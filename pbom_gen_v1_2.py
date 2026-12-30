#!/usr/bin/env python3
"""
PBOM (Proof Bill of Materials) v1.2.0-draft — Open-Source Reference Generator & Validator CLI.

Purely descriptive (non-normative on authorship credit), zero-external-dependency Python 3
tool for Lean 4 formal proof packages. 100% backwards-compatible with PBOM v1.0.0 and v1.1.0.
Implements:
  - Cross-OS canonical SHA-256 source tree digest (Definition 3.1, bit-identical to v1.1.0):
      POSIX '/' paths, Unicode NFC normalization, ascending raw UTF-8 byte order,
      symlinks excluded, CRLF/CR -> LF normalization, lowercase hex per-file SHA-256,
      framed as: path_utf8 || 0x00 || file_sha256_ascii || 0x0A
  - Layer-separated SPDX 3.0 (ISO/IEC 5962:2026) licensing (mandating NOASSERTION when
    upstream lacks an explicit license; optional hash-only redaction for private IP)
  - Pinned Lake dependencies from `lake-manifest.json`
  - Lexer-aware comment stripping (respecting strings `"..."`, char literals `'...'`,
    guillemet identifiers `«...»`, nested `/- ... -/`, and `--` line comments)
  - 12 static Lean 4 TCB/bypass token detectors + syntactic vacuity screening
  - Optional in-toto Attestation Framework v1 (`predicateType`) wrapper & SWHID field
  - Optional PBOM v1.2 `upstream_mathematical_lineage` (`--lineage-file <json>`) strictly
    separating Layer 1 original mathematics (authors/DOIs/arXiv IDs/venues), Layer 2 Lean
    formalizers & independent audits, and Layer 3 extraction/verification tooling scope
  - Optional PBOM v1.2 `conflict_of_interest_disclosure` (`--coi-file <json>` or bundled
    inside `--lineage-file`)
  - Standalone `--validate <pbom.json>` mode validating v1.0.0 / v1.1.0 / v1.2.0 manifests

License: Apache-2.0
"""

from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import os
import platform
import re
import sys
import unicodedata
from collections import deque
from pathlib import Path
from typing import Any

PBOM_SPEC_VERSION = "1.2.0"
SUPPORTED_SPEC_VERSIONS = ("1.0.0", "1.1.0", "1.2.0")
IN_TOTO_PREDICATE_TYPE = "https://mathadoor-labs.github.io/schemas/pbom/v1.2"

STANDARD_LEAN4_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_COMPILER_AXIOMS = {"Lean.ofReduceBool", "Lean.trustCompiler", "sorryAx"}

IMPORT_RE = re.compile(r"^\s*(?:public\s+)?import\s+([A-Za-z0-9_.]+)", re.MULTILINE)
DOI_RE = re.compile(r"^10\.\d{4,9}/[-._;()/:A-Za-z0-9]+$")
ARXIV_RE = re.compile(r"^(\d{4}\.\d{4,5}(v\d+)?|[a-z-]+(\.[A-Z]{2})?/\d{7}(v\d+)?)$")
COMMIT_RE = re.compile(r"^[0-9a-f]{7,40}$")
SWHID_RE = re.compile(r"^swh:1:(cnt|dir|rel|rev|snp):[0-9a-f]{40}(;.*)?$")

ATTRIBUTION_MODELS = {"three-layer-academic", "two-layer-formal", "custom"}
LAYER2_ROLES = {
    "proof_discovery_and_formalization",
    "formal_rewrite",
    "independent_audit",
    "library_foundation",
    "other",
}
LINEAGE_ALLOWED_KEYS = {
    "attribution_model",
    "no_priority_claim_statement",
    "citation_provenance_warning",
    "layer1_original_mathematics",
    "layer2_formalization_and_audits",
    "layer3_extraction_and_verification_scope",
}
LAYER1_ALLOWED_KEYS = {
    "title",
    "authors",
    "year",
    "doi",
    "arxiv_id",
    "publication_venue",
    "citation_verified_via",
    "role_in_proof",
}
LAYER2_ALLOWED_KEYS = {
    "role",
    "authors",
    "automated_assistants",
    "repository_url",
    "pinned_commit",
    "doi",
    "arxiv_id",
    "publication_venue",
    "spdx_id",
    "notes",
}
LAYER3_ALLOWED_KEYS = {
    "scope_summary",
    "extraction_method",
    "checker_families_count",
    "statement_audit_method",
    "upstream_bytes_mutated",
}
COI_ALLOWED_KEYS = {
    "has_conflict_of_interest",
    "statement",
    "funding_sources",
    "commercial_affiliations",
    "ai_vendor_affiliations",
}

ANTICHEAT_RE = {
    # Core 7 (PBOM v1.0)
    "sorry": re.compile(r"\bsorry\b"),
    "admit": re.compile(r"\badmit\b"),
    "custom_axiom": re.compile(r"^\s*(?:private\s+|protected\s+)?axiom\s+", re.MULTILINE),
    "native_decide": re.compile(r"\bnative_decide\b"),
    "unsafe": re.compile(r"^\s*(?:private\s+|protected\s+|noncomputable\s+)?unsafe\s+", re.MULTILINE),
    "implemented_by": re.compile(r"@\[[^\]]*\bimplemented_by\b"),
    "extern": re.compile(r"@\[[^\]]*\bextern\b"),
    # Extended 5 (PBOM v1.1 — 2025/2026 Lean 4 bypass vectors)
    "debug_skip_kernel_tc": re.compile(r"\bdebug\.skipKernelTC\b"),
    "csimp": re.compile(r"@\[[^\]]*\bcsimp\b"),
    "partial_def": re.compile(r"^\s*(?:private\s+|protected\s+|noncomputable\s+)?partial\s+", re.MULTILINE),
    "unsafe_cast": re.compile(r"\bunsafeCast\b"),
    "add_decl_without_checking": re.compile(r"\baddDeclWithoutChecking\b"),
}

VACUITY_RE = {
    "vacuous_prop_true": re.compile(
        r"^\s*(?:private\s+|protected\s+)?(?:def|abbrev|theorem|lemma)\s+[A-Za-z0-9_.]+\b[^:=]*:\s*Prop\s*:=\s*True\b",
        re.MULTILINE,
    ),
    "vacuous_prop_false": re.compile(
        r"^\s*(?:private\s+|protected\s+)?(?:def|abbrev)\s+[A-Za-z0-9_.]+\b[^:=]*:\s*Prop\s*:=\s*False\b",
        re.MULTILINE,
    ),
}

KNOWN_DEP_SPDX = {
    "mathlib": "Apache-2.0",
    "batteries": "Apache-2.0",
    "aesop": "Apache-2.0",
    "Qq": "Apache-2.0",
    "proofwidgets": "Apache-2.0",
    "importGraph": "Apache-2.0",
    "LeanSearchClient": "Apache-2.0",
    "plausible": "Apache-2.0",
    "Cli": "MIT",
}


def normalize_lf(raw: bytes) -> bytes:
    """Normalize CRLF and standalone CR to LF for cross-OS canonical hashing."""
    return raw.replace(b"\r\n", b"\n").replace(b"\r", b"\n")


def canonical_posix_nfc(rel_path: Path) -> str:
    """Return POSIX '/' relative path normalized to Unicode NFC."""
    return unicodedata.normalize("NFC", rel_path.as_posix())


LEX_TOKEN_RE = re.compile(
    r'"(?:\\.|[^"\\])*"|«[^»]*»|(?<![A-Za-z0-9_\'])\'(?:\\.|[^\'\\\n])\'|/-|-/|--[^\n]*'
)


def strip_lean_comments(text: str) -> str:
    """
    C-speed stdlib lexer stripping Lean 4 `--` line comments and nested `/- ... -/`
    block comments while respecting double-quoted strings `"..."`, char literals `'...'`,
    and guillemet-escaped identifiers `«...»`.
    """
    out: list[str] = []
    pos = 0
    depth = 0
    for m in LEX_TOKEN_RE.finditer(text):
        start, end = m.span()
        tok = m.group(0)
        if depth == 0:
            if start > pos:
                out.append(text[pos:start])
            if tok == "/-":
                depth = 1
            elif tok.startswith("--"):
                pass
            elif tok == "-/":
                out.append(tok)
            elif tok.startswith('"'):
                nl = tok.count("\n")
                out.append('"' + ("\n" * nl if nl else " ") + '"')
            elif tok.startswith("«"):
                nl = tok.count("\n")
                out.append("«" + ("\n" * nl if nl else " ") + "»")
            else:
                out.append("' '")
        else:
            if start > pos:
                nl = text.count("\n", pos, start)
                if nl:
                    out.append("\n" * nl)
            if tok == "/-":
                depth += 1
            elif tok == "-/":
                depth -= 1
            else:
                nl = tok.count("\n")
                if nl:
                    out.append("\n" * nl)
        pos = end
    if depth == 0 and pos < len(text):
        out.append(text[pos:])
    return "".join(out)


def detect_source_root(pkg_dir: Path) -> Path:
    if (pkg_dir / "src").is_dir():
        return pkg_dir / "src"
    return pkg_dir


def scan_lean_tree(pkg_dir: Path, root_modules: list[str] | None = None) -> dict[str, Any]:
    src_root = detect_source_root(pkg_dir)
    entries: list[tuple[bytes, str, Path]] = []
    for dp, dns, fns in os.walk(src_root, followlinks=False):
        dns[:] = sorted(d for d in dns if d not in (".lake", ".git", "__pycache__"))
        for fn in fns:
            if not fn.endswith(".lean"):
                continue
            fp = Path(dp) / fn
            if fp.is_symlink():
                continue
            rel_nfc = canonical_posix_nfc(fp.relative_to(src_root))
            entries.append((rel_nfc.encode("utf-8"), rel_nfc, fp))

    entries.sort(key=lambda item: item[0])

    imports: dict[str, list[str]] = {}
    outer_sha = hashlib.sha256()
    nonempty_loc = 0
    anticheat: dict[str, Any] = {k: 0 for k in ANTICHEAT_RE}
    vacuity = {k: 0 for k in VACUITY_RE}

    for rel_utf8, rel_nfc, fp in entries:
        raw_norm = normalize_lf(fp.read_bytes())
        inner_hex = hashlib.sha256(raw_norm).hexdigest().lower()
        outer_sha.update(rel_utf8 + b"\x00" + inner_hex.encode("ascii") + b"\x0A")

        txt = raw_norm.decode("utf-8", errors="ignore")
        nonempty_loc += sum(1 for ln in txt.splitlines() if ln.strip())
        clean = strip_lean_comments(txt)
        mod_name = rel_nfc[:-5].replace("/", ".")
        imports[mod_name] = IMPORT_RE.findall(clean)
        for k, rx in ANTICHEAT_RE.items():
            anticheat[k] += len(rx.findall(clean))
        for k, rx in VACUITY_RE.items():
            vacuity[k] += len(rx.findall(clean))

    if not root_modules:
        imported = {d for deps in imports.values() for d in deps if d in imports}
        root_modules = sorted(m for m in imports if m not in imported)[:16]

    max_depth = 0
    q = deque((r, 0) for r in root_modules if r in imports)
    vis: set[str] = set()
    while q:
        m, d = q.popleft()
        if m in vis:
            continue
        vis.add(m)
        max_depth = max(max_depth, d)
        for dep in imports.get(m, []):
            if dep in imports and dep not in vis:
                q.append((dep, d + 1))

    anticheat["clean"] = all(anticheat[k] == 0 for k in ANTICHEAT_RE)
    stmt_status = (
        "CLEAN"
        if (vacuity["vacuous_prop_true"] == 0 and vacuity["vacuous_prop_false"] == 0)
        else "REQUIRES_MANUAL_REVIEW"
    )

    return {
        "file_count": len(entries),
        "nonempty_loc": nonempty_loc,
        "tree_sha256": outer_sha.hexdigest().lower(),
        "root_modules": root_modules,
        "max_dag_depth": max_depth,
        "anticheat": anticheat,
        "vacuity": {
            **vacuity,
            "statement_audit_status": stmt_status,
            "scope_note": "Syntactic screening only; semantic faithfulness requires human or bridge-theorem statement review.",
        },
    }


def parse_manifest(pkg_dir: Path) -> list[dict[str, Any]]:
    mf = pkg_dir / "lake-manifest.json"
    if not mf.exists():
        return []
    data = json.loads(mf.read_text(encoding="utf-8"))
    deps = []
    for p in data.get("packages", []):
        name = p.get("name", "unknown")
        deps.append({
            "name": name,
            "source_url": p.get("url", ""),
            "pinned_rev": p.get("rev", ""),
            "spdx_id": KNOWN_DEP_SPDX.get(name, "NOASSERTION"),
            "inherited": bool(p.get("inherited", False)),
        })
    return deps


def detect_license_layers(
    pkg_dir: Path,
    upstream_spdx: str | None,
    upstream_copyright: str | None,
    redact_private_ip: bool = False,
) -> list[dict[str, Any]]:
    if redact_private_ip:
        return [
            {
                "scope": "Redacted proprietary Lean proof files (commitment-only privacy profile)",
                "spdx_id": upstream_spdx or "LicenseRef-Proprietary-Private-IP",
                "copyright_holders": [upstream_copyright or "Proprietary Rights Holder"],
                "notice_file": None,
                "notes": "Filenames and declaration identifiers redacted via SHA-256 commitments to avoid leaking trade-secret architecture.",
            }
        ]

    notice_file = None
    for cand in ("UPSTREAM_NOTICE", "NOTICE", "NOTICE.txt"):
        if (pkg_dir / cand).exists():
            notice_file = cand
            break
    lic_file = None
    for cand in ("UPSTREAM_LICENSE", "LICENSE", "LICENSE.txt"):
        if (pkg_dir / cand).exists():
            lic_file = cand
            break

    inferred_spdx = upstream_spdx
    if not inferred_spdx:
        if lic_file:
            txt = (pkg_dir / lic_file).read_text(encoding="utf-8", errors="ignore")
            if "Apache License" in txt and "Version 2.0" in txt:
                inferred_spdx = "Apache-2.0"
            elif "MIT License" in txt:
                inferred_spdx = "MIT"
            else:
                inferred_spdx = "NOASSERTION"
        else:
            inferred_spdx = "NOASSERTION"

    return [
        {
            "scope": "Upstream Lean proof files (src/**/*.lean)",
            "spdx_id": inferred_spdx,
            "copyright_holders": [upstream_copyright] if upstream_copyright else ["See UPSTREAM_NOTICE / original archive"],
            "notice_file": notice_file,
            "notes": (
                "Preserved verbatim without relicensing; NOASSERTION explicitly marks unlicensed upstream code."
                if inferred_spdx == "NOASSERTION"
                else "Upstream license terms and NOTICE preserved verbatim."
            ),
        },
        {
            "scope": "PBOM manifest & verification wrappers (AuditCheck.lean, verify_all.sh, pbom.json)",
            "spdx_id": "Apache-2.0",
            "copyright_holders": ["Kasım Emre Aksoy"],
            "notice_file": None,
            "notes": "Original extraction and verification tooling.",
        },
    ]


def _is_nonempty_str(val: Any) -> bool:
    return isinstance(val, str) and len(val.strip()) > 0


def _validate_nonempty_str_list(val: Any, field: str, errs: list[str], min_items: int = 0) -> None:
    if not isinstance(val, list):
        errs.append(f"{field} must be a list of strings")
        return
    if len(val) < min_items:
        errs.append(f"{field} must have at least {min_items} item(s)")
    for i, item in enumerate(val):
        if not _is_nonempty_str(item):
            errs.append(f"{field}[{i}] must be a non-empty string")


def _validate_optional_regex(val: Any, rx: re.Pattern[str], field: str, errs: list[str]) -> None:
    if val is None:
        return
    if not isinstance(val, str) or not rx.fullmatch(val):
        errs.append(f"{field} has invalid format: {val!r}")


def validate_lineage(lineage: Any) -> list[str]:
    errs: list[str] = []
    if lineage is None:
        return errs
    if not isinstance(lineage, dict):
        return ["upstream_mathematical_lineage must be an object or null"]

    unknown = sorted(set(lineage.keys()) - LINEAGE_ALLOWED_KEYS)
    if unknown:
        errs.append(f"upstream_mathematical_lineage has unexpected keys: {unknown}")

    for req in ("attribution_model", "layer1_original_mathematics", "layer2_formalization_and_audits"):
        if req not in lineage:
            errs.append(f"upstream_mathematical_lineage missing required key: {req}")

    model = lineage.get("attribution_model")
    if model not in ATTRIBUTION_MODELS:
        errs.append(f"upstream_mathematical_lineage.attribution_model must be one of {sorted(ATTRIBUTION_MODELS)}")

    for opt_str in ("no_priority_claim_statement", "citation_provenance_warning"):
        v = lineage.get(opt_str)
        if v is not None and not isinstance(v, str):
            errs.append(f"upstream_mathematical_lineage.{opt_str} must be a string or null")

    # Layer 1: Original Mathematics
    l1 = lineage.get("layer1_original_mathematics")
    if not isinstance(l1, list):
        errs.append("upstream_mathematical_lineage.layer1_original_mathematics must be a list")
    else:
        if model == "three-layer-academic" and len(l1) < 1:
            errs.append("layer1_original_mathematics must have >= 1 entry for three-layer-academic model")
        for idx, item in enumerate(l1):
            pfx = f"upstream_mathematical_lineage.layer1_original_mathematics[{idx}]"
            if not isinstance(item, dict):
                errs.append(f"{pfx} must be an object")
                continue
            bad_k = sorted(set(item.keys()) - LAYER1_ALLOWED_KEYS)
            if bad_k:
                errs.append(f"{pfx} has unexpected keys: {bad_k}")
            if not _is_nonempty_str(item.get("title")):
                errs.append(f"{pfx}.title must be a non-empty string")
            _validate_nonempty_str_list(item.get("authors"), f"{pfx}.authors", errs, min_items=1)
            yr = item.get("year")
            if isinstance(yr, bool) or not isinstance(yr, int) or not (1600 <= yr <= 2100):
                errs.append(f"{pfx}.year must be an integer in [1600, 2100]")
            _validate_optional_regex(item.get("doi"), DOI_RE, f"{pfx}.doi", errs)
            _validate_optional_regex(item.get("arxiv_id"), ARXIV_RE, f"{pfx}.arxiv_id", errs)
            for opt_s in ("publication_venue", "citation_verified_via", "role_in_proof"):
                v = item.get(opt_s)
                if v is not None and not isinstance(v, str):
                    errs.append(f"{pfx}.{opt_s} must be a string or null")

    # Layer 2: Formalization & Audits
    l2 = lineage.get("layer2_formalization_and_audits")
    if not isinstance(l2, list):
        errs.append("upstream_mathematical_lineage.layer2_formalization_and_audits must be a list")
    else:
        if model == "three-layer-academic" and len(l2) < 1:
            errs.append("layer2_formalization_and_audits must have >= 1 entry for three-layer-academic model")
        for idx, item in enumerate(l2):
            pfx = f"upstream_mathematical_lineage.layer2_formalization_and_audits[{idx}]"
            if not isinstance(item, dict):
                errs.append(f"{pfx} must be an object")
                continue
            bad_k = sorted(set(item.keys()) - LAYER2_ALLOWED_KEYS)
            if bad_k:
                errs.append(f"{pfx} has unexpected keys: {bad_k}")
            if item.get("role") not in LAYER2_ROLES:
                errs.append(f"{pfx}.role must be one of {sorted(LAYER2_ROLES)}")
            _validate_nonempty_str_list(item.get("authors"), f"{pfx}.authors", errs, min_items=1)
            if "automated_assistants" in item:
                _validate_nonempty_str_list(item.get("automated_assistants"), f"{pfx}.automated_assistants", errs, min_items=0)
            _validate_optional_regex(item.get("pinned_commit"), COMMIT_RE, f"{pfx}.pinned_commit", errs)
            _validate_optional_regex(item.get("doi"), DOI_RE, f"{pfx}.doi", errs)
            _validate_optional_regex(item.get("arxiv_id"), ARXIV_RE, f"{pfx}.arxiv_id", errs)
            for opt_s in ("repository_url", "publication_venue", "spdx_id", "notes"):
                v = item.get(opt_s)
                if v is not None and not isinstance(v, str):
                    errs.append(f"{pfx}.{opt_s} must be a string or null")

    # Layer 3: Extraction & Verification Scope
    l3 = lineage.get("layer3_extraction_and_verification_scope")
    if model == "three-layer-academic" and not isinstance(l3, dict):
        errs.append("layer3_extraction_and_verification_scope object is required for three-layer-academic model")
    elif l3 is not None:
        if not isinstance(l3, dict):
            errs.append("layer3_extraction_and_verification_scope must be an object or null")
        else:
            bad_k = sorted(set(l3.keys()) - LAYER3_ALLOWED_KEYS)
            if bad_k:
                errs.append(f"layer3_extraction_and_verification_scope has unexpected keys: {bad_k}")
            if not _is_nonempty_str(l3.get("scope_summary")):
                errs.append("layer3_extraction_and_verification_scope.scope_summary must be a non-empty string")
            for opt_s in ("extraction_method", "statement_audit_method"):
                v = l3.get(opt_s)
                if v is not None and not isinstance(v, str):
                    errs.append(f"layer3_extraction_and_verification_scope.{opt_s} must be a string or null")
            cfc = l3.get("checker_families_count")
            if cfc is not None and (isinstance(cfc, bool) or not isinstance(cfc, int) or cfc < 1):
                errs.append("layer3_extraction_and_verification_scope.checker_families_count must be an integer >= 1")
            ubm = l3.get("upstream_bytes_mutated")
            if ubm is not None and (isinstance(ubm, bool) or not isinstance(ubm, int) or ubm < 0):
                errs.append("layer3_extraction_and_verification_scope.upstream_bytes_mutated must be an integer >= 0")

    return errs


def validate_coi(coi: Any) -> list[str]:
    errs: list[str] = []
    if coi is None:
        return errs
    if not isinstance(coi, dict):
        return ["conflict_of_interest_disclosure must be an object or null"]
    unknown = sorted(set(coi.keys()) - COI_ALLOWED_KEYS)
    if unknown:
        errs.append(f"conflict_of_interest_disclosure has unexpected keys: {unknown}")
    if not isinstance(coi.get("has_conflict_of_interest"), bool):
        errs.append("conflict_of_interest_disclosure.has_conflict_of_interest must be a boolean")
    if not _is_nonempty_str(coi.get("statement")):
        errs.append("conflict_of_interest_disclosure.statement must be a non-empty string")
    for list_field in ("funding_sources", "commercial_affiliations", "ai_vendor_affiliations"):
        if list_field in coi:
            _validate_nonempty_str_list(coi[list_field], f"conflict_of_interest_disclosure.{list_field}", errs, min_items=0)
    return errs


def validate_pbom(doc: dict[str, Any]) -> list[str]:
    errs: list[str] = []
    for k in (
        "pbom_spec_version",
        "generated_utc",
        "artifact",
        "toolchain",
        "licensing",
        "dependencies",
        "verification",
        "contributors",
    ):
        if k not in doc:
            errs.append(f"Missing top-level required key: {k}")
    if doc.get("pbom_spec_version") not in SUPPORTED_SPEC_VERSIONS:
        errs.append(f"pbom_spec_version must be one of {SUPPORTED_SPEC_VERSIONS}")
    art = doc.get("artifact", {})
    if not isinstance(art, dict) or not re.fullmatch(r"[0-9a-f]{64}", str(art.get("tree_sha256", ""))):
        errs.append("artifact.tree_sha256 must be a 64-char lowercase hex SHA-256")
    if isinstance(art, dict) and art.get("swhid") is not None:
        _validate_optional_regex(art.get("swhid"), SWHID_RE, "artifact.swhid", errs)
    if not isinstance(doc.get("licensing"), dict) or not doc.get("licensing", {}).get("layers"):
        errs.append("licensing.layers must be non-empty")

    if "upstream_mathematical_lineage" in doc:
        errs.extend(validate_lineage(doc["upstream_mathematical_lineage"]))
    if "conflict_of_interest_disclosure" in doc:
        errs.extend(validate_coi(doc["conflict_of_interest_disclosure"]))
    return errs


def load_lineage_file(path: Path) -> tuple[dict[str, Any] | None, dict[str, Any] | None]:
    """
    Load an optional `--lineage-file` JSON. Supports either:
      1. Wrapper object: {"upstream_mathematical_lineage": {...}, "conflict_of_interest_disclosure": {...}}
      2. Direct lineage object: {"attribution_model": ..., "layer1_original_mathematics": [...], ...}
    """
    raw = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(raw, dict):
        raise TypeError("Lineage JSON file must contain a top-level JSON object")
    if "upstream_mathematical_lineage" in raw or "conflict_of_interest_disclosure" in raw:
        extra = set(raw.keys()) - {"upstream_mathematical_lineage", "conflict_of_interest_disclosure"}
        if extra:
            raise ValueError(f"Lineage wrapper file has unexpected top-level keys: {sorted(extra)}")
        return raw.get("upstream_mathematical_lineage"), raw.get("conflict_of_interest_disclosure")
    return raw, None


def redact_list(items: list[str]) -> list[str]:
    return ["sha256:" + hashlib.sha256(x.encode("utf-8")).hexdigest()[:16] for x in items]


def build_pbom(
    pkg_dir: Path,
    *,
    name: str | None = None,
    version: str = "1.2.0",
    spec_version: str = PBOM_SPEC_VERSION,
    doi: str | None = None,
    repo_url: str | None = None,
    swhid: str | None = None,
    roots: list[str] | None = None,
    decls: list[str] | None = None,
    upstream_spdx: str | None = None,
    upstream_copyright: str | None = None,
    checker_status: str = "NOT_RUN",
    checker_family: str = "lean4-cpp",
    checker_sha256: str | None = None,
    axioms: list[str] | None = None,
    elapsed: float | None = None,
    redact_private_ip: bool = False,
    in_toto: bool = False,
    lineage: dict[str, Any] | None = None,
    coi: dict[str, Any] | None = None,
) -> tuple[dict[str, Any], dict[str, Any], bool]:
    pkg_dir = pkg_dir.resolve()
    tc_file = pkg_dir / "lean-toolchain"
    tc_ver = tc_file.read_text(encoding="utf-8").strip() if tc_file.exists() else "unknown"

    scan = scan_lean_tree(pkg_dir, roots)
    deps = parse_manifest(pkg_dir)
    layers = detect_license_layers(pkg_dir, upstream_spdx, upstream_copyright, redact_private_ip)

    axioms_obs = list(axioms or [])
    has_forbidden_ax = bool(set(axioms_obs) & FORBIDDEN_COMPILER_AXIOMS)
    std_only = (
        (set(axioms_obs).issubset(STANDARD_LEAN4_AXIOMS) and not has_forbidden_ax)
        if axioms_obs
        else (checker_status == "PASS")
    )

    root_mods = redact_list(scan["root_modules"]) if redact_private_ip else scan["root_modules"]
    cert_decls = redact_list(list(decls or [])) if redact_private_ip else list(decls or [])

    predicate_type = (
        f"https://mathadoor-labs.github.io/schemas/pbom/v{'.'.join(spec_version.split('.')[:2])}"
        if in_toto
        else None
    )

    pbom: dict[str, Any] = {
        "pbom_spec_version": spec_version,
        "generated_utc": datetime.datetime.now(datetime.UTC).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "in_toto_predicate_type": predicate_type,
        "artifact": {
            "name": name or pkg_dir.name,
            "version": version,
            "description": f"Formal proof package PBOM generated deterministically from {pkg_dir.name}.",
            "doi": doi,
            "repository_url": repo_url,
            "swhid": swhid,
            "privacy_redacted": bool(redact_private_ip),
            "root_modules": root_mods,
            "certified_declarations": cert_decls,
            "source_file_count": scan["file_count"],
            "nonempty_loc": scan["nonempty_loc"],
            "max_dag_depth": scan["max_dag_depth"],
            "tree_sha256": scan["tree_sha256"],
            "canonicalization": {
                "digest_algorithm": "SHA-256",
                "path_separator": "/",
                "path_unicode_normalization": "NFC",
                "sort_order": "utf8_bytes_asc",
                "line_endings": "LF",
                "hex_case": "lowercase",
                "symlinks_excluded": True,
                "record_format": "path_utf8 || 0x00 || file_sha256_hex || 0x0A",
            },
        },
        "toolchain": {
            "prover": "lean4",
            "version": tc_ver,
            "compiler_flags": ["autoImplicit=false"],
            "os_arch": f"{platform.system().lower()}-{platform.machine()}",
        },
        "licensing": {"layers": layers},
        "dependencies": deps,
        "verification": {
            "kernel_checkers": [
                {
                    "checker_name": "lean4-kernel",
                    "checker_family": checker_family,
                    "checker_version": tc_ver,
                    "checker_binary_sha256": checker_sha256,
                    "status": checker_status,
                    "axioms_observed": axioms_obs,
                    "standard_axioms_only": std_only,
                    "elapsed_seconds": elapsed,
                }
            ],
            "static_anticheat": scan["anticheat"],
            "semantic_non_vacuity": scan["vacuity"],
        },
        "contributors": {
            "human_contributors": [
                {
                    "name": "Kasım Emre Aksoy",
                    "orcid": "0009-0009-9200-5274",
                    "affiliation": "Independent Researcher, Istanbul, Türkiye",
                    "credit_roles": ["Data curation", "Software", "Validation", "Writing - original draft"],
                }
            ],
            "automated_tools": [
                {
                    "tool_name": "pbom_gen_v1_2.py",
                    "version_or_model": spec_version,
                    "role": "Deterministic cross-OS DAG hashing, SPDX layer inspection, static anti-cheat/vacuity screening, and optional three-layer lineage validation",
                    "deterministic": True,
                }
            ],
        },
    }

    if lineage is not None:
        pbom["upstream_mathematical_lineage"] = lineage
    if coi is not None:
        pbom["conflict_of_interest_disclosure"] = coi

    return pbom, scan, has_forbidden_ax


def main() -> None:
    ap = argparse.ArgumentParser(description="Generate and validate a PBOM v1.2.0-draft manifest for a Lean 4 package.")
    ap.add_argument("package_dir", nargs="?", type=Path, help="Path to Lean 4 package directory")
    ap.add_argument("--validate", type=Path, default=None, help="Validate an existing PBOM JSON file (v1.0.0/v1.1.0/v1.2.0) and exit")
    ap.add_argument("--name", default=None, help="Override artifact name")
    ap.add_argument("--version", default="1.2.0", help="Artifact version")
    ap.add_argument("--spec-version", choices=["1.1.0", "1.2.0"], default=PBOM_SPEC_VERSION, help="PBOM spec version to emit")
    ap.add_argument("--doi", default=None, help="Optional DOI")
    ap.add_argument("--repo-url", default=None, help="Optional public repository URL")
    ap.add_argument("--swhid", default=None, help="Optional SWHID (ISO/IEC 18670:2025)")
    ap.add_argument("--roots", nargs="*", default=None, help="Root Lean modules")
    ap.add_argument("--decls", nargs="*", default=[], help="Certified target declarations")
    ap.add_argument("--upstream-spdx", default=None, help="Explicit SPDX ID for upstream Lean files (or NOASSERTION)")
    ap.add_argument("--upstream-copyright", default=None, help="Upstream copyright holder(s)")
    ap.add_argument("--checker-status", choices=["PASS", "FAIL", "NOT_RUN"], default="NOT_RUN")
    ap.add_argument("--checker-family", default="lean4-cpp", help="Checker implementation family")
    ap.add_argument("--checker-sha256", default=None, help="SHA-256 digest of checker binary")
    ap.add_argument("--axioms", nargs="*", default=[], help="Observed axioms from #print axioms")
    ap.add_argument("--elapsed", type=float, default=None, help="Kernel verification runtime in seconds")
    ap.add_argument("--redact-private-ip", action="store_true", help="Hash-only privacy profile for closed-IP certificates")
    ap.add_argument("--in-toto", action="store_true", help="Emit in-toto Attestation Framework v1 predicateType metadata")
    ap.add_argument("--lineage-file", type=Path, default=None, help="Optional JSON file providing PBOM v1.2 upstream_mathematical_lineage (and optional conflict_of_interest_disclosure)")
    ap.add_argument("--coi-file", type=Path, default=None, help="Optional JSON file providing conflict_of_interest_disclosure")
    ap.add_argument("--out", type=Path, default=None, help="Output PBOM JSON path")
    ap.add_argument("--ci-check", action="store_true", help="Exit non-zero if anti-cheat, axiom, or vacuity checks fail.")
    args = ap.parse_args()

    if args.validate is not None:
        try:
            doc = json.loads(args.validate.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError) as exc:
            print(f"PBOM JSON PARSE FAILED: {exc}", file=sys.stderr)
            sys.exit(2)
        errs = validate_pbom(doc) if isinstance(doc, dict) else ["Top-level PBOM must be a JSON object"]
        if errs:
            print("PBOM VALIDATION FAILED:", errs, file=sys.stderr)
            sys.exit(2)
        print(f"[PBOM v{doc.get('pbom_spec_version')} VALID] {args.validate}")
        return

    if args.package_dir is None:
        ap.error("package_dir is required unless --validate is supplied")

    lineage_obj: dict[str, Any] | None = None
    coi_obj: dict[str, Any] | None = None
    if args.lineage_file is not None:
        try:
            lineage_obj, coi_from_lineage = load_lineage_file(args.lineage_file)
            coi_obj = coi_from_lineage
        except (OSError, json.JSONDecodeError, TypeError, ValueError) as exc:
            print(f"LINEAGE FILE LOAD FAILED: {exc}", file=sys.stderr)
            sys.exit(2)

    if args.coi_file is not None:
        try:
            coi_obj = json.loads(args.coi_file.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError) as exc:
            print(f"COI FILE LOAD FAILED: {exc}", file=sys.stderr)
            sys.exit(2)

    pbom, scan, has_forbidden_ax = build_pbom(
        args.package_dir,
        name=args.name,
        version=args.version,
        spec_version=args.spec_version,
        doi=args.doi,
        repo_url=args.repo_url,
        swhid=args.swhid,
        roots=args.roots,
        decls=args.decls,
        upstream_spdx=args.upstream_spdx,
        upstream_copyright=args.upstream_copyright,
        checker_status=args.checker_status,
        checker_family=args.checker_family,
        checker_sha256=args.checker_sha256,
        axioms=args.axioms,
        elapsed=args.elapsed,
        redact_private_ip=args.redact_private_ip,
        in_toto=args.in_toto,
        lineage=lineage_obj,
        coi=coi_obj,
    )

    errs = validate_pbom(pbom)
    if errs:
        print("PBOM VALIDATION FAILED:", errs, file=sys.stderr)
        sys.exit(2)

    out_path = args.out or (args.package_dir.resolve() / "pbom.json")
    out_path.write_text(json.dumps(pbom, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"[PBOM v{args.spec_version} VALID] {out_path}")
    print(
        f"  files={scan['file_count']} | loc={scan['nonempty_loc']} | depth={scan['max_dag_depth']} "
        f"| deps={len(pbom['dependencies'])} | anticheat_clean={scan['anticheat']['clean']} "
        f"| vacuity={scan['vacuity']['statement_audit_status']} | lineage={lineage_obj is not None} "
        f"| coi={coi_obj is not None} | sha256={scan['tree_sha256'][:16]}..."
    )
    if args.ci_check:
        ac_ok = bool(scan["anticheat"]["clean"])
        vac_ok = scan["vacuity"]["statement_audit_status"] == "CLEAN"
        if not (ac_ok and vac_ok and not has_forbidden_ax):
            print(
                f"[PBOM CI-CHECK FAILED] anticheat_clean={ac_ok}, vacuity={scan['vacuity']['statement_audit_status']}, forbidden_axioms={has_forbidden_ax}",
                file=sys.stderr,
            )
            sys.exit(3)
        print("[PBOM CI-CHECK PASS] 0 anti-cheat tokens / 0 forbidden axioms / 0 vacuous syntactic targets.")


if __name__ == "__main__":
    main()
