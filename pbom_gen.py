#!/usr/bin/env python3
"""
PBOM (Proof Bill of Materials) v1.1.0 — Open-Source Reference Generator & Validator CLI.

Purely descriptive (non-normative on authorship credit), zero-external-dependency Python 3
tool for Lean 4 formal proof packages. Implements:
  - Cross-OS canonical SHA-256 source tree digest (Definition 3.1):
      POSIX '/' paths, Unicode NFC normalization, ascending raw UTF-8 byte order,
      symlinks excluded, CRLF/CR -> LF normalization, lowercase hex per-file SHA-256,
      framed as: path_utf8 || 0x00 || file_sha256_ascii || 0x0A
  - Layer-separated SPDX 3.0 (ISO/IEC 5962:2026) licensing (mandating NOASSERTION when
    upstream lacks an explicit license; optional hash-only redaction for private IP)
  - Pinned Lake dependencies from `lake-manifest.json`
  - Lexer-aware comment stripping (respecting strings `"..."`, char literals `'...'`,
    guillemet identifiers `«...»`, nested `/- ... -/`, and `--` line comments)
  - 12 static Lean 4 TCB/bypass token detectors (core 7 + debug.skipKernelTC, @[csimp],
    partial, unsafeCast, addDeclWithoutChecking) + syntactic vacuity screening
  - Optional in-toto Attestation Framework v1 (`predicateType`) wrapper & SWHID field
  - Descriptive CRediT / CITATION.cff human & automated-tool disclosures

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

PBOM_SPEC_VERSION = "1.1.0"
IN_TOTO_PREDICATE_TYPE = "https://mathadoor-labs.github.io/schemas/pbom/v1.1"

STANDARD_LEAN4_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_COMPILER_AXIOMS = {"Lean.ofReduceBool", "Lean.trustCompiler", "sorryAx"}

IMPORT_RE = re.compile(r"^\s*(?:public\s+)?import\s+([A-Za-z0-9_.]+)", re.MULTILINE)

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
    and guillemet-escaped identifiers `«...»`. Replacing string/guillemet interiors with
    spaces prevents `/-` or `--` inside literals from blinding comment depth tracking.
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
                # Preserve newlines for line-anchored regexes, neutralize interior text
                nl = tok.count("\n")
                out.append('"' + ("\n" * nl if nl else " ") + '"')
            elif tok.startswith("«"):
                nl = tok.count("\n")
                out.append("«" + ("\n" * nl if nl else " ") + "»")
            else:
                out.append("' '")
        else:
            # Inside nested block comment: preserve newlines so line-based regexes stay aligned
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


def scan_lean_tree(pkg_dir: Path, root_modules: list[str] | None = None) -> dict:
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

    # Strict ascending raw UTF-8 byte order (cross-OS deterministic!)
    entries.sort(key=lambda item: item[0])

    imports: dict[str, list[str]] = {}
    outer_sha = hashlib.sha256()
    nonempty_loc = 0
    anticheat = {k: 0 for k in ANTICHEAT_RE}
    vacuity = {k: 0 for k in VACUITY_RE}

    for rel_utf8, rel_nfc, fp in entries:
        raw_norm = normalize_lf(fp.read_bytes())
        inner_hex = hashlib.sha256(raw_norm).hexdigest().lower()
        # Exact Definition 3.1 transcript framing: path_utf8 || 0x00 || sha256_hex || 0x0A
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

    # Compute max DAG depth from root modules (or in-degree 0 roots)
    if not root_modules:
        imported = {d for deps in imports.values() for d in deps if d in imports}
        root_modules = sorted(m for m in imports if m not in imported)[:16]

    max_depth = 0
    q = deque((r, 0) for r in root_modules if r in imports)
    vis = set()
    while q:
        m, d = q.popleft()
        if m in vis:
            continue
        vis.add(m)
        if d > max_depth:
            max_depth = d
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


def parse_manifest(pkg_dir: Path) -> list[dict]:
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
) -> list[dict]:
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


def validate_pbom(doc: dict) -> list[str]:
    errs = []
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
    if doc.get("pbom_spec_version") not in ("1.0.0", "1.1.0"):
        errs.append("pbom_spec_version must be '1.0.0' or '1.1.0'")
    art = doc.get("artifact", {})
    if not re.fullmatch(r"[0-9a-f]{64}", str(art.get("tree_sha256", ""))):
        errs.append("artifact.tree_sha256 must be a 64-char lowercase hex SHA-256")
    if not doc.get("licensing", {}).get("layers"):
        errs.append("licensing.layers must be non-empty")
    return errs


def redact_list(items: list[str]) -> list[str]:
    return ["sha256:" + hashlib.sha256(x.encode("utf-8")).hexdigest()[:16] for x in items]


def main():
    ap = argparse.ArgumentParser(description="Generate and validate a PBOM v1.1.0 manifest for a Lean 4 package.")
    ap.add_argument("package_dir", type=Path, help="Path to Lean 4 package directory")
    ap.add_argument("--name", default=None, help="Override artifact name")
    ap.add_argument("--version", default="1.1.0", help="Artifact version")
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
    ap.add_argument("--out", type=Path, default=None, help="Output PBOM JSON path")
    ap.add_argument("--ci-check", action="store_true", help="Exit non-zero if anti-cheat, axiom, or vacuity checks fail.")
    args = ap.parse_args()

    pkg_dir: Path = args.package_dir.resolve()
    tc_file = pkg_dir / "lean-toolchain"
    tc_ver = tc_file.read_text(encoding="utf-8").strip() if tc_file.exists() else "unknown"

    scan = scan_lean_tree(pkg_dir, args.roots)
    deps = parse_manifest(pkg_dir)
    layers = detect_license_layers(pkg_dir, args.upstream_spdx, args.upstream_copyright, args.redact_private_ip)

    axioms_obs = list(args.axioms)
    has_forbidden_ax = bool(set(axioms_obs) & FORBIDDEN_COMPILER_AXIOMS)
    std_only = (
        (set(axioms_obs).issubset(STANDARD_LEAN4_AXIOMS) and not has_forbidden_ax)
        if axioms_obs
        else (args.checker_status == "PASS")
    )

    root_mods = redact_list(scan["root_modules"]) if args.redact_private_ip else scan["root_modules"]
    cert_decls = redact_list(args.decls) if args.redact_private_ip else args.decls

    pbom = {
        "pbom_spec_version": PBOM_SPEC_VERSION,
        "generated_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "in_toto_predicate_type": IN_TOTO_PREDICATE_TYPE if args.in_toto else None,
        "artifact": {
            "name": args.name or pkg_dir.name,
            "version": args.version,
            "description": f"Formal proof package PBOM generated deterministically from {pkg_dir.name}.",
            "doi": args.doi,
            "repository_url": args.repo_url,
            "swhid": args.swhid,
            "privacy_redacted": bool(args.redact_private_ip),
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
                    "checker_family": args.checker_family,
                    "checker_version": tc_ver,
                    "checker_binary_sha256": args.checker_sha256,
                    "status": args.checker_status,
                    "axioms_observed": axioms_obs,
                    "standard_axioms_only": std_only,
                    "elapsed_seconds": args.elapsed,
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
                    "tool_name": "pbom_gen.py",
                    "version_or_model": PBOM_SPEC_VERSION,
                    "role": "Deterministic cross-OS DAG hashing, SPDX layer inspection, and static anti-cheat/vacuity screening",
                    "deterministic": True,
                }
            ],
        },
    }

    errs = validate_pbom(pbom)
    if errs:
        print("PBOM VALIDATION FAILED:", errs, file=sys.stderr)
        sys.exit(2)

    out_path = args.out or (pkg_dir / "pbom.json")
    out_path.write_text(json.dumps(pbom, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"[PBOM v{PBOM_SPEC_VERSION} VALID] {out_path}")
    print(
        f"  files={scan['file_count']} | loc={scan['nonempty_loc']} | depth={scan['max_dag_depth']} "
        f"| deps={len(deps)} | anticheat_clean={scan['anticheat']['clean']} "
        f"| vacuity={scan['vacuity']['statement_audit_status']} | sha256={scan['tree_sha256'][:16]}..."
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
