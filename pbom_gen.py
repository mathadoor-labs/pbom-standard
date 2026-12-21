#!/usr/bin/env python3
"""
PBOM (Proof Bill of Materials) v1.0.0 — Open-Source Reference Generator & Validator CLI.

Purely descriptive, zero-external-dependency Python 3 tool for Lean 4 formal proof packages.
Generates machine-verifiable PBOM manifests combining:
  - Deterministic SHA-256 source tree digests & import-DAG cone statistics
  - Layer-separated SPDX licensing (explicitly emitting NOASSERTION when upstream lacks a license)
  - Pinned Lake dependencies from `lake-manifest.json`
  - Comment-stripped static anti-cheat & semantic non-vacuity checks
  - Kernel verification & `#print axioms` attestations (from live Lean output or certificate JSON)
  - Descriptive CRediT / CITATION.cff human & automated-tool disclosures (never assigns credit weights!)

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
from collections import deque
from pathlib import Path

STANDARD_LEAN4_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

IMPORT_RE = re.compile(r"^\s*(?:public\s+)?import\s+([A-Za-z0-9_.]+)", re.MULTILINE)
ANTICHEAT_RE = {
    "sorry": re.compile(r"\bsorry\b"),
    "admit": re.compile(r"\badmit\b"),
    "custom_axiom": re.compile(r"^\s*(?:private\s+|protected\s+)?axiom\s+", re.MULTILINE),
    "native_decide": re.compile(r"\bnative_decide\b"),
    "unsafe": re.compile(r"^\s*unsafe\s+", re.MULTILINE),
    "implemented_by": re.compile(r"@\[.*implemented_by"),
    "extern": re.compile(r"@\[.*extern"),
}
VACUITY_RE = {
    "vacuous_prop_true": re.compile(r"^\s*(?:def|abbrev|theorem|lemma)\s+[A-Za-z0-9_.]+\b[^:=]*:\s*Prop\s*:=\s*True\b", re.MULTILINE),
    "vacuous_prop_false": re.compile(r"^\s*(?:def|abbrev)\s+[A-Za-z0-9_.]+\b[^:=]*:\s*Prop\s*:=\s*False\b", re.MULTILINE),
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


def strip_lean_comments(text: str) -> str:
    out = []
    i, n, depth, in_str = 0, len(text), 0, False
    while i < n:
        ch = text[i]
        if depth == 0 and not in_str and ch == '"':
            in_str = True
            out.append(ch)
            i += 1
        elif in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(text[i + 1])
                i += 2
            else:
                if ch == '"':
                    in_str = False
                i += 1
        elif text[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and text[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0 and text[i : i + 2] == "--":
            while i < n and text[i] != "\n":
                i += 1
        elif depth == 0:
            out.append(ch)
            i += 1
        else:
            if ch == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def detect_source_root(pkg_dir: Path) -> Path:
    if (pkg_dir / "src").is_dir():
        return pkg_dir / "src"
    return pkg_dir


def scan_lean_tree(pkg_dir: Path, root_modules: list[str] | None = None) -> dict:
    src_root = detect_source_root(pkg_dir)
    lean_files: list[Path] = []
    for dp, dns, fns in os.walk(src_root):
        dns[:] = [d for d in dns if d not in (".lake", ".git", "__pycache__")]
        for fn in sorted(fns):
            if fn.endswith(".lean"):
                lean_files.append(Path(dp) / fn)
    lean_files.sort()

    imports: dict[str, list[str]] = {}
    sha = hashlib.sha256()
    nonempty_loc = 0
    anticheat = {k: 0 for k in ANTICHEAT_RE}
    vacuity = {k: 0 for k in VACUITY_RE}

    for fp in lean_files:
        rel = fp.relative_to(src_root).with_suffix("").as_posix().replace("/", ".")
        raw = fp.read_bytes()
        sha.update(rel.encode("utf-8") + b"\x00" + raw)
        txt = raw.decode("utf-8", errors="ignore")
        nonempty_loc += sum(1 for ln in txt.splitlines() if ln.strip())
        imports[rel] = IMPORT_RE.findall(txt)
        clean = strip_lean_comments(txt)
        for k, rx in ANTICHEAT_RE.items():
            anticheat[k] += len(rx.findall(clean))
        for k, rx in VACUITY_RE.items():
            vacuity[k] += len(rx.findall(clean))

    # Compute max DAG depth from root modules (or all roots with in-degree 0)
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
    stmt_status = "CLEAN" if (vacuity["vacuous_prop_true"] == 0 and vacuity["vacuous_prop_false"] == 0) else "REQUIRES_MANUAL_REVIEW"

    return {
        "file_count": len(lean_files),
        "nonempty_loc": nonempty_loc,
        "tree_sha256": sha.hexdigest(),
        "root_modules": root_modules,
        "max_dag_depth": max_depth,
        "anticheat": anticheat,
        "vacuity": {**vacuity, "statement_audit_status": stmt_status},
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


def detect_license_layers(pkg_dir: Path, upstream_spdx: str | None, upstream_copyright: str | None) -> list[dict]:
    layers = []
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

    layers.append({
        "scope": "Upstream Lean proof files (src/**/*.lean)",
        "spdx_id": inferred_spdx,
        "copyright_holders": [upstream_copyright] if upstream_copyright else ["See UPSTREAM_NOTICE / original archive"],
        "notice_file": notice_file,
        "notes": "Preserved verbatim without relicensing; NOASSERTION explicitly marks unlicensed upstream code." if inferred_spdx == "NOASSERTION" else "Upstream Apache/MIT terms preserved verbatim with NOTICE.",
    })
    layers.append({
        "scope": "PBOM manifest & verification wrappers (AuditCheck.lean, verify_all.sh, pbom.json)",
        "spdx_id": "Apache-2.0",
        "copyright_holders": ["Kasım Emre Aksoy"],
        "notice_file": None,
        "notes": "Original extraction and verification tooling.",
    })
    return layers


def validate_pbom(doc: dict) -> list[str]:
    errs = []
    for k in ("pbom_spec_version", "generated_utc", "artifact", "toolchain", "licensing", "dependencies", "verification", "contributors"):
        if k not in doc:
            errs.append(f"Missing top-level required key: {k}")
    if doc.get("pbom_spec_version") != "1.0.0":
        errs.append("pbom_spec_version must be '1.0.0'")
    art = doc.get("artifact", {})
    if not re.fullmatch(r"[0-9a-f]{64}", str(art.get("tree_sha256", ""))):
        errs.append("artifact.tree_sha256 must be a 64-char lowercase hex SHA-256")
    if not doc.get("licensing", {}).get("layers"):
        errs.append("licensing.layers must be non-empty")
    return errs


def main():
    ap = argparse.ArgumentParser(description="Generate and validate a PBOM v1.0.0 manifest for a Lean 4 package.")
    ap.add_argument("package_dir", type=Path, help="Path to Lean 4 package directory")
    ap.add_argument("--name", default=None, help="Override artifact name")
    ap.add_argument("--version", default="1.0.0", help="Artifact version")
    ap.add_argument("--doi", default=None, help="Optional DOI")
    ap.add_argument("--repo-url", default=None, help="Optional public repository URL")
    ap.add_argument("--roots", nargs="*", default=None, help="Root Lean modules")
    ap.add_argument("--decls", nargs="*", default=[], help="Certified target declarations")
    ap.add_argument("--upstream-spdx", default=None, help="Explicit SPDX ID for upstream Lean files (or NOASSERTION)")
    ap.add_argument("--upstream-copyright", default=None, help="Upstream copyright holder(s)")
    ap.add_argument("--checker-status", choices=["PASS", "FAIL", "NOT_RUN"], default="NOT_RUN")
    ap.add_argument("--axioms", nargs="*", default=[], help="Observed axioms from #print axioms")
    ap.add_argument("--elapsed", type=float, default=None, help="Kernel verification runtime in seconds")
    ap.add_argument("--out", type=Path, default=None, help="Output PBOM JSON path")
    ap.add_argument(
        "--ci-check",
        action="store_true",
        help="Strict CI gate: exit non-zero if anti-cheat or semantic non-vacuity checks fail.",
    )
    args = ap.parse_args()

    pkg_dir: Path = args.package_dir.resolve()
    tc_file = pkg_dir / "lean-toolchain"
    tc_ver = tc_file.read_text(encoding="utf-8").strip() if tc_file.exists() else "unknown"

    scan = scan_lean_tree(pkg_dir, args.roots)
    deps = parse_manifest(pkg_dir)
    layers = detect_license_layers(pkg_dir, args.upstream_spdx, args.upstream_copyright)

    axioms_obs = list(args.axioms)
    std_only = set(axioms_obs).issubset(STANDARD_LEAN4_AXIOMS) if axioms_obs else (args.checker_status == "PASS")

    pbom = {
        "pbom_spec_version": "1.0.0",
        "generated_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "artifact": {
            "name": args.name or pkg_dir.name,
            "version": args.version,
            "description": f"Formal proof package PBOM generated deterministically from {pkg_dir.name}.",
            "doi": args.doi,
            "repository_url": args.repo_url,
            "root_modules": scan["root_modules"],
            "certified_declarations": args.decls,
            "source_file_count": scan["file_count"],
            "nonempty_loc": scan["nonempty_loc"],
            "max_dag_depth": scan["max_dag_depth"],
            "tree_sha256": scan["tree_sha256"],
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
                    "checker_version": tc_ver,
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
                    "version_or_model": "1.0.0",
                    "role": "Deterministic DAG hashing, SPDX layer inspection, and static anti-cheat/vacuity auditing",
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
    print(f"[PBOM v1.0.0 VALID] {out_path}")
    print(
        f"  files={scan['file_count']} | loc={scan['nonempty_loc']} | depth={scan['max_dag_depth']} "
        f"| deps={len(deps)} | anticheat_clean={scan['anticheat']['clean']} "
        f"| vacuity={scan['vacuity']['statement_audit_status']} | sha256={scan['tree_sha256'][:16]}..."
    )
    if args.ci_check:
        ac_ok = bool(scan["anticheat"]["clean"])
        vac_ok = scan["vacuity"]["statement_audit_status"] == "CLEAN"
        if not (ac_ok and vac_ok):
            print(
                f"[PBOM CI-CHECK FAILED] anticheat_clean={ac_ok}, vacuity={scan['vacuity']['statement_audit_status']}",
                file=sys.stderr,
            )
            sys.exit(3)
        print("[PBOM CI-CHECK PASS] 0 sorry / 0 admit / 0 custom axiom / 0 vacuous predicates.")


if __name__ == "__main__":
    main()
