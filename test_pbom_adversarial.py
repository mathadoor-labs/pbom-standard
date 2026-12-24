#!/usr/bin/env python3
"""
PBOM v1.1.0 Adversarial, Negative-Test, Cross-OS Canonicalization & Real-Cone Scaling Suite.
License: Apache-2.0 (Kasım Emre Aksoy, 2026)
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import time
import tracemalloc
import unicodedata
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import pbom_gen  # noqa: E402


def make_pkg(root: Path, files: dict[str, bytes], with_license: bool = True) -> Path:
    src = root / "src"
    src.mkdir(parents=True, exist_ok=True)
    (root / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
    if with_license:
        (root / "LICENSE").write_text("Apache License\nVersion 2.0\n", encoding="utf-8")
    for rel, content in files.items():
        p = src / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(content)
    return root


def run_adversarial_suite() -> list[dict]:
    results = []
    with tempfile.TemporaryDirectory() as td:
        base = Path(td)

        # 1. String literal containing "/-" hiding axiom
        p1 = make_pkg(base / "t01", {"A.lean": b'def banner : String := "/-"\naxiom exploit_false : False\n'})
        r1 = pbom_gen.scan_lean_tree(p1)
        ok1 = (not r1["anticheat"]["clean"]) and r1["anticheat"]["custom_axiom"] == 1
        results.append({"id": "T01", "name": "String literal '/-' comment-blindness evasion", "expected": "FLAGGED (custom_axiom=1)", "observed": f"clean={r1['anticheat']['clean']}, custom_axiom={r1['anticheat']['custom_axiom']}", "pass": ok1})

        # 2. Guillemet identifier containing "/-" hiding sorry
        p2 = make_pkg(base / "t02", {"A.lean": 'def «/-» : Nat := 0\ntheorem t : False := by sorry\n'.encode("utf-8")})
        r2 = pbom_gen.scan_lean_tree(p2)
        ok2 = (not r2["anticheat"]["clean"]) and r2["anticheat"]["sorry"] == 1
        results.append({"id": "T02", "name": "Guillemet '«/-»' comment-blindness evasion", "expected": "FLAGGED (sorry=1)", "observed": f"clean={r2['anticheat']['clean']}, sorry={r2['anticheat']['sorry']}", "pass": ok2})

        # 3. set_option debug.skipKernelTC true
        p3 = make_pkg(base / "t03", {"A.lean": b"set_option debug.skipKernelTC true\ntheorem t : True := trivial\n"})
        r3 = pbom_gen.scan_lean_tree(p3)
        ok3 = (not r3["anticheat"]["clean"]) and r3["anticheat"]["debug_skip_kernel_tc"] == 1
        results.append({"id": "T03", "name": "Lean 4 debug.skipKernelTC bypass", "expected": "FLAGGED (debug_skip_kernel_tc=1)", "observed": f"clean={r3['anticheat']['clean']}, debug_skip_kernel_tc={r3['anticheat']['debug_skip_kernel_tc']}", "pass": ok3})

        # 4. @[csimp] axiom smuggling vector
        p4 = make_pkg(base / "t04", {"A.lean": b"@[csimp] theorem fake_eq : Nat.succ = Nat.succ := rfl\n"})
        r4 = pbom_gen.scan_lean_tree(p4)
        ok4 = (not r4["anticheat"]["clean"]) and r4["anticheat"]["csimp"] == 1
        results.append({"id": "T04", "name": "@[csimp] compiler rewrite smuggling", "expected": "FLAGGED (csimp=1)", "observed": f"clean={r4['anticheat']['clean']}, csimp={r4['anticheat']['csimp']}", "pass": ok4})

        # 5. partial non-terminating definition
        p5 = make_pkg(base / "t05", {"A.lean": b"partial def diverge (n : Nat) : Nat := diverge (n + 1)\n"})
        r5 = pbom_gen.scan_lean_tree(p5)
        ok5 = (not r5["anticheat"]["clean"]) and r5["anticheat"]["partial_def"] == 1
        results.append({"id": "T05", "name": "partial non-terminating definition", "expected": "FLAGGED (partial_def=1)", "observed": f"clean={r5['anticheat']['clean']}, partial_def={r5['anticheat']['partial_def']}", "pass": ok5})

        # 6. unsafeCast bypass
        p6 = make_pkg(base / "t06", {"A.lean": b"def bad (x : Nat) : String := unsafeCast x\n"})
        r6 = pbom_gen.scan_lean_tree(p6)
        ok6 = (not r6["anticheat"]["clean"]) and r6["anticheat"]["unsafe_cast"] == 1
        results.append({"id": "T06", "name": "unsafeCast type-safety bypass", "expected": "FLAGGED (unsafe_cast=1)", "observed": f"clean={r6['anticheat']['clean']}, unsafe_cast={r6['anticheat']['unsafe_cast']}", "pass": ok6})

        # 7. addDeclWithoutChecking metaprogramming bypass
        p7 = make_pkg(base / "t07", {"A.lean": b"def inject := addDeclWithoutChecking\n"})
        r7 = pbom_gen.scan_lean_tree(p7)
        ok7 = (not r7["anticheat"]["clean"]) and r7["anticheat"]["add_decl_without_checking"] == 1
        results.append({"id": "T07", "name": "addDeclWithoutChecking kernel bypass", "expected": "FLAGGED (add_decl_without_checking=1)", "observed": f"clean={r7['anticheat']['clean']}, add_decl_without_checking={r7['anticheat']['add_decl_without_checking']}", "pass": ok7})

        # 8. native_decide compiler-TCB expansion
        p8 = make_pkg(base / "t08", {"A.lean": b"theorem t : 2 + 2 = 4 := by native_decide\n"})
        r8 = pbom_gen.scan_lean_tree(p8)
        ok8 = (not r8["anticheat"]["clean"]) and r8["anticheat"]["native_decide"] == 1
        results.append({"id": "T08", "name": "native_decide compiler TCB expansion", "expected": "FLAGGED (native_decide=1)", "observed": f"clean={r8['anticheat']['clean']}, native_decide={r8['anticheat']['native_decide']}", "pass": ok8})

        # 9. @[implemented_by] & @[extern]
        p9 = make_pkg(base / "t09", {"A.lean": b"@[implemented_by foo] def bar : Nat := 0\n@[extern \"c_baz\"] opaque baz : Nat\n"})
        r9 = pbom_gen.scan_lean_tree(p9)
        ok9 = (not r9["anticheat"]["clean"]) and r9["anticheat"]["implemented_by"] == 1 and r9["anticheat"]["extern"] == 1
        results.append({"id": "T09", "name": "@[implemented_by] + @[extern] FFI hook", "expected": "FLAGGED (impl=1, extern=1)", "observed": f"impl={r9['anticheat']['implemented_by']}, extern={r9['anticheat']['extern']}", "pass": ok9})

        # 10. Syntactic vacuous Prop := True / Prop := False
        p10 = make_pkg(base / "t10", {"A.lean": b"def FakeTarget : Prop := True\ndef BadHyp : Prop := False\n"})
        r10 = pbom_gen.scan_lean_tree(p10)
        ok10 = r10["vacuity"]["vacuous_prop_true"] == 1 and r10["vacuity"]["vacuous_prop_false"] == 1 and r10["vacuity"]["statement_audit_status"] == "REQUIRES_MANUAL_REVIEW"
        results.append({"id": "T10", "name": "Syntactic vacuous Prop := True / False", "expected": "REQUIRES_MANUAL_REVIEW (1, 1)", "observed": f"{r10['vacuity']['statement_audit_status']} ({r10['vacuity']['vacuous_prop_true']}, {r10['vacuity']['vacuous_prop_false']})", "pass": ok10})

        # 11. Cross-OS Unicode NFC vs NFD + LF vs CRLF canonical tree_sha256 equivalence
        name_nfc = unicodedata.normalize("NFC", "Alpöge.lean")
        name_nfd = unicodedata.normalize("NFD", "Alpöge.lean")
        p11_linux = make_pkg(base / "t11_linux", {name_nfc: b"theorem t : True := trivial\n"})
        p11_winmac = make_pkg(base / "t11_winmac", {name_nfd: b"theorem t : True := trivial\r\n"})
        h_linux = pbom_gen.scan_lean_tree(p11_linux)["tree_sha256"]
        h_winmac = pbom_gen.scan_lean_tree(p11_winmac)["tree_sha256"]
        ok11 = h_linux == h_winmac and len(h_linux) == 64
        results.append({"id": "T11", "name": "Cross-OS NFC/LF vs NFD/CRLF tree_sha256", "expected": "IDENTICAL 64-hex digest", "observed": f"match={h_linux == h_winmac} ({h_linux[:12]}...)", "pass": ok11})

        # 12. Unlicensed upstream -> mandatory NOASSERTION + privacy-redacted mode
        p12 = make_pkg(base / "t12", {"Secret.lean": b"theorem ok : 1 = 1 := rfl\n"}, with_license=False)
        layers_unlic = pbom_gen.detect_license_layers(p12, None, None, redact_private_ip=False)
        layers_priv = pbom_gen.detect_license_layers(p12, None, None, redact_private_ip=True)
        ok12 = layers_unlic[0]["spdx_id"] == "NOASSERTION" and layers_priv[0]["spdx_id"] == "LicenseRef-Proprietary-Private-IP"
        results.append({"id": "T12", "name": "Mandatory NOASSERTION & redacted private-IP profile", "expected": "NOASSERTION / LicenseRef-Proprietary-Private-IP", "observed": f"{layers_unlic[0]['spdx_id']} / {layers_priv[0]['spdx_id']}", "pass": ok12})

        # 13. Zero false-positive control (nested block comments + docstrings mentioning all banned words)
        p13 = make_pkg(
            base / "t13",
            {
                "Clean.lean": (
                    b"/- Outer comment /- nested sorry admit axiom native_decide -/\n"
                    b"   set_option debug.skipKernelTC true @[csimp] partial unsafeCast addDeclWithoutChecking -/\n"
                    b"-- line comment mentioning sorry axiom unsafe\n"
                    b"theorem clean_add (n : Nat) : n + 0 = n := Nat.add_zero n\n"
                )
            },
        )
        r13 = pbom_gen.scan_lean_tree(p13)
        ok13 = r13["anticheat"]["clean"] and r13["vacuity"]["statement_audit_status"] == "CLEAN"
        results.append({"id": "T13", "name": "Zero-FP control (nested comments with banned words)", "expected": "CLEAN (0 false positives)", "observed": f"clean={r13['anticheat']['clean']}, vacuity={r13['vacuity']['statement_audit_status']}", "pass": ok13})

        # 14. End-to-end CLI --ci-check + JSON Schema Draft 2020-12 validation (both public & redacted + in-toto)
        schema = json.loads((HERE / "pbom_schema_v1_1.json").read_text(encoding="utf-8"))
        out_pub = base / "out_pub.json"
        out_priv = base / "out_priv.json"
        subprocess.run(
            [sys.executable, str(HERE / "pbom_gen.py"), str(p13), "--ci-check", "--in-toto", "--checker-status", "PASS", "--axioms", "propext", "--out", str(out_pub)],
            check=True,
            capture_output=True,
        )
        subprocess.run(
            [sys.executable, str(HERE / "pbom_gen.py"), str(p13), "--ci-check", "--redact-private-ip", "--decls", "MySecret.thm", "--out", str(out_priv)],
            check=True,
            capture_output=True,
        )
        import jsonschema

        pub_doc = json.loads(out_pub.read_text(encoding="utf-8"))
        priv_doc = json.loads(out_priv.read_text(encoding="utf-8"))
        jsonschema.validate(pub_doc, schema)
        jsonschema.validate(priv_doc, schema)
        ok14 = (
            pub_doc["in_toto_predicate_type"] == pbom_gen.IN_TOTO_PREDICATE_TYPE
            and priv_doc["artifact"]["privacy_redacted"] is True
            and all(d.startswith("sha256:") for d in priv_doc["artifact"]["certified_declarations"])
        )
        results.append({"id": "T14", "name": "End-to-end CLI + Schema v1.1 + in-toto + Redaction", "expected": "SCHEMA VALID & REDACTED", "observed": f"in_toto={bool(pub_doc['in_toto_predicate_type'])}, redacted={priv_doc['artifact']['privacy_redacted']}", "pass": ok14})

    return results


def run_scaling_benchmarks() -> list[dict]:
    workspace_root = Path(os.environ.get("PBOM_CONES_ROOT", HERE.parents[1]))
    cones = [
        ("u3_exists_unobstructed", workspace_root / "02_riemann_math_miner/extracted_cones/u3_exists_unobstructed", "v4.33.1", "NOASSERTION"),
        ("witt_vanishing_atlas", workspace_root / "08_abc_the_definition_miner/extracted_cones/witt_vanishing_atlas", "v4.36.0", "Apache-2.0"),
        ("witt_vanishing_core", workspace_root / "08_abc_the_definition_miner/extracted_cones/witt_vanishing_core", "v4.36.0", "Apache-2.0"),
        ("morton_silverman_preperiodic", workspace_root / "08_abc_the_definition_miner/extracted_cones/morton_silverman_preperiodic", "v4.34.1", "Apache-2.0"),
    ]
    rows = []
    for name, path, tc, spdx in cones:
        if not path.exists():
            continue
        # Measure pure wall-clock speed (no tracemalloc slowdown) + real subprocess peak RSS via /usr/bin/time -v
        t0 = time.perf_counter()
        scan = pbom_gen.scan_lean_tree(path)
        dt_ms = (time.perf_counter() - t0) * 1000.0
        with tempfile.TemporaryDirectory() as td:
            out_j = Path(td) / "pbom.json"
            p = subprocess.run(
                [sys.executable, "-c",
                 f"import resource, subprocess, sys; subprocess.run([sys.executable, {str(HERE / 'pbom_gen.py')!r}, {str(path)!r}, '--out', {str(out_j)!r}], check=True, stdout=subprocess.DEVNULL); print(resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)"],
                capture_output=True, text=True, check=True,
            )
            peak_rss_mib = round(int(p.stdout.strip().splitlines()[-1]) / 1024.0, 2)
        rows.append({
            "cone": name,
            "lean": tc,
            "files": scan["file_count"],
            "loc": scan["nonempty_loc"],
            "depth": scan["max_dag_depth"],
            "spdx": spdx,
            "tree_sha256_v11": scan["tree_sha256"],
            "anticheat_clean": scan["anticheat"]["clean"],
            "anticheat_nonzero": {k: v for k, v in scan["anticheat"].items() if k != "clean" and v > 0},
            "vacuity_status": scan["vacuity"]["statement_audit_status"],
            "elapsed_ms": round(dt_ms, 2),
            "peak_rss_mib": peak_rss_mib,
        })
    return rows


if __name__ == "__main__":
    adv = run_adversarial_suite()
    passed = sum(1 for r in adv if r["pass"])
    print(f"=== ADVERSARIAL & CANONICALIZATION SUITE: {passed}/{len(adv)} PASS ===")
    for r in adv:
        tag = "PASS" if r["pass"] else "FAIL"
        print(f"  [{tag}] {r['id']} {r['name']:48s} -> {r['observed']}")
    assert passed == len(adv), "Some adversarial tests failed!"

    bench = run_scaling_benchmarks()
    if bench:
        print("\n=== REAL EXTERNAL CONE SCALING BENCHMARKS (PBOM v1.1.0) ===")
        for b in bench:
            print(
                f"  {b['cone']:30s} | {b['lean']} | {b['files']:5d} files | {b['loc']:7d} LOC | "
                f"depth={b['depth']:2d} | {b['elapsed_ms']:7.2f} ms | {b['peak_rss_mib']:5.2f} MiB RSS | "
                f"clean={b['anticheat_clean']} nonzero={b['anticheat_nonzero']} | sha={b['tree_sha256_v11'][:12]}"
            )
    if "--write-report" in sys.argv:
        report = {"adversarial_suite": adv, "scaling_benchmarks": bench}
        (HERE / "PBOM_V1_1_BENCHMARK_REPORT.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        print(f"\nSaved benchmark report -> {HERE / 'PBOM_V1_1_BENCHMARK_REPORT.json'}")
