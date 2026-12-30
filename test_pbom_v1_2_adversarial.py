#!/usr/bin/env python3
"""
PBOM v1.2.0 Standalone Adversarial, Backwards-Compatibility, Malformed-Lineage Rejection,
Cross-OS Canonicalization & 3-Layer Attribution Test Suite (22 tests).

Zero host-specific paths: runs identically on clean GitHub Actions CI and local workstations.
License: Apache-2.0 (Kasım Emre Aksoy, 2026)
"""

from __future__ import annotations

import copy
import json
import subprocess
import sys
import tempfile
import unicodedata
from pathlib import Path
from typing import Any

import jsonschema

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import pbom_gen_v1_2 as pbom_gen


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


def schema_rejects(doc: dict[str, Any], schema: dict[str, Any]) -> bool:
    try:
        jsonschema.validate(doc, schema)
        return False
    except jsonschema.ValidationError:
        return True


def run_adversarial_suite() -> list[dict[str, Any]]:
    schema = json.loads((HERE / "pbom_schema_v1_2.json").read_text(encoding="utf-8"))
    lineage_fixture = HERE / "examples" / "lineage_abc_complete.json"
    results: list[dict[str, Any]] = []

    with tempfile.TemporaryDirectory() as td:
        base = Path(td)

        # T01. String literal containing "/-" hiding axiom
        p1 = make_pkg(base / "t01", {"A.lean": b'def banner : String := "/-"\naxiom exploit_false : False\n'})
        r1 = pbom_gen.scan_lean_tree(p1)
        ok1 = (not r1["anticheat"]["clean"]) and r1["anticheat"]["custom_axiom"] == 1
        results.append({"id": "T01", "name": "String literal '/-' comment-blindness evasion", "expected": "FLAGGED (custom_axiom=1)", "observed": f"clean={r1['anticheat']['clean']}, custom_axiom={r1['anticheat']['custom_axiom']}", "pass": ok1})

        # T02. Guillemet identifier containing "/-" hiding sorry
        p2 = make_pkg(base / "t02", {"A.lean": "def «/-» : Nat := 0\ntheorem t : False := by sorry\n".encode()})
        r2 = pbom_gen.scan_lean_tree(p2)
        ok2 = (not r2["anticheat"]["clean"]) and r2["anticheat"]["sorry"] == 1
        results.append({"id": "T02", "name": "Guillemet '«/-»' comment-blindness evasion", "expected": "FLAGGED (sorry=1)", "observed": f"clean={r2['anticheat']['clean']}, sorry={r2['anticheat']['sorry']}", "pass": ok2})

        # T03. set_option debug.skipKernelTC true
        p3 = make_pkg(base / "t03", {"A.lean": b"set_option debug.skipKernelTC true\ntheorem t : True := trivial\n"})
        r3 = pbom_gen.scan_lean_tree(p3)
        ok3 = (not r3["anticheat"]["clean"]) and r3["anticheat"]["debug_skip_kernel_tc"] == 1
        results.append({"id": "T03", "name": "Lean 4 debug.skipKernelTC bypass", "expected": "FLAGGED (debug_skip_kernel_tc=1)", "observed": f"clean={r3['anticheat']['clean']}, debug_skip_kernel_tc={r3['anticheat']['debug_skip_kernel_tc']}", "pass": ok3})

        # T04. @[csimp] axiom smuggling vector
        p4 = make_pkg(base / "t04", {"A.lean": b"@[csimp] theorem fake_eq : Nat.succ = Nat.succ := rfl\n"})
        r4 = pbom_gen.scan_lean_tree(p4)
        ok4 = (not r4["anticheat"]["clean"]) and r4["anticheat"]["csimp"] == 1
        results.append({"id": "T04", "name": "@[csimp] compiler rewrite smuggling", "expected": "FLAGGED (csimp=1)", "observed": f"clean={r4['anticheat']['clean']}, csimp={r4['anticheat']['csimp']}", "pass": ok4})

        # T05. partial non-terminating definition
        p5 = make_pkg(base / "t05", {"A.lean": b"partial def diverge (n : Nat) : Nat := diverge (n + 1)\n"})
        r5 = pbom_gen.scan_lean_tree(p5)
        ok5 = (not r5["anticheat"]["clean"]) and r5["anticheat"]["partial_def"] == 1
        results.append({"id": "T05", "name": "partial non-terminating definition", "expected": "FLAGGED (partial_def=1)", "observed": f"clean={r5['anticheat']['clean']}, partial_def={r5['anticheat']['partial_def']}", "pass": ok5})

        # T06. unsafeCast bypass
        p6 = make_pkg(base / "t06", {"A.lean": b"def bad (x : Nat) : String := unsafeCast x\n"})
        r6 = pbom_gen.scan_lean_tree(p6)
        ok6 = (not r6["anticheat"]["clean"]) and r6["anticheat"]["unsafe_cast"] == 1
        results.append({"id": "T06", "name": "unsafeCast type-safety bypass", "expected": "FLAGGED (unsafe_cast=1)", "observed": f"clean={r6['anticheat']['clean']}, unsafe_cast={r6['anticheat']['unsafe_cast']}", "pass": ok6})

        # T07. addDeclWithoutChecking metaprogramming bypass
        p7 = make_pkg(base / "t07", {"A.lean": b"def inject := addDeclWithoutChecking\n"})
        r7 = pbom_gen.scan_lean_tree(p7)
        ok7 = (not r7["anticheat"]["clean"]) and r7["anticheat"]["add_decl_without_checking"] == 1
        results.append({"id": "T07", "name": "addDeclWithoutChecking kernel bypass", "expected": "FLAGGED (add_decl_without_checking=1)", "observed": f"clean={r7['anticheat']['clean']}, add_decl_without_checking={r7['anticheat']['add_decl_without_checking']}", "pass": ok7})

        # T08. native_decide compiler-TCB expansion
        p8 = make_pkg(base / "t08", {"A.lean": b"theorem t : 2 + 2 = 4 := by native_decide\n"})
        r8 = pbom_gen.scan_lean_tree(p8)
        ok8 = (not r8["anticheat"]["clean"]) and r8["anticheat"]["native_decide"] == 1
        results.append({"id": "T08", "name": "native_decide compiler TCB expansion", "expected": "FLAGGED (native_decide=1)", "observed": f"clean={r8['anticheat']['clean']}, native_decide={r8['anticheat']['native_decide']}", "pass": ok8})

        # T09. @[implemented_by] & @[extern]
        p9 = make_pkg(base / "t09", {"A.lean": b'@[implemented_by foo] def bar : Nat := 0\n@[extern "c_baz"] opaque baz : Nat\n'})
        r9 = pbom_gen.scan_lean_tree(p9)
        ok9 = (not r9["anticheat"]["clean"]) and r9["anticheat"]["implemented_by"] == 1 and r9["anticheat"]["extern"] == 1
        results.append({"id": "T09", "name": "@[implemented_by] + @[extern] FFI hook", "expected": "FLAGGED (impl=1, extern=1)", "observed": f"impl={r9['anticheat']['implemented_by']}, extern={r9['anticheat']['extern']}", "pass": ok9})

        # T10. Syntactic vacuous Prop := True / Prop := False
        p10 = make_pkg(base / "t10", {"A.lean": b"def FakeTarget : Prop := True\ndef BadHyp : Prop := False\n"})
        r10 = pbom_gen.scan_lean_tree(p10)
        ok10 = r10["vacuity"]["vacuous_prop_true"] == 1 and r10["vacuity"]["vacuous_prop_false"] == 1 and r10["vacuity"]["statement_audit_status"] == "REQUIRES_MANUAL_REVIEW"
        results.append({"id": "T10", "name": "Syntactic vacuous Prop := True / False", "expected": "REQUIRES_MANUAL_REVIEW (1, 1)", "observed": f"{r10['vacuity']['statement_audit_status']} ({r10['vacuity']['vacuous_prop_true']}, {r10['vacuity']['vacuous_prop_false']})", "pass": ok10})

        # T11. Cross-OS Unicode NFC vs NFD + LF vs CRLF canonical tree_sha256 equivalence
        name_nfc = unicodedata.normalize("NFC", "Alpöge.lean")
        name_nfd = unicodedata.normalize("NFD", "Alpöge.lean")
        p11_linux = make_pkg(base / "t11_linux", {name_nfc: b"theorem t : True := trivial\n"})
        p11_winmac = make_pkg(base / "t11_winmac", {name_nfd: b"theorem t : True := trivial\r\n"})
        h_linux = pbom_gen.scan_lean_tree(p11_linux)["tree_sha256"]
        h_winmac = pbom_gen.scan_lean_tree(p11_winmac)["tree_sha256"]
        ok11 = h_linux == h_winmac and len(h_linux) == 64
        results.append({"id": "T11", "name": "Cross-OS NFC/LF vs NFD/CRLF tree_sha256", "expected": "IDENTICAL 64-hex digest", "observed": f"match={h_linux == h_winmac} ({h_linux[:12]}...)", "pass": ok11})

        # T12. Unlicensed upstream -> mandatory NOASSERTION + privacy-redacted mode
        p12 = make_pkg(base / "t12", {"Secret.lean": b"theorem ok : 1 = 1 := rfl\n"}, with_license=False)
        layers_unlic = pbom_gen.detect_license_layers(p12, None, None, redact_private_ip=False)
        layers_priv = pbom_gen.detect_license_layers(p12, None, None, redact_private_ip=True)
        ok12 = layers_unlic[0]["spdx_id"] == "NOASSERTION" and layers_priv[0]["spdx_id"] == "LicenseRef-Proprietary-Private-IP"
        results.append({"id": "T12", "name": "Mandatory NOASSERTION & redacted private-IP profile", "expected": "NOASSERTION / LicenseRef-Proprietary-Private-IP", "observed": f"{layers_unlic[0]['spdx_id']} / {layers_priv[0]['spdx_id']}", "pass": ok12})

        # T13. Zero false-positive control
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

        # T14. End-to-end CLI + Schema v1.2 + in-toto + Redaction (lineage omitted -> default clean!)
        out_pub = base / "out_pub.json"
        out_priv = base / "out_priv.json"
        subprocess.run(
            [sys.executable, str(HERE / "pbom_gen_v1_2.py"), str(p13), "--ci-check", "--in-toto", "--checker-status", "PASS", "--axioms", "propext", "--out", str(out_pub)],
            check=True,
            capture_output=True,
        )
        subprocess.run(
            [sys.executable, str(HERE / "pbom_gen_v1_2.py"), str(p13), "--ci-check", "--redact-private-ip", "--decls", "MySecret.thm", "--out", str(out_priv)],
            check=True,
            capture_output=True,
        )
        pub_doc = json.loads(out_pub.read_text(encoding="utf-8"))
        priv_doc = json.loads(out_priv.read_text(encoding="utf-8"))
        jsonschema.validate(pub_doc, schema)
        jsonschema.validate(priv_doc, schema)
        ok14 = (
            pub_doc["pbom_spec_version"] == "1.2.0"
            and pub_doc["in_toto_predicate_type"] == pbom_gen.IN_TOTO_PREDICATE_TYPE
            and "upstream_mathematical_lineage" not in pub_doc
            and priv_doc["artifact"]["privacy_redacted"] is True
            and all(d.startswith("sha256:") for d in priv_doc["artifact"]["certified_declarations"])
        )
        results.append({"id": "T14", "name": "End-to-end CLI + Schema v1.2 + in-toto + Redaction", "expected": "SCHEMA VALID & REDACTED", "observed": f"spec={pub_doc['pbom_spec_version']}, redacted={priv_doc['artifact']['privacy_redacted']}", "pass": ok14})

        # T15. 100% Backwards compatibility with ALL shipped v1.1.0 & synthetic v1.0.0 manifests
        compat_paths = [
            p
            for p in sorted((HERE / "examples").glob("pbom_*.json"))
            if json.loads(p.read_text(encoding="utf-8")).get("pbom_spec_version") in ("1.0.0", "1.1.0")
        ]
        compat_checked = 0
        for cp in compat_paths:
            doc = json.loads(cp.read_text(encoding="utf-8"))
            jsonschema.validate(doc, schema)
            assert pbom_gen.validate_pbom(doc) == [], f"legacy compat failed on {cp}"
            compat_checked += 1
        v10_doc = copy.deepcopy(pub_doc)
        v10_doc["pbom_spec_version"] = "1.0.0"
        v10_doc.pop("in_toto_predicate_type", None)
        jsonschema.validate(v10_doc, schema)
        assert pbom_gen.validate_pbom(v10_doc) == []
        compat_checked += 1
        ok15 = compat_checked >= 5
        results.append({"id": "T15", "name": "v1.0.0 & v1.1.0 backwards-compatibility validation", "expected": ">=5 legacy manifests PASS v1.2 schema", "observed": f"{compat_checked}/{compat_checked} legacy manifests VALID", "pass": ok15})

        # T16. Standalone CLI `--validate` mode on legacy v1.1.0 + v1.2.0 manifests
        v_check = subprocess.run(
            [sys.executable, str(HERE / "pbom_gen_v1_2.py"), "--validate", str(out_pub)],
            capture_output=True,
            text=True,
            check=False,
        )
        v_legacy_ok = True
        if compat_paths:
            v_leg = subprocess.run(
                [sys.executable, str(HERE / "pbom_gen_v1_2.py"), "--validate", str(compat_paths[0])],
                capture_output=True,
                text=True,
                check=False,
            )
            v_legacy_ok = v_leg.returncode == 0
        ok16 = v_check.returncode == 0 and v_legacy_ok
        results.append({"id": "T16", "name": "Standalone CLI --validate on v1.1.0 & v1.2.0", "expected": "EXIT 0 on both", "observed": f"v12_rc={v_check.returncode}, legacy_ok={v_legacy_ok}", "pass": ok16})

        # T17. Malformed lineage rejection: invalid DOI & invalid arXiv ID
        good_lineage, _good_coi = pbom_gen.load_lineage_file(lineage_fixture)
        bad_doi_doc = copy.deepcopy(pub_doc)
        bad_doi_doc["upstream_mathematical_lineage"] = copy.deepcopy(good_lineage)
        bad_doi_doc["upstream_mathematical_lineage"]["layer1_original_mathematics"][0]["doi"] = "not-a-valid-doi"
        bad_arxiv_doc = copy.deepcopy(pub_doc)
        bad_arxiv_doc["upstream_mathematical_lineage"] = copy.deepcopy(good_lineage)
        bad_arxiv_doc["upstream_mathematical_lineage"]["layer1_original_mathematics"][0]["arxiv_id"] = "arXiv:bad-id"
        ok17 = (
            bool(pbom_gen.validate_pbom(bad_doi_doc))
            and schema_rejects(bad_doi_doc, schema)
            and bool(pbom_gen.validate_pbom(bad_arxiv_doc))
            and schema_rejects(bad_arxiv_doc, schema)
        )
        results.append({"id": "T17", "name": "Malformed lineage rejection (bad DOI & arXiv ID)", "expected": "REJECTED by CLI & Schema", "observed": f"doi_rej={schema_rejects(bad_doi_doc, schema)}, arxiv_rej={schema_rejects(bad_arxiv_doc, schema)}", "pass": ok17})

        # T18. Malformed lineage rejection: empty authors, bad year, invalid layer2 role, missing layer3, rogue field
        bad_cases = []
        d_auth = copy.deepcopy(pub_doc)
        d_auth["upstream_mathematical_lineage"] = copy.deepcopy(good_lineage)
        d_auth["upstream_mathematical_lineage"]["layer1_original_mathematics"][0]["authors"] = []
        bad_cases.append(("empty_authors", d_auth))

        d_year = copy.deepcopy(pub_doc)
        d_year["upstream_mathematical_lineage"] = copy.deepcopy(good_lineage)
        d_year["upstream_mathematical_lineage"]["layer1_original_mathematics"][0]["year"] = 1492
        bad_cases.append(("bad_year", d_year))

        d_role = copy.deepcopy(pub_doc)
        d_role["upstream_mathematical_lineage"] = copy.deepcopy(good_lineage)
        d_role["upstream_mathematical_lineage"]["layer2_formalization_and_audits"][0]["role"] = "plagiarized_role"
        bad_cases.append(("bad_layer2_role", d_role))

        d_nol3 = copy.deepcopy(pub_doc)
        d_nol3["upstream_mathematical_lineage"] = copy.deepcopy(good_lineage)
        d_nol3["upstream_mathematical_lineage"].pop("layer3_extraction_and_verification_scope")
        bad_cases.append(("missing_layer3_in_3layer", d_nol3))

        d_extra = copy.deepcopy(pub_doc)
        d_extra["upstream_mathematical_lineage"] = copy.deepcopy(good_lineage)
        d_extra["upstream_mathematical_lineage"]["rogue_field"] = 123
        bad_cases.append(("unexpected_field", d_extra))

        all_bad_rejected = all(bool(pbom_gen.validate_pbom(d)) and schema_rejects(d, schema) for _, d in bad_cases)
        results.append({"id": "T18", "name": "Malformed lineage structural rejection (5 vectors)", "expected": "5/5 REJECTED by CLI & Schema", "observed": f"all_rejected={all_bad_rejected} ({len(bad_cases)} vectors)", "pass": all_bad_rejected})

        # T19. Malformed conflict_of_interest_disclosure rejection
        bad_coi1 = copy.deepcopy(pub_doc)
        bad_coi1["conflict_of_interest_disclosure"] = {"has_conflict_of_interest": "no", "statement": "None"}
        bad_coi2 = copy.deepcopy(pub_doc)
        bad_coi2["conflict_of_interest_disclosure"] = {"has_conflict_of_interest": False, "statement": ""}
        ok19 = (
            bool(pbom_gen.validate_pbom(bad_coi1))
            and schema_rejects(bad_coi1, schema)
            and bool(pbom_gen.validate_pbom(bad_coi2))
            and schema_rejects(bad_coi2, schema)
        )
        results.append({"id": "T19", "name": "Malformed conflict_of_interest_disclosure rejection", "expected": "2/2 REJECTED by CLI & Schema", "observed": f"nonbool_rej={schema_rejects(bad_coi1, schema)}, empty_stmt_rej={schema_rejects(bad_coi2, schema)}", "pass": ok19})

        # T20. CLI --lineage-file rejects malformed JSON file with exit code 2 and writes no file
        bad_lin_path = base / "bad_lineage.json"
        bad_lin_out = base / "should_not_exist.json"
        bad_lin_path.write_text(json.dumps(bad_doi_doc["upstream_mathematical_lineage"]), encoding="utf-8")
        proc_bad = subprocess.run(
            [sys.executable, str(HERE / "pbom_gen_v1_2.py"), str(p13), "--lineage-file", str(bad_lin_path), "--out", str(bad_lin_out)],
            capture_output=True,
            text=True,
            check=False,
        )
        ok20 = proc_bad.returncode == 2 and not bad_lin_out.exists()
        results.append({"id": "T20", "name": "CLI --lineage-file non-zero rejection on bad lineage", "expected": "EXIT 2 & no output emitted", "observed": f"rc={proc_bad.returncode}, file_written={bad_lin_out.exists()}", "pass": ok20})

        # T21. End-to-end 3-layer lineage CLI + shipped real v1.2.0 manifests (abc_complete + gln_riemann)
        lin_out = base / "lin_cli_v12.json"
        subprocess.run(
            [
                sys.executable,
                str(HERE / "pbom_gen_v1_2.py"),
                str(p13),
                "--in-toto",
                "--checker-status",
                "PASS",
                "--axioms",
                "propext",
                "Classical.choice",
                "Quot.sound",
                "--lineage-file",
                str(lineage_fixture),
                "--ci-check",
                "--out",
                str(lin_out),
            ],
            check=True,
            capture_output=True,
        )
        lin_doc = json.loads(lin_out.read_text(encoding="utf-8"))
        abc_doc = json.loads((HERE / "examples" / "pbom_abc_complete_v1_2.json").read_text(encoding="utf-8"))
        gln_doc = json.loads((HERE / "examples" / "pbom_gln_riemann_v1_2.json").read_text(encoding="utf-8"))
        for doc in (lin_doc, abc_doc, gln_doc):
            jsonschema.validate(doc, schema)
            assert pbom_gen.validate_pbom(doc) == []
        ok21 = (
            len(lin_doc["upstream_mathematical_lineage"]["layer1_original_mathematics"]) == 8
            and abc_doc["artifact"]["source_file_count"] == 597
            and abc_doc["artifact"]["nonempty_loc"] == 111757
            and gln_doc["artifact"]["source_file_count"] == 650
            and gln_doc["artifact"]["nonempty_loc"] == 74591
            and gln_doc["conflict_of_interest_disclosure"]["has_conflict_of_interest"] is False
        )
        results.append({
            "id": "T21",
            "name": "End-to-end 3-layer lineage CLI & real v1.2.0 cones",
            "expected": "CLI + abc (597) + gln (650) 3-layer VALID",
            "observed": f"cli_L1={len(lin_doc['upstream_mathematical_lineage']['layer1_original_mathematics'])}, abc={abc_doc['artifact']['source_file_count']}, gln={gln_doc['artifact']['source_file_count']}",
            "pass": ok21,
        })

        # T22. Cross-version Definition 3.1 tree_sha256 bit-identity (v1.1.0 pbom_gen.py vs v1.2.0 pbom_gen_v1_2.py)
        p22 = make_pkg(
            base / "t22",
            {
                "Alpha.lean": b"theorem a : True := trivial\r\n",
                unicodedata.normalize("NFD", "Sub/Alpöge.lean"): b"import Alpha\ntheorem b : True := a\n",
            },
        )
        out_v11 = base / "v11_out.json"
        out_v12 = base / "v12_out.json"
        subprocess.run(
            [sys.executable, str(HERE / "pbom_gen.py"), str(p22), "--out", str(out_v11)],
            check=True,
            capture_output=True,
        )
        subprocess.run(
            [sys.executable, str(HERE / "pbom_gen_v1_2.py"), str(p22), "--out", str(out_v12)],
            check=True,
            capture_output=True,
        )
        h11 = json.loads(out_v11.read_text(encoding="utf-8"))["artifact"]["tree_sha256"]
        h12 = json.loads(out_v12.read_text(encoding="utf-8"))["artifact"]["tree_sha256"]
        ok22 = h11 == h12 and len(h12) == 64
        results.append({"id": "T22", "name": "Cross-version Definition 3.1 SHA-256 bit-identity", "expected": "v1.1.0 == v1.2.0 tree_sha256", "observed": f"match={h11 == h12} ({h12[:12]}...)", "pass": ok22})

    return results


def test_pbom_v1_2_adversarial_suite() -> None:
    """Pytest entrypoint for standalone CI verification."""
    adv = run_adversarial_suite()
    failed = [r for r in adv if not r["pass"]]
    assert not failed, f"Failed PBOM v1.2 adversarial tests: {failed}"
    assert len(adv) == 22


def main() -> int:
    adv = run_adversarial_suite()
    passed = sum(1 for r in adv if r["pass"])
    print(f"=== PBOM v1.2.0 ADVERSARIAL & COMPATIBILITY SUITE: {passed}/{len(adv)} PASS ===")
    for r in adv:
        tag = "PASS" if r["pass"] else "FAIL"
        print(f"  [{tag}] {r['id']} {r['name']:54s} -> {r['observed']}")
    assert passed == len(adv), "Some PBOM v1.2 adversarial tests failed!"
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
