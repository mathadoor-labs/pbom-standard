# PBOM v1.1.0 — Proof Bill of Materials (`ProofBOM`)

![PBOM v1.1](./examples/pbom_badge_witt_vanishing_core.svg)
[![Concept DOI](https://img.shields.io/badge/Concept%20DOI-10.5281%2Fzenodo.25561538-informational.svg)](https://doi.org/10.5281/zenodo.25561538)
[![Zenodo v1.1.0](https://img.shields.io/badge/Zenodo%20v1.1.0-10.5281%2Fzenodo.25589155-blue.svg)](https://doi.org/10.5281/zenodo.25589155)
[![License: CC BY 4.0 / Apache 2.0](https://img.shields.io/badge/License-CC--BY--4.0%20%2F%20Apache--2.0-green.svg)](./LICENSE)

A descriptive (non-normative on authorship credit), machine-verifiable **JSON Schema (`pbom_schema_v1_1.json`, Draft 2020-12, backwards-compatible with `v1.0.0`)**, zero-dependency Python 3 reference CLI (**`pbom_gen.py`**), **14-test adversarial & cross-OS suite (`test_pbom_adversarial.py`)**, GitHub Actions CI workflow (`ci/pbom-verify.yml`), SVG badge renderer (`ci/pbom_badge.py`), and 7-page specification (**`pbom_standard_note.pdf`**) documenting Lean 4 formal-proof supply chains.

- **Author:** Kasım Emre Aksoy (Independent Researcher, Istanbul, Türkiye · ORCID [`0009-0009-9200-5274`](https://orcid.org/0009-0009-9200-5274))
- **Archival Release (PDF + Tarball + Checksums):** Concept DOI [`10.5281/zenodo.25561538`](https://doi.org/10.5281/zenodo.25561538) *(Version 1.1.0 DOI: [`10.5281/zenodo.25589155`](https://doi.org/10.5281/zenodo.25589155), superseding v1.0 at [`10.5281/zenodo.25561539`](https://doi.org/10.5281/zenodo.25561539))*
- **Live Example Adoption:** [`mathadoor-labs/abc-further-cones`](https://github.com/mathadoor-labs/abc-further-cones) (Concept DOI [`10.5281/zenodo.25487889`](https://doi.org/10.5281/zenodo.25487889))

## What Is New in `v1.1.0` (December 23, 2026)

1. **Cross-OS Bit-Exact `tree_sha256` (Definition 3.1 ↔ `pbom_gen.py`):** Exact POSIX `/` + Unicode NFC path normalization + ascending UTF-8 byte sort + symlink exclusion + CRLF/CR → LF normalization + `path_utf8 || 0x00 || file_sha256_hex || 0x0A` framing (verified bit-identical on Linux/macOS/Windows encodings).
2. **Hardened C-Speed Lexer & 12 Lean 4 Bypass Vectors:** Respects `"..."`, `'...'`, and Lean guillemets `«...»` (defeating string/guillemet comment-blindness evasions); adds `debug.skipKernelTC`, `@[csimp]`, `partial`, `unsafeCast`, `addDeclWithoutChecking`, and compiler-axiom gates (`Lean.ofReduceBool`, `Lean.trustCompiler`, `sorryAx`) at ~130,000 LOC/s under < 29 MiB RSS.
3. **Interoperability & Closed-IP Privacy Profile:** Backwards-compatible `pbom_schema_v1_1.json` supporting `in_toto_predicate_type`, `swhid` (`ISO/IEC 18670:2025`), `checker_family` + `checker_binary_sha256`, and `--redact-private-ip` hash-only redaction.
4. **14/14 Adversarial & Scaling Benchmark Suite + Bibliographic Fixes:** Corrects `nanoda_lib` authorship to **Chris Bailey (`ammkrn`)**, updates `Lean4Lean` (`TYPES 2025`, LIPIcs Vol. 384, 2026), `SPDX 3.0` (`ISO/IEC 5962:2026`), `CycloneDX 1.7` (`ECMA-424`), `SLSA v1.2` (`Source Track`), and `QED_LEAF` (Bajpai & Rheinbach) / `Lean Proof Trust Profile` (Mahmud) / Schiller comparisons.

## Quick Start

```bash
# 1. Generate + strictly gate a Lean 4 package with in-toto v1 metadata:
python3 pbom_gen.py <path/to/lean4_package> --ci-check --in-toto --out pbom.json

# 2. Generate a hash-only redacted manifest for closed-IP certificates:
python3 pbom_gen.py <path/to/private_pkg> --ci-check --redact-private-ip --out pbom_private.json

# 3. Run the 14-test adversarial, cross-OS & schema validation suite:
python3 test_pbom_adversarial.py

# 4. Validate all shipped examples against pbom_schema_v1_1.json:
python3 -c 'import json, pathlib, jsonschema; s=json.loads(pathlib.Path("pbom_schema_v1_1.json").read_text()); [jsonschema.validate(json.loads(p.read_text()), s) for p in sorted(pathlib.Path("examples").glob("pbom_*.json"))]; print("ALL EXAMPLES SCHEMA OK")'
```

## Licensing & Tooling Note
- **Specification Exposition (`pbom_standard_note.pdf`, `.tex`, `README.md`):** [`CC-BY-4.0`](./LICENSE).
- **Schema, CLI, Tests & CI Tooling (`pbom_schema_v1*.json`, `pbom_gen.py`, `test_pbom_adversarial.py`, `ci/*`):** [`Apache-2.0`](./LICENSE-CODE-APACHE-2.0).
- Deterministic Python scripts computed all digests, adversarial test outcomes, and runtime/RSS benchmarks; Google Gemini (December 2026) was used under direct human supervision for prose editing and LaTeX formatting. The author assumes sole responsibility for this work.
