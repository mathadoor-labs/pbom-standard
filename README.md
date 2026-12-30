# PBOM v1.2.0 — Proof Bill of Materials (`ProofBOM`)

![PBOM v1.2](./examples/pbom_badge_witt_vanishing_core.svg)
[![Concept DOI (Always Latest)](https://img.shields.io/badge/Concept%20DOI-10.5281%2Fzenodo.25561538-informational.svg)](https://doi.org/10.5281/zenodo.25561538)
[![PBOM Schema v1.2.0](https://img.shields.io/badge/Schema-Draft%202020--12%20v1.2.0-blue.svg)](./pbom_schema_v1_2.json)
[![Adversarial Suite: 22/22 PASS](https://img.shields.io/badge/Adversarial%20Tests-22%2F22%20PASS-brightgreen.svg)](./test_pbom_v1_2_adversarial.py)
[![License: CC BY 4.0 / Apache 2.0](https://img.shields.io/badge/License-CC--BY--4.0%20%2F%20Apache--2.0-green.svg)](./LICENSE)

A descriptive (non-normative on authorship credit), machine-verifiable **JSON Schema (`pbom_schema_v1_2.json`, Draft 2020-12, 100% backwards-compatible with `v1.0.0` and `v1.1.0`)**, zero-dependency Python 3 reference CLIs (**`pbom_gen_v1_2.py`** & legacy **`pbom_gen.py`**), **22-test adversarial, compatibility, and lineage-rejection suite (`test_pbom_v1_2_adversarial.py`)**, GitHub Actions CI workflow (`.github/workflows/pbom-verify.yml`), SVG badge renderer (`ci/pbom_badge.py`), and technical specification (**`pbom_standard_note.pdf`**) documenting Lean 4 formal-proof supply chains.

- **Author:** Kasım Emre Aksoy (Independent Researcher, Istanbul, Türkiye · ORCID [`0009-0009-9200-5274`](https://orcid.org/0009-0009-9200-5274))
- **Archival Release (PDF + Tarball + Checksums):** Concept DOI **[`10.5281/zenodo.25561538`](https://doi.org/10.5281/zenodo.25561538)** *(always resolves to the latest version; v1.2.0 supersedes v1.1.0 [`10.5281/zenodo.25589155`](https://doi.org/10.5281/zenodo.25589155) and v1.0.0 [`10.5281/zenodo.25561539`](https://doi.org/10.5281/zenodo.25561539))*
- **Live Example Adoption:**
  - [`mathadoor-labs/abc-riemann-lean4-blueprint`](https://github.com/mathadoor-labs/abc-riemann-lean4-blueprint) (Concept DOI [`10.5281/zenodo.25786622`](https://doi.org/10.5281/zenodo.25786622))
  - [`mathadoor-labs/abc-further-cones`](https://github.com/mathadoor-labs/abc-further-cones) (Concept DOI [`10.5281/zenodo.25487889`](https://doi.org/10.5281/zenodo.25487889))
  - [`mathadoor-labs/gln-independent-audit`](https://github.com/mathadoor-labs/gln-independent-audit) (`examples/pbom_gln_riemann_v1_2.json`, 650 files, 7/7 checkers)

## What Is New in `v1.2.0` (December 30, 2026)

1. **Optional Three-Layer `upstream_mathematical_lineage` Field (100% Backwards-Compatible):** Cleanly separates **Layer 1 (`layer1_original_mathematics` — historical theorem originators with strict DOI/arXiv regex validation)**, **Layer 2 (`layer2_formalization_and_audits` — upstream formalizers and independent verifier teams)**, and **Layer 3 (`layer3_extraction_and_verification_scope` — scoped engineering/audit role)** without altering any existing `v1.0.0`/`v1.1.0` manifest requirement.
2. **Optional `conflict_of_interest_disclosure` Field:** Structured boolean + mandatory non-empty disclosure statement supporting transparent community governance and peer review.
3. **Zero-Drift Canonical Digest Parity:** Definition 3.1 `tree_sha256` (POSIX `/`, Unicode NFC, UTF-8 byte sort, LF normalization) is verified bit-identical across `v1.1.0` and `v1.2.0` (`test T22`).
4. **Expanded 22/22 Adversarial, Compatibility & Rejection Suite (`test_pbom_v1_2_adversarial.py`):** Adds `T15`–`T22` covering `v1.0.0`/`v1.1.0` backwards compatibility, standalone `--validate` CLI mode, malformed DOI/arXiv rejection, 5-vector structural lineage rejection, malformed COI rejection, fail-closed exit-2 `--lineage-file` guard, real `597`-file `abc` & `650`-file `gln` 3-layer manifests, and cross-version digest bit-identity.

## Quick Start

```bash
# 1. Generate + strictly gate a Lean 4 package with PBOM v1.2.0 + in-toto v1 metadata:
python3 pbom_gen_v1_2.py <path/to/lean4_package> --ci-check --in-toto --out pbom.json

# 2. Attach optional three-layer mathematical lineage + COI disclosure:
python3 pbom_gen_v1_2.py <path/to/lean4_package> --ci-check --in-toto --lineage-file examples/lineage_abc_complete.json --out pbom.json

# 3. Validate any v1.0.0, v1.1.0, or v1.2.0 manifest offline (zero dependencies):
python3 pbom_gen_v1_2.py --validate examples/pbom_gln_riemann_v1_2.json

# 4. Run BOTH the legacy v1.1 (14/14) and v1.2 (22/22) adversarial & schema suites:
python3 test_pbom_adversarial.py && python3 test_pbom_v1_2_adversarial.py
```

## Licensing & Tooling Note
- **Specification Exposition (`pbom_standard_note.pdf`, `.tex`, `README.md`):** [`CC-BY-4.0`](./LICENSE).
- **Schema, CLI, Tests & CI Tooling (`pbom_schema_v1*.json`, `pbom_gen*.py`, `test_pbom*.py`, `ci/*`):** [`Apache-2.0`](./LICENSE-CODE-APACHE-2.0).
- Deterministic Python scripts computed all digests, adversarial test outcomes, and runtime/RSS benchmarks; Google Gemini (December 2026) was used under direct human supervision for prose editing and LaTeX formatting. The author assumes sole responsibility for this work.
