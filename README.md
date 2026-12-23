# PBOM v1.0 — Proof Bill of Materials

![PBOM v1.0](./examples/pbom_badge_witt_vanishing_core.svg)
[![Zenodo v1.0](https://img.shields.io/badge/Zenodo%20v1.0-10.5281%2Fzenodo.25561539-blue.svg)](https://doi.org/10.5281/zenodo.25561539)
[![Concept DOI](https://img.shields.io/badge/Concept%20DOI-10.5281%2Fzenodo.25561538-informational.svg)](https://doi.org/10.5281/zenodo.25561538)
[![License: CC BY 4.0 / Apache 2.0](https://img.shields.io/badge/License-CC--BY--4.0%20%2F%20Apache--2.0-green.svg)](./LICENSE)

A descriptive, machine-verifiable **JSON Schema (`pbom_schema_v1.json`, Draft 2020-12)**, zero-dependency generator/CI validator (**`pbom_gen.py`**), 5-line **GitHub Actions CI workflow** (`ci/pbom-verify.yml`), SVG badge generator (`ci/pbom_badge.py`), and self-contained 5-page specification (**`pbom_standard_note.pdf`**) documenting formal-proof supply chains (Lean 4 toolchain, pinned Mathlib dependencies, multi-checker kernel replay logs, `#print axioms`, static anti-cheat/vacuity counters, threat model, and layered licensing).

- **Author:** Kasım Emre Aksoy (Independent Researcher, Istanbul, Türkiye · ORCID [`0009-0009-9200-5274`](https://orcid.org/0009-0009-9200-5274))
- **Archival Release (PDF + Tarball + Checksums):** [Zenodo `10.5281/zenodo.25561539`](https://doi.org/10.5281/zenodo.25561539) *(Concept DOI for all versions: [`10.5281/zenodo.25561538`](https://doi.org/10.5281/zenodo.25561538))*
- **Live Example Adoption:** [`mathadoor-labs/abc-further-cones`](https://doi.org/10.5281/zenodo.25487889) (GitHub Actions Run `#2`, 14s, GREEN)

## Quick Start

```bash
# Generate + strictly gate a Lean 4 package directory:
python3 pbom_gen.py <path/to/lean4_package> --ci-check --out pbom.json

# Validate an example manifest against pbom_schema_v1.json and render its SVG badge:
python3 -c 'import json, pathlib, jsonschema; jsonschema.validate(json.loads(pathlib.Path("examples/pbom_witt_vanishing_core.json").read_text()), json.loads(pathlib.Path("pbom_schema_v1.json").read_text())); print("SCHEMA OK")'
python3 ci/pbom_badge.py examples/pbom_witt_vanishing_core.json -o badge.svg
```

## Licensing & Tooling Note
- **Specification Exposition (`pbom_standard_note.pdf`, `.tex`, `README.md`):** [`CC-BY-4.0`](./LICENSE).
- **Schema, CLI & CI Tooling (`pbom_schema_v1.json`, `pbom_gen.py`, `ci/*`):** [`Apache-2.0`](./LICENSE-CODE-APACHE-2.0).
- Deterministic Python scripts computed all digests, counts, and compiler logs; AI-assisted drafting was used under direct human supervision. The author assumes sole responsibility for this work.
