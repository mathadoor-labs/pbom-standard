# PBOM v1.0 — Proof Bill of Materials

![PBOM v1.0](./examples/pbom_badge_witt_vanishing_core.svg)
[![License: CC BY 4.0 / Apache 2.0](https://img.shields.io/badge/License-CC--BY--4.0%20%2F%20Apache--2.0-green.svg)](./LICENSE)

A descriptive, machine-verifiable **JSON Schema (`pbom_schema_v1.json`)**, zero-dependency generator/CI validator (**`pbom_gen.py`**), 5-line **GitHub Actions CI workflow** (`ci/pbom-verify.yml`), SVG badge generator (`ci/pbom_badge.py`), and 2-page specification note (**`pbom_standard_note.pdf`**) for documenting formal-proof supply chains (Lean 4 toolchain, pinned Mathlib dependencies, multi-checker kernel replay logs, `#print axioms`, static anti-cheat counts, and layered licensing).

- **Author:** Kasım Emre Aksoy (Independent Researcher, Istanbul, Türkiye · ORCID [`0009-0009-9200-5274`](https://orcid.org/0009-0009-9200-5274))
- **Zenodo DOI:** *(To be inserted upon Tuesday evening release reservation)*
- **Live Example Adoption:** [`mathadoor-labs/abc-further-cones`](https://doi.org/10.5281/zenodo.25487890)

## Quick Start

```bash
python3 pbom_gen.py --ci-check examples/pbom_witt_vanishing_core.json
python3 ci/pbom_badge.py examples/pbom_witt_vanishing_core.json -o badge.svg
```

## Licensing
- **Specification Exposition (`pbom_standard_note.pdf`, `.tex`, `README.md`):** [`CC-BY-4.0`](./LICENSE).
- **Schema, CLI & CI Tooling (`pbom_schema_v1.json`, `pbom_gen.py`, `ci/*`):** [`Apache-2.0`](./LICENSE-CODE-APACHE-2.0).
