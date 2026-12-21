# PBOM v1.0 — 5-Line GitHub Actions CI & Verification Badge

Drop `pbom-verify.yml` into any Lean 4 repository's `.github/workflows/` directory to automatically generate a deterministic `pbom.json` manifest, fail CI if any `sorry` / `admit` / custom `axiom` / `unsafe` / vacuous `Prop := True` sneaks into a pull request, and emit a deterministic SVG badge (`pbom_badge.svg`) requiring **zero external Python packages**.

## Minimal 5-Line Usage Inside Any Existing Workflow

```yaml
- name: PBOM v1.0 Supply-Chain & Anti-Cheat Gate
  run: |
    python3 pbom_gen.py . --ci-check --out pbom.json
    python3 ci/pbom_badge.py pbom.json --out pbom_badge.svg
```

## Example Badge Output
- Clean 6-checker cone (`witt_vanishing_core`):
  `PBOM v1.0 | Verified · 0 sorry · 3 Std Axioms · 6/6 Checkers` (green `#2e8b57`)
- Failed anti-cheat check (`sorry > 0`):
  `PBOM v1.0 | Audit Failed · sorry=N` (red `#dc2626`) + non-zero exit code (`3`) blocking the PR!
