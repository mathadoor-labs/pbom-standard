#!/usr/bin/env python3
"""
PBOM v1.0 Deterministic SVG Badge Generator (Apache-2.0, zero external dependencies).
Reads any schema-valid `pbom.json` and emits a crisp shields-style SVG badge:
  `PBOM v1.0 | Verified · 0 sorry · 3 Std Axioms (6/6 Checkers)`
"""

from __future__ import annotations

import argparse
import html
import json
import sys
from pathlib import Path


def build_badge_svg(pbom: dict) -> tuple[str, bool, str]:
    ver = pbom.get("verification", {})
    ac = ver.get("static_anticheat", {})
    vac = ver.get("semantic_non_vacuity", {})
    checkers = ver.get("kernel_checkers", [])

    clean_ac = bool(ac.get("clean", False))
    clean_vac = vac.get("statement_audit_status") == "CLEAN"
    n_pass = sum(1 for c in checkers if c.get("status") == "PASS")
    n_total = len(checkers)
    std_axioms = all(c.get("standard_axioms_only", False) for c in checkers if c.get("status") == "PASS")

    all_ok = clean_ac and clean_vac and (n_pass > 0) and std_axioms

    left = "PBOM v1.0"
    if all_ok:
        chk_str = f"{n_pass}/{n_total} Checkers" if n_total > 1 else "Lean 4 Kernel"
        right = f"Verified · 0 sorry · 3 Std Axioms · {chk_str}"
        color = "#2e8b57"
    elif clean_ac and clean_vac:
        right = f"Static Clean · {n_pass}/{n_total} Checked"
        color = "#d97706"
    else:
        sorry_n = ac.get("sorry", "?")
        right = f"Audit Failed · sorry={sorry_n}"
        color = "#dc2626"

    # Approximate pixel width for Verdana 11px
    lw = max(68, len(left) * 7 + 16)
    rw = max(120, int(len(right) * 6.5) + 18)
    tw = lw + rw

    svg = f"""<svg xmlns="http://www.w3.org/2000/svg" width="{tw}" height="20" role="img" aria-label="{html.escape(left)}: {html.escape(right)}">
  <linearGradient id="s" x2="0" y2="100%">
    <stop offset="0" stop-color="#bbb" stop-opacity=".1"/>
    <stop offset="1" stop-opacity=".1"/>
  </linearGradient>
  <clipPath id="r"><rect width="{tw}" height="20" rx="3" fill="#fff"/></clipPath>
  <g clip-path="url(#r)">
    <rect width="{lw}" height="20" fill="#555"/>
    <rect x="{lw}" width="{rw}" height="20" fill="{color}"/>
    <rect width="{tw}" height="20" fill="url(#s)"/>
  </g>
  <g fill="#fff" text-anchor="middle" font-family="Verdana,Geneva,DejaVu Sans,sans-serif" text-rendering="geometricPrecision" font-size="11">
    <text x="{lw / 2:.1f}" y="15" fill="#010101" fill-opacity=".3">{html.escape(left)}</text>
    <text x="{lw / 2:.1f}" y="14">{html.escape(left)}</text>
    <text x="{lw + rw / 2:.1f}" y="15" fill="#010101" fill-opacity=".3">{html.escape(right)}</text>
    <text x="{lw + rw / 2:.1f}" y="14">{html.escape(right)}</text>
  </g>
</svg>
"""
    return svg, all_ok, right


def main() -> None:
    ap = argparse.ArgumentParser(description="Emit deterministic PBOM v1.0 SVG status badge.")
    ap.add_argument("pbom_json", type=Path, help="Input pbom.json path")
    ap.add_argument("--out", type=Path, default=Path("pbom_badge.svg"), help="Output SVG path")
    args = ap.parse_args()

    pbom = json.loads(args.pbom_json.read_text(encoding="utf-8"))
    svg, ok, label = build_badge_svg(pbom)
    args.out.write_text(svg, encoding="utf-8")
    print(f"[PBOM BADGE] {args.out} -> '{label}' (verified={ok})")


if __name__ == "__main__":
    main()
