#!/usr/bin/env bash
# Reproduce the kernel check (needs git, elan; ~6 GB disk for the Mathlib cache).
# Uses the Mathlib version pinned by google-deepmind/formal-conjectures at the commit below.
set -euo pipefail
WANT=9097e2f90e66d2f6244209cb1c07f7120d17ec53
HERE="$(cd "$(dirname "$0")" && pwd)"
D="${1:-$HERE/.fc}"
[ -d "$D/.git" ] || git clone --filter=blob:none https://github.com/google-deepmind/formal-conjectures "$D"
cd "$D" && git checkout -q "$WANT"
lake exe cache get
lake env lean "$HERE/ThueMorseSign.lean"
# Expected: rho_sign, rho_closed, rho_four_mul, rho_four_mul_rec, rho_unbounded each depend on axioms: [propext, Classical.choice, Quot.sound]
