# The maximal rank of a 4 × 4 × 4 tensor is eight

Pure-Mathlib Lean 4 (`v4.36.0`) formalization proving that the maximal tensor rank of a
complex `4 × 4 × 4` tensor is **8** (`MaxR_ℂ(4, 4, 4) = 8`, one above Lickteig's generic
rank 7), together with the sub-format bound `MaxR_ℂ(4, 4, 3) ≤ 7`.

## Main statements ([Challenge.lean](Challenge.lean))

- `Maxrank444Challenge.exactMaxRank_444_eight : ExactMaxRank ℂ 4 4 4 8`
- `Maxrank444Challenge.maxRankLe_complex_443_seven : MaxRankLe ℂ 4 4 3 7`

## Verification

- **Zero `sorry`**, **zero custom axioms**, **zero `native_decide`**.
- Standard axioms only: `[propext, Classical.choice, Quot.sound]`.
- Verified with Palomar Registry tooling:
  - `python3 scripts/check-lean-sources.py`
  - `ruby scripts/validate-formalization.rb`
  - `lake comparator` (Lean 4.36 + `con-ron` + `nanoda`)

## Companion paper

See `paper/maxrank444.tex` and `paper/maxrank444.pdf`.
