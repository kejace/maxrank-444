# The maximal rank of a 4 × 4 × 4 tensor is eight

Pure-Mathlib Lean 4 (`v4.36.0`) formalization proving that the maximal tensor rank of a
complex `4 × 4 × 4` tensor is **8** (`MaxR_ℂ(4, 4, 4) = 8`, one above Lickteig's generic
rank 7), together with an unconditional real rank-8 upper bound for every realified
`M₂(ℂ)` four-slice space.

## Main statements ([Challenge.lean](Challenge.lean) / `comparator.json`)

The two declarations selected by `comparator.json` are:

- `Maxrank444Challenge.exactMaxRank_444_eight : ExactMaxRank ℂ 4 4 4 8`
  (Theorem 1.1: the maximal rank of a complex `4 × 4 × 4` tensor is exactly 8; the complex
  lower bound adapts the exterior-algebra witness and substitution argument of Open Math
  Results, while the upper bound `MaxR_ℂ(4, 4, 4) ≤ 8` and resulting exact equality are
  independent.)
- `Maxrank444Challenge.m2c_universal_real_rank_le_eight`
  (Theorem 10.1: every real four-slice tensor in the realified `M₂(ℂ)` locus has real
  tensor rank at most 8.)

## Additional library results (`Maxrank444.lean`)

Proved inside the library (not listed as separate targets in `comparator.json`):

- `Maxrank444.maxRankLe_complex_443_seven : MaxRankLe ℂ 4 4 3 7` (Proposition 2.2:
  sub-format upper bound `MaxR_ℂ(4, 4, 3) ≤ 7`).
- `Maxrank444.Real.real_invariant_plane_rank_le_eight` (Theorem 10.2: complete real
  invariant-plane rank-8 bound).

## Verification

- **Zero `sorry`**, **zero custom axioms**, **zero `native_decide`**.
- Standard axioms only: `[propext, Classical.choice, Quot.sound]`.
- Verified with Palomar Registry tooling:
  - `python3 scripts/check-lean-sources.py`
  - `ruby scripts/validate-formalization.rb`
  - `lake comparator` (Lean 4.36 + `con-ron` + `nanoda`)

## Companion paper

See `paper/maxrank444.tex` and `paper/maxrank444.pdf`.
