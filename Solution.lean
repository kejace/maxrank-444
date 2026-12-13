module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Complex.Basic
import Maxrank444

/-!
# Solution: The maximal rank of a complex 4 × 4 × 4 tensor is eight

Discharges `Challenge.lean` via the complete formalization in `Maxrank444`.
-/

@[expose] public section

namespace Maxrank444Challenge

/-- A 3-way tensor in `K^m ⊗ K^n ⊗ K^p`, represented as a `p`-tuple of `m × n` frontal slices. -/
abbrev Tensor3 (K : Type*) (m n p : ℕ) := Fin p → Matrix (Fin m) (Fin n) K

/-- `HasRankLe T r` asserts that `T` is a sum of `r` rank-at-most-1 tensors over `K`. -/
def HasRankLe {K : Type*} [CommSemiring K] {m n p : ℕ}
    (T : Tensor3 K m n p) (r : ℕ) : Prop :=
  ∃ (u : Fin r → Fin m → K) (v : Fin r → Fin n → K) (w : Fin r → Fin p → K),
    ∀ (k : Fin p) (i : Fin m) (j : Fin n),
      T k i j = ∑ l : Fin r, u l i * v l j * w l k

/-- Maximal tensor rank over `K` in format `(m, n, p)` is at most `r`. -/
def MaxRankLe (K : Type*) [CommSemiring K] (m n p r : ℕ) : Prop :=
  ∀ T : Tensor3 K m n p, HasRankLe T r

/-- Exact maximal tensor rank over `K` in format `(m, n, p)` equals `r` (for `r ≥ 1`). -/
def ExactMaxRank (K : Type*) [CommSemiring K] (m n p r : ℕ) : Prop :=
  MaxRankLe K m n p r ∧ ∃ T : Tensor3 K m n p, ¬ HasRankLe T (r - 1)

/-- Main theorem (Theorem 1.1): the maximal rank of a complex `4 × 4 × 4` tensor is `8`. -/
theorem exactMaxRank_444_eight : ExactMaxRank ℂ 4 4 4 8 :=
  Maxrank444.exactMaxRank_444_eight

/-- Sub-format bound: every complex `4 × 4 × 3` tensor has rank at most `7`. -/
theorem maxRankLe_complex_443_seven : MaxRankLe ℂ 4 4 3 7 :=
  Maxrank444.maxRankLe_complex_443_seven

end Maxrank444Challenge
