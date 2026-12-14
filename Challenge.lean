module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Complex.Basic

/-!
# Challenge: The maximal rank of a complex 4 × 4 × 4 tensor is eight

Self-contained Mathlib-only statement module for Palomar Registry verification of:
- `Maxrank444Challenge.exactMaxRank_444_eight` (Theorem 1.1): every complex `4 × 4 × 4`
  tensor is a sum of at most 8 simple tensors, and there exists one of rank 8.
- `Maxrank444Challenge.m2c_universal_real_rank_le_eight` (Real `M₂(ℂ)` Theorem): every
  four-slice complex `2 × 2` matrix family, embedded in `M₄(ℝ)` by realification, has real
  tensor rank at most 8.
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

/-- Realification embedding `M₂(ℂ) ↪ M₄(ℝ)` replacing each complex entry `a + bi`
by its `2 × 2` real block `[[a, -b], [b, a]]`. -/
def realify₂ (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(X 0 0).re, -(X 0 0).im, (X 0 1).re, -(X 0 1).im;
     (X 0 0).im, (X 0 0).re, (X 0 1).im, (X 0 1).re;
     (X 1 0).re, -(X 1 0).im, (X 1 1).re, -(X 1 1).im;
     (X 1 0).im, (X 1 0).re, (X 1 1).im, (X 1 1).re]

/-- Main theorem (Theorem 1.1): the maximal rank of a complex `4 × 4 × 4` tensor is `8`. -/
theorem exactMaxRank_444_eight : ExactMaxRank ℂ 4 4 4 8 := by sorry

/-- Real `M₂(ℂ)` theorem: every four-slice family in `M₂(ℂ) ↪ M₄(ℝ)` has real tensor rank at most `8`. -/
theorem m2c_universal_real_rank_le_eight (T : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :
    HasRankLe (fun k ↦ realify₂ (T k)) 8 := by sorry

end Maxrank444Challenge
