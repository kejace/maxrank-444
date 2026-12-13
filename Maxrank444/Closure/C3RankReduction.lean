module

public import Maxrank444.Closure.C3QuotientTransport

/-!
# Canonical difference for the Step 2 rank reduction

Preparatory linear algebra for §§5–6 of `docs/research/step2_c2c3_proof.md`.
All operators below are the intrinsic Krylov operators from Step 2.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3RankReduction

open scoped BigOperators
open Step2Closure

/-- Cyclicity is exactly invertibility of the Krylov matrix. -/
theorem krylov_det (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) : (krylov M x).det ≠ 0 := by
  exact (((krylov M x).isUnit_iff_isUnit_det).mp
    (Matrix.linearIndependent_col_iff_isUnit.mp hx)).ne_zero

/-- The canonical multiplier is the interpolator for the original operator. -/
theorem multiplier_interpolator (M A : AssemblyMatrix) (x : AssemblyVector) :
    krylov M (A.mulVec x) * (krylov M x)⁻¹ = interpolator M 0 x (A.mulVec x) := by
  simp [interpolator, secularMatrix]

/-- The subtracted operator is explicitly a polynomial in `M`. -/
theorem multiplier_polynomial (M A : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) :
    krylov M (A.mulVec x) * (krylov M x)⁻¹ =
      ∑ i : Fin 4, ((krylov M x)⁻¹.mulVec (A.mulVec x)) i • M ^ i.val := by
  simpa [interpolator, secularMatrix] using
    interpolator_polynomial M 0 x (A.mulVec x) (by
      simpa [secularMatrix] using krylov_det M x hx)

/-- Every power of a self-adjoint generator is self-adjoint for the bilinear form. -/
theorem power_selfadjoint (M ω : AssemblyMatrix)
    (hself : ω * M = M.transpose * ω) (n : ℕ) :
    ω * M ^ n = (M ^ n).transpose * ω := by
  simpa only [Matrix.transpose_pow, SemiconjBy] using SemiconjBy.pow_right hself n

/-- The original cyclic multiplier is self-adjoint, including nonsimple spectra. -/
theorem multiplier_selfadjoint (M ω A : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) (hself : ω * M = M.transpose * ω) :
    ω * (krylov M (A.mulVec x) * (krylov M x)⁻¹) =
      (krylov M (A.mulVec x) * (krylov M x)⁻¹).transpose * ω := by
  simp only [multiplier_polynomial M A x hx, Matrix.mul_sum, Matrix.transpose_sum,
    Matrix.transpose_smul, Matrix.sum_mul, mul_smul_comm, smul_mul_assoc,
    ← power_selfadjoint M ω hself]

/-- The canonical difference kills the fixed cyclic vector. -/
theorem difference_kernel (M A : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) : (cyclicDifference M A x).mulVec x = 0 := by
  simpa [cyclicDifference, multiplier_interpolator, Matrix.sub_mulVec] using
    sub_eq_zero.mpr (interpolator_apply M 0 x (A.mulVec x) (by
      simpa [secularMatrix] using krylov_det M x hx)).symm

/-- Subtracting the canonical multiplier preserves the skew form exactly. -/
theorem difference_skew (M ω A : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) (hself : ω * M = M.transpose * ω) :
    assemblySkewFor ω (cyclicDifference M A x) = assemblySkewFor ω A := by
  simp only [assemblySkewFor, cyclicDifference, Matrix.mul_sub, Matrix.transpose_sub,
    Matrix.sub_mul, ← multiplier_selfadjoint M ω A x hx hself,
    sub_sub_sub_cancel_right]

/-- Rank zero really means the zero operator over the complex numbers. -/
theorem matrix_zero_of_rank_zero (B : AssemblyMatrix) (hB : B.rank = 0) : B = 0 := by
  exact Matrix.toLin'.injective
    (by simpa only [map_zero, Matrix.toLin'_apply'] using
      (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hB)))

/-- The rank-two skew hypothesis excludes rank zero without using persistence. -/
theorem difference_rank_ne_zero (M ω A : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) (hself : ω * M = M.transpose * ω)
    (hrank : (assemblySkewFor ω A).rank = 2) :
    (cyclicDifference M A x).rank ≠ 0 := by
  exact fun hzero ↦ Nat.noConfusion (show (2 : ℕ) = 0 from by
    simpa only [hrank, Matrix.rank_zero] using congrArg Matrix.rank
      ((difference_skew M ω A x hx hself).symm.trans
        ((congrArg (assemblySkewFor ω) (matrix_zero_of_rank_zero _ hzero)).trans
          (show assemblySkewFor ω 0 = (0 : AssemblyMatrix) by simp [assemblySkewFor]))))

/-- A nonzero kernel vector bounds the rank of a four-dimensional operator. -/
theorem rank_le_three_of_kernel (B : AssemblyMatrix) (x : AssemblyVector)
    (hx : x ≠ 0) (hBx : B.mulVec x = 0) : B.rank ≤ 3 := by
  exact
    let hk : LinearMap.ker B.mulVecLin ≠ ⊥ := fun h ↦
      hx ((Matrix.ker_mulVecLin_eq_bot_iff.mp h) x hBx)
    let hp := Submodule.one_le_finrank_iff.mpr hk
    let hd : B.rank + Module.finrank ℂ (LinearMap.ker B.mulVecLin) = 4 := by
      simpa only [Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
        using B.mulVecLin.finrank_range_add_finrank_ker
    by omega

/-- Rank four is impossible for the canonical difference. -/
theorem difference_rank_le_three (M A : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) : (cyclicDifference M A x).rank ≤ 3 := by
  exact rank_le_three_of_kernel _ x
    (by simpa only [Fin.val_zero, pow_zero, Matrix.one_mulVec] using hx.ne_zero (0 : Fin 4))
    (difference_kernel M A x hx)

/-- Before persistence is used, only the three positive singular ranks remain. -/
theorem difference_rank_cases (M ω A : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) (hself : ω * M = M.transpose * ω)
    (hrank : (assemblySkewFor ω A).rank = 2) :
    (cyclicDifference M A x).rank = 1 ∨
      (cyclicDifference M A x).rank = 2 ∨ (cyclicDifference M A x).rank = 3 := by
  exact
    let hupper := difference_rank_le_three M A x hx
    let hzero := difference_rank_ne_zero M ω A x hx hself hrank
    by omega

/-- The kernel equation for the skew form also gives `G* x = 0`. -/
theorem difference_left_kernel (M ω A : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) (hself : ω * M = M.transpose * ω)
    (hkernel : (assemblySkewFor ω A).mulVec x = 0) :
    (cyclicDifference M A x).transpose.mulVec (ω.mulVec x) = 0 := by
  simpa only [assemblySkewFor, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
    difference_kernel M A x hx, Matrix.mulVec_zero, zero_sub, neg_eq_zero] using
    (congrArg (fun B : AssemblyMatrix ↦ B.mulVec x)
      (difference_skew M ω A x hx hself)).trans hkernel

/-- Entry calculation behind the common nilpotent line in §6. -/
theorem nilpotent_entries (a b c d : ℂ) (htrace : a + d = 0)
    (hdet : a * d - b * c = 0) (hsum : a * d - (1 + b) * c = 0) :
    a = 0 ∧ c = 0 ∧ d = 0 := by
  exact
    let hc : c = 0 := by linear_combination hdet - hsum
    let ha : a = 0 := sq_eq_zero_iff.mp (show a ^ 2 = 0 from by
      linear_combination a * htrace - hdet - b * hc)
    ⟨ha, hc, by linear_combination htrace - ha⟩

/-- In a basis containing `E₁₂`, a traceless nilpotent family is a line. -/
theorem nilpotent_line (B : Matrix (Fin 2) (Fin 2) ℂ)
    (htrace : B.trace = 0) (hdet : B.det = 0)
    (hsum : (!![0, 1; 0, 0] + B).det = 0) :
    B = B 0 1 • !![0, 1; 0, 0] := by
  exact
    let he := nilpotent_entries (B 0 0) (B 0 1) (B 1 0) (B 1 1)
      (by simpa only [Matrix.trace_fin_two] using htrace)
      (by simpa only [Matrix.det_fin_two] using hdet)
      (by simpa [Matrix.det_fin_two] using hsum)
    Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [he.1, he.2.1, he.2.2]

/-- Exact coefficient extraction at a size-two Jordan block. An affine root
through the double eigenvalue forces the first-order off-diagonal obstruction
to vanish; this is the differentiation step in §6, using four specializations. -/
theorem jordan_first_order (T : Matrix (Fin 3) (Fin 3) ℂ) (τ ν ρ : ℂ)
    (hτ : τ ≠ 0) (hν : ν ≠ 0)
    (hroot : ∀ ε : ℂ,
      ((τ + ε * ρ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
        (!![τ, ν, 0; 0, τ, 0; 0, 0, 0] + ε • T)).det = 0) :
    T 1 0 = 0 := by
  exact
    let hc : (τ * ν) * T 1 0 = 0 := by
      linear_combination (norm := (simp [Matrix.det_fin_three]; ring_nf))
        (hroot 2 - hroot (-2) - 8 * hroot 1 + 8 * hroot (-1)) / 12
    (mul_eq_zero.mp hc).resolve_left (mul_ne_zero hτ hν)

/-- The image of the canonical difference lies in the fixed orthogonal hyperplane. -/
theorem difference_image_orthogonal (M ω A : AssemblyMatrix) (x y : AssemblyVector)
    (hsym : ω.transpose = ω) (hx : AssemblyCyclicVector M x)
    (hself : ω * M = M.transpose * ω)
    (hkernel : (assemblySkewFor ω A).mulVec x = 0) :
    x ⬝ᵥ ω.mulVec ((cyclicDifference M A x).mulVec y) = 0 := by
  simpa only [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, zero_dotProduct]
    using congrArg (fun v : AssemblyVector ↦ v ⬝ᵥ y)
      (difference_left_kernel M ω A x hx hself hkernel)

/-- The zero used in the quotient cubic is an actual eigenvalue of `G`. -/
theorem difference_det_eq_zero (M A : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) : (cyclicDifference M A x).det = 0 := by
  exact Classical.byContradiction fun hd ↦
    (show x ≠ 0 from by
      simpa only [Fin.val_zero, pow_zero, Matrix.one_mulVec] using hx.ne_zero (0 : Fin 4))
      (Matrix.mulVec_injective_of_isUnit
        (((cyclicDifference M A x).isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr hd))
        ((difference_kernel M A x hx).trans (Matrix.mulVec_zero _).symm))

/-- The same forced zero survives every left multiplier in the leading family. -/
theorem leading_kernel (M A S : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) :
    (S * cyclicDifference M A x).mulVec x = 0 := by
  simp only [← Matrix.mulVec_mulVec, difference_kernel M A x hx, Matrix.mulVec_zero]

/-- Left multiplication cannot increase the rank of the canonical difference. -/
theorem leading_rank_le_three (M A S : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) : (S * cyclicDifference M A x).rank ≤ 3 :=
  (Matrix.rank_mul_le_right S _).trans (difference_rank_le_three M A x hx)

end Maxrank444.C3RankReduction
