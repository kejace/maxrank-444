module

public import Maxrank444.Closure.C3NonzeroProductMoments
public import Maxrank444.Closure.C3RankTwoAffineRoot

@[expose] public section

namespace Maxrank444.C3MomentIntegrality

open MvPolynomial
abbrev R := MvPolynomial (Fin 4) ℂ
abbrev Mat := Matrix (Fin 4) (Fin 4) R

/-- Reducing the characteristic determinant modulo the denominator leaves
    only the fourth power of its scalar term. No squarefreeness is needed. -/
theorem dvd_fourth (T B : R) (P : Mat) (h : (T • P + B • (1 : Mat)).det = 0) :
    T ∣ B ^ 4 := by
  let I : Ideal R := Ideal.span {T}
  let f := Ideal.Quotient.mk I
  have ht : f T = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have he : f.mapMatrix (T • P + B • (1 : Mat)) =
      f B • (1 : Matrix (Fin 4) (Fin 4) (R ⧸ I)) := by
    ext i j
    simp [RingHom.mapMatrix_apply, Matrix.one_apply, ht, apply_ite f]
  have hz := congrArg f h
  rw [RingHom.map_det, he, Matrix.det_smul, Matrix.det_one, mul_one, map_zero,
    Fintype.card_fin, ← map_pow] at hz
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)

/-- A rational eigenvalue on the norm-open chart is integral there. The
    matrix `P` is already cleared of all powers of the norm. -/
theorem clear_norm (N T B : R) (k : ℕ) (P : Mat) (hn : N ≠ 0)
    (h : ∀ s : Fin 4 → ℂ, eval s N ≠ 0 →
      (eval s T • (eval s).mapMatrix P + (eval s N ^ k * eval s B) • (1 : AssemblyMatrix)).det = 0) :
    T ∣ N ^ (k * 4) * B ^ 4 := by
  rw [pow_mul, ← mul_pow]
  apply dvd_fourth T _ P
  apply (mul_eq_zero.mp (show N * (T • P + (N ^ k * B) • (1 : Mat)).det = 0 from ?_)).resolve_left hn
  apply MvPolynomial.funext
  intro s
  rw [map_mul, map_zero]
  by_cases hs : eval s N = 0
  · rw [hs, zero_mul]
  have he : (eval s).mapMatrix (T • P + (N ^ k * B) • (1 : Mat)) =
      eval s T • (eval s).mapMatrix P + (eval s N ^ k * eval s B) • (1 : AssemblyMatrix) := by
    ext i j
    simp [RingHom.mapMatrix_apply, Matrix.one_apply, apply_ite (eval s)]
  rw [RingHom.map_det, he, h s hs, mul_zero]

/-- The trace-adjusted pencil has the moment ratio as an eigenvalue after
    clearing the scalar denominator. This also covers a zero pairing. -/
theorem moment_det (P : AssemblyMatrix) (v : AssemblyVector) (hv : v ≠ 0)
    (hP : Matrix.vecMul v P = 0) (ρ τ μ t : ℂ)
    (hr : (Polynomial.X - Polynomial.C ρ) ^ 2 ∣ P.charpoly.divX)
    (hμ : μ = τ * (t - 2 * ρ)) :
    (τ • ((2 : ℂ) • P - t • (1 : AssemblyMatrix)) + μ • (1 : AssemblyMatrix)).det = 0 := by
  have hc := C3RankTwoAffineRoot.charpoly_eq_X_mul_divX P.transpose v hv
    (by rw [Matrix.mulVec_transpose]; exact hP)
  rw [Matrix.charpoly_transpose] at hc
  obtain ⟨q, hq⟩ := hr
  have hz : P.charpoly.eval ρ = 0 := by rw [hc, hq]; simp
  rw [Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] at hz
  have he : τ • ((2 : ℂ) • P - t • (1 : AssemblyMatrix)) + μ • (1 : AssemblyMatrix) =
      (-2 * τ) • (ρ • (1 : AssemblyMatrix) - P) := by
    rw [hμ]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  rw [he, Matrix.det_smul, hz, mul_zero]

end Maxrank444.C3MomentIntegrality
