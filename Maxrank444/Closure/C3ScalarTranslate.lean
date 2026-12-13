module

public import Maxrank444.Closure.C3CompanionTransport
public import Maxrank444.Closure.C3ShiftCollision

/-!
# Scalar translation of the first matrix

Subtracting a scalar matrix from `M` translates the secular spectrum and
changes the Krylov columns by a triangular matrix with diagonal entries one.
The second operator `A`, the bilinear form, and both vectors stay fixed.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3ScalarTranslate

open Step2Closure Polynomial

/-- Scalar translation commutes with the secular rank-one perturbation. -/
theorem secularMatrix_sub_scalar (M ω : AssemblyMatrix) (u : AssemblyVector) (r : ℂ) :
    secularMatrix (M - r • 1) ω u = secularMatrix M ω u - r • 1 := by
  simp only [secularMatrix, sub_right_comm]

/-- Binomial column operation taking iterates of `M` to iterates of `M - r`. -/
def shiftMatrix (r : ℂ) : AssemblyMatrix :=
  !![1, -r, r ^ 2, -(r ^ 3);
     0, 1, -2 * r, 3 * r ^ 2;
     0, 0, 1, -3 * r;
     0, 0, 0, 1]

theorem shiftMatrix_upper (r : ℂ) : (shiftMatrix r).IsUpperTriangular := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [shiftMatrix]

theorem shiftMatrix_det (r : ℂ) : (shiftMatrix r).det = 1 := by
  simpa [Fin.prod_univ_four, shiftMatrix] using
    Matrix.det_of_isUpperTriangular (shiftMatrix_upper r)

/-- All four shifted iterates are obtained by the same column operation. -/
theorem krylov_sub_scalar (M : AssemblyMatrix) (y : AssemblyVector) (r : ℂ) :
    krylov (M - r • 1) y = krylov M y * shiftMatrix r := by
  ext i j
  fin_cases j <;>
    simp [krylov, shiftMatrix, Matrix.mul_apply, Fin.sum_univ_four, pow_succ',
      ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul] <;> ring

/-- Translation preserves the Krylov determinant, including its zero locus. -/
theorem krylov_det_sub_scalar (M : AssemblyMatrix) (y : AssemblyVector) (r : ℂ) :
    (krylov (M - r • 1) y).det = (krylov M y).det := by
  simp only [krylov_sub_scalar, Matrix.det_mul, shiftMatrix_det, mul_one]

/-- The interpolator is unchanged, even when its Krylov denominator is singular. -/
theorem interpolator_sub_scalar (M ω : AssemblyMatrix) (u y : AssemblyVector) (r : ℂ) :
    interpolator (M - r • 1) ω u y = interpolator M ω u y := by
  have hS : IsUnit (shiftMatrix r).det := by
    rw [shiftMatrix_det]
    exact isUnit_one
  simp only [interpolator, secularMatrix_sub_scalar, krylov_sub_scalar,
    Matrix.mul_inv_rev]
  rw [← Matrix.mul_assoc, Matrix.mul_assoc (krylov _ _) (shiftMatrix r),
    Matrix.mul_nonsing_inv _ hS, Matrix.mul_one]

/-- Translation leaves the actual equation-(3) operator unchanged. -/
theorem quotientOperator_sub_scalar (M ω A : AssemblyMatrix)
    (u x : AssemblyVector) (r : ℂ) :
    quotientOperator (M - r • 1) ω A u x = quotientOperator M ω A u x := by
  simp only [quotientOperator, interpolator_sub_scalar]

theorem cubicSimple_sub_scalar (M ω A : AssemblyMatrix)
    (u x : AssemblyVector) (r : ℂ) :
    CubicSimple (M - r • 1) ω A u x ↔ CubicSimple M ω A u x := by
  simp only [CubicSimple, quotientOperator_sub_scalar]

/-- Both characteristic polynomials in the spectral test translate together. -/
theorem charpoly_sub_scalar (M : AssemblyMatrix) (r : ℂ) :
    (M - r • 1).charpoly = M.charpoly.comp (X + C r) := by
  simpa only [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] using
    Matrix.charpoly_sub_scalar M r

/-- Simultaneous polynomial translation preserves coprimality. -/
theorem isCoprime_translate_iff (f g : ℂ[X]) (r : ℂ) :
    IsCoprime (f.comp (X + C r)) (g.comp (X + C r)) ↔ IsCoprime f g := by
  constructor
  · intro h
    have h' := h.map (Polynomial.compRingHom (X + C (-r)))
    change IsCoprime ((f.comp (X + C r)).comp (X + C (-r)))
      ((g.comp (X + C r)).comp (X + C (-r))) at h'
    simpa only [Polynomial.comp_assoc, add_comp, X_comp, C_comp,
      C_neg, neg_add_cancel_right, comp_X] using h'
  · intro h
    exact h.map (Polynomial.compRingHom (X + C r))

/-- The full admissible spectral chart is invariant under scalar translation. -/
theorem spectralAt_sub_scalar (M ω : AssemblyMatrix) (u x : AssemblyVector) (r : ℂ) :
    SpectralAt (M - r • 1) ω u x ↔ SpectralAt M ω u x := by
  simp only [SpectralAt, secularMatrix_sub_scalar, charpoly_sub_scalar,
    C3ShiftCollision.separable_translate_iff, isCoprime_translate_iff,
    krylov_det_sub_scalar]

/-- Persistence is invariant when the first matrix alone is translated.
No cyclicity, nondegeneracy, or spectral assumptions are required. -/
theorem persistentCollision_sub_scalar (M ω A : AssemblyMatrix)
    (x : AssemblyVector) (r : ℂ) :
    PersistentCollision (M - r • 1) ω A x ↔ PersistentCollision M ω A x := by
  simp only [PersistentCollision, spectralAt_sub_scalar, cubicSimple_sub_scalar]

end Maxrank444.C3ScalarTranslate
