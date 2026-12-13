module

public import Maxrank444.Closure.C3SupportTrace

/-!
# The polynomial operator on degree-one zero support

For `m = X * e`, multiplication by the monic cubic `e` is the outer
product determined by the top-coefficient Frobenius pairing. This identifies
the support operator in `C3DegreeOneAssembly.normalized_support_contradiction`
with the actual polynomial multiplier used in equation (9).
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3SupportOperator

open Polynomial UpperBound.Step2Cyclic Step2Closure
open C2SpectralOpen.CyclicWitness

variable (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)

include hm hd

/-- Polynomial evaluation at the companion represents multiplication in the
quartic algebra, including when the modulus has repeated roots. -/
theorem companion_polynomial_apply (b : ℂ[X]) :
    ∀ w : AssemblyVector,
      encode m ((aeval (companion m) b).mulVec w) =
        AdjoinRoot.mk m b * encode m w := by
  induction b using Polynomial.induction_on with
  | C c =>
    simp only [aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
      Matrix.one_mulVec, encode_smul, AdjoinRoot.mk_C]
    exact fun w ↦ Algebra.smul_def c (encode m w)
  | add p q hp hq =>
    intro w
    rw [map_add, Matrix.add_mulVec, encode_add, hp, hq, map_add, add_mul]
  | monomial n c hp =>
    intro w
    rw [show C c * X ^ (n + 1) = X * (C c * X ^ n) by ring,
      map_mul, aeval_X, ← Matrix.mulVec_mulVec,
      companion_represents_Lz m hm hd, hp]
    simp only [map_mul, AdjoinRoot.mk_X, Lz, mul_assoc]

/-- The coefficient pairing identifies multiplication by the support element
with its outer product in any pairing-preserving coordinates. -/
theorem support_outer_apply (E : D m ≃ₗ[ℂ] AssemblyVector) (ω : AssemblyMatrix)
    (hpair : ∀ v w, (ω.mulVec (E v)) ⬝ᵥ E w = pairing m hm v w)
    (e : ℂ[X]) (he : m = X * e) (w : D m) :
    (Matrix.vecMulVec (E (AdjoinRoot.mk m e))
      (ω.mulVec (E (AdjoinRoot.mk m e)))).mulVec (E w) =
        E (AdjoinRoot.mk m e * w) := by
  simpa only [C3RigidityMoments.outer_apply, hpair, map_smul] using
    congrArg E (C3RigidityInvertibility.support_multiplication_rank_one m hm
      (AdjoinRoot.mk m e) w
      (C3RigidityInvertibility.support_root_killed m e he)
      (C3RigidityInvertibility.support_top_coefficient m hm hd e he)).symm

/-- The support outer product is evaluation of the actual polynomial `e`
at the companion, with the canonical coefficient coordinates and form. -/
theorem support_outer_eq_aeval (e : ℂ[X]) (he : m = X * e) :
    Matrix.vecMulVec ((coordinatesEquiv m hm hd) (AdjoinRoot.mk m e))
      ((frobeniusMatrix m).mulVec ((coordinatesEquiv m hm hd) (AdjoinRoot.mk m e))) =
        aeval (companion m) e := by
  change Matrix.vecMulVec (coordinates m hm (AdjoinRoot.mk m e))
    ((frobeniusMatrix m).mulVec (coordinates m hm (AdjoinRoot.mk m e))) = _
  refine Matrix.ext_iff_mulVec.mpr (fun w ↦ (encode_injective m hm hd) ?_)
  rw [C3RigidityMoments.outer_apply, encode_smul, encode_coordinates m hm hd,
    companion_polynomial_apply m hm hd, dotProduct_comm,
    pairing_coordinates_matrix m hm hd, encode_coordinates m hm hd, pairing_symm m hm]
  exact (C3RigidityInvertibility.support_multiplication_rank_one m hm
    (AdjoinRoot.mk m e) (encode m w)
    (C3RigidityInvertibility.support_root_killed m e he)
    (C3RigidityInvertibility.support_top_coefficient m hm hd e he)).symm

/-- The support operator in the terminal assembly is the polynomial `γe`
evaluated at the actual companion matrix. -/
theorem support_operator_eq_aeval (e : ℂ[X]) (he : m = X * e) (γ : ℂ) :
    γ • Matrix.vecMulVec ((coordinatesEquiv m hm hd) (AdjoinRoot.mk m e))
      ((frobeniusMatrix m).mulVec ((coordinatesEquiv m hm hd) (AdjoinRoot.mk m e))) =
        aeval (companion m) (γ • e) := by
  simpa only [map_smul] using
    congrArg (fun A : AssemblyMatrix ↦ γ • A) (support_outer_eq_aeval m hm hd e he)

/-- The actual support multiplier has degree at most three, also for `γ = 0`. -/
theorem support_polynomial_degree (e : ℂ[X]) (he : m = X * e) (γ : ℂ) :
    (γ • e).natDegree ≤ 3 :=
  (natDegree_smul_le γ e).trans_eq
    (C3RigidityInvertibility.support_polynomial_data m hm hd e he).2

/-- Equation (9) for the support operator, with the coefficients of the
actual polynomial `γe`, on the kernel of the actual perturbing covector. -/
theorem equation_nine_support_coefficients (e : ℂ[X]) (he : m = X * e) (γ : ℂ)
    (u x y : AssemblyVector)
    (hu : (krylov (secularMatrix (companion m) (frobeniusMatrix m) u) u).det ≠ 0)
    (hy : ((frobeniusMatrix m).mulVec u) ⬝ᵥ y = 0) :
    (quotientOperator (companion m) (frobeniusMatrix m)
      (γ • Matrix.vecMulVec ((coordinatesEquiv m hm hd) (AdjoinRoot.mk m e))
        ((frobeniusMatrix m).mulVec ((coordinatesEquiv m hm hd) (AdjoinRoot.mk m e))))
      u x).mulVec y =
      (C3RigidityMoments.db (companion m) x ((frobeniusMatrix m).mulVec u)
        ((γ • e).coeff 2) ((γ • e).coeff 3)).mulVec y -
      C3MultiplierContribution.kappa (companion m) x ((frobeniusMatrix m).mulVec u)
        ((γ • e).coeff 1) ((γ • e).coeff 2) ((γ • e).coeff 3) • y := by
  simpa only [← support_operator_eq_aeval m hm hd e he γ] using
    C3MultiplierContribution.equation_nine_polynomial (companion m) (frobeniusMatrix m)
      u x y (γ • e) (support_polynomial_degree m hm hd e he γ) hu hy

/-- The same coefficient-exact restriction on the columns of any kernel
frame, so the terminal assembly can use its actual quotient coordinates. -/
theorem equation_nine_support_matrix_coefficients {n : ℕ}
    (e : ℂ[X]) (he : m = X * e) (γ : ℂ) (u x : AssemblyVector)
    (hu : (krylov (secularMatrix (companion m) (frobeniusMatrix m) u) u).det ≠ 0)
    (F : Matrix (Fin 4) (Fin n) ℂ)
    (hF : Matrix.vecMul ((frobeniusMatrix m).mulVec u) F = 0) :
    quotientOperator (companion m) (frobeniusMatrix m)
      (γ • Matrix.vecMulVec ((coordinatesEquiv m hm hd) (AdjoinRoot.mk m e))
        ((frobeniusMatrix m).mulVec ((coordinatesEquiv m hm hd) (AdjoinRoot.mk m e))))
      u x * F =
      (C3RigidityMoments.db (companion m) x ((frobeniusMatrix m).mulVec u)
          ((γ • e).coeff 2) ((γ • e).coeff 3) -
        C3MultiplierContribution.kappa (companion m) x ((frobeniusMatrix m).mulVec u)
          ((γ • e).coeff 1) ((γ • e).coeff 2) ((γ • e).coeff 3) •
            (1 : AssemblyMatrix)) * F := by
  simpa only [← C3MultiplierContribution.polynomial_evaluation (companion m) (γ • e)
      (support_polynomial_degree m hm hd e he γ),
    ← support_operator_eq_aeval m hm hd e he γ] using
    C3MultiplierContribution.equation_nine_matrix (companion m) (frobeniusMatrix m)
      u x ((γ • e).coeff 0) ((γ • e).coeff 1) ((γ • e).coeff 2) ((γ • e).coeff 3)
      hu F hF

/-- All four coefficients are those of the actual support polynomial.
The trace coefficient is supplied by `C3SupportTrace`. -/
theorem support_multiplier_coefficients (e : ℂ[X]) (he : m = X * e) (γ : ℂ) :
    (γ • e).coeff 0 = γ * e.coeff 0 ∧
      (γ • e).coeff 1 = γ * m.coeff 2 ∧
      (γ • e).coeff 2 = -γ * (companion m).trace ∧
      (γ • e).coeff 3 = γ := by
  simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    (C3SupportTrace.support_coefficients m e he).1,
    (C3SupportTrace.support_coefficients m e he).2,
    C3SupportTrace.support_leading_coefficient m hm hd e he,
    mul_one, mul_neg, neg_mul, true_and]

/-- Equation (9) with the normalized support coefficients and the actual
`kappa`. No trace identity for `db` or spectral root assertion is used. -/
theorem equation_nine_support (e : ℂ[X]) (he : m = X * e) (γ : ℂ)
    (u x y : AssemblyVector)
    (hu : (krylov (secularMatrix (companion m) (frobeniusMatrix m) u) u).det ≠ 0)
    (hy : ((frobeniusMatrix m).mulVec u) ⬝ᵥ y = 0) :
    (quotientOperator (companion m) (frobeniusMatrix m)
      (γ • Matrix.vecMulVec ((coordinatesEquiv m hm hd) (AdjoinRoot.mk m e))
        ((frobeniusMatrix m).mulVec ((coordinatesEquiv m hm hd) (AdjoinRoot.mk m e))))
      u x).mulVec y =
      (C3RigidityMoments.db (companion m) x ((frobeniusMatrix m).mulVec u)
        (-γ * (companion m).trace) γ).mulVec y -
      C3MultiplierContribution.kappa (companion m) x ((frobeniusMatrix m).mulVec u)
        (γ * m.coeff 2) (-γ * (companion m).trace) γ • y := by
  simpa only [(support_multiplier_coefficients m hm hd e he γ).2.1,
    (support_multiplier_coefficients m hm hd e he γ).2.2.1,
    (support_multiplier_coefficients m hm hd e he γ).2.2.2] using
    equation_nine_support_coefficients m hm hd e he γ u x y hu hy

/-- The normalized equation on a supplied kernel frame, ready for the
three-dimensional restriction in the terminal assembly. -/
theorem equation_nine_support_matrix {n : ℕ}
    (e : ℂ[X]) (he : m = X * e) (γ : ℂ) (u x : AssemblyVector)
    (hu : (krylov (secularMatrix (companion m) (frobeniusMatrix m) u) u).det ≠ 0)
    (F : Matrix (Fin 4) (Fin n) ℂ)
    (hF : Matrix.vecMul ((frobeniusMatrix m).mulVec u) F = 0) :
    quotientOperator (companion m) (frobeniusMatrix m)
      (γ • Matrix.vecMulVec ((coordinatesEquiv m hm hd) (AdjoinRoot.mk m e))
        ((frobeniusMatrix m).mulVec ((coordinatesEquiv m hm hd) (AdjoinRoot.mk m e))))
      u x * F =
      (C3RigidityMoments.db (companion m) x ((frobeniusMatrix m).mulVec u)
          (-γ * (companion m).trace) γ -
        C3MultiplierContribution.kappa (companion m) x ((frobeniusMatrix m).mulVec u)
          (γ * m.coeff 2) (-γ * (companion m).trace) γ • (1 : AssemblyMatrix)) * F := by
  simpa only [(support_multiplier_coefficients m hm hd e he γ).2.1,
    (support_multiplier_coefficients m hm hd e he γ).2.2.1,
    (support_multiplier_coefficients m hm hd e he γ).2.2.2] using
    equation_nine_support_matrix_coefficients m hm hd e he γ u x hu F hF

end Maxrank444.C3SupportOperator
