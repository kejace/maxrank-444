module

public import Maxrank444.Closure.C3MomentMatrix
public import Maxrank444.Closure.C3MomentEvaluation
public import Maxrank444.Closure.C3MomentQuotient
public import Maxrank444.Closure.C3NonzeroProductMoments

@[expose] public section

namespace Maxrank444.C3LinearMoments
open Polynomial Step2Closure UpperBound.Step2Cyclic
open C3Persistence.CyclicAlgebra C3ZeroProductPairings C3MomentQuotient
open C3NonzeroProductMoments C3AffineRankOne

variable (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)

theorem matrix_identity (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ) (a d : D m)
    (hG : cyclicDifference (companion m) (matrix m hm hd A)
      (coordinates m hm x.val) =
        Matrix.vecMulVec (coordinates m hm a) (frobeniusRow m hm d))
    (hxa : φ m hm (x.val * a) = 0) (hxd : φ m hm (x.val * d) = 0)
    (hpersist : PersistentCollision (companion m)
      (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
      (matrix m hm hd A) (coordinates m hm x.val)) :
    let β := coefficients m hm hd A x.val 2
    let γ := coefficients m hm hd A x.val 3
    ∃ P : C3MomentIntegrality.Mat, ∀ s : Fin 4 → ℂ,
      MvPolynomial.eval s (C3MomentExpansion.N m) ≠ 0 →
      (MvPolynomial.eval s (denominator m hm x.val a d) • (MvPolynomial.eval s).mapMatrix P +
        (MvPolynomial.eval s (C3MomentExpansion.N m) * MvPolynomial.eval s (numerator m hm x.val a d β γ)) •
          (1 : AssemblyMatrix)).det = 0 := by
  dsimp only
  let β := coefficients m hm hd A x.val 2
  let γ := coefficients m hm hd A x.val 3
  have hc := explicit_pencil_constraints m hm hd A x a d hG hxa hxd hpersist
  have he := C3MomentEvaluation.eval_B_of_moment_value m hm hd x a d
  obtain ⟨P, hP⟩ := C3MomentMatrix.exists_matrix m hm hd x a d β γ hxa
    (denominator m hm x.val a d) (numerator m hm x.val a d β γ) (by
      intro u
      obtain ⟨ρ, hr, hμ⟩ := hc u
      refine ⟨ρ, ?_, he u _ β γ hxd hμ⟩
      simpa only [pencil, zero_smul, add_zero, frobeniusRow,
        C2SpectralOpen.CyclicWitness.frobeniusMatrix_mulVec, β, γ] using hr 0)
  exact ⟨P, fun s hs ↦ by simpa only [pow_one, C3MomentExpansion.N] using hP s hs⟩

private theorem cancel_norm {n b t v w r l : ℂ} (hn : n ≠ 0) (ht : t = n * v)
    (hw : w = v * r) (hb : b = t * r) (hl : b = t * l) : w = v * l := by
  have h := hb.symm.trans hl
  rw [ht, mul_assoc, mul_assoc] at h
  exact hw.trans (mul_left_cancel₀ hn h)

/-- The repeated root may vary with the unit. The first moment nevertheless
factors through a single linear functional, even at zero pairing. -/
theorem linear_moments (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ) (a d : D m)
    (hG : cyclicDifference (companion m) (matrix m hm hd A)
      (coordinates m hm x.val) =
        Matrix.vecMulVec (coordinates m hm a) (frobeniusRow m hm d))
    (had : a * d ≠ 0) (hxa : φ m hm (x.val * a) = 0) (hxd : φ m hm (x.val * d) = 0)
    (hpersist : PersistentCollision (companion m)
      (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
      (matrix m hm hd A) (coordinates m hm x.val)) :
    ∃ L : D m →ₗ[ℂ] ℂ, ∀ u : (D m)ˣ, frobeniusRow m hm d ⬝ᵥ
      (C3RigidityMoments.db (companion m) (coordinates m hm x.val)
        (frobeniusRow m hm u.val) (coefficients m hm hd A x.val 2)
          (coefficients m hm hd A x.val 3)).mulVec
        (coordinates m hm ((↑u⁻¹ : D m) * x.val * a)) =
      (frobeniusRow m hm d ⬝ᵥ
        coordinates m hm ((↑u⁻¹ : D m) * x.val * a)) * L u.val := by
  let β := coefficients m hm hd A x.val 2
  let γ := coefficients m hm hd A x.val 3
  have hc := explicit_pencil_constraints m hm hd A x a d hG hxa hxd hpersist
  have he := C3MomentEvaluation.eval_B_of_moment_value m hm hd x a d
  obtain ⟨P, hP⟩ := matrix_identity m hm hd A x a d hG hxa hxd hpersist
  obtain ⟨L, hL⟩ := linear_quotient m hm hd x a d had β γ P hP
  refine ⟨L, fun u ↦ ?_⟩
  obtain ⟨ρ, _, hμ⟩ := hc u
  exact cancel_norm (C3MomentEvaluation.eval_N_ne_zero m hm hd u)
    (C3MomentEvaluation.eval_T0_row m hm hd x.val a d u) hμ
    (he u _ β γ hxd hμ) (hL u.val)

open C3RigidityBalance C3RigidityAnnihilator in
theorem coefficients_zero_of_degree_ge_two (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ) (a d : D m)
    (hG : cyclicDifference (companion m) (matrix m hm hd A)
      (coordinates m hm x.val) =
        Matrix.vecMulVec (coordinates m hm a) (frobeniusRow m hm d))
    (had : a * d ≠ 0) (hxa : φ m hm (x.val * a) = 0) (hxd : φ m hm (x.val * d) = 0)
    (hpersist : PersistentCollision (companion m)
      (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
      (matrix m hm hd A) (coordinates m hm x.val))
    (hn : 2 ≤ (annihilatorModulus m hm (x.val * a * d)).natDegree) :
    coefficients m hm hd A x.val 2 = 0 ∧ coefficients m hm hd A x.val 3 = 0 := by
  obtain ⟨L, hL⟩ := linear_moments m hm hd A x a d hG had hxa hxd hpersist
  exact coefficients_zero_of_linear_moments m hm hd x a d L _ _ hxd hn hL

end Maxrank444.C3LinearMoments
