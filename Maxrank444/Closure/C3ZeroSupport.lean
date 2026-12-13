module

public import Maxrank444.Closure.C3SupportTerminal
public import Maxrank444.Closure.C3SupportTrace
public import Maxrank444.Closure.C3SupportOperator

@[expose] public section

namespace Maxrank444.C3ZeroSupport
open Polynomial UpperBound.Step2Cyclic Step2Closure C3Persistence.CyclicAlgebra
open C3AffineRankOne C2SpectralOpen.CyclicWitness C3ZeroProductPairings
open C3MultiplierContribution C3SupportTrace C3SupportOperator

variable (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)

include hd in
theorem base_identity (e : ℂ[X]) (he : m = X * e) (β γ : ℂ)
    (hβ : β = -(γ * (companion m).trace)) :
    let ε := coordinates m hm (AdjoinRoot.mk m e)
    γ • Matrix.vecMulVec ε ((frobeniusMatrix m).mulVec ε) =
      cubicMultiplier (companion m) (γ * e.coeff 0) (γ * m.coeff 2) β γ := by
  obtain ⟨h₁, h₂⟩ := support_coefficients m e he
  have h := (support_operator_eq_aeval m hm hd e he γ).trans
    (polynomial_evaluation (companion m) _ (support_polynomial_degree m hm hd e he γ))
  simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, h₁, h₂, support_leading_coefficient m hm hd e he,
    mul_one, mul_neg, ← hβ] at h
  exact h

/-- Eliminate the last two coefficients when the supporting eigenvalue is zero. -/
theorem coefficients_zero (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ) (a d : D m)
    (hG : cyclicDifference (companion m) (matrix m hm hd A) (coordinates m hm x.val) =
      Matrix.vecMulVec (coordinates m hm a) (frobeniusRow m hm d))
    (had : a * d ≠ 0) (hxa : φ m hm (x.val * a) = 0) (hxd : φ m hm (x.val * d) = 0)
    (hp : PersistentCollision (companion m) (frobeniusMatrix m)
      (matrix m hm hd A) (coordinates m hm x.val))
    (h0 : m.eval 0 = 0) (hz : Lz m (x.val * a * d) = 0) :
    coefficients m hm hd A x.val 2 = 0 ∧ coefficients m hm hd A x.val 3 = 0 := by
  let β := coefficients m hm hd A x.val 2
  let γ := coefficients m hm hd A x.val 3
  obtain ⟨L, hL⟩ := C3LinearMoments.linear_moments m hm hd A x a d hG had hxa hxd hp
  obtain ⟨hβ, _, hprod⟩ := C3DegreeOneAssembly.zero_support_constraints m hm hd A x a d
    hG had hxa hxd hp h0 hz L hL
  by_cases hγ : γ = 0
  · exact ⟨hβ.trans (by rw [show coefficients m hm hd A x.val 3 = 0 from hγ, zero_mul, neg_zero]), hγ⟩
  have hx : X ∣ m := by simpa only [map_zero, sub_zero] using (dvd_iff_isRoot.mpr (show m.IsRoot 0 from h0))
  obtain ⟨e, he⟩ := hx
  exfalso
  apply C3SupportTerminal.terminal m hm hd x a d e γ he hγ had hz hxa hxd hprod
  intro u
  apply C3SupportTerminal.unshift_support m hm hd u x a d _ _ _ β γ hxa hxd
    (base_identity m hm hd e he β γ hβ)
  exact C3SupportRoot.root_at_one m hm hd A x a d hG had hxa hxd hp h0 hz u _
    (db_trace_of_support_relation m _ _ β γ hβ)

end Maxrank444.C3ZeroSupport
