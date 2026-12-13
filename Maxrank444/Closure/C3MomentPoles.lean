module

public import Maxrank444.Closure.C3NormFactorization
public import Maxrank444.Closure.C3MomentNormBound
public import Maxrank444.Closure.C3MomentNormSymmetry
public import Maxrank444.Closure.C3MomentExpansion
public import Maxrank444.Closure.C3ReducedMoment

@[expose] public section

namespace Maxrank444.C3MomentPoles
open Polynomial UpperBound.Step2Cyclic C3RankThree C3MomentNormSymmetry
open C3MomentExpansion

variable (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)

include hm hd in
theorem numerator_ne_zero (l : D m →ₗ[ℂ] ℂ) (hl : l ≠ 0) : scalarNumerator m l ≠ 0 := by
  intro hz
  have hu (v : (D m)ˣ) : l v.val = 0 := by
    have he := eval_scalarNumerator_unit m hm hd l v⁻¹
    rw [hz, map_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (unit_norm_ne_zero m hm hd v⁻¹)
  apply hl
  ext y
  obtain ⟨v, w, rfl⟩ := exists_sum_units m hm y
  rw [map_add, hu, hu, zero_add, LinearMap.zero_apply]

include hm hd in
/-- Multiplicity along each prime of the norm persists under arbitrary
    translations of the functional, even for a nonreduced quartic algebra. -/
theorem translate_dvd (l : D m →ₗ[ℂ] ℂ) (p : R) (hp : Prime p) (hn : p ∣ N m)
    (j : ℕ) (ht : p ^ j ∣ scalarNumerator m l) (y : D m) :
    p ^ j ∣ scalarNumerator m (translateFunctional m l y) := by
  obtain ⟨θ, hθ, hN⟩ := C3NormFactorization.exists_norm_factorization m hm hd
  rw [N, hN] at hn
  obtain ⟨i, _, hi⟩ := (hp.dvd_finsetProd_iff (fun i ↦ determinantHyperplane (θ i))).mp hn
  have ha := hp.irreducible.associated_of_dvd (determinantHyperplane_prime (θ i)).irreducible hi
  exact (pow_dvd_pow_of_dvd ha.dvd j).trans
    (hyperplane_pow_dvd_translate m hm hd (θ i) (hθ i) j l y
      ((pow_dvd_pow_of_dvd ha.symm.dvd j).trans ht))

include hd in
/-- Norm primes cancel with their full multiplicity in the moment quotient. -/
theorem pole_control (l : D m →ₗ[ℂ] ℂ) (hl : l ≠ 0) (x a d : D m) (β γ : ℂ)
    (p : R) (hp : Prime p) (hn : p ∣ N m) (j : ℕ) (ht : p ^ j ∣ scalarNumerator m l) :
    p ^ j ∣ B m hm x a d β γ
      (scalarNumerator m (translateFunctional m l (AdjoinRoot.root m)))
      (scalarNumerator m (translateFunctional m l (AdjoinRoot.root m ^ 2))) := by
  have hu := translate_dvd m hm hd l p hp hn j ht
  exact common_dvd_B m hm x a d β γ _ _ _
    (C3MomentNormBound.common_divisor_dvd_norm m hm hd l hl _ hu) (hu _) (hu _)

end Maxrank444.C3MomentPoles
