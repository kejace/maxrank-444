module

public import Maxrank444.Closure.C3RescaledKrylov
public import Maxrank444.Closure.C3LeadingSquare
public import Maxrank444.Closure.C3RankTwo

/-!
# From persistent auxiliary collision to the leading family

The substitution `u = x / s` ranges over every unit multiplier in the
quartic algebra, including when the modulus has repeated roots. The resulting
collision is expressed in the original companion coordinates, so that the
rank-three exclusion and the rank-two frame use the same canonical difference.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3LeadingBridge

open scoped BigOperators
open Step2Closure UpperBound.Step2Cyclic
open C3Persistence.CyclicAlgebra

variable (m : Polynomial ℂ) (hm : m.Monic) (hd : m.natDegree = 4)

/-- Multiplication in the quotient algebra is the sum of companion powers
with the given power-basis coefficients. -/
theorem matrix_multiplier (s : AssemblyVector) :
    matrix m hm hd (LinearMap.mul ℂ (D m) (encode m s)) =
      ∑ i : Fin 4, s i • companion m ^ i.val := by
  exact Matrix.ext_iff_mulVec.mpr (fun w ↦ encode_injective m hm hd
    ((encode_matrix m hm hd (LinearMap.mul ℂ (D m) (encode m s)) w).trans
      (C3LeadingSquare.encode_multiplier m hm hd s w).symm))

/-- The auxiliary unit `x / s` realizes exactly the desired leading
multiplier, with no division in the possibly nonreduced quotient algebra. -/
theorem unit_ratio (x s : (D m)ˣ) :
    x.val * (x * s⁻¹).inv = s.val := by
  exact congrArg Units.val (div_div_cancel x s)

/-- Persistence supplies exactly the collision hypothesis of the leading
square theorem for the canonical difference in companion coordinates. -/
theorem leading_collision (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ)
    (hpersist : PersistentCollision (companion m)
      (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
      (matrix m hm hd A) (coordinates m hm x.val))
    (s : AssemblyVector) (hs : IsUnit (encode m s)) :
    ¬ (((∑ i : Fin 4, s i • companion m ^ i.val) *
      cyclicDifference (companion m) (matrix m hm hd A)
        (coordinates m hm x.val)).charpoly.divX.Separable) := by
  simpa only [matrix_comp, unit_ratio, hs.unit_spec, matrix_multiplier,
    matrix_difference m hm hd A x (C3RescaledKrylov.companion_unit_cyclic m hm hd x)]
    using C3RescaledKrylov.auxiliary_leading_collision m hm hd A x
      (x * hs.unit⁻¹) hpersist

/-- The rank-three contradiction now requires only the adjugate factor,
its nonzero scalar, numerator squarefreeness, and original persistence. -/
theorem cyclic_leading_collision_exclusion (A : D m →ₗ[ℂ] D m)
    (x : (D m)ˣ) (c : ℂ) (hc : c ≠ 0)
    (hG : (cyclicDifference (companion m) (matrix m hm hd A)
      (coordinates m hm x.val)).adjugate =
      c • Matrix.vecMulVec (coordinates m hm x.val)
        (dualVec (fun i ↦ m.coeff i) (coordinates m hm x.val)))
    (hF : Squarefree (C3RankThree.cyclicNumerator m (coordinates m hm x.val)))
    (hpersist : PersistentCollision (companion m)
      (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
      (matrix m hm hd A) (coordinates m hm x.val)) : False := by
  exact C3LeadingSquare.cyclic_leading_collision_exclusion m hm hd
    (coordinates m hm x.val)
    (cyclicDifference (companion m) (matrix m hm hd A) (coordinates m hm x.val))
    c hc hG hF (leading_collision m hm hd A x hpersist)

/-- The same companion-power family, bundled as the linear parameter map
required by the rank-two frame theorem. -/
def companionMultiplier : AssemblyVector →ₗ[ℂ] AssemblyMatrix where
  toFun s := ∑ i : Fin 4, s i • companion m ^ i.val
  map_add' s t := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c s := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul, RingHom.id_apply]

/-- The unit parameter witnesses a regular member of the multiplier family. -/
theorem companionMultiplier_one :
    companionMultiplier m (![1, 0, 0, 0] : AssemblyVector) = 1 := by
  simp [companionMultiplier, Fin.sum_univ_succ]

/-- A rank-two factorization of the canonical difference inherits the
simultaneous leading frame from original persistence. Compression regularity
is the explicit algebraic input supplied by the rank-two pairing argument. -/
theorem leading_rank_two_frame (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ)
    (U : Matrix (Fin 4) (Fin 2) ℂ) (V : Matrix (Fin 2) (Fin 4) ℂ)
    (hG : cyclicDifference (companion m) (matrix m hm hd A)
      (coordinates m hm x.val) = U * V)
    (hregular : ∃ s : AssemblyVector, (V * companionMultiplier m s * U).det ≠ 0)
    (hpersist : PersistentCollision (companion m)
      (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
      (matrix m hm hd A) (coordinates m hm x.val)) :
    ∃ (P : C3RankTwo.TwoMatrixˣ) (ν : AssemblyVector →ₗ[ℂ] ℂ),
      (U * P.val) * (P.inv * V) = U * V ∧
      ∀ s, (P.inv * V) * companionMultiplier m s * (U * P.val) =
        ((V * companionMultiplier m s * U).trace / 2) • (1 : C3RankTwo.TwoMatrix) +
          ν s • !![0, 1; 0, 0] := by
  exact C3RankTwo.leading_rank_two_frame (companionMultiplier m) U V
    (fun s hs ↦ by
      change ¬ (((∑ i : Fin 4, s i • companion m ^ i.val) * U * V).charpoly.divX.Separable)
      simpa only [hG, ← Matrix.mul_assoc] using
        leading_collision m hm hd A x hpersist s
          (C3LeadingSquare.unit_of_multiplier_det_ne_zero m hm hd s hs))
    ⟨![1, 0, 0, 0], by simp only [companionMultiplier_one, Matrix.det_one, ne_eq,
      one_ne_zero, not_false_eq_true]⟩ hregular

end Maxrank444.C3LeadingBridge
