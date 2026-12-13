module

public import Maxrank444.Closure.C3SupportReduction

@[expose] public section

namespace Maxrank444.C3SupportRoot
open Polynomial UpperBound.Step2Cyclic Step2Closure
open C3Persistence.CyclicAlgebra C3ZeroProductPairings C3RestrictionFrame
open C3AffineRankOne C3DegreeOneAssembly

/-- Undo a scalar shift on the invariant hyperplane, not on the ambient space. -/
theorem unshift_root (v : AssemblyVector) (hv : v ≠ 0) (T B : AssemblyMatrix)
    (hT : Matrix.vecMul v T = 0) (hB : Matrix.vecMul v B = 0) (κ : ℂ)
    (hshift : ∀ y, v ⬝ᵥ y = 0 → B.mulVec y = T.mulVec y + κ • y)
    (hr : B.charpoly.divX.IsRoot κ) : T.charpoly.divX.IsRoot 0 := by
  rw [C3ShiftCollision.divX_charpoly_shift v hv T B hT hB κ hshift, IsRoot, eval_comp] at hr
  simpa only [IsRoot, eval_sub, eval_X, eval_C, sub_self] using hr

variable (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)

include hd in
theorem slope_nonzero (x : (D m)ˣ) (a d : D m) (had : a * d ≠ 0)
    (hz : Lz m (x.val * a * d) = 0) (u : (D m)ˣ) :
    frobeniusRow m hm d ⬝ᵥ coordinates m hm ((↑u⁻¹ : D m) * x.val * a) ≠ 0 := by
  have hg : x.val * a * d ≠ 0 := by
    rw [mul_assoc]
    intro h
    exact had (x.isUnit.mul_left_cancel (h.trans (mul_zero _).symm))
  rw [row_coordinates_pairing m hm hd]
  simpa only [pairing, mul_assoc, mul_comm, mul_left_comm] using
    support_unit_pairing_ne_zero m hm hd _ hg hz u⁻¹

private theorem pencil_one (u x : (D m)ˣ) (a d : D m) (β γ : ℂ) :
    pencil m hm u x a (frobeniusRow m hm d) β γ 1 =
      C3RigidityMoments.db (companion m) (coordinates m hm x.val)
        (frobeniusRow m hm u.val) β γ + Matrix.vecMulVec
          (offset m hm u x a + (1 : ℂ) • coordinates m hm ((↑u⁻¹ : D m) * x.val * a))
          (frobeniusRow m hm d) := by
  unfold pencil C3AffineRankOne.slope
  rw [mul_comm x.val u.inv, C2SpectralOpen.CyclicWitness.frobeniusMatrix_mulVec]
  rfl

private theorem identify_root {τ v t ρ κ : ℂ} (hne : τ ≠ 0)
    (hz : v = τ * 0) (he : v = τ * (t - 2 * ρ)) (ht : t = 2 * κ) : ρ = κ := by
  have h := mul_left_cancel₀ hne (hz.symm.trans he)
  rw [ht] at h
  linear_combination h / 2

/-- On zero support the linear moment is zero. The trace then determines
    the repeated eigenvalue, including at the original pencil parameter one. -/
theorem root_at_one (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ) (a d : D m)
    (hG : cyclicDifference (companion m) (matrix m hm hd A) (coordinates m hm x.val) =
      Matrix.vecMulVec (coordinates m hm a) (frobeniusRow m hm d))
    (had : a * d ≠ 0) (hxa : φ m hm (x.val * a) = 0) (hxd : φ m hm (x.val * d) = 0)
    (hp : PersistentCollision (companion m) (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
      (matrix m hm hd A) (coordinates m hm x.val))
    (h0 : m.eval 0 = 0) (hz : Lz m (x.val * a * d) = 0) (u : (D m)ˣ) (κ : ℂ) :
    let β := coefficients m hm hd A x.val 2
    let γ := coefficients m hm hd A x.val 3
    (C3RigidityMoments.db (companion m) (coordinates m hm x.val)
      (frobeniusRow m hm u.val) β γ).trace = 2 * κ →
    (pencil m hm u x a (frobeniusRow m hm d) β γ 1).charpoly.divX.IsRoot κ := by
  intro β γ ht
  obtain ⟨L, hL⟩ := C3LinearMoments.linear_moments m hm hd A x a d hG had hxa hxd hp
  obtain ⟨_, rfl, _⟩ := zero_support_constraints m hm hd A x a d hG had hxa hxd hp h0 hz L hL
  obtain ⟨ρ, hr, hμ⟩ := C3NonzeroProductMoments.explicit_pencil_constraints m hm hd A x a d hG hxa hxd hp u
  have hρκ := identify_root (slope_nonzero m hm hd x a d had hz u) (hL u) hμ ht
  rw [pencil_one, ← hρκ]
  exact dvd_iff_isRoot.mp ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans (hr 1))

end Maxrank444.C3SupportRoot
