module

public import Maxrank444.Closure.C3RestrictionFrame

/-!
# Scalar shifts of the covector-kernel cubic

In §7 of `docs/research/step2_c2c3_proof.md`, the scalar shift is made
on the three-dimensional covector kernel.  These lemmas transport a collision
through that shift, removing exactly one forced zero on the ambient space.
The row convention is bilinear, with no complex conjugation.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3ShiftCollision

open Polynomial

/-- Translation of the variable preserves separability in the forward direction. -/
theorem separable_translate {R : Type*} [CommRing R] {f : R[X]}
    (hf : f.Separable) (c : R) : (f.comp (X + C c)).Separable := by
  simpa [Polynomial.Separable, Polynomial.derivative_comp] using
    (show IsCoprime f f.derivative from hf).map (Polynomial.compRingHom (X + C c))

/-- Translation does not create or remove repeated roots. -/
theorem separable_translate_iff {R : Type*} [CommRing R] (f : R[X]) (c : R) :
    (f.comp (X + C c)).Separable ↔ f.Separable := by
  exact ⟨fun hf ↦ by simpa [Polynomial.comp_assoc] using separable_translate hf (-c),
    fun hf ↦ separable_translate hf c⟩

/-- The characteristic polynomial of a scalar shift is a translated polynomial. -/
theorem charpoly_add_scalar {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι K) (κ : K) :
    (D + κ • (1 : Matrix ι ι K)).charpoly = D.charpoly.comp (X - C κ) := by
  simpa [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
    neg_smul, C_neg, sub_eq_add_neg] using Matrix.charpoly_sub_scalar D (-κ)

open C3RestrictionFrame

variable {K : Type*} [Field K]

/-- Selecting a framed vector recovers its three coordinates. -/
theorem selector_frame_apply (v : Fin 4 → K) (p : Fin 4) (y : Fin 3 → K) :
    (selector p).mulVec ((frame v p).mulVec y) = y := by
  rw [Matrix.mulVec_mulVec, selector_frame, Matrix.one_mulVec]

/-- A scalar shift on the kernel is the same scalar shift in its frame. -/
theorem quotient_shift (v : Fin 4 → K) (p : Fin 4) (hp : v p ≠ 0)
    (A B : Matrix (Fin 4) (Fin 4) K) (κ : K)
    (hshift : ∀ y, v ⬝ᵥ y = 0 → B.mulVec y = A.mulVec y + κ • y) :
    quotient v p B = quotient v p A + κ • (1 : Matrix (Fin 3) (Fin 3) K) := by
  apply Matrix.mulVec_injective
  funext y
  simpa only [quotient, ← Matrix.mulVec_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
    selector_frame_apply] using
    congrArg (selector p |>.mulVec)
      (hshift ((frame v p).mulVec y) (by
        rw [Matrix.dotProduct_mulVec, frame_row v p hp, zero_dotProduct]))

/-- Removing the ambient forced zero gives precisely the restriction cubic. -/
theorem frame_divX (v : Fin 4 → K) (p : Fin 4) (hp : v p ≠ 0)
    (A : Matrix (Fin 4) (Fin 4) K) (hA : Matrix.vecMul v A = 0) :
    A.charpoly.divX = (quotient v p A).charpoly := by
  ext n
  rw [frame_charpoly v p hp A hA, coeff_divX, coeff_X_mul]

/-- The two ambient cubics differ only by translation of their variable. -/
theorem divX_charpoly_shift (v : Fin 4 → K) (hv : v ≠ 0)
    (A B : Matrix (Fin 4) (Fin 4) K)
    (hA : Matrix.vecMul v A = 0) (hB : Matrix.vecMul v B = 0) (κ : K)
    (hshift : ∀ y, v ⬝ᵥ y = 0 → B.mulVec y = A.mulVec y + κ • y) :
    B.charpoly.divX = A.charpoly.divX.comp (X - C κ) := by
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hv
  rw [frame_divX v p hp B hB, frame_divX v p hp A hA,
    quotient_shift v p hp A B κ hshift, charpoly_add_scalar]

/-- Simplicity of the cubic is invariant under a scalar shift on the kernel. -/
theorem separable_divX_iff (v : Fin 4 → K) (hv : v ≠ 0)
    (A B : Matrix (Fin 4) (Fin 4) K)
    (hA : Matrix.vecMul v A = 0) (hB : Matrix.vecMul v B = 0) (κ : K)
    (hshift : ∀ y, v ⬝ᵥ y = 0 → B.mulVec y = A.mulVec y + κ • y) :
    B.charpoly.divX.Separable ↔ A.charpoly.divX.Separable := by
  rw [divX_charpoly_shift v hv A B hA hB κ hshift]
  simpa only [C_neg, sub_eq_add_neg] using separable_translate_iff A.charpoly.divX (-κ)

/-- A collision persists when the operator is shifted on the common kernel.
In particular this applies to complex matrices, including collisions at zero. -/
theorem collision_of_shift (v : Fin 4 → K) (hv : v ≠ 0)
    (A B : Matrix (Fin 4) (Fin 4) K)
    (hA : Matrix.vecMul v A = 0) (hB : Matrix.vecMul v B = 0) (κ : K)
    (hshift : ∀ y, v ⬝ᵥ y = 0 → B.mulVec y = A.mulVec y + κ • y)
    (hcollision : ¬ A.charpoly.divX.Separable) : ¬ B.charpoly.divX.Separable := by
  exact fun hs ↦ hcollision ((separable_divX_iff v hv A B hA hB κ hshift).mp hs)

/-- An outer product with row `v` disappears on its kernel. -/
theorem shift_of_difference (v w : Fin 4 → K)
    (A B : Matrix (Fin 4) (Fin 4) K) (κ : K)
    (hdiff : B - A = κ • (1 : Matrix (Fin 4) (Fin 4) K) + Matrix.vecMulVec w v) :
    ∀ y, v ⬝ᵥ y = 0 → B.mulVec y = A.mulVec y + κ • y := by
  exact fun y hy ↦ sub_eq_iff_eq_add'.mp (by
    simpa only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, C3RigidityMoments.outer_apply, hy, zero_smul, add_zero] using
      congrArg (fun D : Matrix (Fin 4) (Fin 4) K ↦ D.mulVec y) hdiff)

/-- Convenience form for a full-space difference equal to a scalar plus `w v`. -/
theorem collision_of_difference (v w : Fin 4 → K) (hv : v ≠ 0)
    (A B : Matrix (Fin 4) (Fin 4) K)
    (hA : Matrix.vecMul v A = 0) (hB : Matrix.vecMul v B = 0) (κ : K)
    (hdiff : B - A = κ • (1 : Matrix (Fin 4) (Fin 4) K) + Matrix.vecMulVec w v)
    (hcollision : ¬ A.charpoly.divX.Separable) : ¬ B.charpoly.divX.Separable := by
  exact collision_of_shift v hv A B hA hB κ (shift_of_difference v w A B κ hdiff)
    hcollision

end Maxrank444.C3ShiftCollision
