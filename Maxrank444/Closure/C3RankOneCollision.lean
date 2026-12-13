module

public import Maxrank444.Closure.C3AffineRankOne
public import Maxrank444.Closure.C3ShiftCollision
public import Maxrank444.Closure.C3RescaledKrylov
public import Maxrank444.Closure.C3ZeroProductPairings

/-!
# Persistent collision for the explicit rank-one pencil

The auxiliary family of §7 is transferred to equation (11) on the actual
Frobenius covector kernel. All parameters, including zero, are retained.
The rank-one difference is supplied as a factored matrix; no case distinction
on the product of its two algebra factors is needed.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3RankOneCollision

open Step2Closure UpperBound.Step2Cyclic
open C3Persistence.CyclicAlgebra C3ZeroProductPairings

variable (m : Polynomial ℂ) (hm : m.Monic) (hd : m.natDegree = 4)

/-- The matrix factorization is the same rank-one map in the quartic algebra. -/
theorem difference_action (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ) (a d : D m)
    (hG : cyclicDifference (companion m) (matrix m hm hd A)
      (coordinates m hm x.val) =
        Matrix.vecMulVec (coordinates m hm a) (frobeniusRow m hm d)) (w : D m) :
    difference m A x w = pairing m hm d w • a := by
  simpa only [matrix_difference m hm hd A x
    (C3RescaledKrylov.companion_unit_cyclic m hm hd x), hG,
    Matrix.vecMulVec_mulVec, op_smul_eq_smul, row_coordinates_pairing m hm hd,
    encode_smul, encode_coordinates m hm hd] using
    (encode_matrix m hm hd (difference m A x) (coordinates m hm w)).symm

/-- Column orthogonality makes the canonical difference orthogonal to `x`. -/
theorem difference_left_pairing (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ) (a d : D m)
    (hG : cyclicDifference (companion m) (matrix m hm hd A)
      (coordinates m hm x.val) =
        Matrix.vecMulVec (coordinates m hm a) (frobeniusRow m hm d))
    (hxa : φ m hm (x.val * a) = 0) (w : D m) :
    pairing m hm x.val (difference m A x w) = 0 := by
  simpa [pairing, mul_smul_comm, hxa] using
    congrArg (pairing m hm x.val) (difference_action m hm hd A x a d hG w)

/-- The factored difference and column orthogonality supply the skew-kernel
pairing required by the auxiliary left-kernel theorem. -/
theorem fixed_pairing (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ) (a d : D m)
    (hG : cyclicDifference (companion m) (matrix m hm hd A)
      (coordinates m hm x.val) =
        Matrix.vecMulVec (coordinates m hm a) (frobeniusRow m hm d))
    (hxa : φ m hm (x.val * a) = 0) (w : D m) :
    pairing m hm x.val (A w) = pairing m hm (A x.val) w := by
  simpa only [pairing, difference, LinearMap.sub_apply, LinearMap.mul_apply',
    mul_sub, map_sub, show x.val * ((A x.val * x.inv) * w) = A x.val * w from
      (show x.val * ((A x.val * x.inv) * w) =
          (x.val * x.inv) * (A x.val * w) by ring).trans
        (by rw [x.val_inv, one_mul]), sub_eq_zero] using
    difference_left_pairing m hm hd A x a d hG hxa w

include hd in
/-- A unit gives a nonzero Frobenius covector, without any spectral condition. -/
theorem unit_row_ne_zero (u : (D m)ˣ) : frobeniusRow m hm u.val ≠ 0 := by
  exact fun h ↦ one_ne_zero (show (1 : ℂ) = 0 from calc
    1 = pairing m hm u.val (u.inv * encode m ![0, 0, 0, 1]) := by
      simp only [pairing, ← mul_assoc, u.val_inv, one_mul, φ_encode m hm hd]
      rfl
    _ = frobeniusRow m hm u.val ⬝ᵥ
        coordinates m hm (u.inv * encode m ![0, 0, 0, 1]) :=
      (row_coordinates_pairing m hm hd _ _).symm
    _ = 0 := by rw [h, zero_dotProduct])

/-- Companion persistence gives an actual collision of equation (11) for
every unit `u` and every parameter `c`. The units discharge every Krylov
denominator and quotient-chart obligation; the factored difference supplies
the left kernel. Neither a simple spectrum nor a nonzero `u*x` is assumed. -/
theorem pencil_collision (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ) (a d : D m)
    (hG : cyclicDifference (companion m) (matrix m hm hd A)
      (coordinates m hm x.val) =
        Matrix.vecMulVec (coordinates m hm a) (frobeniusRow m hm d))
    (hxa : φ m hm (x.val * a) = 0) (hxd : φ m hm (x.val * d) = 0)
    (hpersist : PersistentCollision (companion m)
      (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
      (matrix m hm hd A) (coordinates m hm x.val)) (u : (D m)ˣ) (c : ℂ) :
    ¬ (C3AffineRankOne.pencil m hm u x a (frobeniusRow m hm d)
      (C3AffineRankOne.coefficients m hm hd A x.val 2)
      (C3AffineRankOne.coefficients m hm hd A x.val 3) c).charpoly.divX.Separable := by
  exact C3ShiftCollision.collision_of_shift
    ((C2SpectralOpen.CyclicWitness.frobeniusMatrix m).mulVec (coordinates m hm u.val))
    (by simpa only [C2SpectralOpen.CyclicWitness.frobeniusMatrix_mulVec] using
      unit_row_ne_zero m hm hd u)
    (matrix m hm hd (T m hm hd u.val (auxiliaryF m hm u c) A x.val))
    (C3AffineRankOne.pencil m hm u x a (frobeniusRow m hm d)
      (C3AffineRankOne.coefficients m hm hd A x.val 2)
      (C3AffineRankOne.coefficients m hm hd A x.val 3) c)
    (C3AffineRankOne.auxiliary_left_row m hm hd u x A
      (fixed_pairing m hm hd A x a d hG hxa) c)
    (C3AffineRankOne.pencil_left_kernel m hm hd u x a (frobeniusRow m hm d)
      (by simpa only [one_smul] using
        C3RescaledKrylov.rescaled_krylov_det m hm hd u 1 one_ne_zero)
      hxa (C3AffineRankOne.coefficients m hm hd A x.val 2)
      (C3AffineRankOne.coefficients m hm hd A x.val 3) c)
    (C3AffineRankOne.scalarShift m hm hd u x A)
    (C3AffineRankOne.canonical_rank_one_on_kernel m hm hd u x A a
      (frobeniusRow m hm d) (C3RescaledKrylov.companion_unit_cyclic m hm hd x) hG
      (by simpa only [one_smul] using
        C3RescaledKrylov.rescaled_krylov_det m hm hd u 1 one_ne_zero)
      ((row_coordinates_pairing m hm hd d x.val).trans
        (by simpa only [pairing, mul_comm] using hxd)) c)
    (C3RescaledKrylov.auxiliary_collision m hm hd A x u hpersist c)

/-- Expanded-coordinate form of `pencil_collision`, with the row and scaled
column in the conventions of `C3ZeroProductPairings`. This is the full
ambient pencil with exactly one forced zero removed, even when its remaining
cubic also vanishes at zero. -/
theorem explicit_pencil_collision (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ) (a d : D m)
    (hG : cyclicDifference (companion m) (matrix m hm hd A)
      (coordinates m hm x.val) =
        Matrix.vecMulVec (coordinates m hm a) (frobeniusRow m hm d))
    (hxa : φ m hm (x.val * a) = 0) (hxd : φ m hm (x.val * d) = 0)
    (hpersist : PersistentCollision (companion m)
      (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
      (matrix m hm hd A) (coordinates m hm x.val)) (u : (D m)ˣ) :
    ∀ c : ℂ, ¬ (C3RigidityMoments.db (companion m) (coordinates m hm x.val)
      (frobeniusRow m hm u.val) (C3AffineRankOne.coefficients m hm hd A x.val 2)
      (C3AffineRankOne.coefficients m hm hd A x.val 3) +
        Matrix.vecMulVec (C3AffineRankOne.offset m hm u x a +
          c • coordinates m hm ((↑u⁻¹ : D m) * x.val * a))
          (frobeniusRow m hm d)).charpoly.divX.Separable := by
  simpa only [C3AffineRankOne.pencil, C3AffineRankOne.slope,
    C2SpectralOpen.CyclicWitness.frobeniusMatrix_mulVec, frobeniusRow,
    ← Units.inv_eq_val_inv, mul_comm x.val u.inv] using
    pencil_collision m hm hd A x a d hG hxa hxd hpersist u

end Maxrank444.C3RankOneCollision
