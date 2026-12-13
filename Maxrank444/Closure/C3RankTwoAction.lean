module

public import Maxrank444.Closure.C3RankTwoPairing
public import Maxrank444.Closure.C3MultiplierContribution
public import Maxrank444.Closure.C3RescaledKrylov

/-!
# The actual constant-fiber action in the rank-two calculation

The multiplier contribution in equation (9) is independent of the auxiliary
parameter: its difference operator is zero. We compute it on the normalized
fiber and transfer it to the fiber `c = 0` of `C3Persistence`. The remaining
term is the actual auxiliary interpolator applied to the canonical difference.
This supplies the action hypothesis of `C3RankTwoPairing`; the first-order
zero pairing in §6 is a separate input.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3RankTwoAction

open scoped BigOperators
open Polynomial Step2Closure UpperBound.Step2Cyclic
open C3Persistence.CyclicAlgebra C3ZeroProductPairings

variable (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)

/-- The four coefficients of the canonical polynomial multiplier. -/
def multiplierCoefficients (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ) : AssemblyVector :=
  (krylov (companion m) (coordinates m hm x.val))⁻¹.mulVec
    ((matrix m hm hd A).mulVec (coordinates m hm x.val))

/-- The canonical algebra multiplier has exactly the Krylov coefficients. -/
theorem canonical_multiplier_matrix (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ) :
    matrix m hm hd (LinearMap.mul ℂ (D m) (A x.val * x.inv)) =
      C3MultiplierContribution.cubicMultiplier (companion m)
        (multiplierCoefficients m hm hd A x 0) (multiplierCoefficients m hm hd A x 1)
        (multiplierCoefficients m hm hd A x 2) (multiplierCoefficients m hm hd A x 3) := by
  have he := matrix_difference m hm hd A x
    (C3RescaledKrylov.companion_unit_cyclic m hm hd x)
  rw [difference, map_sub, cyclicDifference,
    C3MultiplierContribution.canonical_multiplier _ _ _
      (C3RescaledKrylov.companion_unit_cyclic m hm hd x)] at he
  change matrix m hm hd A - _ = matrix m hm hd A -
    C3MultiplierContribution.cubicMultiplier (companion m)
      (multiplierCoefficients m hm hd A x 0) (multiplierCoefficients m hm hd A x 1)
      (multiplierCoefficients m hm hd A x 2) (multiplierCoefficients m hm hd A x 3) at he
  exact sub_right_inj.mp he

/-- A pure multiplier has zero canonical difference. -/
theorem multiplier_difference (b : D m) (x : (D m)ˣ) :
    difference m (LinearMap.mul ℂ (D m) b) x = 0 := by
  ext w
  change b * w - (b * x.val * x.inv) * w = 0
  simp only [mul_assoc, x.val_inv, mul_one, sub_self]

/-- The multiplier contribution has the same value on every auxiliary fiber. -/
theorem multiplier_constant (u x : (D m)ˣ) (b : D m) (c : ℂ) :
    matrix m hm hd (T m hm hd u.val (auxiliaryF m hm u c)
      (LinearMap.mul ℂ (D m) b) x.val) =
    matrix m hm hd (T m hm hd u.val (auxiliaryF m hm u 0)
      (LinearMap.mul ℂ (D m) b) x.val) := by
  simpa only [multiplier_difference, LinearMap.comp_zero, map_zero, smul_zero,
    zero_add] using auxiliary_matrix_affine m hm hd u c (LinearMap.mul ℂ (D m) b) x

/-- Split off the canonical multiplier on any auxiliary fiber, including zero. -/
theorem auxiliary_split (u f : D m) (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ) :
    matrix m hm hd (T m hm hd u f A x.val) =
      matrix m hm hd (T m hm hd u f
        (LinearMap.mul ℂ (D m) (A x.val * x.inv)) x.val) +
      C3RankTwoPairing.interpolationMatrix m hm hd u f x.val *
        matrix m hm hd (difference m A x) := by
  have hbx : (LinearMap.mul ℂ (D m) (A x.val * x.inv)) x.val = A x.val := by
    change (A x.val * x.inv) * x.val = A x.val
    rw [mul_assoc, x.inv_val, mul_one]
  rw [T, T, hbx, map_sub, map_sub, matrix_comp, matrix_comp, difference, map_sub,
    Matrix.mul_sub]
  change _ = _ + (matrix m hm hd (Jmap m hm hd u f x.val) * matrix m hm hd A -
    matrix m hm hd (Jmap m hm hd u f x.val) *
      matrix m hm hd (LinearMap.mul ℂ (D m) (A x.val * x.inv)))
  abel

/-- The shift in (9), with the canonical polynomial coefficients. -/
def canonicalKappa (A : D m →ₗ[ℂ] D m) (x u : (D m)ˣ) : ℂ :=
  C3MultiplierContribution.kappa (companion m) (coordinates m hm x.val)
    (frobeniusRow m hm u.val) (multiplierCoefficients m hm hd A x 1)
    (multiplierCoefficients m hm hd A x 2) (multiplierCoefficients m hm hd A x 3)

/-- Equation (9) on the actual zero fiber, with no Krylov-chart hypothesis.
The unit `u` supplies the chart at the normalized fiber. -/
theorem multiplier_zero_action (u x : (D m)ˣ) (A : D m →ₗ[ℂ] D m)
    (w : D m) (hw : φ m hm (u.val * w) = 0) :
    (matrix m hm hd (T m hm hd u.val (auxiliaryF m hm u 0)
      (LinearMap.mul ℂ (D m) (A x.val * x.inv)) x.val)).mulVec
        (coordinates m hm w) =
      (C3RigidityMoments.db (companion m) (coordinates m hm x.val)
        (frobeniusRow m hm u.val) (multiplierCoefficients m hm hd A x 2)
        (multiplierCoefficients m hm hd A x 3)).mulVec (coordinates m hm w) -
      canonicalKappa m hm hd A x u • coordinates m hm w := by
  have hu : (krylov (matrixF m hm u.val) (coordinates m hm u.val)).det ≠ 0 := by
    simpa only [one_smul] using
      C3RescaledKrylov.rescaled_krylov_det m hm hd u 1 one_ne_zero
  have hu' : (krylov
      (secularMatrix (companion m) (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
        (coordinates m hm u.val)) (coordinates m hm u.val)).det ≠ 0 := by
    rw [C2SpectralOpen.CyclicWitness.secularMatrix_companion m hm hd]
    exact hu
  have hw' : ((C2SpectralOpen.CyclicWitness.frobeniusMatrix m).mulVec
      (coordinates m hm u.val)) ⬝ᵥ coordinates m hm w = 0 := by
    rw [C2SpectralOpen.CyclicWitness.frobeniusMatrix_mulVec,
      row_coordinates_pairing m hm hd]
    exact hw
  rw [← multiplier_constant m hm hd u x (A x.val * x.inv) 1,
    Tmatrix_quotientOperator m hm hd u.val (auxiliaryF m hm u 1)
      (LinearMap.mul ℂ (D m) (A x.val * x.inv)) x.val
      (by simpa only [one_smul] using auxiliary_normalization m hm u 1) hu,
    canonical_multiplier_matrix m hm hd A x]
  simpa only [C2SpectralOpen.CyclicWitness.frobeniusMatrix_mulVec, canonicalKappa] using
    C3MultiplierContribution.equation_nine (companion m)
      (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
      (coordinates m hm u.val) (coordinates m hm x.val) (coordinates m hm w)
      (multiplierCoefficients m hm hd A x 0) (multiplierCoefficients m hm hd A x 1)
      (multiplierCoefficients m hm hd A x 2) (multiplierCoefficients m hm hd A x 3) hu' hw'

/-- The full constant-fiber action on `uᗮ`, before choosing the rank-two vector. -/
theorem auxiliary_action (u x : (D m)ˣ) (A : D m →ₗ[ℂ] D m)
    (w : D m) (hw : φ m hm (u.val * w) = 0) :
    (matrix m hm hd (T m hm hd u.val (auxiliaryF m hm u 0) A x.val)).mulVec
        (coordinates m hm w) =
      (C3RigidityMoments.db (companion m) (coordinates m hm x.val)
        (frobeniusRow m hm u.val) (multiplierCoefficients m hm hd A x 2)
        (multiplierCoefficients m hm hd A x 3)).mulVec (coordinates m hm w) -
      canonicalKappa m hm hd A x u • coordinates m hm w +
      (C3RankTwoPairing.interpolationMatrix m hm hd u.val (auxiliaryF m hm u 0)
        x.val).mulVec ((matrix m hm hd (difference m A x)).mulVec
          (coordinates m hm w)) := by
  rw [auxiliary_split, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
    multiplier_zero_action m hm hd u x A w hw]

/-- Exactly the `hT₀` action of `C3RankTwoPairing.certified_equation_in_s`.
Both `T₀` and `G` are the actual constant fiber and canonical difference. -/
theorem action_in_s (A : D m →ₗ[ℂ] D m) (x s : (D m)ˣ) (a : D m)
    (hxa : φ m hm (x.val * a) = 0) :
    (matrix m hm hd (T m hm hd (x * s⁻¹).val
      (auxiliaryF m hm (x * s⁻¹) 0) A x.val)).mulVec (coordinates m hm (s.val * a)) =
      (C3RigidityMoments.db (companion m) (coordinates m hm x.val)
        (frobeniusRow m hm (x * s⁻¹).val) (multiplierCoefficients m hm hd A x 2)
        (multiplierCoefficients m hm hd A x 3)).mulVec (coordinates m hm (s.val * a)) -
      canonicalKappa m hm hd A x (x * s⁻¹) • coordinates m hm (s.val * a) +
      (C3RankTwoPairing.interpolationMatrix m hm hd (x * s⁻¹).val
        (auxiliaryF m hm (x * s⁻¹) 0) x.val).mulVec
          ((cyclicDifference (companion m) (matrix m hm hd A)
            (coordinates m hm x.val)).mulVec (coordinates m hm (s.val * a))) := by
  have hw : φ m hm ((x * s⁻¹).val * (s.val * a)) = 0 := by
    simpa [mul_assoc] using hxa
  simpa only [matrix_difference m hm hd A x
    (C3RescaledKrylov.companion_unit_cyclic m hm hd x)] using
    auxiliary_action m hm hd (x * s⁻¹) x A (s.val * a) hw

/-- Equation (10) gives `Gi = τa` for the same canonical difference. -/
theorem difference_scaled_action (A : D m →ₗ[ℂ] D m) (x s : (D m)ˣ)
    (a h b d g : D m)
    (hG : cyclicDifference (companion m) (matrix m hm hd A) (coordinates m hm x.val) =
      Matrix.vecMulVec (coordinates m hm a) (frobeniusRow m hm b) +
        Matrix.vecMulVec (coordinates m hm h) (frobeniusRow m hm d))
    (had : a * d = 0) (hab : a * b = g) :
    (cyclicDifference (companion m) (matrix m hm hd A)
      (coordinates m hm x.val)).mulVec (coordinates m hm (s.val * a)) =
        φ m hm (s.val * g) • coordinates m hm a :=
  C3RankTwoPairing.factor_action m hm hd a h b d s.val g _ hG had hab

/-- The certified §6 equation for the genuine auxiliary operator.
The only remaining operator input is the first-order zero pairing, proved
separately from persistence. In particular no action identity is assumed. -/
theorem certified_equation_in_s (A : D m →ₗ[ℂ] D m) (x s : (D m)ˣ)
    (a h b d g : D m)
    (hG : cyclicDifference (companion m) (matrix m hm hd A) (coordinates m hm x.val) =
      Matrix.vecMulVec (coordinates m hm a) (frobeniusRow m hm b) +
        Matrix.vecMulVec (coordinates m hm h) (frobeniusRow m hm d))
    (ha : a ≠ 0) (hd₀ : d ≠ 0) (had : a * d = 0) (hab : a * b = g)
    (hxa : φ m hm (x.val * a) = 0) (hxd : φ m hm (x.val * d) = 0)
    (hzero : frobeniusRow m hm d ⬝ᵥ
      (matrix m hm hd (T m hm hd (x * s⁻¹).val
        (auxiliaryF m hm (x * s⁻¹) 0) A x.val)).mulVec (coordinates m hm (s.val * a)) = 0) :
    ∃ k : ℂ, k ≠ 0 ∧
      representative m hm (x.val * a) * representative m hm (x.val * d) = m * C k ∧
      multiplierCoefficients m hm hd A x 3 * φ m hm (AdjoinRoot.root m * x.val * a) *
          φ m hm (AdjoinRoot.root m * x.val * d) +
        k * φ m hm (s.val * g) * φ m hm s.inv = 0 := by
  exact C3RankTwoPairing.certified_equation_in_s m hm hd x s a h b d g
    (auxiliaryF m hm (x * s⁻¹) 0) (multiplierCoefficients m hm hd A x 2)
    (multiplierCoefficients m hm hd A x 3) (canonicalKappa m hm hd A x (x * s⁻¹))
    (cyclicDifference (companion m) (matrix m hm hd A) (coordinates m hm x.val))
    (matrix m hm hd (T m hm hd (x * s⁻¹).val (auxiliaryF m hm (x * s⁻¹) 0) A x.val))
    hG ha hd₀ had hab hxa hxd (action_in_s m hm hd A x s a hxa) hzero

end Maxrank444.C3RankTwoAction
