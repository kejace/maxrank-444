module

public import Maxrank444.Closure.C3RankOneCollision
public import Maxrank444.Closure.C3CommonSquare
public import Maxrank444.Closure.C3RestrictionFrame
public import Maxrank444.Closure.C3Equation14Reduction

/-!
# Characteristic and trace constraints for the nonzero-product pencil

The covector kernel is the actual three-space of equations (11)--(13) in
`docs/research/step2_c2c3_proof.md`, §7.2. The ambient forced zero is removed
exactly once. Pointwise repeated roots are distinguished from the linear
dependence on the algebra parameter needed in equation (14).
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3NonzeroProductMoments

open Polynomial Step2Closure UpperBound.Step2Cyclic
open C3Persistence.CyclicAlgebra C3ZeroProductPairings
open C3RestrictionFrame

/-- Restriction to a covector kernel preserves the full trace when the image
of the ambient matrix lies in that kernel. -/
theorem kernel_trace (v : Fin 4 → ℂ) (p : Fin 4) (hp : v p ≠ 0)
    (B : Matrix (Fin 4) (Fin 4) ℂ) (hB : Matrix.vecMul v B = 0) :
    (quotient v p B).trace = B.trace := by
  exact (Matrix.trace_mul_comm (selector p * B) (frame v p)).trans
    (congrArg Matrix.trace (frame_projection v p hp B hB))

/-- The trace equation without division by the leading pairing. This also
retains information on the locus where that pairing vanishes. -/
theorem moment_of_adjugate_square (Q : Matrix (Fin 3) (Fin 3) ℂ)
    (i d : Fin 3 → ℂ) (ρ : ℂ)
    (hs : C3RankOneRigidity.adjugatePolynomial Q i d =
      C (d ⬝ᵥ i) * (X - C ρ) ^ 2) :
    d ⬝ᵥ Q.mulVec i = (d ⬝ᵥ i) * (Q.trace - 2 * ρ) := by
  have hc := congrArg (fun f : ℂ[X] ↦ f.coeff 1) hs
  simp [C3RankOneRigidity.adjugatePolynomial_coeff_one,
    pow_two, sub_mul, mul_sub] at hc
  linear_combination hc

/-- Persistent collision on the actual covector kernel forces a fixed double
root and the denominator-free form of (13). No nonvanishing of `d i` is
needed, so the statement includes special units on its zero locus. -/
theorem kernel_pencil_constraints (v : Fin 4 → ℂ) (hv : v ≠ 0)
    (B : Matrix (Fin 4) (Fin 4) ℂ) (hB : Matrix.vecMul v B = 0)
    (i j d : Fin 4 → ℂ) (hi : v ⬝ᵥ i = 0) (hj : v ⬝ᵥ j = 0)
    (hcollision : ∀ c : ℂ,
      ¬ (B + Matrix.vecMulVec (j + c • i) d).charpoly.divX.Separable) :
    ∃ ρ : ℂ,
      (∀ c : ℂ, (X - C ρ) ^ 2 ∣
        (B + Matrix.vecMulVec (j + c • i) d).charpoly.divX) ∧
      d ⬝ᵥ B.mulVec i = (d ⬝ᵥ i) * (B.trace - 2 * ρ) := by
  obtain ⟨p, hp⟩ : ∃ p, v p ≠ 0 := Function.ne_iff.mp hv
  let Q := quotient v p B
  let iq := (selector p).mulVec i
  let jq := (selector p).mulVec j
  let dq := Matrix.vecMul d (frame v p)
  have hchar (c : ℂ) :
      (B + Matrix.vecMulVec (j + c • i) d).charpoly.divX =
        (Q + Matrix.vecMulVec (jq + c • iq) dq).charpoly :=
    frame_update_divX v p hp B hB i j d hi hj c
  have hcoll (c : ℂ) :
      ¬ (Q + Matrix.vecMulVec (jq + c • iq) dq).charpoly.Separable := by
    rw [← hchar c]
    exact hcollision c
  obtain ⟨ρ, hρ⟩ := C3CommonSquare.common_square Q iq jq dq hcoll
  have hs : C3RankOneRigidity.adjugatePolynomial Q iq dq =
      C (dq ⬝ᵥ iq) * (X - C ρ) ^ 2 :=
    C3RigidityCompression.adjugatePolynomial_square Q iq dq ρ
      (C3RankOneRigidity.common_factor_dvd_adjugatePolynomial Q iq jq dq _
        (by simpa only [zero_smul, add_zero] using hρ 0) (hρ 1))
  have hτ : dq ⬝ᵥ iq = d ⬝ᵥ i := by
    change Matrix.vecMul d (frame v p) ⬝ᵥ iq = d ⬝ᵥ i
    rw [← Matrix.dotProduct_mulVec, frame_reconstruct v p hp i hi]
  have hmoment : dq ⬝ᵥ Q.mulVec iq = d ⬝ᵥ B.mulVec i :=
    (C3RigidityMoments.restriction_first_moment B Q (frame v p)
      (frame_intertwines v p hp B hB) iq d).symm.trans
      (congrArg (fun y ↦ d ⬝ᵥ B.mulVec y) (frame_reconstruct v p hp i hi))
  refine ⟨ρ, ?_, hmoment.symm.trans ((moment_of_adjugate_square Q iq dq ρ hs).trans
    (congrArg₂ (fun a b : ℂ ↦ a * (b - 2 * ρ)) hτ
      (show Q.trace = B.trace from kernel_trace v p hp B hB)))⟩
  intro c
  rw [hchar c]
  exact hρ c

variable (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)

/-- Equations (12)--(13) for the explicit pencil, obtained from persistence
itself. The moment equation is valid for every unit, including `τ = 0`.
In particular it applies when `a*d` is nonzero. -/
theorem explicit_pencil_constraints (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ) (a d : D m)
    (hG : cyclicDifference (companion m) (matrix m hm hd A)
      (coordinates m hm x.val) =
        Matrix.vecMulVec (coordinates m hm a) (frobeniusRow m hm d))
    (hxa : φ m hm (x.val * a) = 0) (hxd : φ m hm (x.val * d) = 0)
    (hpersist : PersistentCollision (companion m)
      (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
      (matrix m hm hd A) (coordinates m hm x.val)) (u : (D m)ˣ) :
    let B := C3RigidityMoments.db (companion m) (coordinates m hm x.val)
      (frobeniusRow m hm u.val) (C3AffineRankOne.coefficients m hm hd A x.val 2)
      (C3AffineRankOne.coefficients m hm hd A x.val 3)
    let i := coordinates m hm ((↑u⁻¹ : D m) * x.val * a)
    ∃ ρ : ℂ,
      (∀ c : ℂ, (X - C ρ) ^ 2 ∣
        (B + Matrix.vecMulVec (C3AffineRankOne.offset m hm u x a + c • i)
          (frobeniusRow m hm d)).charpoly.divX) ∧
      frobeniusRow m hm d ⬝ᵥ B.mulVec i =
        (frobeniusRow m hm d ⬝ᵥ i) * (B.trace - 2 * ρ) := by
  apply kernel_pencil_constraints (frobeniusRow m hm u.val)
    (C3RankOneCollision.unit_row_ne_zero m hm hd u) _
    (C3MultiplierContribution.db_left_kernel _ _ _ _ _)
  · simpa only [pow_zero, one_mul, Matrix.one_mulVec, hxa] using
      scaled_power_pairing m hm hd x.val a u 0
  · simpa only [C2SpectralOpen.CyclicWitness.frobeniusMatrix_mulVec, frobeniusRow] using
      C3AffineRankOne.offset_kernel m hm hd u x a
        (by simpa only [one_smul] using
          C3RescaledKrylov.rescaled_krylov_det m hm hd u 1 one_ne_zero)
  · exact C3RankOneCollision.explicit_pencil_collision m hm hd A x a d hG hxa hxd
      hpersist u

include hd in
/-- Every companion power pairing in the nonzero-product case is a moment
of `g/u`, where `g = x*a*d`. No assumption on the ideal generated by `g`
is used in this evaluation. -/
theorem product_power_pairing (x a d : D m) (u : (D m)ˣ) (k : ℕ) :
    frobeniusRow m hm d ⬝ᵥ (companion m ^ k).mulVec
      (coordinates m hm ((↑u⁻¹ : D m) * x * a)) =
        pairing m hm ((x * a * d) * u.inv) (AdjoinRoot.root m ^ k) := by
  rw [coordinates_power_pairing m hm hd]
  change φ m hm _ = φ m hm _
  congr 1
  simp only [← Units.inv_eq_val_inv]
  ring

open C3RigidityBalance C3RigidityAnnihilator

include hd in
/-- A scalar first-moment identity gives the pointwise evaluation in (14).
Linearity of its scalar value is not needed for this calculation. -/
theorem equation14_of_moment_value (x : (D m)ˣ) (a d : D m) (u : (D m)ˣ)
    (t β γ : ℂ) (hxd : φ m hm (x.val * d) = 0)
    (hmu : frobeniusRow m hm d ⬝ᵥ
      (C3RigidityMoments.db (companion m) (coordinates m hm x.val)
        (frobeniusRow m hm u.val) β γ).mulVec
        (coordinates m hm ((↑u⁻¹ : D m) * x.val * a)) =
      (frobeniusRow m hm d ⬝ᵥ
        coordinates m hm ((↑u⁻¹ : D m) * x.val * a)) * t) :
    pairing m hm ((x.val * a * d) * u.inv)
      (t • (1 : D m) +
        (β * pairing m hm u.val x.val + γ * pairing m hm u.val (Lz m x.val)) •
          AdjoinRoot.root m +
        (γ * pairing m hm u.val x.val) • AdjoinRoot.root m ^ 2) =
        γ * φ m hm (AdjoinRoot.root m * x.val * a) *
          φ m hm (AdjoinRoot.root m * x.val * d) := by
  have hdx : frobeniusRow m hm d ⬝ᵥ coordinates m hm x.val = 0 :=
    (row_coordinates_pairing m hm hd d x.val).trans
      (by simpa only [pairing, mul_comm] using hxd)
  have hpair := C3RigidityMoments.db_pair (companion m) (coordinates m hm x.val)
    (frobeniusRow m hm u.val) (coordinates m hm ((↑u⁻¹ : D m) * x.val * a))
    (frobeniusRow m hm d) β γ hdx
  have hpow (k : ℕ) := product_power_pairing m hm hd x.val a d u k
  have hfirst : frobeniusRow m hm d ⬝ᵥ (companion m).mulVec
      (coordinates m hm ((↑u⁻¹ : D m) * x.val * a)) =
      pairing m hm ((x.val * a * d) * u.inv) (AdjoinRoot.root m) := by
    simpa only [pow_one] using hpow 1
  have hα : frobeniusRow m hm u.val ⬝ᵥ (companion m).mulVec
      (coordinates m hm ((↑u⁻¹ : D m) * x.val * a)) =
      φ m hm (AdjoinRoot.root m * x.val * a) := by
    simpa only [pow_one] using scaled_power_pairing m hm hd x.val a u 1
  have hδ : frobeniusRow m hm d ⬝ᵥ (companion m).mulVec
      (coordinates m hm x.val) = φ m hm (AdjoinRoot.root m * x.val * d) := by
    simpa only [pow_one, mul_comm, mul_left_comm, mul_assoc] using
      coordinates_power_pairing m hm hd d x.val 1
  have hσ₁ : frobeniusRow m hm u.val ⬝ᵥ (companion m).mulVec
      (coordinates m hm x.val) = pairing m hm u.val (Lz m x.val) := by
    simpa only [pow_one, Lz, pairing, mul_assoc] using
      coordinates_power_pairing m hm hd u.val x.val 1
  rw [hfirst, hpow 2, hα, hδ, hmu] at hpair
  have hzero := hpow 0
  simp only [pow_zero, Matrix.one_mulVec] at hzero
  rw [hzero, row_coordinates_pairing m hm hd, hσ₁] at hpair
  simp only [pairing_add_right, pairing_smul_right]
  linear_combination hpair

include hd in
/-- The linear-map form has exactly the two moments required by
`equation14_reduction_of_moments`. -/
theorem equation14_of_moment (x : (D m)ˣ) (a d : D m) (u : (D m)ˣ)
    (l : D m →ₗ[ℂ] ℂ) (β γ : ℂ) (hxd : φ m hm (x.val * d) = 0)
    (hmu : frobeniusRow m hm d ⬝ᵥ
      (C3RigidityMoments.db (companion m) (coordinates m hm x.val)
        (frobeniusRow m hm u.val) β γ).mulVec
        (coordinates m hm ((↑u⁻¹ : D m) * x.val * a)) =
      (frobeniusRow m hm d ⬝ᵥ
        coordinates m hm ((↑u⁻¹ : D m) * x.val * a)) * l u.val) :
    pairing m hm ((x.val * a * d) * u.inv)
      (rigidityRow m l (moment m hm x.val) (moment m hm (Lz m x.val)) β γ u.val) =
        γ * φ m hm (AdjoinRoot.root m * x.val * a) *
          φ m hm (AdjoinRoot.root m * x.val * d) :=
  equation14_of_moment_value m hm hd x a d u (l u.val) β γ hxd hmu

/-- The actual pencil gives the evaluated equation (14) on every unit, with
the scalar value `tr D_b - 2ρ`. This does not assert that those values come
from one linear form as the unit varies. -/
theorem explicit_equation14_constraints (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ) (a d : D m)
    (hG : cyclicDifference (companion m) (matrix m hm hd A)
      (coordinates m hm x.val) =
        Matrix.vecMulVec (coordinates m hm a) (frobeniusRow m hm d))
    (hxa : φ m hm (x.val * a) = 0) (hxd : φ m hm (x.val * d) = 0)
    (hpersist : PersistentCollision (companion m)
      (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
      (matrix m hm hd A) (coordinates m hm x.val)) (u : (D m)ˣ) :
    let β := C3AffineRankOne.coefficients m hm hd A x.val 2
    let γ := C3AffineRankOne.coefficients m hm hd A x.val 3
    let B := C3RigidityMoments.db (companion m) (coordinates m hm x.val)
      (frobeniusRow m hm u.val) β γ
    let i := coordinates m hm ((↑u⁻¹ : D m) * x.val * a)
    ∃ ρ : ℂ,
      (∀ c : ℂ, (X - C ρ) ^ 2 ∣
        (B + Matrix.vecMulVec (C3AffineRankOne.offset m hm u x a + c • i)
          (frobeniusRow m hm d)).charpoly.divX) ∧
      pairing m hm ((x.val * a * d) * u.inv)
        ((B.trace - 2 * ρ) • (1 : D m) +
          (β * pairing m hm u.val x.val + γ * pairing m hm u.val (Lz m x.val)) •
            AdjoinRoot.root m +
          (γ * pairing m hm u.val x.val) • AdjoinRoot.root m ^ 2) =
        γ * φ m hm (AdjoinRoot.root m * x.val * a) *
          φ m hm (AdjoinRoot.root m * x.val * d) := by
  obtain ⟨ρ, hsquare, hmu⟩ := explicit_pencil_constraints m hm hd A x a d
    hG hxa hxd hpersist u
  exact ⟨ρ, hsquare, equation14_of_moment_value m hm hd x a d u _ _ _ hxd hmu⟩

include hd in
/-- The precise remaining upstream interface: one linear form factoring the
first moment on all units suffices to eliminate both higher coefficients.
The degree bound selects cases `n = 2,3,4` of §7.2. -/
theorem coefficients_zero_of_linear_moments (x : (D m)ˣ) (a d : D m)
    (l : D m →ₗ[ℂ] ℂ) (β γ : ℂ) (hxd : φ m hm (x.val * d) = 0)
    (hn : 2 ≤ (annihilatorModulus m hm (x.val * a * d)).natDegree)
    (hmu : ∀ u : (D m)ˣ, frobeniusRow m hm d ⬝ᵥ
      (C3RigidityMoments.db (companion m) (coordinates m hm x.val)
        (frobeniusRow m hm u.val) β γ).mulVec
        (coordinates m hm ((↑u⁻¹ : D m) * x.val * a)) =
      (frobeniusRow m hm d ⬝ᵥ
        coordinates m hm ((↑u⁻¹ : D m) * x.val * a)) * l u.val) :
    β = 0 ∧ γ = 0 :=
  C3Equation14Reduction.equation14_reduction_of_moments m hm hd (x.val * a * d) x l
    (moment m hm x.val) (moment m hm (Lz m x.val)) β γ
    (γ * φ m hm (AdjoinRoot.root m * x.val * a) *
      φ m hm (AdjoinRoot.root m * x.val * d)) rfl rfl hn
    (fun u ↦ equation14_of_moment m hm hd x a d u l β γ hxd (hmu u))

end Maxrank444.C3NonzeroProductMoments
