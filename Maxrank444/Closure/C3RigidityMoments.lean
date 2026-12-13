module

public import Maxrank444.Closure.C3RankOneRigidity

/-!
# The zero-ideal moments in the rank-one rigidity calculation

This file evaluates the operator `D_b` of equation (9) in
`docs/research/step2_c2c3_proof.md`, §7.1 (see also audit P5).
Rows below represent bilinear covectors, with no complex conjugation.
The moment evaluations are independent of the choice of quotient coordinates.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3RigidityMoments

open scoped BigOperators

section MatrixMoments

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- Equation (9), with `v = u*`, `σ = v x`, and `σ₁ = v Mx`.
The row `v M` is written as `Matrix.vecMul v M`. -/
def db (M : Matrix ι ι K) (x v : ι → K) (β γ : K) : Matrix ι ι K :=
  -(v ⬝ᵥ x) • (β • M + γ • M ^ 2) - (γ * (v ⬝ᵥ M.mulVec x)) • M +
    Matrix.vecMulVec x v * (β • M + γ • M ^ 2) +
    γ • Matrix.vecMulVec (M.mulVec x) (Matrix.vecMul v M)

omit [DecidableEq ι] in
/-- An outer product acts by evaluation of its row. -/
theorem outer_apply (x v y : ι → K) :
    (Matrix.vecMulVec x v).mulVec y = (v ⬝ᵥ y) • x := by
  simpa only [op_smul_eq_smul] using Matrix.vecMulVec_mulVec x v y

/-- The action of (9), before any orthogonality or zero-product reductions. -/
theorem db_apply (M : Matrix ι ι K) (x v y : ι → K) (β γ : K) :
    (db M x v β γ).mulVec y =
      -(v ⬝ᵥ x) • (β • M.mulVec y + γ • (M ^ 2).mulVec y) -
        (γ * (v ⬝ᵥ M.mulVec x)) • M.mulVec y +
        (β * (v ⬝ᵥ M.mulVec y) + γ * (v ⬝ᵥ (M ^ 2).mulVec y)) • x +
        γ • ((v ⬝ᵥ M.mulVec y) • M.mulVec x) := by
  simp only [db, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, outer_apply, dotProduct_add, dotProduct_smul,
    smul_eq_mul, ← Matrix.dotProduct_mulVec]

/-- Pairing (9) with a covector annihilating `x` removes its third term. -/
theorem db_pair (M : Matrix ι ι K) (x v y d : ι → K) (β γ : K)
    (hdx : d ⬝ᵥ x = 0) :
    d ⬝ᵥ (db M x v β γ).mulVec y =
      -(v ⬝ᵥ x) * (β * (d ⬝ᵥ M.mulVec y) + γ * (d ⬝ᵥ (M ^ 2).mulVec y)) -
        γ * (v ⬝ᵥ M.mulVec x) * (d ⬝ᵥ M.mulVec y) +
        γ * (v ⬝ᵥ M.mulVec y) * (d ⬝ᵥ M.mulVec x) := by
  simp only [db_apply, dotProduct_add, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, hdx, mul_zero, add_zero, mul_assoc]

/-- The first moment in §7.1 is `γ α δ`. In the zero-ideal case the
two power pairings vanish because `ad = 0`. -/
theorem first_moment (M : Matrix ι ι K) (x v i d : ι → K) (β γ : K)
    (hdx : d ⬝ᵥ x = 0) (h₁ : d ⬝ᵥ M.mulVec i = 0)
    (h₂ : d ⬝ᵥ (M ^ 2).mulVec i = 0) :
    d ⬝ᵥ (db M x v β γ).mulVec i =
      γ * (v ⬝ᵥ M.mulVec i) * (d ⬝ᵥ M.mulVec x) := by
  simpa only [h₁, h₂, mul_zero, add_zero, sub_self, zero_add] using
    db_pair M x v i d β γ hdx

/-- The mixed moment needed when squaring (9) after setting `γ = 0`. -/
theorem mixed_moment_zero_gamma (M : Matrix ι ι K) (x v i d : ι → K) (β : K)
    (h₂ : d ⬝ᵥ (M ^ 2).mulVec i = 0) :
    d ⬝ᵥ M.mulVec ((db M x v β 0).mulVec i) =
      β * (v ⬝ᵥ M.mulVec i) * (d ⬝ᵥ M.mulVec x) := by
  simp [db_apply, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul,
    dotProduct_add, dotProduct_smul, Matrix.mulVec_mulVec,
    ← pow_two, h₂, mul_assoc]

/-- With `γ = 0`, the second moment in §7.1 is `-β² σ α δ`. -/
theorem second_moment_zero_gamma (M : Matrix ι ι K) (x v i d : ι → K) (β : K)
    (hdx : d ⬝ᵥ x = 0) (h₂ : d ⬝ᵥ (M ^ 2).mulVec i = 0) :
    d ⬝ᵥ ((db M x v β 0) ^ 2).mulVec i =
      -β ^ 2 * (v ⬝ᵥ x) * (v ⬝ᵥ M.mulVec i) * (d ⬝ᵥ M.mulVec x) := by
  simpa only [zero_mul, mul_zero, add_zero, sub_zero,
    mixed_moment_zero_gamma M x v i d β h₂, pow_two, ← Matrix.mulVec_mulVec,
    neg_mul, mul_neg, mul_assoc, mul_comm, mul_left_comm] using
    db_pair M x v ((db M x v β 0).mulVec i) d β 0 hdx

/-- The two evaluated zero moments eliminate both higher coefficients.
The nonzero `σ` is the admissible pairing, and `αδ = k ≠ 0` in §7.1. -/
theorem coefficients_zero_of_evaluations (β γ σ α δ : K)
    (hσ : σ ≠ 0) (hαδ : α * δ ≠ 0)
    (hfirst : γ * α * δ = 0) (hsecond : -β ^ 2 * σ * α * δ = 0) :
    γ = 0 ∧ β = 0 := by
  simpa [mul_eq_zero, (mul_ne_zero_iff.mp hαδ).1,
    (mul_ne_zero_iff.mp hαδ).2, hσ] using And.intro hfirst hsecond

/-- The first zero moment alone eliminates the cubic coefficient. -/
theorem gamma_zero_of_first_moment (M : Matrix ι ι K) (x v i d : ι → K) (β γ : K)
    (hdx : d ⬝ᵥ x = 0) (h₁ : d ⬝ᵥ M.mulVec i = 0)
    (h₂ : d ⬝ᵥ (M ^ 2).mulVec i = 0)
    (hαδ : (v ⬝ᵥ M.mulVec i) * (d ⬝ᵥ M.mulVec x) ≠ 0)
    (hmoment : d ⬝ᵥ (db M x v β γ).mulVec i = 0) : γ = 0 := by
  exact (mul_eq_zero.mp (by simpa only [mul_assoc] using
    (first_moment M x v i d β γ hdx h₁ h₂).symm.trans hmoment)).resolve_right hαδ

/-- The zero-ideal part of §7.1: two zero moments, together with the exact
zero-product pairings, force `γ = β = 0` in equation (9). -/
theorem coefficients_zero_of_moments (M : Matrix ι ι K) (x v i d : ι → K) (β γ : K)
    (hdx : d ⬝ᵥ x = 0) (h₁ : d ⬝ᵥ M.mulVec i = 0)
    (h₂ : d ⬝ᵥ (M ^ 2).mulVec i = 0) (hσ : v ⬝ᵥ x ≠ 0)
    (hαδ : (v ⬝ᵥ M.mulVec i) * (d ⬝ᵥ M.mulVec x) ≠ 0)
    (hm₁ : d ⬝ᵥ (db M x v β γ).mulVec i = 0)
    (hm₂ : d ⬝ᵥ ((db M x v β γ) ^ 2).mulVec i = 0) : γ = 0 ∧ β = 0 :=
  let hγ := gamma_zero_of_first_moment M x v i d β γ hdx h₁ h₂ hαδ hm₁
  coefficients_zero_of_evaluations β γ (v ⬝ᵥ x)
    (v ⬝ᵥ M.mulVec i) (d ⬝ᵥ M.mulVec x) hσ hαδ
    ((first_moment M x v i d β γ hdx h₁ h₂).symm.trans hm₁)
    ((second_moment_zero_gamma M x v i d β hdx h₂).symm.trans
      (by simpa only [hγ] using hm₂))

omit [DecidableEq ι] in
/-- An explicit restriction matrix intertwines the actions on vectors. -/
theorem restriction_action (D : Matrix ι ι K) (Q : Matrix (Fin 3) (Fin 3) K)
    (E : Matrix ι (Fin 3) K) (hE : D * E = E * Q) (y : Fin 3 → K) :
    D.mulVec (E.mulVec y) = E.mulVec (Q.mulVec y) := by
  rw [Matrix.mulVec_mulVec, hE, ← Matrix.mulVec_mulVec]

omit [DecidableEq ι] in
/-- The first scalar moment agrees with the moment in restriction coordinates. -/
theorem restriction_first_moment (D : Matrix ι ι K) (Q : Matrix (Fin 3) (Fin 3) K)
    (E : Matrix ι (Fin 3) K) (hE : D * E = E * Q) (y : Fin 3 → K) (d : ι → K) :
    d ⬝ᵥ D.mulVec (E.mulVec y) = (Matrix.vecMul d E) ⬝ᵥ Q.mulVec y := by
  rw [restriction_action D Q E hE, Matrix.dotProduct_mulVec]

/-- The second scalar moment also agrees, without any inverse or choice
of complementary line. -/
theorem restriction_second_moment (D : Matrix ι ι K) (Q : Matrix (Fin 3) (Fin 3) K)
    (E : Matrix ι (Fin 3) K) (hE : D * E = E * Q) (y : Fin 3 → K) (d : ι → K) :
    d ⬝ᵥ (D ^ 2).mulVec (E.mulVec y) = (Matrix.vecMul d E) ⬝ᵥ (Q ^ 2).mulVec y := by
  rw [pow_two, ← Matrix.mulVec_mulVec, restriction_action D Q E hE,
    restriction_action D Q E hE, Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, ← pow_two]

/-- Audit P5 and the degree-one argument produce both full-space zero moments
from a common squared root of two quotient characteristic polynomials.
The inclusion `E` need only intertwine the matrices. -/
theorem restriction_moments_of_common_square
    (D : Matrix ι ι K) (Q : Matrix (Fin 3) (Fin 3) K)
    (E : Matrix ι (Fin 3) K) (hE : D * E = E * Q)
    (i j : Fin 3 → K) (d : ι → K) (hτ : d ⬝ᵥ E.mulVec i = 0) (ρ : K)
    (h₀ : (Polynomial.X - Polynomial.C ρ) ^ 2 ∣
      (Q + Matrix.vecMulVec j (Matrix.vecMul d E)).charpoly)
    (h₁ : (Polynomial.X - Polynomial.C ρ) ^ 2 ∣
      (Q + Matrix.vecMulVec (j + (1 : K) • i) (Matrix.vecMul d E)).charpoly) :
    d ⬝ᵥ D.mulVec (E.mulVec i) = 0 ∧ d ⬝ᵥ (D ^ 2).mulVec (E.mulVec i) = 0 :=
  let hm := C3RankOneRigidity.moments_of_common_square Q i j (Matrix.vecMul d E)
    (by simpa only [Matrix.dotProduct_mulVec] using hτ) ρ h₀ h₁
  ⟨(restriction_first_moment D Q E hE i d).trans hm.1,
   (restriction_second_moment D Q E hE i d).trans hm.2⟩

/-- The §7.1 conclusion directly from a common repeated root on the
three-space. All coordinate and nonvanishing conditions are explicit;
the repeated root may itself be zero. -/
theorem coefficients_zero_of_common_square
    (M : Matrix ι ι K) (x v i d : ι → K) (β γ : K)
    (hdx : d ⬝ᵥ x = 0) (h₁ : d ⬝ᵥ M.mulVec i = 0)
    (h₂ : d ⬝ᵥ (M ^ 2).mulVec i = 0) (hσ : v ⬝ᵥ x ≠ 0)
    (hαδ : (v ⬝ᵥ M.mulVec i) * (d ⬝ᵥ M.mulVec x) ≠ 0)
    (Q : Matrix (Fin 3) (Fin 3) K) (E : Matrix ι (Fin 3) K)
    (hE : db M x v β γ * E = E * Q) (iq jq : Fin 3 → K)
    (hi : E.mulVec iq = i) (hτ : d ⬝ᵥ i = 0) (ρ : K)
    (hs₀ : (Polynomial.X - Polynomial.C ρ) ^ 2 ∣
      (Q + Matrix.vecMulVec jq (Matrix.vecMul d E)).charpoly)
    (hs₁ : (Polynomial.X - Polynomial.C ρ) ^ 2 ∣
      (Q + Matrix.vecMulVec (jq + (1 : K) • iq) (Matrix.vecMul d E)).charpoly) :
    γ = 0 ∧ β = 0 :=
  let hm := restriction_moments_of_common_square (db M x v β γ) Q E hE iq jq d
    (by simpa only [hi] using hτ) ρ hs₀ hs₁
  coefficients_zero_of_moments M x v i d β γ hdx h₁ h₂ hσ hαδ
    (by simpa only [hi] using hm.1) (by simpa only [hi] using hm.2)

end MatrixMoments

section ZeroProduct

variable {K D : Type*} [Field K] [CommRing D] [Algebra K D]

/-- In the cyclic algebra, `ad = 0` annihilates every power pairing for
`i = xa/u`. This supplies, in particular, the zeroth, first and second
pairings used by the matrix moment lemmas. -/
theorem zero_product_power_pairing (φ : D →ₗ[K] K) (z x a d : D)
    (u : Dˣ) (had : a * d = 0) (k : ℕ) :
    φ (d * z ^ k * ((↑u⁻¹ : D) * x * a)) = 0 := by
  rw [show d * z ^ k * ((↑u⁻¹ : D) * x * a) =
      ((↑u⁻¹ : D) * x * z ^ k) * (a * d) by ring,
    had, mul_zero, map_zero]

/-- Cancellation of the unit `u` gives `u*Mi = φ(zxa) = α`. -/
theorem unit_scaled_power_pairing (φ : D →ₗ[K] K) (z x a : D)
    (u : Dˣ) (k : ℕ) :
    φ ((u : D) * (z ^ k * ((↑u⁻¹ : D) * x * a))) = φ (z ^ k * x * a) := by
  simpa using congrArg φ (show
    (u : D) * (z ^ k * ((↑u⁻¹ : D) * x * a)) =
      ((u : D) * (↑u⁻¹ : D)) * (z ^ k * x * a) by ring)

end ZeroProduct

section LeadingCoefficient

open Polynomial

variable {K : Type*} [Field K]

/-- The degree-four coefficient of `P_a P_d = k m` gives `αδ = k`.
Here `α` and `δ` are the degree-two coefficients of the representatives
`P_a` and `P_d`, whose degrees are at most two by orthogonality to `x`. -/
theorem quadratic_product_coefficient (p q m : K[X])
    (hp : p.natDegree ≤ 2) (hq : q.natDegree ≤ 2)
    (hm : m.Monic) (hdeg : m.natDegree = 4) (k : K)
    (hprod : p * q = C k * m) : p.coeff 2 * q.coeff 2 = k := by
  simpa only [show (2 + 2 : ℕ) = 4 from rfl, hprod, coeff_C_mul,
    ← hdeg, hm.coeff_natDegree, mul_one] using
    (coeff_mul_add_eq_of_natDegree_le hp hq).symm

end LeadingCoefficient

end Maxrank444.C3RigidityMoments
