module

public import Maxrank444.Closure.C3RigidityMoments

/-!
# Zero-product pairings for the quartic cyclic algebra

The degree argument of §5 and the `n = 0` case of §7.1 of
`docs/research/step2_c2c3_proof.md` (see `step2_audit.md`).
All rows and pairings are bilinear, without complex conjugation.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3ZeroProductPairings

open Polynomial UpperBound.Step2Cyclic
open scoped BigOperators

variable {K : Type*} [Field K]
variable (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)

include hm hd

/-- Orthogonality removes the cubic coefficient of the reduced representative. -/
theorem representative_quadratic (a : D m) (ha : φ m hm a = 0) :
    (representative m hm a).natDegree ≤ 2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  exact fun N hN ↦ if h : N = 3 then h ▸ ha else
    coeff_eq_zero_of_natDegree_lt (by have := representative_natDegree m hm hd a; omega)

omit hd in
/-- A nonzero residue has a nonzero reduced representative. -/
theorem representative_ne_zero (a : D m) (ha : a ≠ 0) :
    representative m hm a ≠ 0 :=
  fun h ↦ ha ((mk_representative m hm a).symm.trans
    ((congrArg (AdjoinRoot.mk m) h).trans (map_zero _)))

/-- A quadratic times a quadratic, divisible by the monic quartic, has a
constant division quotient. -/
theorem quadratic_division_constant (p q : K[X])
    (hp : p.natDegree ≤ 2) (hq : q.natDegree ≤ 2) :
    (p * q) /ₘ m = C (((p * q) /ₘ m).coeff 0) :=
  eq_C_of_natDegree_le_zero
    ((natDegree_divByMonic (p * q) hm).trans_le
      (Nat.sub_eq_zero_of_le
        ((natDegree_mul_le.trans (Nat.add_le_add hp hq)).trans_eq hd.symm)).le)

/-- The exact polynomial certificate in §5, with its nonzero constant.
No reducedness or separability of the quartic is needed. -/
theorem zero_product_certificate (x : (D m)ˣ) (a d : D m)
    (ha : a ≠ 0) (hd₀ : d ≠ 0) (had : a * d = 0)
    (hxa : φ m hm (x.val * a) = 0) (hxd : φ m hm (x.val * d) = 0) :
    ∃ k : K, k ≠ 0 ∧
      representative m hm (x.val * a) * representative m hm (x.val * d) = C k * m :=
  let p := representative m hm (x.val * a)
  let q := representative m hm (x.val * d)
  let r := (p * q) /ₘ m
  have hp : p.natDegree ≤ 2 := representative_quadratic m hm hd _ hxa
  have hq : q.natDegree ≤ 2 := representative_quadratic m hm hd _ hxd
  have hr : r = C (r.coeff 0) := quadratic_division_constant m hm hd p q hp hq
  have hz : (x.val * a) * (x.val * d) = 0 :=
    (show (x.val * a) * (x.val * d) = x.val ^ 2 * (a * d) by ring).trans
      (by simp only [had, mul_zero])
  have hprod : p * q = m * r := by
    simpa only [hz, map_zero, zero_add] using exact_division m hm hd (x.val * a) (x.val * d)
  have hp₀ : p ≠ 0 := representative_ne_zero m hm _
    (fun h ↦ ha ((x.mul_right_eq_zero).mp h))
  have hq₀ : q ≠ 0 := representative_ne_zero m hm _
    (fun h ↦ hd₀ ((x.mul_right_eq_zero).mp h))
  have hk : r.coeff 0 ≠ 0 := fun hk ↦ mul_ne_zero hp₀ hq₀
    (hprod.trans ((congrArg (m * ·) hr).trans (by simp only [hk, map_zero, mul_zero])))
  ⟨r.coeff 0, hk, hprod.trans ((congrArg (m * ·) hr).trans (mul_comm _ _))⟩

/-- Multiplying a quadratic representative by `z` reads its leading
coefficient in the Frobenius functional, before any modular reduction. -/
theorem root_moment_coefficient (a : D m)
    (ha : (representative m hm a).natDegree ≤ 2) :
    φ m hm (AdjoinRoot.root m * a) = (representative m hm a).coeff 2 :=
  have hmk : AdjoinRoot.root m * a = AdjoinRoot.mk m (X * representative m hm a) := by
    simp only [map_mul, AdjoinRoot.mk_X, mk_representative m hm]
  have hn : (X * representative m hm a).natDegree < m.natDegree :=
    natDegree_mul_le.trans_lt (by simp only [natDegree_X, hd]; omega)
  have hmod : (X * representative m hm a) %ₘ m = X * representative m hm a :=
    (modByMonic_eq_self_iff hm).mpr (degree_lt_degree hn)
  (congrArg (φ m hm) hmk).trans
    (show (((X * representative m hm a) %ₘ m).coeff 3) =
      (representative m hm a).coeff 2 from
        (congrArg (fun p : K[X] ↦ p.coeff 3) hmod).trans (coeff_X_mul _ 2))

/-- The §7.1 nonvanishing `αδ ≠ 0` follows from the original zero-product
and orthogonality hypotheses, rather than being an additional assumption. -/
theorem alpha_delta_ne_zero (x : (D m)ˣ) (a d : D m)
    (ha : a ≠ 0) (hd₀ : d ≠ 0) (had : a * d = 0)
    (hxa : φ m hm (x.val * a) = 0) (hxd : φ m hm (x.val * d) = 0) :
    φ m hm (AdjoinRoot.root m * x.val * a) *
      φ m hm (AdjoinRoot.root m * x.val * d) ≠ 0 :=
  have hp := representative_quadratic m hm hd _ hxa
  have hq := representative_quadratic m hm hd _ hxd
  have hc := zero_product_certificate m hm hd x a d ha hd₀ had hxa hxd
  hc.elim fun k ⟨hk, hprod⟩ ↦
    have he := C3RigidityMoments.quadratic_product_coefficient _ _ m hp hq hm hd k hprod
    have hα := root_moment_coefficient m hm hd (x.val * a) hp
    have hδ := root_moment_coefficient m hm hd (x.val * d) hq
    fun hz ↦ hk (he.symm.trans (by simpa only [mul_assoc, hα, hδ] using hz))

/-- The existing Frobenius covector in power-basis coordinates. -/
abbrev frobeniusRow (a : D m) : Vec K :=
  dualVec (fun j ↦ m.coeff j) (coordinates m hm a)

/-- The coordinate row evaluates the actual Frobenius pairing. -/
theorem row_encode_pairing (a : D m) (y : Vec K) :
    frobeniusRow m hm a ⬝ᵥ y = pairing m hm a (encode m y) := by
  simpa only [frobeniusRow, dotProduct, encode_coordinates m hm hd] using
    (pairing_coordinates m hm hd (coordinates m hm a) y).symm

/-- All companion powers represent multiplication by the corresponding
powers of the residue class of `X`. -/
theorem encode_companion_power (k : ℕ) (y : Vec K) :
    encode m ((companion m ^ k).mulVec y) =
      AdjoinRoot.root m ^ k * encode m y :=
  Nat.rec
    (by simp only [pow_zero, Matrix.one_mulVec, one_mul])
    (fun k ih ↦ calc
      encode m ((companion m ^ (k + 1)).mulVec y) =
          encode m ((companion m).mulVec ((companion m ^ k).mulVec y)) := by
        rw [pow_succ', Matrix.mulVec_mulVec]
      _ = AdjoinRoot.root m * encode m ((companion m ^ k).mulVec y) :=
        companion_represents_Lz m hm hd _
      _ = AdjoinRoot.root m ^ (k + 1) * encode m y := by
        simp only [ih, pow_succ', mul_assoc]) k

/-- Power pairings can be evaluated entirely in the cyclic algebra. -/
theorem coordinates_power_pairing (d a : D m) (k : ℕ) :
    frobeniusRow m hm d ⬝ᵥ (companion m ^ k).mulVec (coordinates m hm a) =
      φ m hm (d * AdjoinRoot.root m ^ k * a) :=
  (row_encode_pairing m hm hd d _).trans (by
    simp only [pairing, encode_companion_power m hm hd, encode_coordinates m hm hd, mul_assoc])

/-- The zero product supplies every power pairing, including `τ = 0`
and the first and second pairings used in the moment calculation. -/
theorem zero_product_power_pairing (x a d : D m) (u : (D m)ˣ)
    (had : a * d = 0) (k : ℕ) :
    frobeniusRow m hm d ⬝ᵥ (companion m ^ k).mulVec
      (coordinates m hm ((↑u⁻¹ : D m) * x * a)) = 0 :=
  (coordinates_power_pairing m hm hd d _ k).trans
    (C3RigidityMoments.zero_product_power_pairing (φ m hm)
      (AdjoinRoot.root m) x a d u had k)

/-- Cancelling the scaling unit supplies `u* M i = α`. -/
theorem scaled_power_pairing (x a : D m) (u : (D m)ˣ) (k : ℕ) :
    frobeniusRow m hm u.val ⬝ᵥ (companion m ^ k).mulVec
      (coordinates m hm ((↑u⁻¹ : D m) * x * a)) =
        φ m hm (AdjoinRoot.root m ^ k * x * a) :=
  (coordinates_power_pairing m hm hd u.val _ k).trans (by
    simpa only [mul_assoc] using C3RigidityMoments.unit_scaled_power_pairing
      (φ m hm) (AdjoinRoot.root m) x a u k)

/-- The zeroth power is the ordinary pairing of coordinate vectors. -/
theorem row_coordinates_pairing (a b : D m) :
    frobeniusRow m hm a ⬝ᵥ coordinates m hm b = pairing m hm a b :=
  (row_encode_pairing m hm hd a _).trans
    (congrArg (pairing m hm a) (encode_coordinates m hm hd b))

/-- The actual scaled vector `i = xa/u` has zero pairing with `d`. -/
theorem zero_product_pairing (x a d : D m) (u : (D m)ˣ) (had : a * d = 0) :
    frobeniusRow m hm d ⬝ᵥ coordinates m hm ((↑u⁻¹ : D m) * x * a) = 0 := by
  simpa only [pow_zero, Matrix.one_mulVec] using
    zero_product_power_pairing m hm hd x a d u had 0

/-- The two matrix factors in `hαδ` are exactly the nonzero algebraic moments. -/
theorem matrix_alpha_delta_ne_zero (x : (D m)ˣ) (a d : D m) (u : (D m)ˣ)
    (ha : a ≠ 0) (hd₀ : d ≠ 0) (had : a * d = 0)
    (hxa : φ m hm (x.val * a) = 0) (hxd : φ m hm (x.val * d) = 0) :
    (frobeniusRow m hm u.val ⬝ᵥ (companion m).mulVec
      (coordinates m hm ((↑u⁻¹ : D m) * x.val * a))) *
      (frobeniusRow m hm d ⬝ᵥ (companion m).mulVec (coordinates m hm x.val)) ≠ 0 :=
  have hα : frobeniusRow m hm u.val ⬝ᵥ (companion m).mulVec
      (coordinates m hm ((↑u⁻¹ : D m) * x.val * a)) =
        φ m hm (AdjoinRoot.root m * x.val * a) := by
    simpa only [pow_one] using scaled_power_pairing m hm hd x.val a u 1
  have hδ : frobeniusRow m hm d ⬝ᵥ (companion m).mulVec (coordinates m hm x.val) =
      φ m hm (AdjoinRoot.root m * x.val * d) :=
    (show frobeniusRow m hm d ⬝ᵥ (companion m).mulVec (coordinates m hm x.val) =
        φ m hm (d * AdjoinRoot.root m * x.val) by
      simpa only [pow_one] using coordinates_power_pairing m hm hd d x.val 1).trans
        (congrArg (φ m hm) (by ring))
  fun hz ↦ alpha_delta_ne_zero m hm hd x a d ha hd₀ had hxa hxd
    ((congrArg₂ (· * ·) hα hδ).symm.trans hz)

/-- The `n = 0` case of §7.1 on any restriction chart. The zero-product
and orthogonality hypotheses supply every pairing required by
`C3RigidityMoments.coefficients_zero_of_common_square`.

Only the chart intertwining and the two common-square characteristic
polynomial divisibilities remain as spectral input. -/
theorem coefficients_zero_of_common_square
    (x : (D m)ˣ) (a d : D m) (u : (D m)ˣ) (β γ : K)
    (ha : a ≠ 0) (hd₀ : d ≠ 0) (had : a * d = 0)
    (hxa : φ m hm (x.val * a) = 0) (hxd : φ m hm (x.val * d) = 0)
    (hσ : φ m hm (u.val * x.val) ≠ 0)
    (Q : Matrix (Fin 3) (Fin 3) K) (E : Matrix (Fin 4) (Fin 3) K)
    (hE : C3RigidityMoments.db (companion m) (coordinates m hm x.val)
      (frobeniusRow m hm u.val) β γ * E = E * Q)
    (iq jq : Fin 3 → K)
    (hi : E.mulVec iq = coordinates m hm ((↑u⁻¹ : D m) * x.val * a)) (ρ : K)
    (hs₀ : (Polynomial.X - Polynomial.C ρ) ^ 2 ∣
      (Q + Matrix.vecMulVec jq (Matrix.vecMul (frobeniusRow m hm d) E)).charpoly)
    (hs₁ : (Polynomial.X - Polynomial.C ρ) ^ 2 ∣
      (Q + Matrix.vecMulVec (jq + (1 : K) • iq)
        (Matrix.vecMul (frobeniusRow m hm d) E)).charpoly) :
    γ = 0 ∧ β = 0 :=
  C3RigidityMoments.coefficients_zero_of_common_square (companion m)
    (coordinates m hm x.val) (frobeniusRow m hm u.val)
    (coordinates m hm ((↑u⁻¹ : D m) * x.val * a)) (frobeniusRow m hm d) β γ
    ((row_coordinates_pairing m hm hd d x.val).trans
      (by simpa only [pairing, mul_comm] using hxd))
    (by simpa only [pow_one] using zero_product_power_pairing m hm hd x.val a d u had 1)
    (zero_product_power_pairing m hm hd x.val a d u had 2)
    (fun hz ↦ hσ ((row_coordinates_pairing m hm hd u.val x.val).symm.trans hz))
    (matrix_alpha_delta_ne_zero m hm hd x a d u ha hd₀ had hxa hxd)
    Q E hE iq jq hi (zero_product_pairing m hm hd x.val a d u had) ρ hs₀ hs₁

end Maxrank444.C3ZeroProductPairings
