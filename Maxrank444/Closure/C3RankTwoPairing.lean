module

public import Maxrank444.Closure.C3ZeroProductPairings
public import Maxrank444.Closure.C3RigidityInvertibility

/-!
# The rank-two pairing in Step 2, §6

Compute `d* T₀ i` in the companion basis, using (8), (9), and the
factorization in (10) of `docs/research/step2_c2c3_proof.md`.
See also the rank-two calculation in `docs/research/step2_audit.md`.
The equation for `T₀` is explicit input: deriving it from persistence,
and deriving the zero pairing by first-order extraction, are separate steps.
All covectors are bilinear, without complex conjugation.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3RankTwoPairing

open Polynomial UpperBound.Step2Cyclic
open C3ZeroProductPairings
open scoped BigOperators

variable {K : Type*} [Field K]
variable (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)

include hd

/-- The genuine formula (4) in the ordered companion basis. -/
def interpolationMatrix (u f x : D m) : Matrix (Fin 4) (Fin 4) K :=
  LinearMap.toMatrix' ((coordinatesEquiv m hm hd).conj (Jmap m hm hd u f x))

/-- Applying the companion-coordinate interpolator agrees with formula (4). -/
theorem interpolationMatrix_apply (u f x a : D m) :
    (interpolationMatrix m hm hd u f x).mulVec (coordinates m hm a) =
      coordinates m hm (J m hm u f x a) := by
  rw [interpolationMatrix, LinearMap.toMatrix'_mulVec]
  change coordinates m hm (J m hm u f x (encode m (coordinates m hm a))) = _
  rw [encode_coordinates m hm hd]

/-- Equation (8), with the actual companion-coordinate interpolator. -/
theorem interpolation_pairing (x : (D m)ˣ) (a d u f : D m) (k : K)
    (hp : representative m hm (x.val * a) * representative m hm (x.val * d) =
      m * C k) :
    frobeniusRow m hm d ⬝ᵥ
      (interpolationMatrix m hm hd u f x.val).mulVec (coordinates m hm a) =
        k * φ m hm (x.inv * u) := by
  rw [interpolationMatrix_apply, row_coordinates_pairing m hm hd]
  exact C3RigidityInvertibility.product_certificate_moment m hm hd x a d u f k hp

/-- Equation (9) paired with `d` and the scaled vector `i = xa/u`.
The two unwanted power pairings follow from `ad = 0`. -/
theorem db_scaled_pairing (x : (D m)ˣ) (a d : D m) (u : (D m)ˣ) (β γ : K)
    (had : a * d = 0) (hxd : φ m hm (x.val * d) = 0) :
    frobeniusRow m hm d ⬝ᵥ
      (C3RigidityMoments.db (companion m) (coordinates m hm x.val)
        (frobeniusRow m hm u.val) β γ).mulVec
          (coordinates m hm ((↑u⁻¹ : D m) * x.val * a)) =
      γ * φ m hm (AdjoinRoot.root m * x.val * a) *
        φ m hm (AdjoinRoot.root m * x.val * d) := by
  have hdx : frobeniusRow m hm d ⬝ᵥ coordinates m hm x.val = 0 := by
    rw [row_coordinates_pairing m hm hd]
    simpa only [pairing, mul_comm] using hxd
  have hδ : frobeniusRow m hm d ⬝ᵥ
      (companion m).mulVec (coordinates m hm x.val) =
        φ m hm (AdjoinRoot.root m * x.val * d) := by
    simpa only [pow_one, mul_comm, mul_left_comm, mul_assoc] using
      coordinates_power_pairing m hm hd d x.val 1
  have hα : frobeniusRow m hm u.val ⬝ᵥ (companion m).mulVec
      (coordinates m hm ((↑u⁻¹ : D m) * x.val * a)) =
        φ m hm (AdjoinRoot.root m * x.val * a) := by
    simpa only [pow_one] using scaled_power_pairing m hm hd x.val a u 1
  simpa only [hδ, hα] using
    C3RigidityMoments.first_moment (companion m) (coordinates m hm x.val)
      (frobeniusRow m hm u.val)
      (coordinates m hm ((↑u⁻¹ : D m) * x.val * a))
      (frobeniusRow m hm d) β γ hdx
      (by simpa only [pow_one] using
        zero_product_power_pairing m hm hd x.val a d u had 1)
      (zero_product_power_pairing m hm hd x.val a d u had 2)

/-- The part of (10) used in the computation: `G(sa) = φ(sg) a`.
Neither nonvanishing of the upper-right entry nor a spectral assumption
is needed for this algebraic identity. -/
theorem factor_action (a h b d s g : D m) (G : Matrix (Fin 4) (Fin 4) K)
    (hG : G = Matrix.vecMulVec (coordinates m hm a) (frobeniusRow m hm b) +
      Matrix.vecMulVec (coordinates m hm h) (frobeniusRow m hm d))
    (had : a * d = 0) (hab : a * b = g) :
    G.mulVec (coordinates m hm (s * a)) =
      φ m hm (s * g) • coordinates m hm a := by
  have hdsa : pairing m hm d (s * a) = 0 := by
    rw [pairing, show d * (s * a) = s * (a * d) by ring, had, mul_zero, map_zero]
  have hbsa : pairing m hm b (s * a) = φ m hm (s * g) := by
    rw [pairing, show b * (s * a) = s * (a * b) by ring, hab]
  rw [hG, Matrix.add_mulVec, C3RigidityMoments.outer_apply,
    C3RigidityMoments.outer_apply, row_coordinates_pairing m hm hd,
    row_coordinates_pairing m hm hd, hdsa, zero_smul, add_zero, hbsa]

/-- Combining (8), (9), and (10) evaluates the full `T₀` pairing.
The scalar shift `κ` disappears because `d*i = 0`.
Here `s = x/u`; `f` may be the actual value on the `c = 0` fiber. -/
theorem t0_pairing (x : (D m)ˣ) (a h b d g f : D m) (u : (D m)ˣ)
    (β γ κ k : K) (G T₀ : Matrix (Fin 4) (Fin 4) K)
    (hG : G = Matrix.vecMulVec (coordinates m hm a) (frobeniusRow m hm b) +
      Matrix.vecMulVec (coordinates m hm h) (frobeniusRow m hm d))
    (had : a * d = 0) (hab : a * b = g)
    (hxd : φ m hm (x.val * d) = 0)
    (hp : representative m hm (x.val * a) * representative m hm (x.val * d) =
      m * C k)
    (hT₀ : T₀.mulVec (coordinates m hm ((↑u⁻¹ : D m) * x.val * a)) =
      (C3RigidityMoments.db (companion m) (coordinates m hm x.val)
        (frobeniusRow m hm u.val) β γ).mulVec
          (coordinates m hm ((↑u⁻¹ : D m) * x.val * a)) -
      κ • coordinates m hm ((↑u⁻¹ : D m) * x.val * a) +
      (interpolationMatrix m hm hd u.val f x.val).mulVec
        (G.mulVec (coordinates m hm ((↑u⁻¹ : D m) * x.val * a)))) :
    frobeniusRow m hm d ⬝ᵥ T₀.mulVec
        (coordinates m hm ((↑u⁻¹ : D m) * x.val * a)) =
      γ * φ m hm (AdjoinRoot.root m * x.val * a) *
        φ m hm (AdjoinRoot.root m * x.val * d) +
      k * φ m hm (((↑u⁻¹ : D m) * x.val) * g) * φ m hm (x.inv * u.val) := by
  have hGi := factor_action m hm hd a h b d ((↑u⁻¹ : D m) * x.val) g G hG had hab
  rw [hT₀, hGi, Matrix.mulVec_smul,
    dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    zero_product_pairing m hm hd x.val a d u had, smul_zero, sub_zero,
    db_scaled_pairing m hm hd x a d u β γ had hxd,
    interpolation_pairing m hm hd x a d u.val f k hp]
  simp only [smul_eq_mul]
  ring

/-- The zero first-order pairing in §6 implies the displayed scalar equation,
with no extra assumptions about its three summands. -/
theorem equation_of_t0_pairing_zero (x : (D m)ˣ) (a h b d g f : D m)
    (u : (D m)ˣ) (β γ κ k : K) (G T₀ : Matrix (Fin 4) (Fin 4) K)
    (hG : G = Matrix.vecMulVec (coordinates m hm a) (frobeniusRow m hm b) +
      Matrix.vecMulVec (coordinates m hm h) (frobeniusRow m hm d))
    (had : a * d = 0) (hab : a * b = g)
    (hxd : φ m hm (x.val * d) = 0)
    (hp : representative m hm (x.val * a) * representative m hm (x.val * d) =
      m * C k)
    (hT₀ : T₀.mulVec (coordinates m hm ((↑u⁻¹ : D m) * x.val * a)) =
      (C3RigidityMoments.db (companion m) (coordinates m hm x.val)
        (frobeniusRow m hm u.val) β γ).mulVec
          (coordinates m hm ((↑u⁻¹ : D m) * x.val * a)) -
      κ • coordinates m hm ((↑u⁻¹ : D m) * x.val * a) +
      (interpolationMatrix m hm hd u.val f x.val).mulVec
        (G.mulVec (coordinates m hm ((↑u⁻¹ : D m) * x.val * a))))
    (hzero : frobeniusRow m hm d ⬝ᵥ T₀.mulVec
      (coordinates m hm ((↑u⁻¹ : D m) * x.val * a)) = 0) :
    γ * φ m hm (AdjoinRoot.root m * x.val * a) *
        φ m hm (AdjoinRoot.root m * x.val * d) +
      k * φ m hm (((↑u⁻¹ : D m) * x.val) * g) * φ m hm (x.inv * u.val) = 0 :=
  (t0_pairing m hm hd x a h b d g f u β γ κ k G T₀ hG had hab hxd hp hT₀).symm.trans
    hzero

/-- Exactly the displayed equation of §6: `γαδ + k φ(sg) φ(1/s) = 0`.
Use `u = x/s`, so that the vector in the zero-pairing hypothesis is `i = sa`.
The factorization and product certificate are the algebraic inputs (10), (8). -/
theorem equation_in_s (x s : (D m)ˣ) (a h b d g f : D m)
    (β γ κ k : K) (G T₀ : Matrix (Fin 4) (Fin 4) K)
    (hG : G = Matrix.vecMulVec (coordinates m hm a) (frobeniusRow m hm b) +
      Matrix.vecMulVec (coordinates m hm h) (frobeniusRow m hm d))
    (had : a * d = 0) (hab : a * b = g)
    (hxd : φ m hm (x.val * d) = 0)
    (hp : representative m hm (x.val * a) * representative m hm (x.val * d) =
      m * C k)
    (hT₀ : T₀.mulVec (coordinates m hm (s.val * a)) =
      (C3RigidityMoments.db (companion m) (coordinates m hm x.val)
        (frobeniusRow m hm (x * s⁻¹).val) β γ).mulVec
          (coordinates m hm (s.val * a)) - κ • coordinates m hm (s.val * a) +
      (interpolationMatrix m hm hd (x * s⁻¹).val f x.val).mulVec
        (G.mulVec (coordinates m hm (s.val * a))))
    (hzero : frobeniusRow m hm d ⬝ᵥ
      T₀.mulVec (coordinates m hm (s.val * a)) = 0) :
    γ * φ m hm (AdjoinRoot.root m * x.val * a) *
        φ m hm (AdjoinRoot.root m * x.val * d) +
      k * φ m hm (s.val * g) * φ m hm s.inv = 0 := by
  have hscale : (↑((x * s⁻¹)⁻¹) : D m) * x.val = s.val := by
    simp [mul_assoc]
  have hinverse : x.inv * (x * s⁻¹).val = s.inv := by
    simp
  have hz : frobeniusRow m hm d ⬝ᵥ T₀.mulVec
      (coordinates m hm ((↑((x * s⁻¹)⁻¹) : D m) * x.val * a)) = 0 := by
    simpa only [hscale] using hzero
  simpa only [hscale, hinverse] using
    equation_of_t0_pairing_zero m hm hd x a h b d g f (x * s⁻¹) β γ κ k G T₀
      hG had hab hxd hp (by simpa only [hscale] using hT₀) hz

/-- The nonzero constant in the rank-two equation need not be assumed.
The quartic degree argument supplies its exact polynomial certificate from
the original nonzero vectors, `ad = 0`, and perpendicularity to the unit `x`.
Only the structural `T₀` equation and its zero pairing remain as operator input. -/
theorem certified_equation_in_s (x s : (D m)ˣ) (a h b d g f : D m)
    (β γ κ : K) (G T₀ : Matrix (Fin 4) (Fin 4) K)
    (hG : G = Matrix.vecMulVec (coordinates m hm a) (frobeniusRow m hm b) +
      Matrix.vecMulVec (coordinates m hm h) (frobeniusRow m hm d))
    (ha : a ≠ 0) (hd₀ : d ≠ 0) (had : a * d = 0) (hab : a * b = g)
    (hxa : φ m hm (x.val * a) = 0) (hxd : φ m hm (x.val * d) = 0)
    (hT₀ : T₀.mulVec (coordinates m hm (s.val * a)) =
      (C3RigidityMoments.db (companion m) (coordinates m hm x.val)
        (frobeniusRow m hm (x * s⁻¹).val) β γ).mulVec
          (coordinates m hm (s.val * a)) - κ • coordinates m hm (s.val * a) +
      (interpolationMatrix m hm hd (x * s⁻¹).val f x.val).mulVec
        (G.mulVec (coordinates m hm (s.val * a))))
    (hzero : frobeniusRow m hm d ⬝ᵥ
      T₀.mulVec (coordinates m hm (s.val * a)) = 0) :
    ∃ k : K, k ≠ 0 ∧
      representative m hm (x.val * a) * representative m hm (x.val * d) = m * C k ∧
      γ * φ m hm (AdjoinRoot.root m * x.val * a) *
          φ m hm (AdjoinRoot.root m * x.val * d) +
        k * φ m hm (s.val * g) * φ m hm s.inv = 0 := by
  obtain ⟨k, hk, hp⟩ := zero_product_certificate m hm hd x a d ha hd₀ had hxa hxd
  have hp' : representative m hm (x.val * a) * representative m hm (x.val * d) =
      m * C k := hp.trans (mul_comm _ _)
  exact ⟨k, hk, hp', equation_in_s m hm hd x s a h b d g f β γ κ k G T₀
    hG had hab hxd hp' hT₀ hzero⟩

end Maxrank444.C3RankTwoPairing
