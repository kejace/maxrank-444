module

public import Maxrank444.Closure.C3RankOneRigidity

/-!
# Annihilator specializations for the rank-one calculation

This file constructs the vectors used in §7.2 of
`docs/research/step2_c2c3_proof.md`, including audit patch P6.
The terminal coefficient reductions are imported from `C3RankOneRigidity`.
The input `q` is the monic annihilator divisor used in (15), and its degree is
the integer `n` of that calculation. The witnesses work for any such divisor,
including repeated-root moduli. Deriving (15) from `PersistentCollision` and
transporting the canonical matrix multiplier to these algebra coordinates
remain separate tasks; this file does not discharge the rigidity gap.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3RigidityAnnihilator

open Polynomial UpperBound.Step2Cyclic

variable {K : Type*} [Field K]

/-- Below the quartic modulus, the Frobenius functional reads coefficient three. -/
theorem top_mk (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (p : K[X]) (hp : p.natDegree < 4) :
    φ m hm (AdjoinRoot.mk m p) = p.coeff 3 := by
  change (p %ₘ m).coeff 3 = p.coeff 3
  rw [(modByMonic_eq_self_iff hm).mpr
    (degree_lt_degree (by omega))]

/-- Dividing a vector by the unit `x` cancels `x` in both moment forms. -/
theorem inverse_moments (m : K[X]) (hm : m.Monic) (x : (D m)ˣ) (v : D m) :
    pairing m hm ((↑(x⁻¹) : D m) * v) (↑x) = φ m hm v ∧
      pairing m hm ((↑(x⁻¹) : D m) * v) (Lz m (↑x)) =
        φ m hm (AdjoinRoot.root m * v) := by
  simp [pairing, Lz, mul_assoc, mul_left_comm]

/-- The moment of `z p` is read before reduction if `p` has degree at most two. -/
theorem top_root_mul_mk (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (p : K[X]) (hp : p.natDegree < 3) :
    φ m hm (AdjoinRoot.root m * AdjoinRoot.mk m p) = p.coeff 2 := by
  simpa only [map_mul, AdjoinRoot.mk_X, coeff_X_mul] using
    top_mk m hm hd (X * p)
      (natDegree_mul_le.trans_lt (by simpa using Nat.add_lt_add_left hp 1))

/-- The natural quotient map used in equation (15). -/
def quotient (m q : K[X]) (hqm : q ∣ m) : D m →ₐ[K] D q :=
  AdjoinRoot.liftAlgHom m (Algebra.ofId K (D q)) (AdjoinRoot.root q)
    ((AdjoinRoot.aeval_eq m).trans (AdjoinRoot.mk_eq_zero.mpr hqm))

/-- The quotient map acts on ordinary polynomial representatives. -/
@[simp] theorem quotient_mk (m q : K[X]) (hqm : q ∣ m) (p : K[X]) :
    quotient m q hqm (AdjoinRoot.mk m p) = AdjoinRoot.mk q p :=
  AdjoinRoot.aeval_eq p

/-- A linear-map view of the existing Frobenius pairing, in the variable `u`. -/
def moment (m : K[X]) (hm : m.Monic) (v : D m) : D m →ₗ[K] K :=
  (φ m hm).comp (LinearMap.mulRight K v)

@[simp] theorem moment_apply (m : K[X]) (hm : m.Monic) (v u : D m) :
    moment m hm v u = pairing m hm u v := rfl

/-- A polynomial residue divided by the unit cyclic generator. -/
def divided (m : K[X]) (x : (D m)ˣ) (p : K[X]) : D m :=
  (↑(x⁻¹) : D m) * AdjoinRoot.mk m p

/-- Divided multiples of `q` vanish in the quotient by `q`. -/
theorem quotient_divided (m q : K[X]) (hqm : q ∣ m) (x : (D m)ˣ)
    (p : K[X]) (hqp : q ∣ p) : quotient m q hqm (divided m x p) = 0 := by
  simp only [divided, map_mul, quotient_mk, AdjoinRoot.mk_eq_zero.mpr hqp, mul_zero]

/-- The first moment of a divided representative of degree less than four. -/
theorem divided_first_moment (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (x : (D m)ˣ) (p : K[X]) (hp : p.natDegree < 4) :
    moment m hm (↑x) (divided m x p) = p.coeff 3 :=
  (inverse_moments m hm x (AdjoinRoot.mk m p)).1.trans (top_mk m hm hd p hp)

/-- The vector `q/x` has moments `(σ, σ₁) = (0, 1)` when `q` is monic quadratic. -/
theorem quadratic_first_moments (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (x : (D m)ˣ) (q : K[X]) (hq : q.Monic) (hqd : q.natDegree = 2) :
    moment m hm (↑x) (divided m x q) = 0 ∧
      moment m hm (Lz m (↑x)) (divided m x q) = 1 := by
  exact ⟨(divided_first_moment m hm hd x q (by omega)).trans
      (coeff_eq_zero_of_natDegree_lt (by omega)),
    (inverse_moments m hm x (AdjoinRoot.mk m q)).2.trans
      ((top_root_mul_mk m hm hd q (by omega)).trans (hqd ▸ hq.coeff_natDegree))⟩

/-- For a monic cubic `q`, the vector `q/x` has `σ = 1`. -/
theorem cubic_first_moment (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (x : (D m)ˣ) (q : K[X]) (hq : q.Monic) (hqd : q.natDegree = 3) :
    moment m hm (↑x) (divided m x q) = 1 := by
  exact (divided_first_moment m hm hd x q (by omega)).trans
    (hqd ▸ hq.coeff_natDegree)

/-- The shifted quadratic supplies the other nonzero first moment. -/
theorem quadratic_shift_first_moment (m : K[X]) (hm : m.Monic)
    (hd : m.natDegree = 4) (x : (D m)ˣ) (q : K[X])
    (hq : q.Monic) (hqd : q.natDegree = 2) :
    moment m hm (↑x) (divided m x (X * q)) = 1 :=
  cubic_first_moment m hm hd x (X * q) (monic_X.mul hq)
    ((natDegree_X_mul hq.ne_zero).trans (congrArg (· + 1) hqd))

/-- Correct `zq/x` by a multiple of `q/x` to make its second moment zero. -/
def quadraticSecond (m : K[X]) (hm : m.Monic) (x : (D m)ˣ) (q : K[X]) : D m :=
  divided m x (X * q) -
    moment m hm (Lz m (↑x)) (divided m x (X * q)) • divided m x q

/-- The corrected vector has moments `(σ, σ₁) = (1, 0)`. -/
theorem quadratic_second_moments (m : K[X]) (hm : m.Monic)
    (hd : m.natDegree = 4) (x : (D m)ˣ) (q : K[X])
    (hq : q.Monic) (hqd : q.natDegree = 2) :
    moment m hm (↑x) (quadraticSecond m hm x q) = 1 ∧
      moment m hm (Lz m (↑x)) (quadraticSecond m hm x q) = 0 := by
  simp only [quadraticSecond, map_sub, map_smul,
    (quadratic_first_moments m hm hd x q hq hqd).1,
    (quadratic_first_moments m hm hd x q hq hqd).2,
    quadratic_shift_first_moment m hm hd x q hq hqd,
    smul_eq_mul, mul_zero, sub_zero, mul_one, sub_self, and_self]

/-- The correction stays in the ideal generated by `q`. -/
theorem quotient_quadraticSecond (m : K[X]) (hm : m.Monic)
    (q : K[X]) (hqm : q ∣ m) (x : (D m)ˣ) :
    quotient m q hqm (quadraticSecond m hm x q) = 0 := by
  simp only [quadraticSecond, map_sub, map_smul,
    quotient_divided m q hqm x q dvd_rfl,
    quotient_divided m q hqm x (X * q) (dvd_mul_left q X), smul_zero, sub_zero]

/-- If `gq = 0`, every vector killed by the quotient map belongs to `ann(g)`. -/
theorem quotient_kernel_annihilated (m q : K[X]) (hqm : q ∣ m)
    (g : D m) (hg : g * AdjoinRoot.mk m q = 0) (u : D m)
    (hu : quotient m q hqm u = 0) : g * u = 0 :=
  let ⟨p, hp⟩ := AdjoinRoot.mk_surjective u
  let hqp : q ∣ p := AdjoinRoot.mk_eq_zero.mp
    ((quotient_mk m q hqm p).symm.trans ((congrArg (quotient m q hqm) hp).trans hu))
  let ⟨v, hv⟩ := hqp
  let heq : u = AdjoinRoot.mk m q * AdjoinRoot.mk m v :=
    hp.symm.trans ((congrArg (AdjoinRoot.mk m) hv).trans (map_mul (AdjoinRoot.mk m) q v))
  (congrArg (g * ·) heq).trans
    ((mul_assoc g (AdjoinRoot.mk m q) (AdjoinRoot.mk m v)).symm.trans
      ((congrArg (· * AdjoinRoot.mk m v) hg).trans (zero_mul _)))

/-- The two required annihilator vectors for the quadratic quotient. Their
moments are exactly the two specializations in §7.2, rather than mere independence. -/
theorem quadratic_annihilator_specializations (m : K[X]) (hm : m.Monic)
    (hd : m.natDegree = 4) (q : K[X]) (hq : q.Monic) (hqd : q.natDegree = 2)
    (hqm : q ∣ m) (x : (D m)ˣ) (g : D m) (hg : g * AdjoinRoot.mk m q = 0) :
    ∃ u v : D m, g * u = 0 ∧ g * v = 0 ∧
      moment m hm (↑x) u = 0 ∧ moment m hm (Lz m (↑x)) u = 1 ∧
      moment m hm (↑x) v = 1 ∧ moment m hm (Lz m (↑x)) v = 0 :=
  ⟨divided m x q, quadraticSecond m hm x q,
    quotient_kernel_annihilated m q hqm g hg _ (quotient_divided m q hqm x q dvd_rfl),
    quotient_kernel_annihilated m q hqm g hg _ (quotient_quadraticSecond m hm q hqm x),
    (quadratic_first_moments m hm hd x q hq hqd).1,
    (quadratic_first_moments m hm hd x q hq hqd).2,
    (quadratic_second_moments m hm hd x q hq hqd).1,
    (quadratic_second_moments m hm hd x q hq hqd).2⟩

/-- The cubic quotient has an annihilator vector with nonzero first moment. -/
theorem cubic_annihilator_specialization (m : K[X]) (hm : m.Monic)
    (hd : m.natDegree = 4) (q : K[X]) (hq : q.Monic) (hqd : q.natDegree = 3)
    (hqm : q ∣ m) (x : (D m)ˣ) (g : D m) (hg : g * AdjoinRoot.mk m q = 0) :
    ∃ u : D m, g * u = 0 ∧ moment m hm (↑x) u = 1 :=
  ⟨divided m x q,
    quotient_kernel_annihilated m q hqm g hg _ (quotient_divided m q hqm x q dvd_rfl),
    cubic_first_moment m hm hd x q hq hqd⟩

/-- Specialize the reduced identity at a vector whose quotient class is zero. -/
theorem residue_zero_of_quotient_zero (m q : K[X]) (hqm : q ∣ m)
    (r : D q) (u : D m) (p : K[X])
    (h : r * quotient m q hqm u = AdjoinRoot.mk q p)
    (hu : quotient m q hqm u = 0) : AdjoinRoot.mk q p = 0 :=
  h.symm.trans ((congrArg (r * ·) hu).trans (mul_zero _))

/-- Equation (15) for the quadratic quotient, now with both annihilator
specializations constructed. This uses the checked terminal reduction (audit P6). -/
theorem quadratic_equation15_reduction (m : K[X]) (hm : m.Monic)
    (hd : m.natDegree = 4) (q : K[X]) (hq : q.Monic) (hqd : q.natDegree = 2)
    (hqm : q ∣ m) (x : (D m)ˣ) (r : D q) (l : D m → K) (β γ : K)
    (h : ∀ u : D m, r * quotient m q hqm u =
      AdjoinRoot.mk q (C (l u) +
        C (β * moment m hm (↑x) u + γ * moment m hm (Lz m (↑x)) u) * X +
        C (γ * moment m hm (↑x) u) * X ^ 2)) : β = 0 ∧ γ = 0 := by
  exact C3RankOneRigidity.quadratic_annihilator_reduction q hqd
    (l (divided m x q)) (l (quadraticSecond m hm x q)) β γ
    (by simpa only [(quadratic_first_moments m hm hd x q hq hqd).1,
        (quadratic_first_moments m hm hd x q hq hqd).2,
        mul_zero, mul_one, zero_add, C_0, zero_mul, add_zero] using
      (residue_zero_of_quotient_zero m q hqm r _ _ (h (divided m x q))
        (quotient_divided m q hqm x q dvd_rfl)))
    (by simpa only [(quadratic_second_moments m hm hd x q hq hqd).1,
        (quadratic_second_moments m hm hd x q hq hqd).2,
        mul_zero, mul_one, add_zero] using
      (residue_zero_of_quotient_zero m q hqm r _ _ (h (quadraticSecond m hm x q))
        (quotient_quadraticSecond m hm q hqm x)))

/-- Equation (15) for the cubic quotient, using `q/x` as the annihilator
specialization with nonzero `σ` and the checked cubic terminal reduction. -/
theorem cubic_equation15_reduction (m : K[X]) (hm : m.Monic)
    (hd : m.natDegree = 4) (q : K[X]) (hq : q.Monic) (hqd : q.natDegree = 3)
    (hqm : q ∣ m) (x : (D m)ˣ) (r : D q) (l : D m → K) (β γ : K)
    (h : ∀ u : D m, r * quotient m q hqm u =
      AdjoinRoot.mk q (C (l u) +
        C (β * moment m hm (↑x) u + γ * moment m hm (Lz m (↑x)) u) * X +
        C (γ * moment m hm (↑x) u) * X ^ 2)) : β = 0 ∧ γ = 0 := by
  exact C3RankOneRigidity.cubic_annihilator_reduction q hqd
    (l (divided m x q)) β γ (moment m hm (↑x) (divided m x q))
    (moment m hm (Lz m (↑x)) (divided m x q))
    ((cubic_first_moment m hm hd x q hq hqd).trans_ne one_ne_zero)
    (residue_zero_of_quotient_zero m q hqm r _ _ (h (divided m x q))
      (quotient_divided m q hqm x q dvd_rfl))

/-- The two intermediate ideal dimensions in §7.2 have the same conclusion:
the quadratic and cubic coefficients of the multiplier vanish, given (15). -/
theorem equation15_reduction (m : K[X]) (hm : m.Monic)
    (hd : m.natDegree = 4) (q : K[X]) (hq : q.Monic)
    (hqd : q.natDegree = 2 ∨ q.natDegree = 3) (hqm : q ∣ m)
    (x : (D m)ˣ) (r : D q) (l : D m → K) (β γ : K)
    (h : ∀ u : D m, r * quotient m q hqm u =
      AdjoinRoot.mk q (C (l u) +
        C (β * moment m hm (↑x) u + γ * moment m hm (Lz m (↑x)) u) * X +
        C (γ * moment m hm (↑x) u) * X ^ 2)) : β = 0 ∧ γ = 0 :=
  hqd.elim
    (fun hn ↦ quadratic_equation15_reduction m hm hd q hq hn hqm x r l β γ h)
    (fun hn ↦ cubic_equation15_reduction m hm hd q hq hn hqm x r l β γ h)

end Maxrank444.C3RigidityAnnihilator
