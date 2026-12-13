module

public import Maxrank444.Closure.C3RigidityBalance
public import Maxrank444.Closure.C3RigidityAnnihilator

/-!
# The coefficient reduction from equation (14)

This combines the balance identity with the annihilator specializations of
§7.2 of `docs/research/step2_c2c3_proof.md`. The gcd used by
`annihilatorModulus` is Euclidean, so its quotient is only monic up to a unit.
We normalize that polynomial before applying the monic-divisor reductions.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3Equation14Reduction

open Polynomial UpperBound.Step2Cyclic C3RigidityBalance C3RigidityAnnihilator
open scoped Classical

variable {K : Type*} [Field K]

/-- The literal annihilator modulus divides the original modulus. -/
theorem modulus_dvd (m : K[X]) (hm : m.Monic) (g : D m) :
    annihilatorModulus m hm g ∣ m :=
  EuclideanDomain.div_dvd_of_dvd (EuclideanDomain.gcd_dvd_left _ _)

/-- The annihilator modulus is nonzero even when `g` vanishes. -/
theorem modulus_ne_zero (m : K[X]) (hm : m.Monic) (g : D m) :
    annihilatorModulus m hm g ≠ 0 :=
  ne_zero_of_dvd_ne_zero hm.ne_zero (modulus_dvd m hm g)

/-- For a nonzero constant, the Euclidean gcd retains that constant's scale.
Thus the literal modulus need not be monic, even when its degree is four. -/
theorem modulus_of_constant (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (c : K) (hc : c ≠ 0) :
    annihilatorModulus m hm (AdjoinRoot.mk m (C c)) = m * C c⁻¹ := by
  have hsmall : (C c : K[X]).degree < m.degree :=
    degree_lt_degree (by simp [hd])
  have hrep : representative m hm (AdjoinRoot.mk m (C c)) = C c :=
    (modByMonic_eq_self_iff hm).mpr hsmall
  change m / EuclideanDomain.gcd m (representative m hm (AdjoinRoot.mk m (C c))) = _
  rw [hrep, EuclideanDomain.gcd_val, (mod_eq_self_iff hm.ne_zero).mpr hsmall,
    EuclideanDomain.gcd_eq_left.mpr ((isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)).dvd),
    div_C]

/-- This pinpoints why the monic normalization below is necessary. -/
theorem modulus_constant_monic_iff (m : K[X]) (hm : m.Monic)
    (hd : m.natDegree = 4) (c : K) (hc : c ≠ 0) :
    (annihilatorModulus m hm (AdjoinRoot.mk m (C c))).Monic ↔ c = 1 := by
  rw [Monic, modulus_of_constant m hm hd c hc, leadingCoeff_mul,
    hm.leadingCoeff, leadingCoeff_C, one_mul, inv_eq_one]

/-- The monic generator of the same annihilator ideal. -/
def monicModulus (m : K[X]) (hm : m.Monic) (g : D m) : K[X] :=
  normalize (annihilatorModulus m hm g)

theorem monicModulus_monic (m : K[X]) (hm : m.Monic) (g : D m) :
    (monicModulus m hm g).Monic := by
  classical
  exact monic_normalize (modulus_ne_zero m hm g)

theorem monicModulus_dvd (m : K[X]) (hm : m.Monic) (g : D m) :
    monicModulus m hm g ∣ m :=
  normalize_dvd_iff.mpr (modulus_dvd m hm g)

theorem monicModulus_dvd_modulus (m : K[X]) (hm : m.Monic) (g : D m) :
    monicModulus m hm g ∣ annihilatorModulus m hm g :=
  normalize_dvd_iff.mpr dvd_rfl

theorem monicModulus_natDegree (m : K[X]) (hm : m.Monic) (g : D m) :
    (monicModulus m hm g).natDegree = (annihilatorModulus m hm g).natDegree := by
  classical
  exact natDegree_normalize (p := annihilatorModulus m hm g)

/-- A monic quartic annihilator divisor is the whole modulus. -/
theorem monicModulus_eq_of_degree_four (m : K[X]) (hm : m.Monic)
    (hd : m.natDegree = 4) (g : D m)
    (hn : (monicModulus m hm g).natDegree = 4) : monicModulus m hm g = m :=
  (eq_of_monic_of_dvd_of_natDegree_le (monicModulus_monic m hm g) hm
    (monicModulus_dvd m hm g) (by omega)).symm

/-- Both constructions of the projection have the same action on representatives. -/
theorem projection_eq_quotient (m : K[X]) (hm : m.Monic) (g u : D m) :
    annihilatorProjection m hm g u =
      quotient m (annihilatorModulus m hm g) (modulus_dvd m hm g) u := by
  conv_lhs => rw [← mk_representative m hm u]
  rw [annihilatorProjection_mk, ← quotient_mk m _ (modulus_dvd m hm g),
    mk_representative]

/-- Projection to any further divisor commutes with the canonical projection. -/
theorem quotient_projection (m : K[X]) (hm : m.Monic) (g : D m)
    (q : K[X]) (hqm : q ∣ m) (hqa : q ∣ annihilatorModulus m hm g) (u : D m) :
    quotient (annihilatorModulus m hm g) q hqa (annihilatorProjection m hm g u) =
      quotient m q hqm u := by
  conv_lhs => rw [← mk_representative m hm u]
  rw [annihilatorProjection_mk, quotient_mk, ← quotient_mk m q hqm,
    mk_representative]

@[simp] theorem quotient_root (m q : K[X]) (hqm : q ∣ m) :
    quotient m q hqm (AdjoinRoot.root m) = AdjoinRoot.root q := by
  simpa only [AdjoinRoot.mk_X] using quotient_mk m q hqm X

@[simp] theorem quotient_self (m : K[X]) (hm : m.Monic) (u : D m) :
    quotient m m dvd_rfl u = u := by
  conv_lhs => rw [← mk_representative m hm u]
  rw [quotient_mk, mk_representative]

/-- The degree-two row in the coordinate encoding used by the full-ideal lemma. -/
theorem encode_quadratic (m : K[X]) (a b c : K) :
    encode m ![a, b, c, 0] = AdjoinRoot.mk m (C a + C b * X + C c * X ^ 2) := by
  simp [encode, ofFn_eq_sum_monomial, Fin.sum_univ_succ,
    ← C_mul_X_pow_eq_monomial, add_assoc]

/-- A unit cyclic generator gives a vector whose first moment is one. -/
theorem exists_moment_one (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (x : (D m)ˣ) : ∃ v : D m, moment m hm (↑x) v = 1 :=
  ⟨divided m x (X ^ 3),
    (divided_first_moment m hm hd x (X ^ 3) (by simp)).trans
      (Polynomial.coeff_X_pow_self (R := K) 3)⟩

section Reduction

variable [CharZero K]

/-- Equation (15) may be passed from the literal annihilator modulus to any
divisor, in particular its monic normalization. -/
theorem equation14_to15_divisor (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (g : D m) (q : K[X]) (hqm : q ∣ m) (hqa : q ∣ annihilatorModulus m hm g)
    (l σ σ₁ : D m →ₗ[K] K) (β γ k : K)
    (h14 : ∀ u : (D m)ˣ,
      pairing m hm (g * u.inv) (rigidityRow m l σ σ₁ β γ u.val) = k) (u : D m) :
    quotient m q hqm (rigidityRow m l σ σ₁ β γ 1) * quotient m q hqm u =
      AdjoinRoot.mk q (C (l u) + C (β * σ u + γ * σ₁ u) * X +
        C (γ * σ u) * X ^ 2) := by
  simpa only [map_mul, map_add, map_smul, map_one, map_pow,
    quotient_projection m hm g q hqm hqa, quotient_root,
    AdjoinRoot.mk_C, AdjoinRoot.mk_X, Algebra.smul_def, mul_one,
    ← AdjoinRoot.algebraMap_eq, AlgHom.commutes] using
    congrArg (quotient (annihilatorModulus m hm g) q hqa)
      (equation14_to15_polynomial m hm hd g l σ σ₁ β γ k h14 u)

/-- The full-ideal case uses nondegeneracy and one nonzero first moment. -/
theorem equation14_full_reduction (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (g : D m) (hfull : m ∣ annihilatorModulus m hm g) (x : (D m)ˣ)
    (l : D m →ₗ[K] K) (β γ k : K)
    (h14 : ∀ u : (D m)ˣ,
      pairing m hm (g * u.inv)
        (rigidityRow m l (moment m hm (↑x)) (moment m hm (Lz m (↑x))) β γ u.val) = k) :
    β = 0 ∧ γ = 0 := by
  obtain ⟨v, hv⟩ := exists_moment_one m hm hd x
  apply C3RankOneRigidity.full_ideal_reduction m hm hd
    (rigidityRow m l (moment m hm (↑x)) (moment m hm (Lz m (↑x))) β γ 1)
    l (moment m hm (↑x)) (moment m hm (Lz m (↑x))) β γ _ v
    (hv.trans_ne one_ne_zero)
  intro u
  simpa only [quotient_self m hm, encode_quadratic] using
    equation14_to15_divisor m hm hd g m dvd_rfl hfull l
      (moment m hm (↑x)) (moment m hm (Lz m (↑x))) β γ k h14 u

/-- Equation (14) on all units eliminates both higher coefficients whenever
the annihilator quotient has degree at least two, including repeated roots. -/
theorem equation14_reduction (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (g : D m) (x : (D m)ˣ) (l : D m →ₗ[K] K) (β γ k : K)
    (hn : 2 ≤ (annihilatorModulus m hm g).natDegree)
    (h14 : ∀ u : (D m)ˣ,
      pairing m hm (g * u.inv)
        (rigidityRow m l (moment m hm (↑x)) (moment m hm (Lz m (↑x))) β γ u.val) = k) :
    β = 0 ∧ γ = 0 := by
  let q := monicModulus m hm g
  have hqm : q ∣ m := monicModulus_dvd m hm g
  have hqa : q ∣ annihilatorModulus m hm g := monicModulus_dvd_modulus m hm g
  have hq : q.Monic := monicModulus_monic m hm g
  have hlow : 2 ≤ q.natDegree := (monicModulus_natDegree m hm g).symm ▸ hn
  have hupp : q.natDegree ≤ 4 := hd ▸ natDegree_le_of_dvd hqm hm.ne_zero
  by_cases hfour : q.natDegree = 4
  · have heq : q = m := monicModulus_eq_of_degree_four m hm hd g hfour
    exact equation14_full_reduction m hm hd g ((dvd_of_eq heq.symm).trans hqa)
      x l β γ k h14
  · exact equation15_reduction m hm hd q hq (by omega) hqm x
      (quotient m q hqm
        (rigidityRow m l (moment m hm (↑x)) (moment m hm (Lz m (↑x))) β γ 1))
      l β γ (equation14_to15_divisor m hm hd g q hqm hqa l
        (moment m hm (↑x)) (moment m hm (Lz m (↑x))) β γ k h14)

/-- The same reduction with the two moment identifications supplied explicitly. -/
theorem equation14_reduction_of_moments (m : K[X]) (hm : m.Monic)
    (hd : m.natDegree = 4) (g : D m) (x : (D m)ˣ)
    (l σ σ₁ : D m →ₗ[K] K) (β γ k : K)
    (hσ : σ = moment m hm (↑x)) (hσ₁ : σ₁ = moment m hm (Lz m (↑x)))
    (hn : 2 ≤ (annihilatorModulus m hm g).natDegree)
    (h14 : ∀ u : (D m)ˣ,
      pairing m hm (g * u.inv) (rigidityRow m l σ σ₁ β γ u.val) = k) :
    β = 0 ∧ γ = 0 := by
  subst σ σ₁
  exact equation14_reduction m hm hd g x l β γ k hn h14

end Reduction

end Maxrank444.C3Equation14Reduction
