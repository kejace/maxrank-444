module

public import Maxrank444.Closure.C3RankOneRigidity

/-!
# Bilinear balance and the annihilator quotient in Step 2

Exact algebra for the passage from (14) to (15) in §7.2 of
`docs/research/step2_c2c3_proof.md`. The quotient statements do not require
squarefreeness of the quartic modulus.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3RigidityBalance

open Polynomial UpperBound.Step2Cyclic
open scoped BigOperators

section Quotient

variable {R : Type*} [CommRing R]

/-- Equality after multiplication by `g` is equality modulo its annihilator. -/
theorem annihilator_quotient_eq (g a b : R) :
    Ideal.Quotient.mk (Submodule.span R ({g} : Set R)).annihilator a =
      Ideal.Quotient.mk (Submodule.span R ({g} : Set R)).annihilator b ↔
        g * a = g * b := by
  rw [Ideal.Quotient.eq, Submodule.mem_annihilator_span_singleton]
  simp only [smul_eq_mul, mul_sub, sub_eq_zero, mul_comm]

/-- Evaluate a balanced identity at one before cancelling `g` in its quotient. -/
theorem balance_descends (g h : R) (T : R → R)
    (hbalance : ∀ u, g * T u = h * u) (u : R) :
    Ideal.Quotient.mk (Submodule.span R ({g} : Set R)).annihilator (T 1) *
        Ideal.Quotient.mk (Submodule.span R ({g} : Set R)).annihilator u =
      Ideal.Quotient.mk (Submodule.span R ({g} : Set R)).annihilator (T u) := by
  rw [← map_mul, annihilator_quotient_eq]
  calc
    g * (T 1 * u) = (g * T 1) * u := (mul_assoc _ _ _).symm
    _ = h * u := by rw [hbalance 1, mul_one]
    _ = g * T u := (hbalance u).symm

end Quotient

section Pairing

variable {K : Type*} [Field K]
variable (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)

include hd in
/-- Nondegeneracy turns a scalar row identity into the vector balance identity. -/
theorem vector_balance_of_pairing (g h : D m) (T : D m →ₗ[K] D m)
    (hrow : ∀ w u, pairing m hm w (g * T u) = pairing m hm w (h * u))
    (u : D m) : g * T u = h * u := by
  apply sub_eq_zero.mp
  apply pairing_nondegenerate m hm hd
  intro w
  simpa only [pairing, sub_mul, mul_sub, map_sub, mul_comm] using sub_eq_zero.mpr (hrow w u)

/-- The right hand side of (15), as a linear map into the quartic algebra. -/
def rigidityRow (l σ σ₁ : D m →ₗ[K] K) (β γ : K) : D m →ₗ[K] D m :=
  l.smulRight 1 + (β • σ + γ • σ₁).smulRight (AdjoinRoot.root m) +
    (γ • σ).smulRight (AdjoinRoot.root m ^ 2)

@[simp] theorem rigidityRow_apply (l σ σ₁ : D m →ₗ[K] K) (β γ : K) (u : D m) :
    rigidityRow m l σ σ₁ β γ u =
      l u • (1 : D m) + (β * σ u + γ * σ₁ u) • AdjoinRoot.root m +
        (γ * σ u) • AdjoinRoot.root m ^ 2 := rfl

include hd in
/-- Equation (15) in the actual annihilator quotient, following a balanced row. -/
theorem equation15_of_balanced_row (g h : D m) (l σ σ₁ : D m →ₗ[K] K) (β γ : K)
    (hrow : ∀ w u, pairing m hm w (g * rigidityRow m l σ σ₁ β γ u) =
      pairing m hm w (h * u)) (u : D m) :
    Ideal.Quotient.mk (Submodule.span (D m) ({g} : Set (D m))).annihilator
        (rigidityRow m l σ σ₁ β γ 1) *
      Ideal.Quotient.mk (Submodule.span (D m) ({g} : Set (D m))).annihilator u =
    Ideal.Quotient.mk (Submodule.span (D m) ({g} : Set (D m))).annihilator
      (rigidityRow m l σ σ₁ β γ u) :=
  balance_descends g h _ (vector_balance_of_pairing m hm hd g h _ hrow) u

end Pairing

section InverseRows

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

/-- Clearing the scalar denominator in the inverse-pair hypothesis. -/
theorem inverse_row_numerator (B : R →ₗ[K] R →ₗ[K] K)
    (hB : ∀ u : Rˣ, B u.inv u.val = B 1 1)
    (a N : R) (s : K) (hs : s ≠ 0) (hN : a * N = s • (1 : R)) :
    B N a = s * B 1 1 := by
  have hu : IsUnit a := isUnit_iff_exists_inv.mpr ⟨s⁻¹ • N, by
    rw [mul_smul_comm, hN, smul_smul, inv_mul_cancel₀ hs, one_smul]⟩
  obtain ⟨u, rfl⟩ := hu
  have he : N = s • u.inv := by
    calc
      N = (u.val * N) * u.inv := by simp [mul_comm]
      _ = s • u.inv := by rw [hN, smul_mul_assoc, one_mul]
  simpa only [he, map_smul, LinearMap.smul_apply, smul_eq_mul] using
    congrArg (fun t : K ↦ s * t) (hB u)

/-- A monic quartic evaluated at a scalar. -/
def quarticScalar (c : Fin 4 → K) : K[X] :=
  X ^ 4 + C (c 3) * X ^ 3 + C (c 2) * X ^ 2 + C (c 1) * X + C (c 0)

/-- The denominator-free inverse of `t-a` furnished by a quartic relation. -/
def inverseNumerator (a : R) (c : Fin 4 → K) (t : K) : R :=
  t ^ 3 • (1 : R) + t ^ 2 • (a + c 3 • (1 : R)) +
    t • (a ^ 2 + c 3 • a + c 2 • (1 : R)) +
      (a ^ 3 + c 3 • a ^ 2 + c 2 • a + c 1 • (1 : R))

theorem inverseNumerator_mul (a : R) (c : Fin 4 → K)
    (ha : a ^ 4 + c 3 • a ^ 3 + c 2 • a ^ 2 + c 1 • a + c 0 • (1 : R) = 0)
    (t : K) :
    (t • (1 : R) - a) * inverseNumerator a c t =
      (quarticScalar c).eval t • (1 : R) := by
  simp only [inverseNumerator, quarticScalar, eval_add, eval_mul, eval_pow,
    eval_X, eval_C, Algebra.smul_def, map_pow, map_add, map_mul]
  simp only [Algebra.smul_def, mul_one] at ha
  linear_combination -ha

/-- The cleared inverse identity determines the first three moments of a row.
The argument uses an infinite field, not a separable defining polynomial. -/
theorem inverse_row_moments [Infinite K] (B : R →ₗ[K] R →ₗ[K] K)
    (hB : ∀ u : Rˣ, B u.inv u.val = B 1 1)
    (a : R) (c : Fin 4 → K)
    (ha : a ^ 4 + c 3 • a ^ 3 + c 2 • a ^ 2 + c 1 • a + c 0 • (1 : R) = 0) :
    B a 1 = B 1 a ∧ B (a ^ 2) 1 = B a a ∧ B (a ^ 3) 1 = B (a ^ 2) a := by
  let p := quarticScalar c
  let F : K[X] :=
    (X ^ 3 * C (B 1 1) + X ^ 2 * C (B a 1 + c 3 * B 1 1) +
      X * C (B (a ^ 2) 1 + c 3 * B a 1 + c 2 * B 1 1) +
      C (B (a ^ 3) 1 + c 3 * B (a ^ 2) 1 + c 2 * B a 1 + c 1 * B 1 1)) * X -
    (X ^ 3 * C (B 1 a) + X ^ 2 * C (B a a + c 3 * B 1 a) +
      X * C (B (a ^ 2) a + c 3 * B a a + c 2 * B 1 a) +
      C (B (a ^ 3) a + c 3 * B (a ^ 2) a + c 2 * B a a + c 1 * B 1 a)) -
    C (B 1 1) * p
  have hp : p ≠ 0 := by
    intro h
    have he := congrArg (fun q : K[X] ↦ q.coeff 4) h
    simp [p, quarticScalar] at he
  have hF : F = 0 := by
    apply eq_zero_of_infinite_isRoot
    apply ((finite_setOfPred_isRoot hp).infinite_compl).mono
    intro t ht
    have ht' : p.eval t ≠ 0 := ht
    have he := inverse_row_numerator B hB (t • (1 : R) - a)
      (inverseNumerator a c t) (p.eval t) ht' (inverseNumerator_mul a c ha t)
    simp only [inverseNumerator, map_add, map_sub, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at he
    change F.eval t = 0
    simp only [F, eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_C]
    linear_combination he
  have h₃ := congrArg (fun q : K[X] ↦ q.coeff 3) hF
  have h₂ := congrArg (fun q : K[X] ↦ q.coeff 2) hF
  have h₁ := congrArg (fun q : K[X] ↦ q.coeff 1) hF
  simp [F, p, quarticScalar, mul_add, ← mul_assoc, coeff_mul_C] at h₃ h₂ h₁
  simp only [← C_mul] at h₃ h₂ h₁
  norm_num only [coeff_C_mul_X_pow] at h₃ h₂ h₁
  simp only [ite_true, ite_false] at h₃ h₂ h₁
  refine ⟨?_, ?_, ?_⟩
  · linear_combination h₃
  · linear_combination h₂ - c 3 * h₃
  · linear_combination h₁ - c 3 * h₂ + (c 3 ^ 2 - c 2) * h₃

/-- Coefficient expansion of a monic quartic, with no condition on its roots. -/
theorem quartic_expansion (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4) :
    m = quarticScalar (fun i : Fin 4 ↦ m.coeff i) := by
  classical
  calc
    m = X ^ 4 + ofFn 4 (fun i : Fin 4 ↦ m.coeff i) := modulus_expansion m hm hd
    _ = quarticScalar (fun i : Fin 4 ↦ m.coeff i) := by
      change X ^ 4 + ofFn 4 (fun i : Fin 4 ↦ m.coeff i) =
        X ^ 4 + C (m.coeff 3) * X ^ 3 + C (m.coeff 2) * X ^ 2 +
          C (m.coeff 1) * X + C (m.coeff 0)
      simp only [ofFn_eq_sum_monomial, Fin.sum_univ_succ,
        ← C_mul_X_pow_eq_monomial]
      simp only [Fin.val_zero, Fin.val_succ, pow_zero, mul_one]
      ring

/-- Cayley--Hamilton supplies the required quartic relation for every element
of a four-dimensional algebra, including nonunits and nilpotent elements. -/
theorem inverse_row_all_moments [Infinite K] [FiniteDimensional K R]
    (hd : Module.finrank K R = 4) (B : R →ₗ[K] R →ₗ[K] K)
    (hB : ∀ u : Rˣ, B u.inv u.val = B 1 1) (a : R) :
    B a 1 = B 1 a ∧ B (a ^ 2) 1 = B a a ∧ B (a ^ 3) 1 = B (a ^ 2) a := by
  let p := (Algebra.lmul K R a).charpoly
  have hp : p.natDegree = 4 := (LinearMap.charpoly_natDegree _).trans hd
  have he := Algebra.aeval_self_charpoly_lmul (R := K) a
  change (aeval a) p = 0 at he
  rw [quartic_expansion p (LinearMap.charpoly_monic _) hp] at he
  apply inverse_row_moments B hB a (fun i : Fin 4 ↦ p.coeff i)
  simpa [quarticScalar, Algebra.smul_def] using he

end InverseRows

section Polarization

variable {K : Type*} [Field K]
variable (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)

/-- The ordinary power expansion in the fixed quartic coordinates. -/
theorem encode_power_sum (v : Vec K) :
    encode m v = ∑ i : Fin 4, v i • AdjoinRoot.root m ^ i.val := by
  simp [encode, ofFn_eq_sum_monomial, ← C_mul_X_pow_eq_monomial,
    Algebra.smul_def, AdjoinRoot.mk_X]

include hm hd in
/-- The quartic relation satisfied by the cyclic generator. -/
theorem root_quartic :
    AdjoinRoot.root m ^ 4 + m.coeff 3 • AdjoinRoot.root m ^ 3 +
      m.coeff 2 • AdjoinRoot.root m ^ 2 + m.coeff 1 • AdjoinRoot.root m +
        m.coeff 0 • (1 : D m) = 0 := by
  have he : AdjoinRoot.mk m (quarticScalar (fun i : Fin 4 ↦ m.coeff i)) = 0 := by
    rw [← quartic_expansion m hm hd, AdjoinRoot.mk_self]
  simpa [quarticScalar, Algebra.smul_def, AdjoinRoot.mk_X] using he

variable [CharZero K]

include hm hd in
/-- A bilinear row with zero quadratic and cubic diagonals vanishes on a
monogenic quartic algebra. This is the polarization part of the row observation. -/
theorem row_zero_of_diagonals (E : D m →ₗ[K] D m →ₗ[K] K)
    (hunit : ∀ a, E 1 a = 0) (hquad : ∀ a, E a a = 0)
    (hcub : ∀ a, E (a ^ 2) a = 0) : E = 0 := by
  let z := AdjoinRoot.root m
  have hskew (a b : D m) : E a b = - E b a := by
    have he := hquad (a + b)
    simp only [map_add, LinearMap.add_apply, hquad] at he
    linear_combination he
  have hone (a : D m) : E a 1 = 0 := by rw [hskew, hunit, neg_zero]
  have h₂ : E (z ^ 2) z = 0 := hcub z
  have h₄₂ : E (z ^ 4) (z ^ 2) = 0 := by
    convert hcub (z ^ 2) using 1
    congr 2
    ring
  have hplus := hcub (z + z ^ 2)
  have hminus := hcub (z - z ^ 2)
  rw [show (z + z ^ 2) ^ 2 = z ^ 2 + z ^ 3 + z ^ 3 + z ^ 4 by ring] at hplus
  rw [show (z - z ^ 2) ^ 2 = z ^ 2 - z ^ 3 - z ^ 3 + z ^ 4 by ring] at hminus
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
    hquad, h₂, h₄₂] at hplus hminus
  have h₃ : E (z ^ 3) z = 0 := by linear_combination (hplus - hminus) / 4
  have h₄ : E (z ^ 4) z = 0 := by
    have he := congrArg (fun a : D m ↦ E a z) (root_quartic m hm hd)
    simp only [map_zero, LinearMap.zero_apply] at he
    change E (z ^ 4 + m.coeff 3 • z ^ 3 + m.coeff 2 • z ^ 2 +
      m.coeff 1 • z + m.coeff 0 • (1 : D m)) z = 0 at he
    simpa only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      map_zero, h₃, h₂, hquad, hunit, smul_zero, add_zero] using he
  have h₃₂ : E (z ^ 3) (z ^ 2) = 0 := by
    linear_combination (hplus + hminus - 2 * h₄) / 4
  have h₁₂ : E z (z ^ 2) = 0 := by rw [hskew, h₂, neg_zero]
  have h₁₃ : E z (z ^ 3) = 0 := by rw [hskew, h₃, neg_zero]
  have h₂₃ : E (z ^ 2) (z ^ 3) = 0 := by rw [hskew, h₃₂, neg_zero]
  have hbasis (i j : Fin 4) : E (z ^ i.val) (z ^ j.val) = 0 := by
    fin_cases i <;> fin_cases j <;>
      simp [hunit, hone, hquad, h₂, h₃, h₃₂, h₁₂, h₁₃, h₂₃]
  dsimp only [z] at hbasis
  ext a b
  obtain ⟨v, rfl⟩ := encode_surjective m hm hd a
  obtain ⟨w, rfl⟩ := encode_surjective m hm hd b
  simp [encode_power_sum, map_sum, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply, hbasis]

end Polarization



section RowObservation

variable {K : Type*} [Field K] [CharZero K]
variable (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)

include hm hd

/-- The degree-one bilinear row observation of §4.2. Constancy on inverse
pairs forces a multiplication pairing, even for a nonreduced quartic algebra.
Here exact inverse numerators and polarization replace the minor argument. -/
theorem inverse_row_factors (B : D m →ₗ[K] D m →ₗ[K] K)
    (hB : ∀ u : (D m)ˣ, B u.inv u.val = B 1 1) (w u : D m) :
    B w u = B 1 (w * u) := by
  let e := coordinatesEquiv m hm hd
  let : FiniteDimensional K (D m) := FiniteDimensional.of_injective e.toLinearMap e.injective
  have hdim : Module.finrank K (D m) = 4 := e.finrank_eq.trans (by simp)
  have hmoment := inverse_row_all_moments hdim B hB
  let E := B - (LinearMap.mul K (D m)).compr₂ (B 1)
  have hE (a b : D m) : E a b = B a b - B 1 (a * b) := rfl
  have hunit (a : D m) : E 1 a = 0 := by simp only [hE, one_mul, sub_self]
  have hquad (a : D m) : E a a = 0 := by
    rw [hE, ← pow_two, ← (hmoment a).2.1, (hmoment (a ^ 2)).1, sub_self]
  have hcub (a : D m) : E (a ^ 2) a = 0 := by
    rw [hE, ← pow_succ, ← (hmoment a).2.2, (hmoment (a ^ 3)).1, sub_self]
  have hz := row_zero_of_diagonals m hm hd E hunit hquad hcub
  have he := congrArg (fun F : D m →ₗ[K] D m →ₗ[K] K ↦ F w u) hz
  exact sub_eq_zero.mp (show B w u - B 1 (w * u) = 0 from he)

/-- Symmetric formulation of the bilinear row observation. -/
theorem inverse_row_balanced (B : D m →ₗ[K] D m →ₗ[K] K)
    (hB : ∀ u : (D m)ˣ, B u.inv u.val = B 1 1) (w u : D m) :
    B w u = B (w * u) 1 :=
  (inverse_row_factors m hm hd B hB w u).trans
    (by simpa only [mul_one] using (inverse_row_factors m hm hd B hB (w * u) 1).symm)

/-- The scalar identity (14), with any constant on its right, yields the
vector identity immediately preceding (15). Its multiplier is canonically `T 1`. -/
theorem balance_of_inverse_pairing (g : D m) (T : D m →ₗ[K] D m) (k : K)
    (h14 : ∀ u : (D m)ˣ, pairing m hm (g * u.inv) (T u.val) = k) (u : D m) :
    g * T u = (g * T 1) * u := by
  let B := ((LinearMap.mul K (D m)).compr₂ (φ m hm)).compl₂
    ((LinearMap.mul K (D m) g).comp T)
  have hB (w v : D m) : B w v = pairing m hm w (g * T v) := rfl
  have hk : B 1 1 = k := by simpa [hB, pairing] using h14 1
  have hinv (v : (D m)ˣ) : B v.inv v.val = B 1 1 := by
    rw [hk, hB]
    simpa only [pairing, mul_assoc, mul_left_comm] using h14 v
  apply vector_balance_of_pairing m hm hd g (g * T 1) T
  intro w v
  have he := inverse_row_balanced m hm hd B hinv w v
  simpa only [hB, pairing, mul_assoc, mul_left_comm, mul_comm] using he

/-- Equations (14) and (15), in the literal annihilator ideal quotient. -/
theorem equation14_to15 (g : D m) (l σ σ₁ : D m →ₗ[K] K) (β γ k : K)
    (h14 : ∀ u : (D m)ˣ,
      pairing m hm (g * u.inv) (rigidityRow m l σ σ₁ β γ u.val) = k) (u : D m) :
    Ideal.Quotient.mk (Submodule.span (D m) ({g} : Set (D m))).annihilator
        (rigidityRow m l σ σ₁ β γ 1) *
      Ideal.Quotient.mk (Submodule.span (D m) ({g} : Set (D m))).annihilator u =
    Ideal.Quotient.mk (Submodule.span (D m) ({g} : Set (D m))).annihilator
      (rigidityRow m l σ σ₁ β γ u) :=
  balance_descends g (g * rigidityRow m l σ σ₁ β γ 1) _
    (balance_of_inverse_pairing m hm hd g _ k h14) u

end RowObservation

section PolynomialAnnihilator

variable {K : Type*} [Field K]

local instance polynomialGCD : GCDMonoid K[X] := by
  classical
  exact EuclideanDomain.gcdMonoid _

/-- The annihilator calculation in the polynomial PID, with multiplicities
retained in the quotient modulus. -/
theorem annihilator_polynomial_dvd (m P f : K[X]) (hm : m ≠ 0) :
    m ∣ P * f ↔ m / gcd m P ∣ f := by
  let d := gcd m P
  let q := m / d
  have hd : d ≠ 0 := gcd_ne_zero_of_left hm
  have he : d * q = m := EuclideanDomain.mul_div_cancel' hd (gcd_dvd_left m P)
  calc
    m ∣ P * f ↔ m ∣ d * f := dvd_gcd_mul_iff_dvd_mul.symm
    _ ↔ q ∣ f := by rw [← he, mul_dvd_mul_iff_left hd]

/-- The polynomial modulus of the quotient by `Ann(g)`. -/
def annihilatorModulus (m : K[X]) (hm : m.Monic) (g : D m) : K[X] :=
  m / gcd m (representative m hm g)

/-- The canonical projection to the smaller cyclic algebra. -/
def annihilatorProjection (m : K[X]) (hm : m.Monic) (g : D m) :
    D m →ₐ[K] D (annihilatorModulus m hm g) :=
  AdjoinRoot.algHomOfDvd K m _ (EuclideanDomain.div_dvd_of_dvd (gcd_dvd_left _ _))

@[simp] theorem annihilatorProjection_root (m : K[X]) (hm : m.Monic) (g : D m) :
    annihilatorProjection m hm g (AdjoinRoot.root m) =
      AdjoinRoot.root (annihilatorModulus m hm g) := by
  exact AdjoinRoot.algHomOfDvd_root (R := K) m _ _

@[simp] theorem annihilatorProjection_mk (m : K[X]) (hm : m.Monic) (g : D m)
    (p : K[X]) :
    annihilatorProjection m hm g (AdjoinRoot.mk m p) =
      AdjoinRoot.mk (annihilatorModulus m hm g) p := by
  rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply,
    annihilatorProjection_root, AdjoinRoot.aeval_eq]

/-- The projection has exactly the annihilator kernel; the modulus is not
replaced by its squarefree part. -/
theorem annihilatorProjection_eq_zero_iff (m : K[X]) (hm : m.Monic) (g a : D m) :
    annihilatorProjection m hm g a = 0 ↔ g * a = 0 := by
  nth_rw 1 [← mk_representative m hm a]
  rw [annihilatorProjection_mk, AdjoinRoot.mk_eq_zero]
  change m / gcd m (representative m hm g) ∣ representative m hm a ↔ g * a = 0
  rw [← annihilator_polynomial_dvd m _ _ hm.ne_zero, ← AdjoinRoot.mk_eq_zero]
  simp only [map_mul, mk_representative]

/-- Equality in the smaller polynomial quotient is precisely equality after
multiplication by `g` in the original quartic algebra. -/
theorem annihilatorProjection_eq_iff (m : K[X]) (hm : m.Monic) (g a b : D m) :
    annihilatorProjection m hm g a = annihilatorProjection m hm g b ↔
      g * a = g * b := by
  rw [← sub_eq_zero, ← map_sub, annihilatorProjection_eq_zero_iff, mul_sub, sub_eq_zero]

end PolynomialAnnihilator

section Equation15

variable {K : Type*} [Field K] [CharZero K]
variable (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)

include hd

/-- Equation (15) with the explicit modulus `m / gcd(m, ĝ)` and the canonical
choice `r = projection(T 1)`. The only substantive input is exactly (14).
This is ready for the quadratic and cubic residue reductions of audit P6. -/
theorem equation14_to15_polynomial (g : D m) (l σ σ₁ : D m →ₗ[K] K) (β γ k : K)
    (h14 : ∀ u : (D m)ˣ,
      pairing m hm (g * u.inv) (rigidityRow m l σ σ₁ β γ u.val) = k) (u : D m) :
    annihilatorProjection m hm g (rigidityRow m l σ σ₁ β γ 1) *
        annihilatorProjection m hm g u =
      l u • (1 : D (annihilatorModulus m hm g)) +
        (β * σ u + γ * σ₁ u) • AdjoinRoot.root (annihilatorModulus m hm g) +
        (γ * σ u) • AdjoinRoot.root (annihilatorModulus m hm g) ^ 2 := by
  have he : annihilatorProjection m hm g (rigidityRow m l σ σ₁ β γ 1 * u) =
      annihilatorProjection m hm g (rigidityRow m l σ σ₁ β γ u) := by
    apply (annihilatorProjection_eq_iff m hm g _ _).2
    rw [← mul_assoc]
    exact (balance_of_inverse_pairing m hm hd g _ k h14 u).symm
  simpa only [map_mul, rigidityRow_apply, map_add, map_smul, map_one,
    map_pow, annihilatorProjection_root] using he

end Equation15

end Maxrank444.C3RigidityBalance
