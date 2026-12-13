module

public import Maxrank444.Closure.C3RigidityCompression

/-!
# Restricted independence in the one-dimensional ideal case

Section 7.3 of `docs/research/step2_c2c3_proof.md`, checked against
`docs/research/step2_audit.md`. The witnesses are `1/x` and `z²/x`.
The algebra is the actual quartic quotient, including repeated roots.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3RestrictedIndependence

open Polynomial UpperBound.Step2Cyclic
open scoped Classical

variable {K : Type*} [Field K]

/-- Evaluation at the supporting eigenvalue, after translating it to zero. -/
def evaluationZero (m : K[X]) (h0 : m.eval 0 = 0) : D m →ₐ[K] K :=
  AdjoinRoot.liftAlgHom m (Algebra.ofId K K) 0
    (by simpa [← coeff_zero_eq_eval_zero] using h0)

@[simp] theorem evaluationZero_mk (m : K[X]) (h0 : m.eval 0 = 0) (p : K[X]) :
    evaluationZero m h0 (AdjoinRoot.mk m p) = p.eval 0 := by
  simp [evaluationZero, AdjoinRoot.liftAlgHom_mk, ← coeff_zero_eq_eval_zero]

@[simp] theorem evaluationZero_root (m : K[X]) (h0 : m.eval 0 = 0) :
    evaluationZero m h0 (AdjoinRoot.root m) = 0 :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- Evaluation agrees with the constant coefficient of the chosen representative. -/
theorem evaluationZero_representative (m : K[X]) (hm : m.Monic)
    (h0 : m.eval 0 = 0) (u : D m) :
    evaluationZero m h0 u = (representative m hm u).coeff 0 := by
  simpa only [evaluationZero_mk, ← coeff_zero_eq_eval_zero] using
    congrArg (evaluationZero m h0) (mk_representative m hm u).symm

/-- The moment row, with the variable in the first slot. -/
def moment (m : K[X]) (hm : m.Monic) (v : D m) : D m →ₗ[K] K :=
  (φ m hm).comp (LinearMap.mulRight K v)

@[simp] theorem moment_apply (m : K[X]) (hm : m.Monic) (v u : D m) :
    moment m hm v u = φ m hm (u * v) := rfl

/-- The hyperplane `σ = φ(ux) = 0`. -/
abbrev sigmaKernel (m : K[X]) (hm : m.Monic) (x : (D m)ˣ) :=
  LinearMap.ker (moment m hm (↑x))

/-- `σ₁` restricted to `σ = 0`. -/
def restrictedSigmaOne (m : K[X]) (hm : m.Monic) (x : (D m)ˣ) :
    sigmaKernel m hm x →ₗ[K] K :=
  (moment m hm (Lz m (↑x))).comp (sigmaKernel m hm x).subtype

/-- `u(0)` restricted to the same hyperplane. -/
def restrictedEvaluation (m : K[X]) (hm : m.Monic) (h0 : m.eval 0 = 0)
    (x : (D m)ˣ) : sigmaKernel m hm x →ₗ[K] K :=
  (evaluationZero m h0).toLinearMap.comp (sigmaKernel m hm x).subtype

private theorem top_mk (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (p : K[X]) (hp : p.natDegree < 4) :
    φ m hm (AdjoinRoot.mk m p) = p.coeff 3 := by
  change (p %ₘ m).coeff 3 = p.coeff 3
  rw [(modByMonic_eq_self_iff hm).mpr (degree_lt_degree (by omega))]

/-- A polynomial of degree at most two, divided by `x`, lies on `σ = 0`. -/
theorem divided_mem_sigmaKernel (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (x : (D m)ˣ) (p : K[X]) (hp : p.natDegree < 3) :
    (↑(x⁻¹) : D m) * AdjoinRoot.mk m p ∈ sigmaKernel m hm x := by
  change φ m hm ((↑(x⁻¹) : D m) * AdjoinRoot.mk m p * ↑x) = 0
  simp only [mul_right_comm _ _ (↑x : D m), Units.inv_mul, one_mul]
  rw [top_mk m hm hd p (by omega), coeff_eq_zero_of_natDegree_lt hp]

/-- The unit `1/x` on the hyperplane. -/
def inversePoint (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (x : (D m)ˣ) : sigmaKernel m hm x :=
  ⟨↑(x⁻¹), by simpa using divided_mem_sigmaKernel m hm hd x 1 (by simp)⟩

/-- The second witness, `z²/x`, on the hyperplane. -/
def quadraticPoint (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (x : (D m)ˣ) : sigmaKernel m hm x :=
  ⟨(↑(x⁻¹) : D m) * AdjoinRoot.mk m (X ^ 2),
    divided_mem_sigmaKernel m hm hd x (X ^ 2) (by simp)⟩

theorem restrictedSigmaOne_inversePoint (m : K[X]) (hm : m.Monic)
    (hd : m.natDegree = 4) (x : (D m)ˣ) :
    restrictedSigmaOne m hm x (inversePoint m hm hd x) = 0 := by
  change φ m hm ((↑(x⁻¹) : D m) * (AdjoinRoot.root m * ↑x)) = 0
  rw [mul_comm (AdjoinRoot.root m) (↑x), ← mul_assoc, Units.inv_mul, one_mul]
  simpa [coeff_X] using top_mk m hm hd X (by simp)

theorem restrictedSigmaOne_quadraticPoint (m : K[X]) (hm : m.Monic)
    (hd : m.natDegree = 4) (x : (D m)ˣ) :
    restrictedSigmaOne m hm x (quadraticPoint m hm hd x) = 1 := by
  change φ m hm (((↑(x⁻¹) : D m) * AdjoinRoot.mk m (X ^ 2)) *
    (AdjoinRoot.root m * ↑x)) = 1
  have hmul : ((↑(x⁻¹) : D m) * AdjoinRoot.mk m (X ^ 2)) *
      (AdjoinRoot.root m * ↑x) = AdjoinRoot.mk m (X ^ 3) := by
    calc
      _ = ((↑(x⁻¹) : D m) * ↑x) *
          (AdjoinRoot.mk m (X ^ 2) * AdjoinRoot.root m) := by ring
      _ = AdjoinRoot.mk m (X ^ 3) := by
        rw [Units.inv_mul, one_mul, ← AdjoinRoot.mk_X, ← map_mul, ← pow_succ]
  rw [hmul, top_mk m hm hd (X ^ 3) (by simp)]
  simp

theorem restrictedEvaluation_quadraticPoint (m : K[X]) (hm : m.Monic)
    (hd : m.natDegree = 4) (h0 : m.eval 0 = 0) (x : (D m)ˣ) :
    restrictedEvaluation m hm h0 x (quadraticPoint m hm hd x) = 0 := by
  change evaluationZero m h0 ((↑(x⁻¹) : D m) * AdjoinRoot.mk m (X ^ 2)) = 0
  simp

theorem restrictedEvaluation_inversePoint_ne_zero (m : K[X]) (hm : m.Monic)
    (hd : m.natDegree = 4) (h0 : m.eval 0 = 0) (x : (D m)ˣ) :
    restrictedEvaluation m hm h0 x (inversePoint m hm hd x) ≠ 0 := by
  exact ((x⁻¹).isUnit.map (evaluationZero m h0).toMonoidHom).ne_zero

/-- The two forms in §7.3 are independent after restriction to `σ = 0`.
Evaluating at `z²/x` first kills the coefficient of `σ₁`; evaluating at
`1/x` then kills the coefficient of `u(0)`. -/
theorem restricted_independent (m : K[X]) (hm : m.Monic)
    (hd : m.natDegree = 4) (h0 : m.eval 0 = 0) (x : (D m)ˣ) :
    LinearIndependent K ![restrictedSigmaOne m hm x, restrictedEvaluation m hm h0 x] := by
  apply linearIndependent_fin2.mpr
  constructor
  · intro hz
    exact restrictedEvaluation_inversePoint_ne_zero m hm hd h0 x
      (LinearMap.congr_fun hz (inversePoint m hm hd x))
  · intro a ha
    have he := LinearMap.congr_fun ha (quadraticPoint m hm hd x)
    simp [restrictedEvaluation_quadraticPoint, restrictedSigmaOne_quadraticPoint] at he

section Density

variable [IsAlgClosed K]

omit [IsAlgClosed K] in
private theorem unit_of_coprime (m p : K[X]) (h : IsCoprime m p) :
    IsUnit (AdjoinRoot.mk m p) := by
  obtain ⟨a, b, hab⟩ := h
  have he := congrArg (AdjoinRoot.mk m) hab
  simp only [map_add, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add, map_one] at he
  exact isUnit_iff_exists_inv'.mpr ⟨AdjoinRoot.mk m b, he⟩

/-- A scalar translate of a residue is a unit away from finitely many scalars.
The excluded scalars are the negatives of its values at roots of `m`;
root multiplicities do not change the argument. -/
theorem eventually_unit_scalar_translate (m : K[X]) (hm : m.Monic) (p : K[X]) :
    ∀ᶠ t : K in Filter.cofinite,
      IsUnit (AdjoinRoot.mk m (p + C t)) := by
  have hf : ((fun z : K ↦ -p.eval z) '' {z : K | m.IsRoot z}).Finite :=
    (finite_setOfPred_isRoot hm.ne_zero).image _
  filter_upwards [hf.eventually_cofinite_notMem] with t ht
  apply unit_of_coprime
  apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K m (p + C t)).mpr
  intro z
  by_cases hz : m.eval z ≠ 0
  · exact Or.inl (by simpa using hz)
  · right
    have hn : t ≠ -p.eval z := by
      intro he
      exact ht ⟨z, not_ne_iff.mp hz, he.symm⟩
    intro he
    apply hn
    have he' : p.eval z + t = 0 := by simpa using he
    linear_combination he'

/-- Every line in direction `1/x` consists of units away from finitely
many parameters. This is the algebraic density used in §7.3. -/
theorem eventually_unit_inverse_line (m : K[X]) (hm : m.Monic)
    (x : (D m)ˣ) (u : D m) :
    ∀ᶠ t : K in Filter.cofinite, IsUnit (u + t • (↑(x⁻¹) : D m)) := by
  filter_upwards [eventually_unit_scalar_translate m hm
    (representative m hm (↑x * u))] with t ht
  have he : (↑(x⁻¹) : D m) *
      AdjoinRoot.mk m (representative m hm (↑x * u) + C t) =
      u + t • (↑(x⁻¹) : D m) := by
    simp [map_add, mk_representative, AdjoinRoot.mk_C, Algebra.smul_def,
      mul_add, mul_assoc, mul_comm]
  rw [← he]
  exact (x⁻¹).isUnit.mul ht

omit [IsAlgClosed K] in
/-- The inverse direction stays inside `σ = 0`. -/
theorem inverse_line_mem (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (x : (D m)ˣ) (u : sigmaKernel m hm x) (t : K) :
    (↑u : D m) + t • (↑(x⁻¹) : D m) ∈ sigmaKernel m hm x :=
  (sigmaKernel m hm x).add_mem u.property
    ((sigmaKernel m hm x).smul_mem t (inversePoint m hm hd x).property)

/-- A linear functional vanishing on the units of `σ = 0` vanishes on
the whole hyperplane. The dense lines have direction `1/x`. -/
theorem linear_zero_of_units (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (x : (D m)ˣ) (l : sigmaKernel m hm x →ₗ[K] K)
    (h : ∀ u : sigmaKernel m hm x, IsUnit (u : D m) → l u = 0) : l = 0 := by
  have hi : l (inversePoint m hm hd x) = 0 := h _ (x⁻¹).isUnit
  ext u
  obtain ⟨t, ht⟩ := (eventually_unit_inverse_line m hm x (↑u)).exists
  have he := h (u + t • inversePoint m hm hd x) ht
  simpa [map_add, map_smul, hi] using he

end Density

/-- Instantiation of `sigma_zero_coefficients` with the actual restricted
cyclic-algebra forms. The comparison only needs to hold at units. -/
theorem coefficients_of_unit_comparison [IsAlgClosed K]
    (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (h0 : m.eval 0 = 0) (x : (D m)ˣ) (β γ t α δ k : K) (hk : k ≠ 0)
    (h : ∀ u : sigmaKernel m hm x, IsUnit (u : D m) →
      (β + γ * t) * restrictedSigmaOne m hm x u +
        (γ * α * δ / k) * restrictedEvaluation m hm h0 x u = 0) :
    β = -(γ * t) ∧ γ * α * δ = 0 := by
  have hlin := linear_zero_of_units m hm hd x
    ((β + γ * t) • restrictedSigmaOne m hm x +
      (γ * α * δ / k) • restrictedEvaluation m hm h0 x) h
  exact C3RigidityCompression.sigma_zero_coefficients
    (restrictedSigmaOne m hm x) (restrictedEvaluation m hm h0 x)
    (restricted_independent m hm hd h0 x) β γ t α δ k hk
    (fun u ↦ LinearMap.congr_fun hlin u)

/-- The comparison as it occurs in (13), before substituting `τ = k/u(0)`.
It yields both coefficient conclusions without assuming the comparison
away from the units or any independence statement. -/
theorem coefficients_of_unit_tau_comparison [IsAlgClosed K]
    (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (h0 : m.eval 0 = 0) (x : (D m)ˣ) (β γ t α δ k : K) (hk : k ≠ 0)
    (τ : sigmaKernel m hm x → K)
    (hτ : ∀ u : sigmaKernel m hm x, IsUnit (u : D m) →
      τ u = k / restrictedEvaluation m hm h0 x u)
    (h : ∀ u : sigmaKernel m hm x, IsUnit (u : D m) →
      (β + γ * t) * restrictedSigmaOne m hm x u + γ * α * δ / τ u = 0) :
    β = -(γ * t) ∧ γ * α * δ = 0 := by
  apply coefficients_of_unit_comparison m hm hd h0 x β γ t α δ k hk
  intro u hu
  have he := h u hu
  rw [hτ u hu, div_div_eq_mul_div] at he
  simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using he

end Maxrank444.C3RestrictedIndependence
