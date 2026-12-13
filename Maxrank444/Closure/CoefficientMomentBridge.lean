module

public import Maxrank444.Closure.CoefficientIdealContainment
public import Maxrank444.Closure.CoefficientAnnihilatorSplit

/-!
# From dense resolvent tests to the annihilator moments

The identities used after generator transfer in §4.2 of
`docs/research/step1_omega_pfaffian.md` are linear polynomial identities in
the perturbing parameter. We extend those identities, without extending the
unit normalization of a resolvent, and then specialize the parameter to `Y`.
This includes nonunit `Y`, as required by audit Part B.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step1Closure.CoefficientMomentBridge

open LinearMap (BilinForm)
open CoefficientProductElimination CoefficientIdealContainment CoefficientAnnihilatorSplit
open Polynomial

variable (m : ℂ[X])

local notation "R" => UpperBound.Step2Cyclic.D m
local notation "z" => AdjoinRoot.root m
local notation "Bφ" => UpperBound.Step1Pfaffian.omegaForm m
local notation "Triple" => R →ₗ[ℂ] R →ₗ[ℂ] R →ₗ[ℂ] ℂ

/-- The linear part of the resolvent tests. Unit normalization is deliberately
absent: it is needed for ideal containment, but not for moment transfer. -/
structure MomentRelations (φ : R →ₗ[ℂ] ℂ) (K : Submodule ℂ R)
    (x k Ax Ak u : R) (S : Triple) : Prop where
  swap12 : ∀ v w y, S v w y = S w v y
  swap23 : ∀ v w y, S v w y = S v y w
  boundary : ∀ v w y, S (z * v) w y - S v (z * w) y =
    φ (u * v) * φ (w * y) - φ (u * w) * φ (v * y)
  vanishes : ∀ Y ∈ (Bφ φ).orthogonal K, S x Ak Y - S k Ax Y = 0

/-- Solvability of the linear polynomial identities is a linear subspace
of the parameter space. This avoids any regularity assumption on `u ↦ T u`. -/
def momentParameters (φ : R →ₗ[ℂ] ℂ) (K : Submodule ℂ R)
    (x k Ax Ak : R) : Submodule ℂ R where
  carrier := {u | ∃ S : Triple, MomentRelations m φ K x k Ax Ak u S}
  zero_mem' := by
    refine ⟨0, ?_⟩
    constructor <;> intros <;> simp
  add_mem' := by
    rintro u v ⟨S, hS⟩ ⟨T, hT⟩
    refine ⟨S + T, ?_⟩
    constructor
    · intro a b c
      simp only [LinearMap.add_apply, hS.swap12 a b c, hT.swap12 a b c]
    · intro a b c
      simp only [LinearMap.add_apply, hS.swap23 a b c, hT.swap23 a b c]
    · intro a b c
      simp only [LinearMap.add_apply, add_mul, map_add]
      linear_combination hS.boundary a b c + hT.boundary a b c
    · intro Y hY
      simp only [LinearMap.add_apply]
      linear_combination hS.vanishes Y hY + hT.vanishes Y hY
  smul_mem' := by
    rintro c u ⟨S, hS⟩
    refine ⟨c • S, ?_⟩
    constructor
    · intro a b y
      simp only [LinearMap.smul_apply, smul_eq_mul, hS.swap12 a b y]
    · intro a b y
      simp only [LinearMap.smul_apply, smul_eq_mul, hS.swap23 a b y]
    · intro a b y
      simp only [LinearMap.smul_apply, smul_mul_assoc, map_smul, smul_eq_mul]
      linear_combination c * hS.boundary a b y
    · intro Y hY
      simp only [LinearMap.smul_apply, smul_eq_mul]
      linear_combination c * hS.vanishes Y hY

/-- At the self-specialization `u = Y`, the boundary in the slice at `Y`
vanishes. Generator transfer therefore identifies its coefficient test with
the multiplication component. -/
theorem MomentRelations.self_specialization (φ : R →ₗ[ℂ] ℂ)
    (K : Submodule ℂ R) (x k Ax Ak Y : R) (S : Triple)
    (hS : MomentRelations m φ K x k Ax Ak Y S)
    (hY : Y ∈ (Bφ φ).orthogonal K) : S 1 (x * Ak - k * Ax) Y = 0 := by
  have hz (a b : R) :
      sliceThird m S Y (UpperBound.Step2Cyclic.Lz m a) b =
        sliceThird m S Y a (UpperBound.Step2Cyclic.Lz m b) := by
    apply sub_eq_zero.mp
    change S (z * a) b Y - S a (z * b) Y = 0
    rw [hS.boundary, mul_comm b Y, mul_comm a Y]
    ring
  have hfactor (a b : R) : S a b Y = S 1 (a * b) Y := by
    have he := UpperBound.Step1Pfaffian.balanced_of_Lz m (sliceThird m S Y) hz a 1 b
    change S (a * 1) b Y = S 1 (a * b) Y at he
    simpa only [mul_one] using he
  have he := hS.vanishes Y hY
  rw [hfactor x Ak, hfactor k Ax] at he
  simpa only [map_sub, LinearMap.sub_apply] using he

/-- The cyclic permutation used in the generator-transfer identities. -/
theorem MomentRelations.cycle (φ : R →ₗ[ℂ] ℂ) (K : Submodule ℂ R)
    (x k Ax Ak u : R) (S : Triple) (hS : MomentRelations m φ K x k Ax Ak u S)
    (a b : R) : S a b 1 = S 1 a b :=
  (hS.swap23 a b 1).trans (hS.swap12 a 1 b)

section DenseExtension

variable [TopologicalSpace (UpperBound.Step2Cyclic.D m)]
    [IsTopologicalAddGroup (UpperBound.Step2Cyclic.D m)]
    [ContinuousSMul ℂ (UpperBound.Step2Cyclic.D m)]
    [T2Space (UpperBound.Step2Cyclic.D m)]
    [FiniteDimensional ℂ (UpperBound.Step2Cyclic.D m)]

/-- Extend the degree-one polynomial identities from a dense family of
parameters. This extends their solvability, not the normalized resolvent
itself; consequently it also applies at nonunits. -/
theorem moment_relations_of_dense (φ : R →ₗ[ℂ] ℂ) (K : Submodule ℂ R)
    (x k Ax Ak : R) (W : Set R) (hdense : Dense W)
    (T : R → Triple)
    (hT : ∀ u ∈ W, IdealResolventAt m φ u (T u))
    (hzero : ∀ u ∈ W, ∀ Y ∈ (Bφ φ).orthogonal K,
      T u x Ak Y - T u k Ax Y = 0) (u : R) :
    ∃ S : Triple, MomentRelations m φ K x k Ax Ak u S := by
  let P := momentParameters m φ K x k Ax Ak
  have hWP : ∀ u ∈ W, u ∈ P := by
    intro u hu
    exact ⟨T u, (hT u hu).swap12, (hT u hu).swap23,
      (hT u hu).boundary, hzero u hu⟩
  exact hdense.induction hWP P.isClosed_of_finiteDimensional u

/-- The linear moment required by `zero_of_annihilator_moments`, including
the nonunit specialization `u = (z - μ) * v`. -/
theorem linear_moment_of_dense (φ : R →ₗ[ℂ] ℂ) (K : Submodule ℂ R)
    (x k Ax Ak : R) (W : Set R) (hdense : Dense W) (T : R → Triple)
    (hT : ∀ u ∈ W, IdealResolventAt m φ u (T u))
    (hzero : ∀ u ∈ W, ∀ Y ∈ (Bφ φ).orthogonal K,
      T u x Ak Y - T u k Ax Y = 0)
    (μ : ℂ) (hann : z * (x * Ak - k * Ax) = μ • (x * Ak - k * Ax))
    (v : R) (hY : (z - μ • (1 : R)) * v ∈ (Bφ φ).orthogonal K) :
    φ (((z - μ • (1 : R)) * v) * v) * φ (x * Ak - k * Ax) -
      φ (((z - μ • (1 : R)) * v) * (x * Ak - k * Ax)) * φ v = 0 := by
  let Y := (z - μ • (1 : R)) * v
  obtain ⟨S, hS⟩ := moment_relations_of_dense m φ K x k Ax Ak W hdense T hT hzero Y
  have hcycle := MomentRelations.cycle m φ K x k Ax Ak Y S hS
  have he := linear_annihilator_expression m φ S Y hcycle hS.boundary
    (x * Ak - k * Ax) v μ hann
  have harg : z * v - μ • v = Y := by
    simp only [Y, sub_mul, smul_mul_assoc, one_mul]
  rw [harg, MomentRelations.self_specialization m φ K x k Ax Ak Y S hS hY] at he
  exact he.symm

/-- The quadratic moment required by `zero_of_annihilator_moments`, obtained
by transferring the generator twice and specializing at the resulting `Y`. -/
theorem quadratic_moment_of_dense (φ : R →ₗ[ℂ] ℂ) (K : Submodule ℂ R)
    (x k Ax Ak : R) (W : Set R) (hdense : Dense W) (T : R → Triple)
    (hT : ∀ u ∈ W, IdealResolventAt m φ u (T u))
    (hzero : ∀ u ∈ W, ∀ Y ∈ (Bφ φ).orthogonal K,
      T u x Ak Y - T u k Ax Y = 0)
    (a b : ℂ) (hann : (z ^ 2 + a • z + b • (1 : R)) * (x * Ak - k * Ax) = 0)
    (v : R) :
    let Y := (z ^ 2 + a • z + b • (1 : R)) * v
    Y ∈ (Bφ φ).orthogonal K →
      φ (Y * v) * (φ (z * (x * Ak - k * Ax)) + a * φ (x * Ak - k * Ax)) +
        φ (Y * (z * v)) * φ (x * Ak - k * Ax) -
        (φ (Y * (z * (x * Ak - k * Ax))) + a * φ (Y * (x * Ak - k * Ax))) * φ v -
        φ (Y * (x * Ak - k * Ax)) * φ (z * v) = 0 := by
  dsimp only
  intro hY
  let Y := (z ^ 2 + a • z + b • (1 : R)) * v
  obtain ⟨S, hS⟩ := moment_relations_of_dense m φ K x k Ax Ak W hdense T hT hzero Y
  have hcycle := MomentRelations.cycle m φ K x k Ax Ak Y S hS
  have hrel : z ^ 2 * (x * Ak - k * Ax) + a • (z * (x * Ak - k * Ax)) +
      b • (x * Ak - k * Ax) = 0 := by
    simpa only [add_mul, smul_mul_assoc, one_mul] using hann
  have he := quadratic_annihilator_expression m φ S Y hcycle hS.boundary
    (x * Ak - k * Ax) v a b hrel
  have harg : z ^ 2 * v + a • (z * v) + b • v = Y := by
    simp only [Y, add_mul, smul_mul_assoc, one_mul]
  rw [harg, MomentRelations.self_specialization m φ K x k Ax Ak Y S hS hY] at he
  exact he.symm

/-- The abstract cyclic-algebra step toward
`Gap_CoefficientProductElimination`: the hypotheses of ideal containment,
together with a quartic modulus and a kernel plane, force `πH = 0`.
Both annihilator moments are derived from the dense resolvent tests. -/
theorem coefficient_product_zero (hm : m.Monic) (hd : m.natDegree = 4)
    (φ : R →ₗ[ℂ] ℂ) (hnondeg : ∀ q, (∀ r, φ (q * r) = 0) → q = 0)
    (K : Submodule ℂ R) (hK : Module.finrank ℂ K = 2)
    (x k Ax Ak : R) (W : Set R)
    (hopen : IsOpen W) (hdense : Dense W) (hunit : ∀ u ∈ W, IsUnit u)
    (T : R → Triple) (hT : ∀ u ∈ W, IdealResolventAt m φ u (T u))
    (hzero : ∀ u ∈ W, ∀ Y ∈ (Bφ φ).orthogonal K,
      T u x Ak Y - T u k Ax Y = 0) : x * Ak - k * Ax = 0 := by
  apply zero_of_annihilator_moments m hm hd φ hnondeg K hK (x * Ak - k * Ax)
  · exact coefficient_product_ideal_containment m φ hnondeg K x k Ax Ak W
      hopen hdense hunit T hT hzero
  · intro μ hann v hY
    exact linear_moment_of_dense m φ K x k Ax Ak W hdense T hT hzero μ hann v hY
  · intro a b hann v
    exact quadratic_moment_of_dense m φ K x k Ax Ak W hdense T hT hzero a b hann v

/-- Equality form of the multiplication-component elimination, for use in
the conclusion of `CyclicProductBalanced`. -/
theorem coefficient_product_eq (hm : m.Monic) (hd : m.natDegree = 4)
    (φ : R →ₗ[ℂ] ℂ) (hnondeg : ∀ q, (∀ r, φ (q * r) = 0) → q = 0)
    (K : Submodule ℂ R) (hK : Module.finrank ℂ K = 2)
    (x k Ax Ak : R) (W : Set R)
    (hopen : IsOpen W) (hdense : Dense W) (hunit : ∀ u ∈ W, IsUnit u)
    (T : R → Triple) (hT : ∀ u ∈ W, IdealResolventAt m φ u (T u))
    (hzero : ∀ u ∈ W, ∀ Y ∈ (Bφ φ).orthogonal K,
      T u x Ak Y - T u k Ax Y = 0) : x * Ak = k * Ax :=
  sub_eq_zero.mp (coefficient_product_zero m hm hd φ hnondeg K hK x k Ax Ak W
    hopen hdense hunit T hT hzero)

end DenseExtension

end Maxrank444.Step1Closure.CoefficientMomentBridge
