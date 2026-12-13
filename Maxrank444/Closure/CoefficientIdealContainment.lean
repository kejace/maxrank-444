module

public import Maxrank444.Closure.CoefficientProductElimination

/-!
# The coefficient product generates an ideal in the kernel plane

The density and scaling step between (9) and the annihilator split in
`docs/research/step1_omega_pfaffian.md`, §4.2 (audit Part B).
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step1Closure.CoefficientIdealContainment

open LinearMap (BilinForm)
open CoefficientProductElimination
open Polynomial

section InverseDensity

variable {R : Type*} [CommRing R] [Algebra ℂ R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The regular representation, in an arbitrary finite basis. -/
def idealRegularMatrix (b : Module.Basis ι ℂ R) : R →ₐ[ℂ] Matrix ι ι ℂ :=
  (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp (Algebra.lmul ℂ R)

/-- Evaluation at the unit retracts the regular representation. -/
def idealMatrixEvaluation (b : Module.Basis ι ℂ R) : Matrix ι ι ℂ →ₗ[ℂ] R :=
  (LinearMap.applyₗ (R := ℂ) (M₂ := R) (1 : R)).comp
    (LinearMap.toMatrix b b).symm.toLinearMap

@[simp] theorem idealMatrixEvaluation_regular (b : Module.Basis ι ℂ R) (r : R) :
    idealMatrixEvaluation b (idealRegularMatrix b r) = r := by
  change ((LinearMap.toMatrix b b).symm
    ((LinearMap.toMatrix b b) (Algebra.lmul ℂ R r))) 1 = r
  simp

/-- The regular representation detects units, also in nonreduced algebras. -/
theorem idealRegularMatrix_isUnit (b : Module.Basis ι ℂ R) (r : R) :
    IsUnit (idealRegularMatrix b r) ↔ IsUnit r :=
  (LinearMap.isUnit_toMatrix_iff b).trans Algebra.lmul_isUnit_iff

/-- Inverting the regular matrix and evaluating recovers the inverse unit. -/
theorem idealMatrixEvaluation_inv (b : Module.Basis ι ℂ R) (u : Rˣ) :
    idealMatrixEvaluation b (idealRegularMatrix b (u : R))⁻¹ = (↑u⁻¹ : R) := by
  rw [Matrix.inv_eq_left_inv (show
    idealRegularMatrix b (↑u⁻¹ : R) * idealRegularMatrix b (u : R) = 1 by
      rw [← map_mul, Units.inv_mul, map_one])]
  exact idealMatrixEvaluation_regular b _

variable [TopologicalSpace R] [IsTopologicalAddGroup R] [ContinuousSMul ℂ R]
    [T2Space R] [FiniteDimensional ℂ R]

/-- Units embed openly in every finite-dimensional complex algebra. -/
theorem idealUnits_openEmbedding (b : Module.Basis ι ℂ R) :
    Topology.IsOpenEmbedding (Units.val : Rˣ → R) := by
  have hA := (idealRegularMatrix b).toLinearMap.continuous_of_finiteDimensional
  have hE := (idealMatrixEvaluation b).continuous_of_finiteDimensional
  have hcont (u : Rˣ) : ContinuousAt
      (fun r : R ↦ idealMatrixEvaluation b (idealRegularMatrix b r)⁻¹) (u : R) := by
    have hdet : (idealRegularMatrix b (u : R)).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
        ((idealRegularMatrix_isUnit b _).mpr u.isUnit))
    have hi : ContinuousAt Ring.inverse (idealRegularMatrix b (u : R)).det := by
      have he : (Ring.inverse : ℂ → ℂ) = Inv.inv := funext Ring.inverse_eq_inv
      rw [he]
      exact continuousAt_inv₀ hdet
    exact hE.continuousAt.comp
      ((continuousAt_matrix_inv _ hi).comp hA.continuousAt)
  refine ⟨Units.isEmbedding_val_mk'
    (f := fun r : R ↦ idealMatrixEvaluation b (idealRegularMatrix b r)⁻¹)
    (fun r hr ↦ ?_) (idealMatrixEvaluation_inv b), ?_⟩
  · obtain ⟨u, rfl⟩ := hr
    exact (hcont u).continuousWithinAt
  · have ho : IsOpen {r : R | (idealRegularMatrix b r).det ≠ 0} :=
      isOpen_ne.preimage hA.matrix_det
    convert ho using 1
    ext r
    exact (show (∃ u : Rˣ, (u : R) = r) ↔
      (idealRegularMatrix b r).det ≠ 0 from
        (idealRegularMatrix_isUnit b r).symm.trans
          ((Matrix.isUnit_iff_isUnit_det _).trans isUnit_iff_ne_zero))

/-- Inverses of a dense family of units are dense in the algebra itself.
This uses neither a reduced algebra nor distinct roots of its modulus. -/
theorem ideal_admissible_inverses_dense (b : Module.Basis ι ℂ R)
    (U : Set Rˣ) (hU : Dense ((Units.val : Rˣ → R) '' U)) :
    Dense ((fun u : Rˣ ↦ (↑u⁻¹ : R)) '' U) := by
  let : ContinuousInv Rˣ :=
    ⟨Units.continuous_iff.mpr ⟨Units.continuous_coe_inv, Units.continuous_val⟩⟩
  have hd : Dense U := by
    simpa only [Set.preimage_image_eq _ Units.val_injective] using
      hU.preimage (idealUnits_openEmbedding b).isOpenMap
  have hval : DenseRange (Units.val : Rˣ → R) :=
    hU.mono (Set.image_subset_range _ _)
  have hinv : Dense ((Inv.inv : Rˣ → Rˣ) '' U) :=
    (Homeomorph.inv Rˣ).surjective.denseRange.dense_image continuous_inv hd
  simpa only [Set.image_image, Function.comp_def] using
    hval.dense_image Units.continuous_val hinv

/-- A linear functional vanishing on admissible inverses vanishes everywhere. -/
theorem ideal_linear_zero_of_inverse_tests (b : Module.Basis ι ℂ R)
    (U : Set Rˣ) (hU : Dense ((Units.val : Rˣ → R) '' U))
    (L : R →ₗ[ℂ] ℂ) (hL : ∀ u ∈ U, L (↑u⁻¹ : R) = 0) (r : R) : L r = 0 := by
  apply (ideal_admissible_inverses_dense b U hU).induction
    (P := fun r ↦ L r = 0) _ (isClosed_eq L.continuous_of_finiteDimensional continuous_const) r
  rintro _ ⟨u, hu, rfl⟩
  exact hL u hu

omit [IsTopologicalAddGroup R] [T2Space R] [FiniteDimensional ℂ R] in
/-- An open admissible set contains a second scale with nonzero coefficient
`s⁻¹ - s` in (9). No fixed scale is presumed admissible. -/
theorem ideal_nontrivial_admissible_scaling (W : Set R) (hW : IsOpen W)
    (u : R) (hu : u ∈ W) :
    ∃ s : ℂ, s ≠ 0 ∧ s⁻¹ - s ≠ 0 ∧ s • u ∈ W := by
  have hd : Dense ((Set.univ : Set ℂ) \ {0, 1, -1}) :=
    dense_univ.sdiff_finite (by simp)
  have ho : IsOpen {s : ℂ | s • u ∈ W} :=
    hW.preimage (continuous_id.smul continuous_const)
  obtain ⟨s, hs, hsu⟩ := hd.exists_mem_open ho ⟨1, by simpa using hu⟩
  have hav : s ≠ 0 ∧ s ≠ 1 ∧ s ≠ -1 := by simpa using hs
  refine ⟨s, hav.1, ?_, hsu⟩
  intro he
  rcases inv_eq_self₀.mp (sub_eq_zero.mp he) with he | he | he
  · exact hav.2.2 he
  · exact hav.1 he
  · exact hav.2.1 he

end InverseDensity

section Resolvents

variable (m : ℂ[X])

local notation "R" => UpperBound.Step2Cyclic.D m
local notation "z" => AdjoinRoot.root m

/-- Precisely the symmetry and two identities (8) of a normalized resolvent.
The perturbing vector is not required to be a unit in this definition. -/
structure IdealResolventAt (φ : R →ₗ[ℂ] ℂ) (u : R)
    (T : R →ₗ[ℂ] R →ₗ[ℂ] R →ₗ[ℂ] ℂ) : Prop where
  swap12 : ∀ v w y, T v w y = T w v y
  swap23 : ∀ v w y, T v w y = T v y w
  at_unit : ∀ v w, T u v w = φ (v * w)
  boundary : ∀ v w y, T (z * v) w y - T v (z * w) y =
    φ (u * v) * φ (w * y) - φ (u * w) * φ (v * y)

/-- The already verified orthogonal spectral expansion supplies (8). -/
theorem ideal_spectral_resolvent (φ : R →ₗ[ℂ] ℂ) (u : R)
    (ℓ : Fin 4 → R →ₗ[ℂ] ℂ) (d μ : Fin 4 → ℂ)
    (hu : ∀ i, ℓ i u = 1)
    (hexp : ∀ v w, (∑ i, ℓ i v * ℓ i w / d i) = φ (v * w))
    (hM : ∀ i v, ℓ i (z * v) = μ i * ℓ i v + φ (u * v)) :
    IdealResolventAt m φ u (spectralTripleMap ℓ d) := by
  refine ⟨spectralTripleMap_swap₁₂ ℓ d, spectralTripleMap_swap₂₃ ℓ d, ?_, ?_⟩
  · intro v w
    rw [spectralTripleMap_apply]
    exact spectralTriple_unit ℓ d (UpperBound.Step1Pfaffian.omegaForm m φ) u hu hexp v w
  · intro v w y
    simp only [spectralTripleMap_apply]
    exact spectralTriple_boundary ℓ d μ (UpperBound.Step1Pfaffian.omegaForm m φ)
      (LinearMap.mul ℂ R z) u hexp hM v w y

/-- Equation (9), with the scaled normalization deduced from (8). -/
theorem ideal_resolvent_rescaling (φ : R →ₗ[ℂ] ℂ) (u : Rˣ) (s : ℂ)
    (hs : s ≠ 0) (T S : R →ₗ[ℂ] R →ₗ[ℂ] R →ₗ[ℂ] ℂ)
    (hT : IdealResolventAt m φ (u : R) T)
    (hS : IdealResolventAt m φ (s • (u : R)) S) (v w y : R) :
    S v w y = s * T v w y + (s⁻¹ - s) * φ (v * w * y * (↑u⁻¹ : R)) := by
  apply resolvent_scaling m φ T S u s hT.swap12 hT.swap23 hS.swap12 hS.swap23
    hT.boundary
  · intro a b c
    rw [hS.boundary]
    simp only [smul_mul_assoc, map_smul, smul_eq_mul]
    ring
  · exact hT.at_unit
  · intro a b
    have he := hS.at_unit a b
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at he
    calc
      S (u : R) a b = s⁻¹ * (s * S (u : R) a b) := by
        rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]
      _ = s⁻¹ * φ (a * b) := by rw [he]

/-- Vanishing at two admissible scales extracts the multiplication component
of `H = x ⊙ Ak - k ⊙ Ax`, without choosing its exterior preimage. -/
theorem ideal_product_pairing_zero (φ : R →ₗ[ℂ] ℂ) (u : Rˣ) (s : ℂ)
    (hs : s ≠ 0) (hscale : s⁻¹ - s ≠ 0)
    (T S : R →ₗ[ℂ] R →ₗ[ℂ] R →ₗ[ℂ] ℂ)
    (hT : IdealResolventAt m φ (u : R) T)
    (hS : IdealResolventAt m φ (s • (u : R)) S)
    (x k Ax Ak Y : R)
    (hTzero : T x Ak Y - T k Ax Y = 0)
    (hSzero : S x Ak Y - S k Ax Y = 0) :
    φ ((x * Ak - k * Ax) * Y * (↑u⁻¹ : R)) = 0 := by
  have h₁ := ideal_resolvent_rescaling m φ u s hs T S hT hS x Ak Y
  have h₂ := ideal_resolvent_rescaling m φ u s hs T S hT hS k Ax Y
  have he : (x * Ak - k * Ax) * Y * (↑u⁻¹ : R) =
      x * Ak * Y * (↑u⁻¹ : R) - k * Ax * Y * (↑u⁻¹ : R) := by ring
  rw [he, map_sub]
  apply (mul_eq_zero.mp (show (s⁻¹ - s) *
    (φ (x * Ak * Y * (↑u⁻¹ : R)) - φ (k * Ax * Y * (↑u⁻¹ : R))) = 0 from ?_)).resolve_left hscale
  linear_combination -h₁ + h₂ - s * hTzero + hSzero

variable [TopologicalSpace (UpperBound.Step2Cyclic.D m)]
    [IsTopologicalAddGroup (UpperBound.Step2Cyclic.D m)]
    [ContinuousSMul ℂ (UpperBound.Step2Cyclic.D m)]
    [T2Space (UpperBound.Step2Cyclic.D m)] [FiniteDimensional ℂ (UpperBound.Step2Cyclic.D m)]

local notation "Bφ" => UpperBound.Step1Pfaffian.omegaForm m

/-- Double orthogonality converts inverse tests into containment of the whole
principal ideal. The inverse density is proved above, rather than assumed. -/
theorem ideal_containment_of_inverse_tests (φ : R →ₗ[ℂ] ℂ)
    (hnondeg : ∀ a, (∀ b, φ (a * b) = 0) → a = 0)
    (K : Submodule ℂ R) (h : R) (U : Set Rˣ)
    (hU : Dense ((Units.val : Rˣ → R) '' U))
    (htest : ∀ u ∈ U, ∀ Y ∈ (Bφ φ).orthogonal K,
      φ (h * Y * (↑u⁻¹ : R)) = 0) (r : R) : h * r ∈ K := by
  have hB : (Bφ φ).Nondegenerate := by
    refine ⟨hnondeg, fun a ha ↦ hnondeg a (fun b ↦ ?_)⟩
    have hb : φ (b * a) = 0 := ha b
    simpa only [mul_comm] using hb
  have hrefl : (Bφ φ).IsRefl := fun v w hvw ↦ by
    simpa only [UpperBound.Step1Pfaffian.omegaForm_symm] using hvw
  rw [← (Bφ φ).orthogonal_orthogonal hB hrefl K]
  intro Y hY
  change φ (Y * (h * r)) = 0
  have he := ideal_linear_zero_of_inverse_tests (Module.finBasis ℂ R) U hU
    (φ.comp ((LinearMap.mul ℂ R) (h * Y))) (fun u hu ↦ htest u hu Y hY) r
  change φ (h * Y * r) = 0 at he
  simpa only [mul_assoc, mul_left_comm, mul_comm] using he

/-- The step `hR ⊆ K` in §4.2, where `h = π H = x * Ak - k * Ax`.
The hypotheses are (6), (8), and an open dense set of admissible units.
Equation (9), the second admissible scale, and inverse density are derived. -/
theorem coefficient_product_ideal_containment (φ : R →ₗ[ℂ] ℂ)
    (hnondeg : ∀ a, (∀ b, φ (a * b) = 0) → a = 0)
    (K : Submodule ℂ R) (x k Ax Ak : R) (W : Set R)
    (hopen : IsOpen W) (hdense : Dense W) (hunit : ∀ u ∈ W, IsUnit u)
    (T : R → R →ₗ[ℂ] R →ₗ[ℂ] R →ₗ[ℂ] ℂ)
    (hT : ∀ u ∈ W, IdealResolventAt m φ u (T u))
    (hzero : ∀ u ∈ W, ∀ Y ∈ (Bφ φ).orthogonal K,
      T u x Ak Y - T u k Ax Y = 0) (r : R) :
    (x * Ak - k * Ax) * r ∈ K := by
  let U : Set Rˣ := {u | (u : R) ∈ W}
  have himage : (Units.val : Rˣ → R) '' U = W := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro hu
      obtain ⟨v, rfl⟩ := hunit u hu
      exact ⟨v, hu, rfl⟩
  have hU : Dense ((Units.val : Rˣ → R) '' U) := by rwa [himage]
  apply ideal_containment_of_inverse_tests m φ hnondeg K (x * Ak - k * Ax) U hU
  intro u hu Y hY
  obtain ⟨s, hs, hscale, hsu⟩ :=
    ideal_nontrivial_admissible_scaling W hopen (u : R) hu
  exact ideal_product_pairing_zero m φ u s hs hscale (T u) (T (s • (u : R)))
    (hT u hu) (hT _ hsu) x k Ax Ak Y (hzero u hu Y hY) (hzero _ hsu Y hY)

end Resolvents

end Maxrank444.Step1Closure.CoefficientIdealContainment
