module

public import Maxrank444.Closure.FixedRootFiber

/-!
# A uniform lift on one moving-root hyperplane

This is the pointwise hyperplane step preceding (11) in §5 of
`docs/research/step1_omega_pfaffian.md`. The root representative and the
cyclic slice are fixed. A nonempty open in the root hyperplane is covered
by the finitely many affine rank-two corrections, so one correction
annihilates the whole hyperplane, including its singular forms.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.MovingRootHyperplane

open Step1Closure
open scoped Matrix

/-- Symmetric self-adjoint forms on the chosen root hyperplane. -/
def rootSpace (M : AssemblyMatrix) (l₁ : AssemblyMatrix →ₗ[ℂ] ℂ) :
    Submodule ℂ AssemblyMatrix :=
  FixedRootFiber.symmetrizerSpace M ⊓ LinearMap.ker l₁

/-- The inclusion into the full symmetrizer space. -/
def symmetrizerInclusion (M : AssemblyMatrix) (l₁ : AssemblyMatrix →ₗ[ℂ] ℂ) :
    rootSpace M l₁ → FixedRootFiber.symmetrizerSpace M :=
  fun ρ ↦ ⟨ρ.val, ρ.property.1⟩

/-- Restrict the existing transverse open to the root hyperplane. -/
def rootOpen (M A D : AssemblyMatrix) (l₁ : AssemblyMatrix →ₗ[ℂ] ℂ) :
    Set (rootSpace M l₁) :=
  symmetrizerInclusion M l₁ ⁻¹' FixedRootFiber.testOpen M A D

theorem isOpen_rootOpen (M A D : AssemblyMatrix)
    (l₁ : AssemblyMatrix →ₗ[ℂ] ℂ) : IsOpen (rootOpen M A D l₁) := by
  apply (FixedRootFiber.isOpen_testOpen M A D).preimage
  exact continuous_subtype_val.subtype_mk _

/-- The square pencil identity supplies the full double-root conditions
on `ker l₁`, with the original transverse representative `D`. -/
theorem doubleRoot_conditions (A D ρ : AssemblyMatrix) (x y : ℂ)
    (hq : ∀ s t : ℂ, assemblyPfaffian (assemblySkewFor ρ (s • A + t • D)) =
      (s * x + t * y) ^ 2) (hx : x = 0) :
    assemblyPfaffian (assemblySkewFor ρ A) = 0 ∧
      assemblyPfaffianLinear (assemblySkewFor ρ A) (assemblySkewFor ρ D) = 0 ∧
      assemblyPfaffian (assemblySkewFor ρ D) = y ^ 2 := by
  have hp : assemblyPfaffian (assemblySkewFor ρ A) = 0 := by
    simpa only [one_smul, zero_smul, add_zero, one_mul, zero_mul, hx, zero_pow
      (by decide : 2 ≠ 0)] using hq 1 0
  have ht : assemblyPfaffian (assemblySkewFor ρ D) = y ^ 2 := by
    simpa only [zero_smul, one_smul, zero_add, zero_mul, one_mul] using hq 0 1
  have he : assemblySkewFor ρ ((1 : ℂ) • A + (-1 : ℂ) • D) =
      assemblySkewFor ρ A - assemblySkewFor ρ D := by
    change UpperBound.Step1Pfaffian.Ω ρ _ = _
    rw [UpperBound.Step1Pfaffian.Ω_add, UpperBound.Step1Pfaffian.Ω_smul,
      UpperBound.Step1Pfaffian.Ω_smul]
    simp only [one_smul, neg_one_smul, sub_eq_add_neg]
    rfl
  have hm : assemblyPfaffian (assemblySkewFor ρ A - assemblySkewFor ρ D) =
      y ^ 2 := by
    have h := hq 1 (-1)
    rw [he, hx] at h
    simpa only [mul_zero, neg_one_mul, zero_add, neg_sq] using h
  refine ⟨hp, ?_, ht⟩
  rw [assemblyPfaffianLinear, hm, hp, ht]
  ring

/-- A single witness makes the transverse rank-two open nonempty. -/
theorem rootOpen_nonempty (T : Tensor3 ℂ 4 4 4) (c a d : AssemblyVector)
    (l₁ l₂ : AssemblyMatrix →ₗ[ℂ] ℂ) (ω : AssemblyMatrix)
    (hω : AssemblyCyclicData T c ω) (h₁ : l₁ ω = 0) (h₂ : l₂ ω ≠ 0)
    (hr : (assemblySkewFor ω (assemblyCombination T a)).rank = 2)
    (hq : ∀ s t : ℂ, assemblyPfaffian (assemblySkewFor ω
      (s • assemblyCombination T a + t • assemblyCombination T d)) =
        (s * l₁ ω + t * l₂ ω) ^ 2) :
    (rootOpen (assemblyCombination T c) (assemblyCombination T a)
      (assemblyCombination T d) l₁).Nonempty := by
  have ht := (doubleRoot_conditions _ _ ω _ _ hq h₁).2.2
  refine ⟨⟨ω, FixedRootFiber.mem_symmetrizerSpace T c ω hω, h₁⟩,
    hω.2.2.1, ht.trans_ne (pow_ne_zero 2 h₂), ?_⟩
  intro hz
  change assemblySkewFor ω (assemblyCombination T a) = 0 at hz
  rw [hz, Matrix.rank_zero] at hr
  norm_num at hr

/-- Failure of the coefficient tests on the nonsingular rank-two root
open yields one rank-two correction annihilating every symmetric
self-adjoint form in `ker l₁`. No independence of the functionals is needed
for this pointwise step, nor is any variation in the root representative.
-/
theorem uniform_lift_of_failed_tests (helim : Gap_CoefficientElimination)
    (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T) (c a d : AssemblyVector)
    (l₁ l₂ : AssemblyMatrix →ₗ[ℂ] ℂ)
    (hsquare : ∀ ρ, AssemblyCyclicData T c ρ → ∀ s t : ℂ,
      assemblyPfaffian (assemblySkewFor ρ
        (s • assemblyCombination T a + t • assemblyCombination T d)) =
          (s * l₁ ρ + t * l₂ ρ) ^ 2)
    (ω : AssemblyMatrix) (hω : AssemblyCyclicData T c ω)
    (h₁ : l₁ ω = 0) (h₂ : l₂ ω ≠ 0)
    (hr : (assemblySkewFor ω (assemblyCombination T a)).rank = 2)
    (hno : ∀ ρ, AssemblyCyclicData T c ρ → l₁ ρ = 0 → l₂ ρ ≠ 0 →
      (assemblySkewFor ρ (assemblyCombination T a)).rank = 2 →
      ¬ AssemblyCoefficientTest (assemblyCombination T c) ρ
        (assemblyCombination T a) (assemblyCombination T d)) :
    ∃ (α β : ℂ) (B : AssemblyMatrix),
      B = assemblyCombination T a - (α • 1 + β • assemblyCombination T c) ∧
      B.rank = 2 ∧
      ∀ ρ : AssemblyMatrix, ρ.transpose = ρ →
        ρ * assemblyCombination T c = (assemblyCombination T c).transpose * ρ →
        l₁ ρ = 0 → ∀ x : AssemblyVector, B.mulVec x = 0 →
          ∀ y : AssemblyVector, dotProduct x ((ρ * B).mulVec y) = 0 := by
  let S := rootSpace (assemblyCombination T c) l₁
  let U := rootOpen (assemblyCombination T c) (assemblyCombination T a)
    (assemblyCombination T d) l₁
  have htest : ∀ ρ ∈ U, AssemblyCyclicData T c ρ.val ∧
      (assemblySkewFor ρ.val (assemblyCombination T a)).rank = 2 ∧
      CoefficientVanishes (assemblyCombination T c) ρ.val (assemblyCombination T a)
        (LinearMap.ker (assemblySkewFor ρ.val (assemblyCombination T a)).mulVecLin) := by
    intro ρ hρ
    have hc : AssemblyCyclicData T c ρ.val :=
      FixedRootFiber.cyclicData_of_mem T c hω.1
        (symmetrizerInclusion _ l₁ ρ) hρ.1
    have hz : l₁ ρ.val = 0 := ρ.property.2
    obtain ⟨hp, hl, ht⟩ := doubleRoot_conditions _ _ ρ.val _ _
      (hsquare ρ.val hc) hz
    have hrank := MovingRootSkewRank.rank_two _
      (UpperBound.Step1Pfaffian.Ω_transpose _ _ hc.2.1) hp hρ.2.2
    have hn : l₂ ρ.val ≠ 0 := by
      intro h
      apply hρ.2.1
      change assemblyPfaffian (assemblySkewFor ρ.val (assemblyCombination T d)) = 0
      rw [ht, h, zero_pow (by decide : 2 ≠ 0)]
    refine ⟨hc, hrank, ?_⟩
    exact coefficientVanishes_of_failed_test _ _ _ _ _ hc.1 hc.2.1 hc.2.2.1
      hc.2.2.2 (MovingRootCoefficientTest.kernel_finrank_two _ hrank)
      (fun _ hx ↦ hx) hrank hp hl hρ.2.1 (hno ρ.val hc hz hn hrank)
  obtain ⟨α, β, B, he, hB, hann⟩ := AffineLiftCover.uniform_lift helim T hT c a S U
    (isOpen_rootOpen _ _ _ l₁)
    (rootOpen_nonempty T c a d l₁ l₂ ω hω h₁ h₂ hr (hsquare ω hω)) htest
  exact ⟨α, β, B, he, hB, fun ρ hs hm hz ↦ hann ρ ⟨⟨hs, hm⟩, hz⟩⟩

end Maxrank444.MovingRootHyperplane
