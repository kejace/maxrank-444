module

public import Maxrank444.Closure.AffineLiftFiniteness
public import Maxrank444.Closure.MovingRootCoefficientTest
public import Maxrank444.Closure.FixedRootLocalTests

@[expose] public section

namespace Maxrank444.Step1Closure.AffineLiftCover

open MovingRootCoefficientTest FixedRootLocalTests

/-- A single corrected slice works on the entire linear family of forms, even
when the vanishing tests are known only on an open subset of that family. -/
theorem uniform_lift (helim : Gap_CoefficientElimination)
    (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T) (c a : AssemblyVector)
    (S : Submodule ℂ AssemblyMatrix) (U : Set S) (ho : IsOpen U) (hne : U.Nonempty)
    (htest : ∀ ω ∈ U, AssemblyCyclicData T c ω.val ∧
      (assemblySkewFor ω.val (assemblyCombination T a)).rank = 2 ∧
      CoefficientVanishes (assemblyCombination T c) ω.val (assemblyCombination T a)
        (LinearMap.ker (assemblySkewFor ω.val (assemblyCombination T a)).mulVecLin)) :
    ∃ (α β : ℂ) (B : AssemblyMatrix), B = assemblyCombination T a -
      (α • 1 + β • assemblyCombination T c) ∧ B.rank = 2 ∧
      ∀ ω ∈ S, ∀ x : AssemblyVector, B.mulVec x = 0 →
        ∀ y : AssemblyVector, dotProduct x ((ω * B).mulVec y) = 0 := by
  obtain ⟨ω₀, h₀⟩ := hne
  let F (p : ℂ × ℂ) := assemblyCombination T a - (p.1 • 1 + p.2 • assemblyCombination T c)
  let I := {p : ℂ × ℂ | (F p).rank = 2}
  have hfin : I.Finite := by
    apply (AffineLiftFiniteness.finite_affine_parameters _ (assemblyCombination T a)
      (htest ω₀ h₀).1.1).subset
    intro p hp
    change (assemblyCombination T a - p.1 • 1 - p.2 • assemblyCombination T c).rank ≤ 2
    rw [sub_sub]
    exact le_of_eq hp
  let : Finite I := hfin.to_subtype
  have hcover : ∀ ω ∈ U, ∃ p : I, ∀ x : AssemblyVector, (F p.val).mulVec x = 0 →
      ∀ y : AssemblyVector, dotProduct x ((ω.val * F p.val).mulVec y) = 0 := by
    intro ω hω
    obtain ⟨hc, hr, hv⟩ := htest ω hω
    obtain ⟨α, β, B, he, hb, _, horth⟩ := rankTwo_lift_of_vanishing helim T hT c a ω.val hc hr hv
    have heq : F (α, β) = B := by
      change assemblyCombination T a - (α • 1 + β • assemblyCombination T c) = B
      rw [he, add_sub_cancel_left]
    refine ⟨⟨(α, β), show (F (α, β)).rank = 2 by rw [heq, hb]⟩, ?_⟩
    dsimp only
    rw [heq]
    exact fun x hx ↦ horth x hx
  obtain ⟨p, hp⟩ := finite_annihilator_cover_on_open S (fun p : I ↦ F p.val) U ho ⟨ω₀, h₀⟩ hcover
  exact ⟨p.val.1, p.val.2, F p.val, rfl, p.property, hp⟩

/-- In the fixed case the open family is in the full symmetrizer space, so
both the kernel and image of the same corrected slice are invariant. -/
theorem invariant_lift (helim : Gap_CoefficientElimination)
    (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T) (c a : AssemblyVector)
    (S : Submodule ℂ AssemblyMatrix) (hfull : ∀ ω, AssemblyCyclicData T c ω → ω ∈ S)
    (U : Set S) (ho : IsOpen U) (hne : U.Nonempty)
    (htest : ∀ ω ∈ U, AssemblyCyclicData T c ω.val ∧
      (assemblySkewFor ω.val (assemblyCombination T a)).rank = 2 ∧
      CoefficientVanishes (assemblyCombination T c) ω.val (assemblyCombination T a)
        (LinearMap.ker (assemblySkewFor ω.val (assemblyCombination T a)).mulVecLin)) :
    ∃ α β : ℂ, InvariantLiftAt T c (a - (α • Pi.single 0 1 + β • c)) := by
  obtain ⟨α, β, B, he, hr, horth⟩ := uniform_lift helim T hT c a S U ho hne htest
  rw [← corrected_combination T hT.1 c a α β] at he
  subst B
  obtain ⟨ω, hω⟩ := hne
  exact ⟨α, β, invariantLiftAt_of_all_annihilators T c _ ω.val (htest ω hω).1 hr
    (fun ρ hρ ↦ horth ρ (hfull ρ hρ))⟩

end Maxrank444.Step1Closure.AffineLiftCover
