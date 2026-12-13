module

public import Maxrank444.Closure.MovingRootEigenvector
public import Maxrank444.Closure.MovingRootSkewRank

@[expose] public section

namespace Maxrank444.MovingRootVariation
open Step1Closure

private theorem shear (M A D : AssemblyMatrix) (t : ℂ)
    (hli : LinearIndependent ℂ ![1, M, A, D]) :
    LinearIndependent ℂ ![1, M, A + t • D, D] := by
  let v : Fin 4 → AssemblyMatrix := ![1, M, A, D]
  let f : Fin 4 → ℂ := ![0, 0, t, 0]
  have he : ![1, M, A + t • D, D] = v + (fun i ↦ f i • v 3) := by
    funext i
    fin_cases i <;> simp [v, f]
  rw [he]
  exact (linearIndependent_add_smul_iff (show f 3 = 0 from rfl)).mpr hli

/-- Shear the coefficient frame to the chosen member of the pencil. The
original two witnesses ensure transversality for every parameter. -/
theorem eigenvector_at (helim : Gap_CoefficientElimination)
    (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T) (c a d : AssemblyVector)
    (l₁ l₂ : AssemblyMatrix →ₗ[ℂ] ℂ)
    (hli : LinearIndependent ℂ ![1, assemblyCombination T c,
      assemblyCombination T a, assemblyCombination T d])
    (hsquare : ∀ ρ, AssemblyCyclicData T c ρ → ∀ s t : ℂ,
      assemblyPfaffian (assemblySkewFor ρ
        (s • assemblyCombination T a + t • assemblyCombination T d)) =
          (s * l₁ ρ + t * l₂ ρ) ^ 2)
    (ω : AssemblyMatrix) (hω : AssemblyCyclicData T c ω)
    (h₁ : l₁ ω = 0) (h₂ : l₂ ω ≠ 0)
    (τ : AssemblyMatrix) (hτ : AssemblyCyclicData T c τ) (ht : l₁ τ ≠ 0)
    (hno : ∀ ρ, AssemblyCyclicData T c ρ → ¬ AssemblyGoodPfaffian T c ρ)
    (t : ℂ) (ρ : AssemblyMatrix) (hρ : AssemblyCyclicData T c ρ)
    (hz : l₁ ρ + t * l₂ ρ = 0) (hn : l₂ ρ ≠ 0)
    (hr : (assemblySkewFor ρ (assemblyCombination T a + t • assemblyCombination T d)).rank = 2) :
    ∃ μ α : ℂ, ∃ v : AssemblyVector, v ≠ 0 ∧
      (assemblyCombination T c).mulVec v = μ • v ∧
      (assemblyCombination T a + t • assemblyCombination T d).mulVec v = α • v := by
  let l := l₁ + t • l₂
  have hex : ∃ σ, AssemblyCyclicData T c σ ∧ l σ ≠ 0 := by
    by_cases h : t = 0
    · exact ⟨τ, hτ, by simpa [l, h] using ht⟩
    · exact ⟨ω, hω, by simpa [l, h₁] using mul_ne_zero h h₂⟩
  obtain ⟨σ, hσ, hne⟩ := hex
  have ha : assemblyCombination T (a + t • d) =
      assemblyCombination T a + t • assemblyCombination T d := by
    simpa only [one_smul] using MovingRootSkewRank.combination_add_smul T a d 1 t
  rw [← ha]
  refine MovingRootEigenvector.common_eigenvector helim T hT c _ d l l₂
    (by rw [ha]; exact shear _ _ _ t hli) ?_ ρ hρ hz hn (by rw [ha]; exact hr) σ hσ hne hno
  intro η hη p q
  rw [ha, show p • (assemblyCombination T a + t • assemblyCombination T d) +
      q • assemblyCombination T d = p • assemblyCombination T a +
        (p * t + q) • assemblyCombination T d by module, hsquare η hη]
  simp only [l, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

end Maxrank444.MovingRootVariation
