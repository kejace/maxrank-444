module

public import Maxrank444.Closure.MovingRootHyperplane
public import Maxrank444.Closure.MovingRootProductBound
public import Maxrank444.Closure.MovingRootProductNonzero
public import Maxrank444.Closure.MovingRootCorrection

@[expose] public section

namespace Maxrank444.MovingRootEigenvector
open Step1Closure Step1Closure.CoefficientCyclicModel MovingRootHyperplane

/-- Failure along one root hyperplane forces a common eigenvector. The full
hyperplane bounds the product dimension above; a transverse form excludes zero. -/
theorem common_eigenvector (helim : Gap_CoefficientElimination)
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
    (hr : (assemblySkewFor ω (assemblyCombination T a)).rank = 2)
    (τ : AssemblyMatrix) (hτ : AssemblyCyclicData T c τ) (ht : l₁ τ ≠ 0)
    (hno : ∀ ρ, AssemblyCyclicData T c ρ → ¬ AssemblyGoodPfaffian T c ρ) :
    ∃ μ α : ℂ, ∃ v : AssemblyVector, v ≠ 0 ∧
      (assemblyCombination T c).mulVec v = μ • v ∧
      (assemblyCombination T a).mulVec v = α • v := by
  obtain ⟨α, β, B, he, hB, hann⟩ := uniform_lift_of_failed_tests helim T hT c a d
    l₁ l₂ hsquare ω hω h₁ h₂ hr (by
      intro ρ hρ hz hn hR htest
      obtain ⟨hp, hl, hd⟩ := doubleRoot_conditions _ _ _ _ _ (hsquare ρ hρ) hz
      exact hno ρ hρ ⟨a, d, hli, hR, hp, hd.trans_ne (pow_ne_zero 2 hn), Or.inr ⟨hl, htest⟩⟩)
  let C := ofCyclic (assemblyCombination T c) hω.1
  have hub := MovingRootProductBound.finrank_product_le_one _ C l₁ B hann
  have hp : assemblyPfaffian (assemblySkewFor τ (assemblyCombination T a)) ≠ 0 := by
    have h := hsquare τ hτ 1 0
    simp only [one_smul, zero_smul, add_zero, one_mul, zero_mul] at h
    exact h.trans_ne (pow_ne_zero 2 ht)
  have hn := MovingRootProductNonzero.product_finrank_ne_zero _ _ _ C α β he hB τ
    hτ.2.1 hτ.2.2.2 hp
  obtain ⟨μ, v, hv, hv₀, hm⟩ := MovingRootCorrection.rankTwo_kernel_contains_eigenvector
    _ ω B C hω.2.2.1 hω.2.2.2 hB (hann ω hω.2.1 hω.2.2.2 h₁) (by omega)
  exact ⟨μ, α + β * μ, v, hv₀, hm, MovingRootCorrection.affine_eigenvalue _ _ B α β μ v
    (sub_eq_iff_eq_add'.mp he.symm) hv hm⟩

end Maxrank444.MovingRootEigenvector
