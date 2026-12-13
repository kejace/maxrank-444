module

public import Maxrank444.Closure.MovingRootVariation
public import Maxrank444.Closure.MovingRootInfinite
public import Maxrank444.Closure.MovingRootFiniteLines
public import Maxrank444.Closure.RootTestOpenness

@[expose] public section

namespace Maxrank444.MovingRootAssembly
open Step1Closure

/-- A moving square pencil in a frame centered at a rank-two root admits a good
Pfaffian. Otherwise infinitely many shears would have a common eigenline with
one fixed cyclic matrix, contradicting the standing hypotheses. -/
theorem general_good (helim : Gap_CoefficientElimination)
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
    (τ : AssemblyMatrix) (hτ : AssemblyCyclicData T c τ) (ht : l₁ τ ≠ 0) :
    AssemblyGeneral T (AssemblyGoodPfaffian T) := by
  by_contra hbad
  have hno : ∀ ρ, AssemblyCyclicData T c ρ → ¬ AssemblyGoodPfaffian T c ρ :=
    fun ρ hc hg ↦ hbad (RootTestOpenness.assemblyGeneral_of_goodPfaffian T c ρ hc hg)
  obtain ⟨U, hU, hinc⟩ := MovingRootInfinite.infinite_moving_incidence T c a d l₁ l₂
    hsquare ω hω h₁ h₂ hr τ hτ ht
  apply MovingRootFiniteLines.no_finite_eigenline_cover T hT c a d hli hω.1 U hU
  intro t htU
  obtain ⟨ρ, hρ, hz, hn, hR⟩ := hinc t htU
  exact MovingRootVariation.eigenvector_at helim T hT c a d l₁ l₂ hli hsquare
    ω hω h₁ h₂ τ hτ ht hno t ρ hρ hz hn hR

end Maxrank444.MovingRootAssembly
