module

public import Maxrank444.Closure.MovingLinearSelection
public import Maxrank444.Closure.MovingSimpleDescent
public import Maxrank444.Closure.MovingRepeatedOrbit

@[expose] public section

namespace Maxrank444.MovingSimpleAlternative
open MovingQuotient MovingLiftColumns MovingLinearSelection

variable {T : Tensor3 ℂ 4 4 4} {c : AssemblyVector} {ω : AssemblyMatrix}
  {D : Step3RestrictedData T c ω} {C : RestrictedModel D}

/-- Coincidence of the selected and lifted roots forces multiplicity. -/
theorem distinct_of_simple (S : MovingCharacter C)
    (hs : (assemblyCombination T c).charpoly.derivative.eval (eigenvalue S) ≠ 0) :
    D.θ ≠ eigenvalue S := by
  intro h
  apply hs
  rw [← h, ← MovingSimpleRows.cofactor_evaluation C, h]
  exact cofactor_character_root D.θ C.q S.ρ

/-- Once the finitely many simple linear branches have been avoided, a simple
    lifted eigenvalue forces a second simple eigenvalue and cannot be linear. -/
theorem residual_pair (S : MovingCharacter C) (hT : AssemblyStanding T)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (havoid : ∀ lam, NormalizedLinearEigenvalue T lam → ¬ simpleLinearData T lam c)
    (hs : (assemblyCombination T c).charpoly.derivative.eval (eigenvalue S) ≠ 0) :
    (assemblyCombination T c).charpoly.derivative.eval D.θ ≠ 0 ∧
      ∀ lam, NormalizedLinearEigenvalue T lam → lam c ≠ eigenvalue S := by
  have hd := distinct_of_simple S hs
  obtain ⟨f, hf₀, hfθ⟩ := MovingRepeatedOrbit.exists_hyperplane_eigenvector D
  have hn : ∀ lam, NormalizedLinearEigenvalue T lam → lam c ≠ eigenvalue S := by
    intro lam hl he
    apply havoid lam hl
    unfold simpleLinearData
    rw [he]
    exact ⟨hs, D.θ, vector S, f, hd, (vector_spec S).1, hf₀, (vector_spec S).2, hfθ,
      distinct_root_column S hT.1 hd.symm f hf₀ hfθ⟩
  refine ⟨?_, hn⟩
  intro hm
  obtain ⟨lam, hl, he, _, hdet⟩ := MovingSimpleDescent.linear_branch S hT ell hf hs hm
  exact hn lam ⟨hl, hdet⟩ he

end Maxrank444.MovingSimpleAlternative
