module

public import Maxrank444.Closure.MovingSimpleCorrection
public import Maxrank444.Closure.MovingSimpleRows
public import Maxrank444.Closure.FixedRepeated

@[expose] public section

namespace Maxrank444.MovingSimpleDescent
open MovingQuotient MovingLiftColumns MovingSimpleCorrection

/-- A simple lifted root above a multiple selected eigenvalue belongs to a
    global linear eigenvalue branch, determined by one normalized eigenrow. -/
theorem linear_branch {T : Tensor3 ℂ 4 4 4} {c : AssemblyVector} {ω : AssemblyMatrix}
    {D : Step3RestrictedData T c ω} {C : RestrictedModel D} (S : MovingCharacter C)
    (hT : AssemblyStanding T) (ell : AssemblyVector →ₗ[ℂ] ℂ)
    (hf : Step3RepeatedFactor T ell)
    (hs : (assemblyCombination T c).charpoly.derivative.eval (eigenvalue S) ≠ 0)
    (hm : (assemblyCombination T c).charpoly.derivative.eval D.θ = 0) :
    ∃ lam : AssemblyVector →ₗ[ℂ] ℂ, lam (Pi.single 0 1) = 1 ∧ lam c = eigenvalue S ∧
      (∀ d ∈ lam.ker, (assemblyCombination T d).det = 0) ∧
      ∀ d, (assemblyCombination T d - lam d • (1 : AssemblyMatrix)).det = 0 := by
  have hd : D.θ ≠ eigenvalue S := fun h ↦ hs (h ▸ hm)
  have hn : eigenvalue S ≠ ell c := by
    intro he
    exact hs (he.symm ▸ (FixedRepeated.repeated_root T hT.1 ell hf c).2)
  obtain ⟨l, f, _, hl, hle, _, hv, hr, hspan⟩ :=
    MovingSimpleRows.exists_normalized_row_and_repeated_vector C S hT hs hd hm
  have he := (vector_spec S).2
  exact ⟨eigenvalueFunctional T (vector S) l, eigenvalueFunctional_identity T hT.1 _ _ hle,
    eigenvalueFunctional_base T c _ _ _ he hle,
    global_linear_eigenvalue T hT.1 ell hf c (vector S) f l D.ρ _ _ hd hn he hv hl hle hr
      (fun d ↦ (hspan d).2) (fun d ↦ (hspan d).1)⟩

end Maxrank444.MovingSimpleDescent
