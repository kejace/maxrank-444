module

public import Maxrank444.Closure.ResidualQuadraticEncoding
public import Maxrank444.Closure.ResidualQuadraticDescent

@[expose] public section

namespace Maxrank444.ResidualQuadraticDescent
open ResidualQuadraticEncoding MovingLinearSelection

/-- The constructible family of translated simple pairs cannot dominate the
    slice space if its incidence descends to the residual quadric. -/
theorem avoid_centered_pairs (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hell : ell (Pi.single 0 1) = 1)
    (Q : AssemblyMatrix) (hQ : Q.transpose = Q) (h00 : Q 0 0 = 1) (hr : 2 < Q.rank)
    (hdet : ∀ c, (assemblyCombination T c).det = ell c ^ 2 * (c ⬝ᵥ Q.mulVec c))
    (hdesc : Step3GeneralOn Set.univ (fun c ↦ ∃ θ : ℂ,
        let b := c - θ • Pi.single 0 1
        b ⬝ᵥ Q.mulVec b = 0 ∧ residualEigenlines T b) →
      Step3GeneralOn {b | b ⬝ᵥ Q.mulVec b = 0} (residualEigenlines T)) :
    ∃ p : MvPolynomial (Fin 4) ℂ, p ≠ 0 ∧ ∀ c, MvPolynomial.eval c p ≠ 0 →
      ∀ θ : ℂ, ¬ simplePair T (c - θ • Pi.single 0 1) := by
  let P := fun c : AssemblyVector ↦ ∃ θ : ℂ, residualEigenlines T (c - θ • Pi.single 0 1)
  have hn : ¬ Step3GeneralOn Set.univ P := by
    rintro ⟨q, hq, hg⟩
    apply not_general T hT ell hell Q hQ h00 hr hdet
    apply hdesc
    refine ⟨q, hq, ?_⟩
    intro c hc hqc
    obtain ⟨θ, hθ⟩ := hg c hc hqc
    exact ⟨θ, on_quadric T hT.1 ell hell Q hdet _ hθ, hθ⟩
  obtain ⟨p, hp, hz⟩ := constructible_annihilator P
    (exists_centeredResidualEigenlines_constructible T) hn
  exact ⟨p, hp, fun c hc θ hθ ↦ hc (hz c ⟨θ, hθ⟩)⟩

end Maxrank444.ResidualQuadraticDescent
