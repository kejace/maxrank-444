module

public import Maxrank444.Closure.ResidualQuadraticAvoidance
public import Maxrank444.Closure.ResidualQuadraticSplit
public import Maxrank444.Closure.ExceptionalMultiplicity

@[expose] public section

namespace Maxrank444.ResidualQuadraticAssembly
open MovingLinearSelection MovingLiftColumns MovingQuotient ResidualQuadraticEncoding

/-- The residual quadratic either splits into linear branches, already excluded
    on the first open, or contributes one additional open by incidence descent. -/
theorem moving_repeated
    (hlin : ∀ (T : Tensor3 ℂ 4 4 4), AssemblyStanding T →
      ∀ ell, Step3RepeatedFactor T ell →
      ∃ p : MvPolynomial (Fin 4) ℂ, p ≠ 0 ∧ ∀ c, MvPolynomial.eval c p ≠ 0 →
        ∀ lam, NormalizedLinearEigenvalue T lam → ¬ simpleLinearData T lam c)
    (hdesc : ∀ (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix),
      Q.transpose = Q → Q 0 0 = 1 → 2 < Q.rank →
      Step3GeneralOn Set.univ (fun c ↦ ∃ θ : ℂ,
        let b := c - θ • Pi.single 0 1
        b ⬝ᵥ Q.mulVec b = 0 ∧ residualEigenlines T b) →
      Step3GeneralOn {b | b ⬝ᵥ Q.mulVec b = 0} (residualEigenlines T)) :
    Gap_Step3MovingRepeated := by
  apply MovingRepeatedOrbit.gap_step3MovingRepeated_of_no_general_simple
  intro T ell hT hf _
  obtain ⟨p, hp, hav⟩ := hlin T hT ell hf
  obtain ⟨hell, Q, hdet⟩ := hf
  have hf : Step3RepeatedFactor T ell := ⟨hell, Q, hdet⟩
  rcases ResidualQuadraticSplit.dichotomy T hT.1 ell hell Q hdet with
    ⟨R, hR, h00, hr, hval⟩ | hsplit
  · have hdet' : ∀ c, (assemblyCombination T c).det = ell c ^ 2 * (c ⬝ᵥ R.mulVec c) :=
      fun c ↦ by rw [hdet, hval]
    obtain ⟨q, hq, havoid⟩ := ResidualQuadraticDescent.avoid_centered_pairs T hT ell hell
      R hR h00 hr hdet' (hdesc T R hR h00 hr)
    refine ⟨p * q, mul_ne_zero hp hq, ?_⟩
    intro c ω _ hc D C S
    rw [map_mul] at hc
    apply Step1Closure.square_dvd_of_derivative_zero _ _ (MovingRepeatedOrbit.eigenvalue_isRoot S)
    by_contra hs
    exact havoid c (right_ne_zero_of_mul hc) (eigenvalue S)
      (ResidualQuadraticDescent.centered_pair S hT ell hf (hav c (left_ne_zero_of_mul hc)) hs)
  · refine ⟨p, hp, ?_⟩
    intro c ω _ hc D C S
    have he := MovingRepeatedOrbit.eigenvalue_isRoot S
    apply Step1Closure.square_dvd_of_derivative_zero _ _ he
    by_contra hs
    obtain ⟨lam, hl, hν⟩ := hsplit c _ he hs
    exact (MovingSimpleAlternative.residual_pair S hT ell hf (hav c hc) hs).2 lam hl hν.symm

end Maxrank444.ResidualQuadraticAssembly
