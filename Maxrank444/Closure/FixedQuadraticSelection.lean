module

public import Maxrank444.Closure.FixedQuadraticDistinct
public import Maxrank444.Closure.FixedQuadraticEncoding
public import Maxrank444.Closure.FixedRepeatedChoice

@[expose] public section

namespace Maxrank444.FixedQuadraticSelection

/-- Project a general family to coefficients and intersect with a prescribed nonzero test. -/
theorem project_with_test (T : Tensor3 ℂ 4 4 4) (P : AssemblyVector → AssemblyMatrix → Prop)
    (h : AssemblyGeneral T P) (p : MvPolynomial (Fin 4) ℂ) (hp : p ≠ 0) :
    Step3GeneralOn Set.univ (fun c ↦ MvPolynomial.eval c p ≠ 0 ∧
      ∃ ω, AssemblyCyclicData T c ω ∧ P c ω) := by
  obtain ⟨x, r, hn, hr⟩ := Step1Closure.FixedSymmetrizerChart.general_chart T P h
  obtain ⟨q, ⟨c, _, hc⟩, hq⟩ := FixedRepeatedDescent.coefficient_general_of_chart
    (fun c ↦ ∃ ω, AssemblyCyclicData T c ω ∧ P c ω) r hn
    (fun c s hs ↦ ⟨_, hr c s hs⟩)
  have hne : q ≠ 0 := fun hz ↦ hc (by rw [hz, map_zero])
  refine ⟨p * q, ?_, ?_⟩
  · by_contra hz
    apply mul_ne_zero hp hne
    apply MvPolynomial.funext
    intro a
    rw [map_zero]
    exact not_ne_iff.mp (fun hne' ↦ hz ⟨a, Set.mem_univ a, hne'⟩)
  · intro a ha htest
    rw [map_mul, mul_ne_zero_iff] at htest
    exact ⟨htest.1, hq a ha htest.2⟩

/-- Only the root recorded by the fixed member is needed, not both quadratic roots. -/
theorem general_selected_root (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : T 0 = 1) (hQ : Step3Quadratic T Q) (hf : Step3FixedInput T) :
    Step3GeneralOn Set.univ (fun c ↦ ∃ θ : ℂ,
      (assemblyCombination T c - θ • 1).det = 0 ∧
        FixedQuadraticEncoding.sharedNullLines T (c - θ • Pi.single 0 1)) := by
  obtain ⟨q, hn, hq⟩ := project_with_test T _ hf _
    (FixedQuadraticDistinct.distinctPolynomial_ne_zero T Q hT hQ)
  refine ⟨q, hn, ?_⟩
  intro c hc hne
  obtain ⟨hp, ω, hdata, D, hfixed⟩ := hq c hc hne
  refine ⟨D.θ, Matrix.exists_vecMul_eq_zero_iff.mp ⟨D.ρ, D.rho_ne, ?_⟩,
    FixedQuadraticDistinct.fixed_member_shifted_point D hfixed hT Q hQ hp hdata.1⟩
  rw [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one, D.eigenrow, sub_self]

end Maxrank444.FixedQuadraticSelection
