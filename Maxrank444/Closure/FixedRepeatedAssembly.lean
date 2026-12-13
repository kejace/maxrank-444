module

public import Maxrank444.Closure.FixedRepeatedNormalForms
public import Maxrank444.Closure.FixedRepeatedSimpleFrame
public import Maxrank444.Closure.FixedRepeatedMultipleFrame
public import Maxrank444.Closure.FixedRepeatedSpectrum
public import Maxrank444.Closure.FixedQuadraticSelection
public import Maxrank444.Closure.FixedLiftRationalSelection
public import Maxrank444.Closure.ShiftCriterion

@[expose] public section

namespace Maxrank444.FixedRepeatedAssembly
open Polynomial FixedRepeatedDescent FixedRepeatedNormalForms FixedRepeatedSimpleFrame

lemma cyclic_sub (M : AssemblyMatrix) (hc : AssemblyCyclic M) (t : ℂ) :
    AssemblyCyclic (M - t • 1) := by
  apply shiftCriterion_cyclic_of_eigenspaces
  intro a
  rw [shiftCriterion_eigenspace_eq_ker, sub_sub, ← add_smul]
  exact Step1Closure.FixedLiftRationalSelection.cyclic_shift_kernel_finrank_le_one M hc _

lemma shift_poly (M : AssemblyMatrix) (t : ℂ) :
    (M - t • 1).charpoly = M.charpoly.comp (X + C t) := by
  simpa only [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] using
    Matrix.charpoly_sub_scalar M t

lemma centered_square (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1) (c : AssemblyVector)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell) :
    (X : ℂ[X]) ^ 2 ∣ (assemblyCombination T c - ell c • 1).charpoly := by
  obtain ⟨he, Q, hQ⟩ := hf
  rw [shift_poly, FixedRepeatedSpectrum.charpoly_factor T hT ell he Q hQ c,
    mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right]
  exact dvd_mul_right _ _

lemma shift_simple (M : AssemblyMatrix) (t θ : ℂ) (hr : M.charpoly.IsRoot θ)
    (hs : ¬ (X - C θ) ^ 2 ∣ M.charpoly) :
    (M - t • 1).charpoly.IsRoot (θ - t) ∧
      ¬ (X - C (θ - t)) ^ 2 ∣ (M - t • 1).charpoly := by
  rw [shift_poly]
  constructor
  · simpa only [IsRoot, eval_comp, eval_add, eval_X, eval_C, sub_add_cancel] using hr
  · rintro ⟨q, hq⟩
    have he := congrArg (fun p : ℂ[X] ↦ p.comp (X - C t)) hq
    change (M.charpoly.comp _).comp _ = (_ * q).comp _ at he
    rw [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X,
      mul_comp, pow_comp, sub_comp, X_comp, C_comp, map_sub] at he
    rw [show (X : ℂ[X]) - C t - (C θ - C t) = X - C θ by ring] at he
    exact hs ⟨_, he⟩

lemma multiple_case {T c ω} (D : Step3RestrictedData T c ω) (hT : T 0 = 1)
    (hc : AssemblyCyclic (assemblyCombination T c)) (hfixed : Step3FixedMember D)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell) (hθ : D.θ = ell c) :
    rightAlternative T ell c := by
  obtain ⟨P, hP⟩ := exists_normalForm _ (cyclic_sub _ hc _) (centered_square T hT c ell hf)
  apply FixedRepeatedMultipleFrame.rightAlternative_of_frame D hT ell hf hfixed hθ P
  rcases hP with h | h | h | ⟨ν, θ, hn, ht, _, he⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨ν, θ, hn, ht, he⟩))

lemma simple_case {T c ω} (D : Step3RestrictedData T c ω) (hT : T 0 = 1)
    (hc : AssemblyCyclic (assemblyCombination T c)) (hfixed : Step3FixedMember D)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (hr : (assemblyCombination T c).charpoly.IsRoot D.θ)
    (hs : ¬ (X - C D.θ) ^ 2 ∣ (assemblyCombination T c).charpoly) :
    rightAlternative T ell c ∨ rightAlternative (transposeTensor T) ell c := by
  obtain ⟨hr', hs'⟩ := shift_simple _ (ell c) _ hr hs
  obtain ⟨P, ht, hP⟩ := exists_simple_normalForm _ (cyclic_sub _ hc _)
    (centered_square T hT c ell hf) _ hr' hs'
  rcases hP with h | ⟨ν, hn, hne, h⟩
  · exact simple_fixed_alternative31_fromFrame D hT ell hf P _ ht rfl h hfixed
  · exact simple_fixed_alternative211_fromFrame D hT ell hf P ν _ hn ht hne.symm rfl h hfixed

end Maxrank444.FixedRepeatedAssembly

namespace Maxrank444
open FixedRepeatedAssembly

/-- The repeated factor can vary with the selected eigenvalue before finite descent. -/
theorem gap_step3FixedRepeated : Gap_Step3FixedRepeated := by
  intro T ell hT hf hfixed
  obtain ⟨p, ⟨b, _, hb⟩, hp⟩ := FixedRepeatedSpectrum.general_spectral_classification T hT.1 ell hf
  obtain ⟨q, hn, hq⟩ := FixedQuadraticSelection.project_with_test T _ hfixed p
    (fun he ↦ hb (by rw [he, map_zero]))
  apply FixedRepeatedChoice.planeInput_of_general_cyclic_choice T hT
  refine ⟨q, hn, ?_⟩
  intro c hc hne
  obtain ⟨ht, ω, hdata, D, hd⟩ := hq c hc hne
  refine ⟨hdata.1, ?_⟩
  have hr := FixedQuadraticDistinct.charpoly_root_of_eigenrow _ D.θ D.ρ D.rho_ne D.eigenrow
  rcases hp c hc ht D.θ hr with ⟨l, hl, he⟩ | hs
  · exact ⟨l, hl, Or.inl (multiple_case D hT.1 hdata.1 hd l hl he)⟩
  · exact ⟨ell, hf, simple_case D hT.1 hdata.1 hd ell hf hr hs⟩

end Maxrank444
