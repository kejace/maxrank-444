module

public import Maxrank444.Closure.FixedRepeatedNormalForms
public import Maxrank444.Closure.ExceptionalTransport
public import Maxrank444.Closure.ExceptionalLocal
public import Maxrank444.Closure.ExceptionalDouble
public import Maxrank444.Closure.FixedLiftRationalSelection
public import Maxrank444.Closure.ShiftCriterion

/-!
# Exceptional containment at a multiple eigenvalue

The selected eigenvalue is centered before choosing a cyclic normal form.
Whole-space containment is transported to its canonical eigenrow, so the
four local exclusions apply without any normalization of the original row.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.ExceptionalMultipleAssembly

open Polynomial FixedQuadraticTransport
open Step1Closure.HyperplanePairReduction

/-- Scalar centering preserves cyclicity. -/
theorem cyclic_center (M : AssemblyMatrix) (hM : AssemblyCyclic M) (θ : ℂ) :
    AssemblyCyclic (M - θ • 1) := by
  apply shiftCriterion_cyclic_of_eigenspaces
  intro a
  rw [shiftCriterion_eigenspace_eq_ker, sub_sub, ← add_smul]
  exact Step1Closure.FixedLiftRationalSelection.cyclic_shift_kernel_finrank_le_one M hM _

/-- A selected double root becomes a double root at zero after centering. -/
theorem centered_square (M : AssemblyMatrix) (θ : ℂ)
    (hθ : (X - C θ) ^ 2 ∣ M.charpoly) :
    (X : ℂ[X]) ^ 2 ∣ (M - θ • 1).charpoly := by
  obtain ⟨q, hq⟩ := hθ
  refine ⟨q.comp (X + C θ), ?_⟩
  rw [show (M - θ • 1).charpoly = M.charpoly.comp (X + C θ) from
    by simpa only [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] using
      Matrix.charpoly_sub_scalar M θ,
    hq, mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right]

/-- The centered member is realized by shifting the coefficient of the
identity slice, then applying the same similarity to every slice. -/
theorem centered_member (P : AssemblyMatrixˣ) (T : Tensor3 ℂ 4 4 4)
    (hT : T 0 = 1) (c : AssemblyVector) (θ : ℂ) (J : AssemblyMatrix)
    (hJ : inFrame P (assemblyCombination T c - θ • 1) = J) :
    assemblyCombination (tensorInFrame P T) (c - θ • Pi.single 0 1) = J := by
  rw [combination_inFrame, shifted_combination T hT, hJ]

/-- Whole-space exceptional containment uses any specified nonzero null
row of the centered normal form. -/
theorem containment_in_normalForm (P : AssemblyMatrixˣ) (T : Tensor3 ℂ 4 4 4)
    (c ρ : AssemblyVector) (θ : ℂ)
    (hcyc : AssemblyCyclic (assemblyCombination T c)) (hρ : ρ ≠ 0)
    (heig : Matrix.vecMul ρ (assemblyCombination T c) = θ • ρ)
    (J : AssemblyMatrix) (σ : AssemblyVector) (hσ : σ ≠ 0)
    (hnull : Matrix.vecMul σ J = 0)
    (hJ : inFrame P (assemblyCombination T c - θ • 1) = J)
    (hcontain : ∀ a, assemblyCombination T a ∈
      exceptionalSpace (assemblyCombination T c) ρ) :
    ∀ a, assemblyCombination (tensorInFrame P T) a ∈ exceptionalSpace J σ := by
  simpa only [hJ] using
    ExceptionalTransport.containment_toFrame_eigenrow P T _ hcyc ρ σ θ θ
      hρ hσ heig (by simpa only [hJ, sub_self, zero_smul] using hnull) hcontain

/-- The determinant classification supplies the alternatives needed by
the two-double-block local exclusion. -/
theorem not_contained22 (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (c : AssemblyVector) (θ : ℂ) (hθ : θ ≠ 0)
    (hM : assemblyCombination T c = FixedRepeatedBlocks.jordan22 θ) :
    ¬ ∀ a, assemblyCombination T a ∈
      exceptionalSpace (FixedRepeatedBlocks.jordan22 θ) (Pi.single 1 1) :=
  Step1Closure.ExceptionalDouble.not_exceptional_containment T hT
    (DeterminantForms.determinant_cases_of_repeated_factor T hT.1
      (DeterminantRepeated.exists_repeated_irreducible T hT)) c θ hθ hM

/-- Exceptional containment is impossible at a specified multiple eigenvalue
of a cyclic member of a standing slice space. -/
theorem not_contained_multiple (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (c : AssemblyVector) (θ : ℂ) (ρ : AssemblyVector)
    (hcyc : AssemblyCyclic (assemblyCombination T c)) (hρ : ρ ≠ 0)
    (heig : Matrix.vecMul ρ (assemblyCombination T c) = θ • ρ)
    (hmultiple : (X - C θ) ^ 2 ∣ (assemblyCombination T c).charpoly) :
    ¬ ∀ a, assemblyCombination T a ∈
      exceptionalSpace (assemblyCombination T c) ρ := by
  obtain ⟨P, hP⟩ := FixedRepeatedNormalForms.exists_normalForm _
    (cyclic_center _ hcyc θ) (centered_square _ θ hmultiple)
  intro hcontain
  have hlocal (J : AssemblyMatrix) (r : Fin 4)
      (hnull : Matrix.vecMul (Pi.single r 1) J = 0)
      (hJ : inFrame P (assemblyCombination T c - θ • 1) = J) :
      ∀ a, assemblyCombination (tensorInFrame P T) a ∈
        exceptionalSpace J (Pi.single r 1) :=
    containment_in_normalForm P T c ρ θ hcyc hρ heig J (Pi.single r 1)
      (by simp) hnull hJ hcontain
  rcases hP with hJ | ⟨μ, hμ, hJ⟩ | ⟨μ, hμ, hJ⟩ | ⟨ν, μ, hν, hμ, hne, hJ⟩
  · exact Step1Closure.ExceptionalLocal.not_contained_j4 (tensorInFrame P T)
      (ExceptionalTransport.standing_toFrame P T hT) (c - θ • Pi.single 0 1)
      (centered_member P T hT.1 c θ _ hJ)
      (hlocal _ 3 (by ext j; fin_cases j <;> simp [Matrix.row, step3J4]) hJ)
  · exact Step1Closure.ExceptionalLocal.not_contained31 (tensorInFrame P T)
      (ExceptionalTransport.standing_toFrame P T hT) (c - θ • Pi.single 0 1) μ hμ
      (centered_member P T hT.1 c θ _ hJ)
      (hlocal _ 2 (by
        ext j; fin_cases j <;> simp [Matrix.row, FixedRepeatedBlocks.jordan31]) hJ)
  · exact not_contained22 (tensorInFrame P T)
      (ExceptionalTransport.standing_toFrame P T hT) (c - θ • Pi.single 0 1) μ hμ
      (centered_member P T hT.1 c θ _ hJ)
      (hlocal _ 1 (by
        ext j; fin_cases j <;> simp [Matrix.row, FixedRepeatedBlocks.jordan22]) hJ)
  · exact Step1Closure.ExceptionalLocal.not_contained211 (tensorInFrame P T)
      (ExceptionalTransport.standing_toFrame P T hT) (c - θ • Pi.single 0 1)
      ν μ hν hμ hne (centered_member P T hT.1 c θ _ hJ)
      (hlocal _ 1 (by
        ext j; fin_cases j <;> simp [Matrix.row, FixedRepeatedBlocks.jordan211]) hJ)

end Maxrank444.ExceptionalMultipleAssembly
