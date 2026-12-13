module

public import Maxrank444.Closure.FixedRepeatedNormalForms
public import Maxrank444.Closure.ExceptionalTransport
public import Maxrank444.Closure.ExceptionalSimple
public import Maxrank444.Closure.FixedQuadraticDistinct
public import Maxrank444.Closure.DeterminantForms
public import Maxrank444.Closure.DeterminantRepeated
public import Maxrank444.Closure.FixedLiftRationalSelection
public import Maxrank444.Closure.ShiftCriterion

/-!
# Exceptional containment at an arbitrary simple eigenrow

The determinant classification leaves a repeated linear factor: a quadratic
square cannot have a simple characteristic root. Centering at that linear
factor and normalizing the cyclic member puts the selected simple root last
in either `3+1` or `2+1+1`. Whole exceptional containment then contradicts the
checked local simple-root exclusions.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.ExceptionalSimpleAssembly

open Polynomial FixedRepeatedNormalForms FixedRepeatedBlocks FixedQuadraticTransport
open Step1Closure.HyperplanePairReduction

/-- Scalar centering preserves cyclicity. -/
theorem cyclic_sub (M : AssemblyMatrix) (hc : AssemblyCyclic M) (t : ℂ) :
    AssemblyCyclic (M - t • 1) := by
  apply shiftCriterion_cyclic_of_eigenspaces
  intro a
  rw [shiftCriterion_eigenspace_eq_ker, sub_sub, ← add_smul]
  exact Step1Closure.FixedLiftRationalSelection.cyclic_shift_kernel_finrank_le_one M hc _

/-- Characteristic polynomials translate along with scalar centering. -/
theorem shift_charpoly (M : AssemblyMatrix) (t : ℂ) :
    (M - t • 1).charpoly = M.charpoly.comp (X + C t) := by
  simpa only [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] using
    Matrix.charpoly_sub_scalar M t

/-- The chosen repeated linear factor becomes a double root at zero. -/
theorem centered_square (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1) (c : AssemblyVector)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell) :
    (X : ℂ[X]) ^ 2 ∣ (assemblyCombination T c - ell c • 1).charpoly := by
  obtain ⟨q, hq⟩ := FixedRepeated.charpoly_factor T hT ell hf c
  rw [shift_charpoly, hq, mul_comp, pow_comp, sub_comp, X_comp, C_comp,
    add_sub_cancel_right]
  exact dvd_mul_right _ _

/-- The derivative test for a selected simple root survives centering. -/
theorem shift_simple (M : AssemblyMatrix) (t θ : ℂ) (hr : M.charpoly.IsRoot θ)
    (hs : M.charpoly.derivative.eval θ ≠ 0) :
    (M - t • 1).charpoly.IsRoot (θ - t) ∧
      (M - t • 1).charpoly.derivative.eval (θ - t) ≠ 0 := by
  rw [shift_charpoly]
  constructor
  · simpa only [IsRoot, eval_comp, eval_add, eval_X, eval_C, sub_add_cancel] using hr
  · simpa only [derivative_comp, derivative_add, derivative_X, derivative_C,
      add_zero, one_mul, eval_comp, eval_add, eval_X, eval_C, sub_add_cancel] using hs

/-- A quadratic determinant square has no simple characteristic root. -/
theorem not_quadratic_of_derivative (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (c : AssemblyVector) (θ : ℂ) (hr : (assemblyCombination T c).charpoly.IsRoot θ)
    (hs : (assemblyCombination T c).charpoly.derivative.eval θ ≠ 0)
    (Q : AssemblyMatrix) : ¬ Step3Quadratic T Q := by
  intro hQ
  have hp := FixedQuadraticDistinct.charpoly_square T Q hT hQ c
  have hq : (FixedQuadraticDistinct.spectralQuadratic Q c).eval θ = 0 := by
    apply mul_self_eq_zero.mp
    simpa only [IsRoot, hp, pow_two, eval_mul] using hr
  apply hs
  rw [hp]
  simp [derivative_pow, hq]

/-- A centered `3+1` frame excludes containment for the original eigenrow. -/
theorem not_contained31_fromFrame (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (c : AssemblyVector) (hc : AssemblyCyclic (assemblyCombination T c))
    (θ : ℂ) (ρ : AssemblyVector) (hρ : ρ ≠ 0)
    (he : Matrix.vecMul ρ (assemblyCombination T c) = θ • ρ)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (P : AssemblyMatrixˣ)
    (hM : inFrame P (assemblyCombination T c - ell c • 1) = jordan31 (θ - ell c)) :
    ¬ ∀ a, assemblyCombination T a ∈ exceptionalSpace (assemblyCombination T c) ρ := by
  intro hcontain
  have hM' : assemblyCombination (tensorInFrame P T) (c - ell c • Pi.single 0 1) =
      jordan31 (θ - ell c) := by
    rw [combination_inFrame, shifted_combination T hT.1, hM]
  apply Step1Closure.ExceptionalSimple.not_contained_jordan31 (tensorInFrame P T)
    (ExceptionalTransport.standing_toFrame P T hT) ell
    (ExceptionalTransport.repeatedFactor_toFrame P T ell hf)
    (c - ell c • Pi.single 0 1) (FixedRepeated.centered_mem ell hf.1 c)
    (θ - ell c) hM'
  have hσ : Matrix.vecMul (Pi.single 3 1) (inFrame P
      (assemblyCombination T c - ell c • 1)) = (θ - ell c) • Pi.single 3 1 := by
    rw [hM]
    ext i
    fin_cases i <;> simp [jordan31, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
  simpa only [hM] using ExceptionalTransport.containment_toFrame_eigenrow P T
    (assemblyCombination T c) hc ρ (Pi.single 3 1) θ (ell c) hρ (by simp) he hσ hcontain

/-- The same descent applies with a second distinct nonzero simple root. -/
theorem not_contained211_fromFrame (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (c : AssemblyVector) (hc : AssemblyCyclic (assemblyCombination T c))
    (θ : ℂ) (ρ : AssemblyVector) (hρ : ρ ≠ 0)
    (he : Matrix.vecMul ρ (assemblyCombination T c) = θ • ρ)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (P : AssemblyMatrixˣ) (ν : ℂ) (hν : ν ≠ 0) (ht : θ - ell c ≠ 0)
    (hM : inFrame P (assemblyCombination T c - ell c • 1) = jordan211 ν (θ - ell c)) :
    ¬ ∀ a, assemblyCombination T a ∈ exceptionalSpace (assemblyCombination T c) ρ := by
  intro hcontain
  have hM' : assemblyCombination (tensorInFrame P T) (c - ell c • Pi.single 0 1) =
      jordan211 ν (θ - ell c) := by
    rw [combination_inFrame, shifted_combination T hT.1, hM]
  apply Step1Closure.ExceptionalSimple.not_contained_jordan211 (tensorInFrame P T)
    (ExceptionalTransport.standing_toFrame P T hT) ell
    (ExceptionalTransport.repeatedFactor_toFrame P T ell hf)
    (c - ell c • Pi.single 0 1) (FixedRepeated.centered_mem ell hf.1 c)
    ν (θ - ell c) hν ht hM'
  have hσ : Matrix.vecMul (Pi.single 3 1) (inFrame P
      (assemblyCombination T c - ell c • 1)) = (θ - ell c) • Pi.single 3 1 := by
    rw [hM]
    ext i
    fin_cases i <;> simp [jordan211, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
  simpa only [hM] using ExceptionalTransport.containment_toFrame_eigenrow P T
    (assemblyCombination T c) hc ρ (Pi.single 3 1) θ (ell c) hρ (by simp) he hσ hcontain

/-- A repeated linear determinant factor suffices at any specified simple eigenrow. -/
theorem not_contained_of_repeated (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (c : AssemblyVector) (hc : AssemblyCyclic (assemblyCombination T c))
    (θ : ℂ) (ρ : AssemblyVector) (hρ : ρ ≠ 0)
    (he : Matrix.vecMul ρ (assemblyCombination T c) = θ • ρ)
    (hs : (assemblyCombination T c).charpoly.derivative.eval θ ≠ 0)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell) :
    ¬ ∀ a, assemblyCombination T a ∈ exceptionalSpace (assemblyCombination T c) ρ := by
  have hr := FixedQuadraticDistinct.charpoly_root_of_eigenrow _ θ ρ hρ he
  obtain ⟨hr', hs'⟩ := shift_simple _ (ell c) θ hr hs
  obtain ⟨P, ht, hP⟩ := exists_simple_normalForm_of_derivative _ (cyclic_sub _ hc _)
    (centered_square T hT.1 c ell hf) _ hr' hs'
  rcases hP with h31 | ⟨ν, hν, _, h211⟩
  · exact not_contained31_fromFrame T hT c hc θ ρ hρ he ell hf P h31
  · exact not_contained211_fromFrame T hT c hc θ ρ hρ he ell hf P ν hν ht h211

/-- Under standing hypotheses, a simple eigenrow of a cyclic member never
has its whole slice space contained in the exceptional family. -/
theorem not_contained (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (c : AssemblyVector) (hc : AssemblyCyclic (assemblyCombination T c))
    (θ : ℂ) (ρ : AssemblyVector) (hρ : ρ ≠ 0)
    (he : Matrix.vecMul ρ (assemblyCombination T c) = θ • ρ)
    (hs : (assemblyCombination T c).charpoly.derivative.eval θ ≠ 0) :
    ¬ ∀ a, assemblyCombination T a ∈ exceptionalSpace (assemblyCombination T c) ρ := by
  rcases DeterminantForms.determinant_cases_of_repeated_factor T hT.1
    (DeterminantRepeated.exists_repeated_irreducible T hT) with ⟨ell, hf⟩ | ⟨Q, hQ⟩
  · exact not_contained_of_repeated T hT c hc θ ρ hρ he hs ell hf
  · exact False.elim (not_quadratic_of_derivative T hT.1 c θ
      (FixedQuadraticDistinct.charpoly_root_of_eigenrow _ θ ρ hρ he) hs Q hQ)

/-- Avoidance form for choosing a slice outside the exceptional family. -/
theorem exists_outside (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (c : AssemblyVector) (hc : AssemblyCyclic (assemblyCombination T c))
    (θ : ℂ) (ρ : AssemblyVector) (hρ : ρ ≠ 0)
    (he : Matrix.vecMul ρ (assemblyCombination T c) = θ • ρ)
    (hs : (assemblyCombination T c).charpoly.derivative.eval θ ≠ 0) :
    ∃ a, assemblyCombination T a ∉ exceptionalSpace (assemblyCombination T c) ρ :=
  not_forall.mp (not_contained T hT c hc θ ρ hρ he hs)

end Maxrank444.ExceptionalSimpleAssembly
