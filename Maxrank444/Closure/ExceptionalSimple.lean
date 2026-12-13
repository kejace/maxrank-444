module

public import Maxrank444.Closure.HyperplanePairReduction
public import Maxrank444.Closure.FixedRepeatedBlocks

/-!
# Exclusion of exceptional families at a simple eigenvalue

The simple eigenrow is coordinate `3`. Symmetrizer tests determine the
other blocks, and exact determinant persistence forces one of their two
coordinate eigenlines. Linearity makes one orientation common to all slices.
This implements the simple-block case of §2.3 of
`docs/research/step1_omega_pfaffian.md`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step1Closure.ExceptionalSimple

open scoped BigOperators Matrix
open HyperplanePairReduction FixedRepeatedBlocks

/-- Exceptional containment for the last coordinate row gives precisely the
restriction tests used by the checked simple-block calculations. -/
theorem restriction_of_exceptional (M A : AssemblyMatrix)
    (hA : A ∈ exceptionalSpace M (Pi.single 3 1)) :
    ∀ σ, Step3Symmetrizer M σ → step3Restriction step3J4Hyperplane σ A = 0 := by
  intro σ hσ
  have h01 := hA σ hσ.1 hσ.2 (Pi.single 0 1) (by simp)
    (Pi.single 1 1) (by simp)
  have h02 := hA σ hσ.1 hσ.2 (Pi.single 0 1) (by simp)
    (Pi.single 2 1) (by simp)
  have h12 := hA σ hσ.1 hσ.2 (Pi.single 1 1) (by simp)
    (Pi.single 2 1) (by simp)
  simp only [Matrix.mulVec_single_one, single_one_dotProduct, Matrix.col_apply] at h01 h02 h12
  ext i
  fin_cases i <;>
    simpa [step3Restriction, step3J4Hyperplane, Matrix.mul_apply,
      Fin.sum_univ_succ] using (by assumption : _)

/-- A linear family covered by two fixed eigenline conditions satisfies one
condition everywhere. The orientation cannot vary with the coefficient. -/
theorem uniform_orientation (F G : AssemblyVector →ₗ[ℂ] AssemblyVector)
    (e f : AssemblyVector)
    (h : ∀ a, (∃ d : ℂ, F a = d • e) ∨ (∃ d : ℂ, G a = d • f)) :
    (∀ a, ∃ d : ℂ, F a = d • e) ∨ (∀ a, ∃ d : ℂ, G a = d • f) := by
  let R := (Submodule.span ℂ {e}).comap F
  let L := (Submodule.span ℂ {f}).comap G
  by_cases hR : R = ⊤
  · left
    intro a
    have ha : a ∈ R := by rw [hR]; exact Submodule.mem_top
    simpa only [R, Submodule.mem_comap, Submodule.mem_span_singleton, eq_comm] using ha
  by_cases hL : L = ⊤
  · right
    intro a
    have ha : a ∈ L := by rw [hL]; exact Submodule.mem_top
    simpa only [L, Submodule.mem_comap, Submodule.mem_span_singleton, eq_comm] using ha
  let W : Bool → Submodule ℂ AssemblyVector := fun b ↦ cond b L R
  have hW : ∀ b, W b ≠ ⊤ := by
    intro b
    cases b
    · exact hR
    · exact hL
  obtain ⟨a, ha⟩ := Submodule.exists_forall_notMem_of_forall_ne_top W hW
  rcases h a with ⟨d, hd⟩ | ⟨d, hd⟩
  · exact False.elim (ha false (Submodule.mem_span_singleton.mpr ⟨d, hd.symm⟩))
  · exact False.elim (ha true (Submodule.mem_span_singleton.mpr ⟨d, hd.symm⟩))

/-- The standing small-slice exclusion rules out a cover by one fixed right
eigenline condition and one fixed left eigenline condition. -/
theorem no_pointwise_eigenline_alternative (T : Tensor3 ℂ 4 4 4)
    (hT : AssemblyStanding T) (e f : AssemblyVector) (he : e ≠ 0) (hf : f ≠ 0)
    (h : ∀ a,
      (∃ d : ℂ, (assemblyCombination T a).mulVec e = d • e) ∨
      (∃ d : ℂ, Matrix.vecMul f (assemblyCombination T a) = d • f)) : False := by
  classical
  let F := step3Evaluation T e
  let G := step3Evaluation (fun k ↦ (T k).transpose) f
  have hG (a : AssemblyVector) : G a = Matrix.vecMul f (assemblyCombination T a) := by
    change (assemblyCombination (fun k ↦ (T k).transpose) a).mulVec f = _
    rw [transpose_combination, Matrix.mulVec_transpose]
  have hFG : ∀ a, (∃ d : ℂ, F a = d • e) ∨ (∃ d : ℂ, G a = d • f) := by
    intro a
    rw [hG]
    exact h a
  rcases uniform_orientation F G e f hFG with hR | hL
  · choose d hd using fun k : Fin 4 ↦ hR (Pi.single k 1)
    apply hT.2.1 (smallSlice_of_right_eigenvector T e he d ?_)
    intro k
    simpa [F, step3Evaluation, assemblyCombination] using hd k
  · choose d hd using fun k : Fin 4 ↦ hL (Pi.single k 1)
    apply hT.2.1 (smallSlice_of_left_eigenvector T f hf d ?_)
    intro k
    simpa [hG, assemblyCombination] using hd k

/-- The exceptional family for the last coordinate of `3+1` cannot contain
the slice space. The symmetrizer tests force `simpleFamily31`; the determinant
at `ell(a) * t` has degree-two obstruction `r 0 * p 2`. The checked pointwise
test therefore gives the fixed right or left line used below. In fact this
argument does not require the simple eigenvalue to be nonzero. -/
theorem not_contained_jordan31 (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (c : AssemblyVector) (hc : ell c = 0) (θ : ℂ)
    (hM : assemblyCombination T c = jordan31 θ) :
    ¬ ∀ a, assemblyCombination T a ∈ exceptionalSpace (jordan31 θ) (Pi.single 3 1) := by
  intro hcontain
  apply no_pointwise_eigenline_alternative T hT
    (Pi.single 0 1) (Pi.single 2 1) (by simp) (by simp)
  intro a
  exact simple_fixed_eigenline31 T hT.1 ell hf c a hc θ hM
    (restriction_of_exceptional _ _ (hcontain a))

/-- The analogous exclusion for `2+1+1`. Symmetrizer tests give
`simpleFamily211`. Derivative persistence first forces the scalar part of
the double block to equal `ell(a)`; the degree-two determinant coefficient
then forces `r 0 * p 1 = 0`. Thus a fixed right or left eigenline covers
the whole slice space, contradicting standing. Distinctness of the two
nonzero simple eigenvalues is not needed for this stronger statement. -/
theorem not_contained_jordan211 (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (c : AssemblyVector) (hc : ell c = 0) (ν θ : ℂ) (hν : ν ≠ 0) (hθ : θ ≠ 0)
    (hM : assemblyCombination T c = jordan211 ν θ) :
    ¬ ∀ a, assemblyCombination T a ∈
      exceptionalSpace (jordan211 ν θ) (Pi.single 3 1) := by
  intro hcontain
  apply no_pointwise_eigenline_alternative T hT
    (Pi.single 0 1) (Pi.single 1 1) (by simp) (by simp)
  intro a
  exact simple_fixed_eigenline211 T hT.1 ell hf c a hc ν θ hν hθ hM
    (restriction_of_exceptional _ _ (hcontain a))

end Maxrank444.Step1Closure.ExceptionalSimple
