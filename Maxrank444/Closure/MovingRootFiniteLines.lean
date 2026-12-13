module

public import Maxrank444.Closure.MovingRootCoefficientTest
public import Maxrank444.Closure.FixedLiftRationalSelection
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Finite eigenlines for the moving-root pencil

Cyclicity makes every eigenspace at most one-dimensional. Choosing one
nonzero vector for each eigenvalue therefore converts a cover by arbitrary
common eigenvectors into the finite cover excluded by the coefficient test.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.MovingRootFiniteLines

open Step1Closure
open scoped Matrix

/-- The matrix shift kernel is exactly the endomorphism eigenspace. -/
theorem eigenspace_eq_ker (M : AssemblyMatrix) (μ : ℂ) :
    Module.End.eigenspace M.toLin' μ = LinearMap.ker (M - μ • 1).mulVecLin :=
  Submodule.ext fun v ↦ by
    simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] using
      (show v ∈ Module.End.eigenspace M.toLin' μ ↔ M.mulVec v = μ • v from
        Module.End.mem_eigenspace_iff)

/-- A cyclic matrix has at most one eigenline at each eigenvalue. -/
theorem eigenspace_finrank_le_one (M : AssemblyMatrix)
    (hM : AssemblyCyclic M) (μ : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace M.toLin' μ) ≤ 1 :=
  (eigenspace_eq_ker M μ).symm ▸
    FixedLiftRationalSelection.cyclic_shift_kernel_finrank_le_one M hM μ

/-- Nonzero eigenvectors of a cyclic matrix at the same eigenvalue differ
by a nonzero scalar, including at repeated roots of the characteristic polynomial. -/
theorem eigenvectors_proportional (M : AssemblyMatrix) (hM : AssemblyCyclic M)
    (μ : ℂ) (v w : AssemblyVector) (hv : v ≠ 0) (hw : w ≠ 0)
    (hMv : M.mulVec v = μ • v) (hMw : M.mulVec w = μ • w) :
    ∃ r : ℂ, r ≠ 0 ∧ r • v = w :=
  let E := Module.End.eigenspace M.toLin' μ
  let v' : E := ⟨v, Module.End.mem_eigenspace_iff.mpr hMv⟩
  let w' : E := ⟨w, Module.End.mem_eigenspace_iff.mpr hMw⟩
  have hv' : v' ≠ 0 := fun hz ↦ hv (congrArg Subtype.val hz)
  have hμ : Module.End.HasEigenvalue M.toLin' μ :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨v'.property, hv⟩
  have hpos : 0 < Module.finrank ℂ E := by
    simpa only [finrank_bot] using
      (Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hμ))
  have hdim : Module.finrank ℂ E = 1 :=
    Nat.le_antisymm (eigenspace_finrank_le_one M hM μ) hpos
  (exists_smul_eq_of_finrank_eq_one hdim hv' w').elim fun r hr ↦
    have he : r • v = w := congrArg Subtype.val hr
    ⟨r, (fun hz ↦ hw (he.symm.trans (by simp only [hz, zero_smul]))), he⟩

/-- An eigenvector equation descends through nonzero rescaling. -/
theorem eigenvector_of_smul (B : AssemblyMatrix) (v : AssemblyVector)
    (α r : ℂ) (hr : r ≠ 0)
    (h : B.mulVec (r • v) = α • (r • v)) : B.mulVec v = α • v := by
  simpa [Matrix.mulVec_smul, smul_smul, mul_comm, mul_left_comm, mul_assoc, hr]
    using congrArg (fun x : AssemblyVector ↦ r⁻¹ • x) h

/-- Convert arbitrary common eigenvectors into a cover by fixed representatives
indexed by the finite spectrum. No infinitude assumption on the parameter set is
needed for this conversion. -/
theorem finite_cover_of_common_eigenvectors (M A D : AssemblyMatrix)
    (hM : AssemblyCyclic M) (U : Set ℂ)
    (hcover : ∀ t ∈ U, ∃ μ α : ℂ, ∃ w : AssemblyVector,
      w ≠ 0 ∧ M.mulVec w = μ • w ∧ (A + t • D).mulVec w = α • w) :
    ∃ v : Module.End.Eigenvalues M.toLin' → AssemblyVector,
      (∀ μ, v μ ≠ 0 ∧ M.mulVec (v μ) = μ.val • v μ) ∧
      ∀ t ∈ U, ∃ μ : Module.End.Eigenvalues M.toLin', ∃ α : ℂ,
        (A + t • D).mulVec (v μ) = α • v μ :=
  let f : Module.End ℂ AssemblyVector := M.toLin'
  let v : f.Eigenvalues → AssemblyVector :=
    fun μ ↦ (Module.End.HasEigenvalue.exists_hasEigenvector μ.property).choose
  have hv (μ : f.Eigenvalues) : f.HasEigenvector μ.val (v μ) :=
    (Module.End.HasEigenvalue.exists_hasEigenvector μ.property).choose_spec
  ⟨v, (fun μ ↦ ⟨(hv μ).2, (hv μ).apply_eq_smul⟩), fun t ht ↦
    (hcover t ht).elim fun μ h ↦ h.elim fun α h ↦ h.elim fun w h ↦
      let i : f.Eigenvalues :=
        ⟨μ, Module.End.hasEigenvalue_of_hasEigenvector
          ⟨Module.End.mem_eigenspace_iff.mpr h.2.1, h.1⟩⟩
      (eigenvectors_proportional M hM μ (v i) w
        (hv i).2 h.1 (hv i).apply_eq_smul h.2.1).elim fun r hr ↦
          ⟨i, α, eigenvector_of_smul (A + t • D) (v i) α r hr.1
            ((congrArg (A + t • D).mulVec hr.2).trans
              (h.2.2.trans (congrArg (fun x : AssemblyVector ↦ α • x) hr.2.symm)))⟩⟩

/-- The moving pencil cannot share an eigenline with its cyclic generator
at every parameter of an infinite set. The eigenvalue and eigenvector may
both vary with the parameter. -/
theorem no_finite_eigenline_cover (T : Tensor3 ℂ 4 4 4)
    (hT : AssemblyStanding T) (c a d : AssemblyVector)
    (hli : LinearIndependent ℂ ![1, assemblyCombination T c,
      assemblyCombination T a, assemblyCombination T d])
    (hcyc : AssemblyCyclic (assemblyCombination T c))
    (U : Set ℂ) (hU : U.Infinite) :
    ¬ (∀ t ∈ U, ∃ μ α : ℂ, ∃ v : AssemblyVector,
      v ≠ 0 ∧ (assemblyCombination T c).mulVec v = μ • v ∧
        (assemblyCombination T a + t • assemblyCombination T d).mulVec v = α • v) :=
  fun hcover ↦
    (finite_cover_of_common_eigenvectors (assemblyCombination T c)
      (assemblyCombination T a) (assemblyCombination T d) hcyc U hcover).elim
      fun v hv ↦ MovingRootCoefficientTest.no_finite_eigenline_cover
        T hT c a d hli v (fun μ ↦ (hv.1 μ).1) (fun μ ↦ μ.val)
        (fun μ ↦ (hv.1 μ).2) U hU hv.2

end Maxrank444.MovingRootFiniteLines
