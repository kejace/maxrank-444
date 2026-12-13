module

public import Maxrank444.Closure.Step3Geometry
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Noncyclic subspaces and eigen-hyperplanes

Pointwise finite-cover argument from §6.1 of `docs/paper/maxrank444.tex`
and §1 of `docs/research/step3_final_closure.md`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444

open scoped BigOperators

/-- A left eigenrow acts geometrically on every power of the matrix. -/
theorem step3_eigenrow_pow (M : AssemblyMatrix) (ρ : AssemblyVector) (θ : ℂ)
    (hρ : Matrix.vecMul ρ M = θ • ρ) (n : ℕ) :
    Matrix.vecMul ρ (M ^ n) = θ ^ n • ρ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, ih, Matrix.smul_vecMul, hρ,
      smul_smul, pow_succ]

/-- The Krylov matrix has the orbit vectors as its columns. -/
def step3Krylov (M : AssemblyMatrix) (v : AssemblyVector) : AssemblyMatrix :=
  fun j i ↦ ((M ^ i.val).mulVec v) j

theorem step3_krylov_isUnit {M : AssemblyMatrix} {v : AssemblyVector}
    (hv : AssemblyCyclicVector M v) : IsUnit (step3Krylov M v) := by
  exact Matrix.linearIndependent_col_iff_isUnit.mp hv

/-- A left eigenrow is determined by its value on a cyclic generator. -/
theorem step3_eigenrow_eq_zero {M : AssemblyMatrix} {v ρ : AssemblyVector} {θ : ℂ}
    (hv : AssemblyCyclicVector M v) (hρ : Matrix.vecMul ρ M = θ • ρ)
    (hz : ρ ⬝ᵥ v = 0) : ρ = 0 := by
  apply (Matrix.vecMul_injective_iff_isUnit.mpr (step3_krylov_isUnit hv))
  ext i
  change ρ ⬝ᵥ (M ^ i.val).mulVec v = _
  rw [Matrix.dotProduct_mulVec, step3_eigenrow_pow M ρ θ hρ,
    smul_dotProduct, hz, smul_zero]
  simp

/-- For a cyclic matrix, all nonzero left eigenrows at a given eigenvalue
have the same kernel. -/
theorem step3_eigenrow_kernel {M : AssemblyMatrix} {v ρ σ x : AssemblyVector} {θ : ℂ}
    (hv : AssemblyCyclicVector M v) (hρ : Matrix.vecMul ρ M = θ • ρ)
    (hσ : Matrix.vecMul σ M = θ • σ) (hσn : σ ≠ 0)
    (hx : σ ⬝ᵥ x = 0) : ρ ⬝ᵥ x = 0 := by
  have hσv : σ ⬝ᵥ v ≠ 0 := fun hz ↦ hσn (step3_eigenrow_eq_zero hv hσ hz)
  have he : (σ ⬝ᵥ v) • ρ - (ρ ⬝ᵥ v) • σ = 0 := by
    apply step3_eigenrow_eq_zero hv (θ := θ)
    · simp only [Matrix.sub_vecMul, Matrix.smul_vecMul, hρ, hσ]
      module
    · simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]
      ring
  have hz := congrArg (fun r ↦ r ⬝ᵥ x) he
  simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul, hx, mul_zero,
    sub_zero, zero_dotProduct] at hz
  exact (mul_eq_zero.mp hz).resolve_left hσv

/-- A singular matrix commuting with `M` has a left null vector which is
also a left eigenvector of `M`. -/
theorem step3_commuting_null_eigenrow (M A : AssemblyMatrix)
    (hcomm : Commute M A) (hA : A.det = 0) :
    ∃ (θ : ℂ) (ρ : AssemblyVector), ρ ≠ 0 ∧
      Matrix.vecMul ρ M = θ • ρ ∧ Matrix.vecMul ρ A = 0 := by
  let U := LinearMap.ker A.vecMulLinear
  obtain ⟨r, hrn, hr⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
    (show A.transpose.det = 0 by simpa using hA)
  have hrU : r ∈ U := by
    change Matrix.vecMul r A = 0
    simpa only [Matrix.mulVec_transpose] using hr
  have : Nontrivial U := ⟨⟨⟨r, hrU⟩, 0, fun he ↦ hrn (congrArg Subtype.val he)⟩⟩
  have hinv : ∀ r ∈ U, M.vecMulLinear r ∈ U := by
    intro r hr
    change Matrix.vecMul r A = 0 at hr
    change Matrix.vecMul (Matrix.vecMul r M) A = 0
    rw [Matrix.vecMul_vecMul, hcomm.eq, ← Matrix.vecMul_vecMul, hr,
      Matrix.zero_vecMul]
  let f : U →ₗ[ℂ] U := M.vecMulLinear.restrict hinv
  obtain ⟨θ, hθ⟩ := Module.End.exists_eigenvalue f
  obtain ⟨ρ, hρ⟩ := hθ.exists_hasEigenvector
  refine ⟨θ, ρ.val, ?_, ?_, ρ.property⟩
  · intro hz
    exact hρ.2 (Subtype.ext hz)
  · exact congrArg Subtype.val hρ.apply_eq_smul

/-- Every vector is obtained from a cyclic generator by a polynomial in `M`. -/
theorem step3_cyclic_polynomial_map {M : AssemblyMatrix} {v : AssemblyVector}
    (hv : AssemblyCyclicVector M v) (x : AssemblyVector) :
    ∃ A : AssemblyMatrix, Commute M A ∧ A.mulVec v = x := by
  obtain ⟨a, ha⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    (step3_krylov_isUnit hv) x
  let A : AssemblyMatrix := ∑ i : Fin 4, a i • M ^ i.val
  refine ⟨A, ?_, ?_⟩
  · change M * (∑ i : Fin 4, a i • M ^ i.val) =
      (∑ i : Fin 4, a i • M ^ i.val) * M
    simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    exact Finset.sum_congr rfl
      (fun i _ ↦ congrArg (a i • ·) ((Commute.refl M).pow_right i.val).eq)
  · change (∑ i : Fin 4, a i • M ^ i.val).mulVec v = x
    rw [Matrix.sum_mulVec]
    simp only [Matrix.smul_mulVec]
    rw [← ha]
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change (∑ i : Fin 4, a i * ((M ^ i.val).mulVec v) j) =
      ∑ i : Fin 4, ((M ^ i.val).mulVec v) j * a i
    exact Finset.sum_congr rfl (fun i _ ↦ mul_comm _ _)

/-- Every noncyclic vector of a cyclic matrix lies in an eigen-hyperplane. -/
theorem step3_noncyclic_eigenrow {M : AssemblyMatrix} {v : AssemblyVector}
    (hv : AssemblyCyclicVector M v) (x : AssemblyVector)
    (hx : ¬ AssemblyCyclicVector M x) :
    ∃ (θ : ℂ) (ρ : AssemblyVector), ρ ≠ 0 ∧
      Matrix.vecMul ρ M = θ • ρ ∧ ρ ⬝ᵥ x = 0 := by
  obtain ⟨A, hcomm, hAv⟩ := step3_cyclic_polynomial_map hv x
  have hA : A.det = 0 := by
    by_contra hdet
    have hunit : IsUnit A := A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet)
    apply hx
    have hli := hv.map' A.mulVecLin
      (LinearMap.ker_eq_bot.mpr (Matrix.mulVec_injective_iff_isUnit.mpr hunit))
    change LinearIndependent ℂ (fun i : Fin 4 ↦ (M ^ i.val).mulVec x)
    convert hli using 1
    funext i
    change (M ^ i.val).mulVec x = A.mulVec ((M ^ i.val).mulVec v)
    rw [← hAv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, (hcomm.pow_left i.val).eq]
  obtain ⟨θ, ρ, hρn, hρM, hρA⟩ := step3_commuting_null_eigenrow M A hcomm hA
  refine ⟨θ, ρ, hρn, hρM, ?_⟩
  rw [← hAv, Matrix.dotProduct_mulVec, hρA, zero_dotProduct]

/-- Finite eigen-hyperplane covering: a linear subspace containing no cyclic
vector is contained in a single left eigen-hyperplane. -/
theorem step3_noncyclic_subspace {M : AssemblyMatrix} {v : AssemblyVector}
    (hv : AssemblyCyclicVector M v) (K : Submodule ℂ AssemblyVector)
    (hK : ∀ x ∈ K, ¬ AssemblyCyclicVector M x) :
    ∃ (θ : ℂ) (ρ : AssemblyVector), ρ ≠ 0 ∧
      Matrix.vecMul ρ M = θ • ρ ∧ ∀ x ∈ K, ρ ⬝ᵥ x = 0 := by
  classical
  let f : Module.End ℂ AssemblyVector := M.vecMulLinear
  choose r hr using fun θ : f.Eigenvalues ↦
    Module.End.HasEigenvalue.exists_hasEigenvector (f := f) (μ := θ.val) θ.property
  by_contra! h
  let F : f.Eigenvalues → Module.Dual ℂ AssemblyVector :=
    fun θ ↦ dotProductBilin ℂ ℂ (r θ)
  obtain ⟨x, hxK, hx⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
    K F (fun θ ↦ h θ.val (r θ) (hr θ).2 (hr θ).apply_eq_smul)
  obtain ⟨θ, ρ, hρn, hρM, hρx⟩ := step3_noncyclic_eigenrow hv x (hK x hxK)
  have ht : f.HasEigenvector θ ρ := ⟨Module.End.mem_eigenspace_iff.mpr hρM, hρn⟩
  let e : f.Eigenvalues := ⟨θ, Module.End.hasEigenvalue_of_hasEigenvector ht⟩
  apply hx e
  change r e ⬝ᵥ x = 0
  exact step3_eigenrow_kernel hv (hr e).apply_eq_smul hρM hρn hρx

/-- Pointwise extraction of the nonunit hyperplane. No persistence hypothesis
or restriction identity is needed for this finite-cover step. -/
theorem gap_step3NonunitHyperplane : Gap_Step3NonunitHyperplane := by
  intro T c ω hdata hroot
  obtain ⟨a, ha, hbad⟩ := hroot
  obtain ⟨v, hv⟩ := hdata.1
  obtain ⟨θ, ρ, hρn, hρM, hker⟩ := step3_noncyclic_subspace hv
    (LinearMap.ker (assemblySkewFor ω (assemblyCombination T a)).mulVecLin)
    (fun x hx ↦ hbad x hx)
  exact ⟨a, ρ, θ, hρn, hρM, ha, fun x hx ↦ hker x hx⟩

end Maxrank444
