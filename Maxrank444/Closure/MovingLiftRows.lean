module

public import Maxrank444.Closure.MovingQuotient

/-!
# Lifting the moving character to rows

The distinct-root row conclusion of equation (3) in
`docs/research/step3_final_closure.md`. All coordinates come from the
restricted model; only the character identities for the two induced slices
are used.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.MovingLiftRows

open MovingQuotient
open scoped BigOperators

section Transfer

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- On the principal hyperplane, the induced character identity transfers
with the nonzero factor given by the value of its generator. -/
theorem character_on_principal_range (g : R) (ρ : Quotient g →ₐ[ℂ] ℂ)
    (A : R →ₗ[ℂ] R) (d : ℂ)
    (h : ∀ y, ρ (induced g A y) = d * ρ y)
    (hg : ρ (projection g g) ≠ 0) :
    ∀ x ∈ (LinearMap.mulLeft ℂ g).range,
      ρ (projection g (A x)) =
        (d / ρ (projection g g)) * ρ (projection g x) := by
  rintro x ⟨y, rfl⟩
  simpa [induced, map_mul, div_eq_mul_inv, mul_assoc, hg] using h (projection g y)

end Transfer

/-- A functional expressed as a row in the original four coordinates. -/
def rowOf (φ : Module.Dual ℂ AssemblyVector) : AssemblyVector :=
  fun i ↦ φ (Pi.single i 1)

theorem rowOf_dot (φ : Module.Dual ℂ AssemblyVector) (x : AssemblyVector) :
    rowOf φ ⬝ᵥ x = φ x := by
  simpa [rowOf, dotProduct, mul_comm] using
    congrArg φ ((Pi.basisFun ℂ (Fin 4)).sum_repr x)

theorem row_eq_of_dot (l r : AssemblyVector)
    (h : ∀ x, l ⬝ᵥ x = r ⬝ᵥ x) : l = r :=
  funext fun i ↦ by simpa using h (Pi.single i 1)

/-- The existing functional lifting lemma in matrix-row coordinates. -/
theorem row_mem_span_of_hyperplane (l r : AssemblyVector) (A : AssemblyMatrix)
    (d : ℂ) (h : ∀ x, r ⬝ᵥ x = 0 → l ⬝ᵥ A.mulVec x = d * (l ⬝ᵥ x)) :
    Matrix.vecMul l A ∈ Submodule.span ℂ {l, r} := by
  have hs := MovingQuadratic.lift_row_from_hyperplane A.toLin'
    (dotProductBilin ℂ ℂ r) (dotProductBilin ℂ ℂ l) d h
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hs
  refine Submodule.mem_span_pair.mpr ⟨a, b, ?_⟩
  exact row_eq_of_dot _ _ (fun x ↦ by
    simpa [dotProductBilin, add_dotProduct, smul_dotProduct,
      ← Matrix.dotProduct_mulVec] using LinearMap.congr_fun hab x)

section Model

open Polynomial

variable {T : Tensor3 ℂ 4 4 4} {c : AssemblyVector} {ω : AssemblyMatrix}
  {D : Step3RestrictedData T c ω} (C : RestrictedModel D) (S : MovingCharacter C)

/-- Evaluation at the root selected by the moving quotient character. -/
def ambientCharacter : AdjoinRoot ((X - Polynomial.C D.θ) * C.q) →ₐ[ℂ] ℂ :=
  S.ρ.comp (projection (rootDifference D.θ C.q))

/-- The selected eigenvalue. -/
def ν : ℂ := S.ρ (projection (rootDifference D.θ C.q) (AdjoinRoot.root _))

/-- The character pulled back to the original vector coordinates. -/
def eigenFunctional : Module.Dual ℂ AssemblyVector :=
  (ambientCharacter C S).toLinearMap.comp C.e.toLinearMap

/-- The left eigenrow supplied by the moving character. -/
def eigenrow : AssemblyVector := rowOf (eigenFunctional C S)

theorem eigenrow_dot (x : AssemblyVector) :
    eigenrow C S ⬝ᵥ x = ambientCharacter C S (C.e x) :=
  rowOf_dot (eigenFunctional C S) x

theorem character_generator :
    ambientCharacter C S (rootDifference D.θ C.q) = ν C S - D.θ := by
  simp only [ambientCharacter, ν, rootDifference, map_sub,
    AdjoinRoot.mk_X, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq, AlgHom.commutes,
    Algebra.algebraMap_self]
  rfl

theorem eigenrow_ne_zero : eigenrow C S ≠ 0 :=
  fun hz ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by
    simpa [hz] using (eigenrow_dot C S (C.e.symm 1)).symm)

theorem eigenrow_eigen :
    Matrix.vecMul (eigenrow C S) (assemblyCombination T c) = ν C S • eigenrow C S := by
  apply row_eq_of_dot
  intro x
  simp only [← Matrix.dotProduct_mulVec, smul_dotProduct, smul_eq_mul,
    eigenrow_dot, C.intertwines, map_mul]
  rfl

/-- The recorded hyperplane agrees with the principal ideal in model coordinates. -/
theorem model_hyperplane (x : AssemblyVector) :
    C.e x ∈ (LinearMap.mulLeft ℂ (rootDifference D.θ C.q)).range ↔ D.ρ ⬝ᵥ x = 0 := by
  simpa only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe, dotProductBilin,
    LinearMap.coe_mk, AddHom.coe_mk,
    C.e.symm_apply_apply] using
    (SetLike.ext_iff.mp (eigenFunctional_kernel D.θ C.q
      ((dotProductBilin ℂ ℂ D.ρ).comp C.e.symm.toLinearMap)
      (restricted_eigenFunctional D _ C.e C.intertwines).1
      (restricted_eigenFunctional D _ C.e C.intertwines).2) (C.e x))

/-- The distinct root makes the value of the hyperplane generator invertible. -/
theorem generator_ne_zero (hν : ν C S ≠ D.θ) :
    S.ρ (projection (rootDifference D.θ C.q) (rootDifference D.θ C.q)) ≠ 0 := by
  change ambientCharacter C S (rootDifference D.θ C.q) ≠ 0
  exact ne_of_eq_of_ne (character_generator C S) (sub_ne_zero.mpr hν)

/-- A character identity for one induced slice gives the desired row inclusion. -/
theorem row_mem_span_of_character (A : AssemblyMatrix) (hν : ν C S ≠ D.θ)
    (hA : ∀ y, S.ρ (induced (rootDifference D.θ C.q) (C.operator A) y) =
      S.ρ (induced (rootDifference D.θ C.q) (C.operator A) 1) * S.ρ y) :
    Matrix.vecMul (eigenrow C S) A ∈ Submodule.span ℂ {eigenrow C S, D.ρ} := by
  apply row_mem_span_of_hyperplane _ _ _
    (S.ρ (induced (rootDifference D.θ C.q) (C.operator A) 1) / (ν C S - D.θ))
  intro x hx
  have ht := character_on_principal_range (rootDifference D.θ C.q) S.ρ
    (C.operator A) _ hA (generator_ne_zero C S hν) (C.e x)
    ((model_hyperplane C x).mpr hx)
  simpa only [RestrictedModel.operator_image, eigenrow_dot, ← character_generator C S,
    ambientCharacter, AlgHom.comp_apply] using ht

theorem row_mem_span_a (hν : ν C S ≠ D.θ) :
    Matrix.vecMul (eigenrow C S) (assemblyCombination T D.a) ∈
      Submodule.span ℂ {eigenrow C S, D.ρ} :=
  row_mem_span_of_character C S _ hν S.a_eigen.2

theorem row_mem_span_b (hν : ν C S ≠ D.θ) :
    Matrix.vecMul (eigenrow C S) (assemblyCombination T D.b) ∈
      Submodule.span ℂ {eigenrow C S, D.ρ} :=
  row_mem_span_of_character C S _ hν S.b_eigen.2

private theorem coefficient_frame_independent (hT : T 0 = 1) :
    LinearIndependent ℂ ![Pi.single 0 1, c, D.a, D.b] := by
  apply LinearIndependent.of_comp (Fintype.linearCombination ℂ T)
  convert D.frame using 1
  exact funext fun i ↦ by
    fin_cases i <;> simp [Fintype.linearCombination_apply,
      assemblyCombination, hT]

/-- Equation (3), row part: every slice sends the selected left eigenrow
into the span of that row and the originally recorded eigenrow. -/
theorem row_mem_span_all (hT : T 0 = 1) (hν : ν C S ≠ D.θ) (w : AssemblyVector) :
    Matrix.vecMul (eigenrow C S) (assemblyCombination T w) ∈
      Submodule.span ℂ {eigenrow C S, D.ρ} := by
  classical
  let b := basisOfPiSpaceOfLinearIndependent (coefficient_frame_independent (D := D) hT)
  let F := (Matrix.vecMulBilin ℂ ℂ (eigenrow C S)).comp (Fintype.linearCombination ℂ T)
  let P := Submodule.span ℂ {eigenrow C S, D.ρ}
  have hb : ∀ i, F (b i) ∈ P := by
    intro i
    simp only [b, coe_basisOfPiSpaceOfLinearIndependent]
    change Matrix.vecMul (eigenrow C S)
      (assemblyCombination T (![Pi.single 0 1, c, D.a, D.b] i)) ∈ P
    fin_cases i
    · simpa [assemblyCombination, hT] using
        (Submodule.subset_span (by simp) : eigenrow C S ∈ P)
    · exact (eigenrow_eigen C S).symm ▸
        P.smul_mem (ν C S) (Submodule.subset_span (by simp))
    · exact row_mem_span_a C S hν
    · exact row_mem_span_b C S hν
  have hw : ∑ i, b.repr w i • F (b i) ∈ P :=
    P.sum_mem (fun i _ ↦ P.smul_mem _ (hb i))
  change F w ∈ P
  simpa only [← map_smul, ← map_sum, b.sum_repr] using hw

/-- The row alternative of equation (3), with the nonzero eigenrow constructed
from the supplied model and moving character. -/
theorem exists_lifted_row (hT : T 0 = 1)
    (hν : S.ρ (projection (rootDifference D.θ C.q) (AdjoinRoot.root _)) ≠ D.θ) :
    ∃ l : AssemblyVector, l ≠ 0 ∧
      Matrix.vecMul l (assemblyCombination T c) =
        S.ρ (projection (rootDifference D.θ C.q) (AdjoinRoot.root _)) • l ∧
      ∀ w, Matrix.vecMul l (assemblyCombination T w) ∈ Submodule.span ℂ {l, D.ρ} :=
  ⟨eigenrow C S, eigenrow_ne_zero C S, eigenrow_eigen C S, row_mem_span_all C S hT hν⟩

end Model

end Maxrank444.MovingLiftRows
