module

public import Maxrank444.Closure.FixedRepeatedDescent
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Finiteness of affine rank-two lifts

This proves §5 (10) of `docs/research/step1_omega_pfaffian.md`, audited in
`step1_audit_partB.md`. A Krylov determinant makes `M + t • A` cyclic away
from finitely many parameters. Scalar shifts then bound the possible slopes,
and characteristic polynomials bound the intercepts.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step1Closure.AffineLiftFiniteness

open scoped BigOperators Matrix
open Polynomial

private def frame {R : Type*} [CommRing R]
    (N : Matrix (Fin 4) (Fin 4) R) (x : Fin 4 → R) : Matrix (Fin 4) (Fin 4) R :=
  fun i j ↦ (N ^ j.val).mulVec x i

private theorem map_frame {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (N : Matrix (Fin 4) (Fin 4) R) (x : Fin 4 → R) :
    (frame N x).map f = frame (N.map f) (f ∘ x) := by
  ext i j
  simpa only [frame, Matrix.map_apply, Matrix.map_pow] using
    f.map_mulVec (N ^ j.val) x i

private def pencil (M A : AssemblyMatrix) : Matrix (Fin 4) (Fin 4) ℂ[X] :=
  fun i j ↦ Polynomial.C (M i j) + Polynomial.X * Polynomial.C (A i j)

private theorem eval_pencil (M A : AssemblyMatrix) (t : ℂ) :
    (pencil M A).map (Polynomial.evalRingHom t) = M + t • A := by
  ext i j
  simp only [pencil, Matrix.map_apply, coe_evalRingHom, eval_add, eval_mul,
    eval_C, eval_X, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

private def cyclicPolynomial (M A : AssemblyMatrix) (x : AssemblyVector) : ℂ[X] :=
  (frame (pencil M A) (fun i ↦ Polynomial.C (x i))).det

private theorem frame_det_ne_zero (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) : (frame M x).det ≠ 0 :=
  isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_col_iff_isUnit.mp hx))

private theorem eval_cyclicPolynomial (M A : AssemblyMatrix) (x : AssemblyVector) (t : ℂ) :
    (cyclicPolynomial M A x).eval t = (frame (M + t • A) x).det :=
  ((Polynomial.evalRingHom t).map_det _).trans
    (congrArg Matrix.det ((map_frame (Polynomial.evalRingHom t) (pencil M A)
      (fun i ↦ Polynomial.C (x i))).trans
        (congrArg₂ frame (eval_pencil M A t) (funext (fun _ ↦ Polynomial.eval_C)))))

private theorem cyclicPolynomial_eval_zero_ne_zero (M A : AssemblyMatrix)
    (x : AssemblyVector) (hx : AssemblyCyclicVector M x) :
    (cyclicPolynomial M A x).eval 0 ≠ 0 := by
  simpa only [eval_cyclicPolynomial, zero_smul, add_zero] using frame_det_ne_zero M x hx

private theorem cyclicPolynomial_ne_zero (M A : AssemblyMatrix)
    (x : AssemblyVector) (hx : AssemblyCyclicVector M x) : cyclicPolynomial M A x ≠ 0 :=
  fun hp ↦ cyclicPolynomial_eval_zero_ne_zero M A x hx
    ((congrArg (Polynomial.eval 0) hp).trans Polynomial.eval_zero)

private theorem cyclic_of_eval_ne_zero (M A : AssemblyMatrix) (x : AssemblyVector)
    (t : ℂ) (ht : (cyclicPolynomial M A x).eval t ≠ 0) :
    AssemblyCyclic (M + t • A) :=
  ⟨x, Matrix.linearIndependent_cols_of_det_ne_zero
    (fun hd ↦ ht ((eval_cyclicPolynomial M A x t).trans hd))⟩

/-- A pencil through a cyclic matrix has only finitely many noncyclic members. -/
theorem finite_noncyclic_parameters (M A : AssemblyMatrix) (hM : AssemblyCyclic M) :
    Set.Finite {t : ℂ | ¬ AssemblyCyclic (M + t • A)} :=
  let ⟨x, hx⟩ := hM
  (Polynomial.finite_setOfPred_isRoot (cyclicPolynomial_ne_zero M A x hx)).subset
    (fun t ht ↦ Classical.byContradiction
      (fun hn ↦ ht (cyclic_of_eval_ne_zero M A x t hn)))

private theorem rescale_lift (M A : AssemblyMatrix) (α β : ℂ) (hβ : β ≠ 0) :
    M + (-β⁻¹) • A - (-β⁻¹ * α) • 1 = (-β⁻¹) • (A - α • 1 - β • M) := by
  simp only [smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ hβ, neg_one_smul,
    sub_neg_eq_add]
  abel

/-- Every nonzero slope of a rank-two lift gives a noncyclic pencil member. -/
theorem noncyclic_of_affine_rank_le_two (M A : AssemblyMatrix) (α β : ℂ)
    (hβ : β ≠ 0) (hr : (A - α • 1 - β • M).rank ≤ 2) :
    ¬ AssemblyCyclic (M + (-β⁻¹) • A) :=
  fun hcyc ↦ Nat.not_succ_le_self 2
    ((FixedRepeatedDescent.cyclic_shift_rank_ge_three _ hcyc (-β⁻¹ * α)).trans
      ((le_of_eq ((congrArg Matrix.rank (rescale_lift M A α β hβ)).trans
        (Matrix.rank_smul_of_mem_nonZeroDivisors _
          (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.mpr (inv_ne_zero hβ)))))).trans hr))

/-- There are only finitely many slopes of affine lifts of rank at most two. -/
theorem finite_slopes (M A : AssemblyMatrix) (hM : AssemblyCyclic M) :
    Set.Finite {β : ℂ | ∃ α : ℂ, (A - α • 1 - β • M).rank ≤ 2} :=
  (((finite_noncyclic_parameters M A hM).image (fun t : ℂ ↦ -t⁻¹)).insert 0).subset
    (fun β ⟨α, hr⟩ ↦ if hβ : β = 0 then Or.inl hβ else
      Or.inr ⟨-β⁻¹, noncyclic_of_affine_rank_le_two M A α β hβ hr, by simp⟩)

private theorem det_eq_zero_of_rank_le_two (B : AssemblyMatrix) (hB : B.rank ≤ 2) :
    B.det = 0 :=
  (eq_or_ne B.det 0).resolve_right (fun hd ↦
    (show ¬ Fintype.card (Fin 4) ≤ 2 from by decide)
      ((Matrix.rank_of_det_ne_zero hd) ▸ hB))

private theorem scalar_sub_eq_neg_lift (M A : AssemblyMatrix) (α β : ℂ) :
    Matrix.scalar (Fin 4) α - (A - β • M) = -(A - α • 1 - β • M) :=
  (congrArg (fun N : AssemblyMatrix ↦ N - (A - β • M))
    (Matrix.smul_one_eq_diagonal α).symm).trans (by abel)

private theorem charpoly_root_of_rank_le_two (M A : AssemblyMatrix) (α β : ℂ)
    (hr : (A - α • 1 - β • M).rank ≤ 2) : (A - β • M).charpoly.IsRoot α :=
  (Matrix.eval_charpoly (A - β • M) α).trans
    ((congrArg Matrix.det (scalar_sub_eq_neg_lift M A α β)).trans
      ((Matrix.det_neg _).trans
        (mul_eq_zero_of_right _ (det_eq_zero_of_rank_le_two _ hr))))

/-- For each fixed slope, only finitely many intercepts give rank at most two. -/
theorem finite_intercepts (M A : AssemblyMatrix) (β : ℂ) :
    Set.Finite {α : ℂ | (A - α • 1 - β • M).rank ≤ 2} :=
  (Polynomial.finite_setOfPred_isRoot (A - β • M).charpoly_monic.ne_zero).subset
    (fun α hr ↦ charpoly_root_of_rank_le_two M A α β hr)

/-- §5 (10): the affine rank-at-most-two lift locus is finite for every cyclic `M`
and every matrix `A`, with no independence or spectral-type assumptions. -/
theorem finite_affine_parameters (M A : AssemblyMatrix) (hM : AssemblyCyclic M) :
    Set.Finite {p : ℂ × ℂ | (A - p.1 • 1 - p.2 • M).rank ≤ 2} :=
  ((finite_slopes M A hM).biUnion
    (fun β _ ↦ (finite_intercepts M A β).image (fun α ↦ (α, β)))).subset
      (fun p hp ↦ Set.mem_iUnion₂.mpr ⟨p.2, ⟨p.1, hp⟩, ⟨p.1, hp, rfl⟩⟩)

/-- An exact finite list of all rank-at-most-two affine parameters. -/
def parameterCover (M A : AssemblyMatrix) (hM : AssemblyCyclic M) : Finset (ℂ × ℂ) :=
  (finite_affine_parameters M A hM).toFinset

@[simp] theorem mem_parameterCover (M A : AssemblyMatrix) (hM : AssemblyCyclic M)
    (p : ℂ × ℂ) :
    p ∈ parameterCover M A hM ↔ (A - p.1 • 1 - p.2 • M).rank ≤ 2 :=
  (finite_affine_parameters M A hM).mem_toFinset

/-- Existential interface for consumers that only need a finite parameter cover. -/
theorem exists_finset_cover (M A : AssemblyMatrix) (hM : AssemblyCyclic M) :
    ∃ S : Finset (ℂ × ℂ), ∀ α β : ℂ,
      (α, β) ∈ S ↔ (A - α • 1 - β • M).rank ≤ 2 :=
  ⟨parameterCover M A hM, fun α β ↦ mem_parameterCover M A hM (α, β)⟩

/-- The exact-rank-two locus is finite as well; this excludes lower-rank indices
when applying the invariant-plane tests in `FixedRootLocalTests`. -/
theorem finite_rankTwo_parameters (M A : AssemblyMatrix) (hM : AssemblyCyclic M) :
    Set.Finite {p : ℂ × ℂ | (A - p.1 • 1 - p.2 • M).rank = 2} :=
  (finite_affine_parameters M A hM).subset (fun _ hp ↦ le_of_eq hp)

/-- A finite indexing type for local tests that require rank exactly two.
Use the subtype of this finset as the index type of a finite cover. -/
def rankTwoParameterCover (M A : AssemblyMatrix) (hM : AssemblyCyclic M) :
    Finset (ℂ × ℂ) :=
  (finite_rankTwo_parameters M A hM).toFinset

@[simp] theorem mem_rankTwoParameterCover (M A : AssemblyMatrix) (hM : AssemblyCyclic M)
    (p : ℂ × ℂ) :
    p ∈ rankTwoParameterCover M A hM ↔ (A - p.1 • 1 - p.2 • M).rank = 2 :=
  (finite_rankTwo_parameters M A hM).mem_toFinset

/-- The rank-two matrices themselves, for the annihilator-cover interfaces. -/
def rankTwoLiftCover (M A : AssemblyMatrix) (hM : AssemblyCyclic M) :
    Finset AssemblyMatrix :=
  letI := Classical.decEq AssemblyMatrix
  (rankTwoParameterCover M A hM).image (fun p ↦ A - p.1 • 1 - p.2 • M)

theorem rankTwoLiftCover_complete (M A : AssemblyMatrix) (hM : AssemblyCyclic M)
    (α β : ℂ) (hr : (A - α • 1 - β • M).rank = 2) :
    A - α • 1 - β • M ∈ rankTwoLiftCover M A hM :=
  letI := Classical.decEq AssemblyMatrix
  Finset.mem_image.mpr
    ⟨(α, β), (mem_rankTwoParameterCover M A hM (α, β)).mpr hr, rfl⟩

theorem rankTwoLiftCover_rank (M A : AssemblyMatrix) (hM : AssemblyCyclic M)
    (B : AssemblyMatrix) (hB : B ∈ rankTwoLiftCover M A hM) : B.rank = 2 :=
  letI := Classical.decEq AssemblyMatrix
  (Finset.mem_image.mp hB).elim (fun p ⟨hp, hpB⟩ ↦
    (congrArg Matrix.rank hpB).symm.trans ((mem_rankTwoParameterCover M A hM p).mp hp))

/-- A matrix cover with both completeness and the exact-rank hypothesis needed
by the local annihilator and invariant-plane tests. -/
theorem exists_finset_rankTwo_lifts (M A : AssemblyMatrix) (hM : AssemblyCyclic M) :
    ∃ S : Finset AssemblyMatrix,
      (∀ B ∈ S, B.rank = 2) ∧
      ∀ α β : ℂ, (A - α • 1 - β • M).rank = 2 → A - α • 1 - β • M ∈ S :=
  ⟨rankTwoLiftCover M A hM, rankTwoLiftCover_rank M A hM,
    rankTwoLiftCover_complete M A hM⟩

end Maxrank444.Step1Closure.AffineLiftFiniteness
