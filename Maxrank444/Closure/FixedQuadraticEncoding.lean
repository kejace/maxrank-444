module

public import Maxrank444.Closure.MovingEncoding

/-!
# Constructible encoding of the fixed shared-null-line incidence

This file encodes precisely the rank-three predicate in `Step3FixedNullLines`,
used in §2.2 of `docs/research/step3_final_closure.md`. The existential
coefficient vector and the two nonzero null vectors are retained explicitly.
Rank is certified by invertible row and column operations; independence and
the four null equations are finite polynomial conditions. Projection uses
the complex-point lifting theorem of `MovingProjection`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.FixedQuadraticEncoding

open Step3Closure.MovingEncoding Step3Closure.MovingSelection Topology
open scoped BigOperators

/-- The pointwise predicate occurring verbatim in `Step3FixedNullLines`. -/
def sharedNullLines (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector) : Prop :=
  (assemblyCombination T c).rank = 3 ∧ ∃ d e l : AssemblyVector,
    LinearIndependent ℂ ![c, d] ∧ e ≠ 0 ∧ l ≠ 0 ∧
      (assemblyCombination T c).mulVec e = 0 ∧
      Matrix.vecMul l (assemblyCombination T c) = 0 ∧
      (assemblyCombination T d).mulVec e = 0 ∧
      Matrix.vecMul l (assemblyCombination T d) = 0

theorem fixedNullLines_iff (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix) :
    Step3FixedNullLines T Q ↔
      Step3GeneralOn {c | c ⬝ᵥ Q.mulVec c = 0} (sharedNullLines T) := Iff.rfl

/-- The rank-three normal form, with the finite choice of coordinates exposed. -/
def rankThreeNormal (e : Fin 4 ≃ Fin 3 ⊕ Fin 1) : AssemblyMatrix :=
  (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℂ).submatrix e e

theorem rankThreeNormal_rank (e : Fin 4 ≃ Fin 3 ⊕ Fin 1) :
    (rankThreeNormal e).rank = 3 := by
  classical
  rw [rankThreeNormal, Matrix.rank_submatrix]
  have hD : (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℂ) =
      Matrix.diagonal (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.fromBlocks, Matrix.diagonal, Matrix.one_apply]
  rw [hD, Matrix.rank_diagonal]
  let e' : {i : Fin 3 ⊕ Fin 1 // Sum.elim (fun _ ↦ (1 : ℂ)) (fun _ ↦ 0) i ≠ 0} ≃ Fin 3 :=
    { toFun := fun i ↦ match i with
        | ⟨Sum.inl j, _⟩ => j
        | ⟨Sum.inr _, h⟩ => False.elim (h rfl)
      invFun := fun j ↦ ⟨Sum.inl j, one_ne_zero⟩
      left_inv := fun i ↦ by
        rcases i with ⟨i | i, h⟩
        · rfl
        · exact False.elim (h rfl)
      right_inv := fun _ ↦ rfl }
  exact Fintype.card_congr e'

/-- Rank three is an existential system of matrix equations and determinant
inequations, with a finite disjunction over reindexings. -/
theorem rank_three_iff_normal (A : AssemblyMatrix) :
    A.rank = 3 ↔ ∃ V U : AssemblyMatrix, V.det ≠ 0 ∧ U.det ≠ 0 ∧
      ∃ e : Fin 4 ≃ Fin 3 ⊕ Fin 1, V * A * U = rankThreeNormal e := by
  constructor
  · intro h
    have hn := Matrix.exists_rank_normal_form A
    rw [h] at hn
    obtain ⟨V, U, e, hV, hU, he⟩ := hn
    exact ⟨V, U, (Matrix.isUnit_iff_isUnit_det V).mp hV |>.ne_zero,
      (Matrix.isUnit_iff_isUnit_det U).mp hU |>.ne_zero, e, he⟩
  · rintro ⟨V, U, hV, hU, e, he⟩
    have hr := congrArg Matrix.rank he
    simpa only [Matrix.rank_mul_eq_left_of_det_ne_zero U (V * A) hU,
      Matrix.rank_mul_eq_right_of_det_ne_zero V A hV, rankThreeNormal_rank] using hr

/-- The explicit quantified polynomial system before projection. The two
determinants certify rank three, the scalar relation tests independence, and
the last four equations impose the specified shared right and left kernels.
Vector equations are finite conjunctions of scalar polynomial equations. -/
theorem sharedNullLines_iff_polynomial_system (T : Tensor3 ℂ 4 4 4)
    (c : AssemblyVector) :
    sharedNullLines T c ↔
      (∃ V U : AssemblyMatrix, V.det ≠ 0 ∧ U.det ≠ 0 ∧
        ∃ r : Fin 4 ≃ Fin 3 ⊕ Fin 1,
          V * assemblyCombination T c * U = rankThreeNormal r) ∧
      ∃ d e l : AssemblyVector,
        (∀ w : Fin 2 → ℂ, w 0 • c + w 1 • d = 0 → ∀ i, w i = 0) ∧
        e ≠ 0 ∧ l ≠ 0 ∧
        (assemblyCombination T c).mulVec e = 0 ∧
        Matrix.vecMul l (assemblyCombination T c) = 0 ∧
        (assemblyCombination T d).mulVec e = 0 ∧
        Matrix.vecMul l (assemblyCombination T d) = 0 := by
  simp only [sharedNullLines, rank_three_iff_normal, Fintype.linearIndependent_iff,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Eliminate all auxiliary coefficient and null-vector coordinates. This
statement is on the four coefficient coordinates alone, without a symmetrizer
or a choice of eigenvalue. -/
theorem sharedNullLines_definable (T : Tensor3 ℂ 4 4 4) :
    Definable (Fin 4) (sharedNullLines T) := by
  unfold sharedNullLines
  simp only [rank_three_iff_normal, Fintype.linearIndependent_iff,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  moving_encoding_def

/-- A spectral constructible set with exactly the desired complex points.
This is the four-coordinate interface for downstream descent. -/
theorem sharedNullLines_constructible (T : Tensor3 ℂ 4 4 4) :
    ∃ s : Set (PrimeSpectrum (MvPolynomial (Fin 4) ℂ)), IsConstructible s ∧
      ∀ c : AssemblyVector,
        MvPolynomial.pointToPoint (k := ℂ) c ∈ s ↔ sharedNullLines T c :=
  sharedNullLines_definable T

/-- A finite disjunction of systems of coefficient-polynomial equations and
one inequation describes the projected incidence, with no auxiliary complex
variables remaining. This is a polynomial description on four coordinates. -/
theorem sharedNullLines_polynomial_description (T : Tensor3 ℂ 4 4 4) :
    ∃ S : PrimeSpectrum.ConstructibleSetData (MvPolynomial (Fin 4) ℂ),
      ∀ c : AssemblyVector, sharedNullLines T c ↔
        ∃ B ∈ S, (∀ i, MvPolynomial.eval c (B.g i) = 0) ∧
          MvPolynomial.eval c B.f ≠ 0 := by
  obtain ⟨s, hs, hsem⟩ := sharedNullLines_definable T
  obtain ⟨S, hS⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hs
  refine ⟨S, fun c ↦ ?_⟩
  simpa only [← hS, PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion,
    Step3Closure.MovingProjection.mem_basic_iff, exists_prop] using (hsem c).symm

/-- The same incidence in the assembly coordinates, ignoring the form.
Keeping this interface allows the existing Boolean polynomial syntax and
principal-open refinement lemmas to be used directly. -/
theorem sharedNullLines_assembly_definable (T : Tensor3 ℂ 4 4 4) :
    Definable Variables (fun x ↦ sharedNullLines T (x ∘ Sum.inl)) := by
  simp only [sharedNullLines, rank_three_iff_normal, Fintype.linearIndependent_iff,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  moving_encoding_def

/-- A finite Boolean polynomial description in the existing moving-selection
syntax; the equivalence holds for every form, including singular forms. -/
theorem sharedNullLines_description (T : Tensor3 ℂ 4 4 4) :
    ∃ F : PolynomialFormula, ∀ c ω, sharedNullLines T c ↔ F.holds c ω := by
  obtain ⟨s, hs, hsem⟩ := sharedNullLines_assembly_definable T
  obtain ⟨F, hF⟩ := Step3Closure.MovingProjection.constructible_description s hs
  exact ⟨F, fun c ω ↦ (hsem (coordinates c ω)).symm.trans (hF c ω)⟩

/-- Intersecting with the determinant quadric preserves constructibility.
No irreducibility or rank hypothesis on the supplied quadratic form is needed. -/
theorem quadricSharedNullLines_constructible (T : Tensor3 ℂ 4 4 4)
    (Q : AssemblyMatrix) :
    ∃ s : Set (PrimeSpectrum (MvPolynomial (Fin 4) ℂ)), IsConstructible s ∧
      ∀ c : AssemblyVector, MvPolynomial.pointToPoint (k := ℂ) c ∈ s ↔
        c ⬝ᵥ Q.mulVec c = 0 ∧ sharedNullLines T c := by
  apply Definable.and (hQ := sharedNullLines_definable T)
  apply Definable.eq
  · moving_encoding_poly
  · exact Polynomial.const 0

/-- The pullback used on the selected-root incidence is constructible as
well. The shift is kept polynomial rather than choosing a root function. -/
theorem centeredSharedNullLines_constructible (T : Tensor3 ℂ 4 4 4) :
    ∃ s : Set (PrimeSpectrum (MvPolynomial (Fin 4 ⊕ Unit) ℂ)), IsConstructible s ∧
      ∀ x : (Fin 4 ⊕ Unit) → ℂ,
        MvPolynomial.pointToPoint (k := ℂ) x ∈ s ↔
          sharedNullLines T ((x ∘ Sum.inl) - x (.inr ()) • Pi.single 0 1) := by
  change Definable (Fin 4 ⊕ Unit) _
  simp only [sharedNullLines, rank_three_iff_normal, Fintype.linearIndependent_iff,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_def]
  moving_encoding_def

end Maxrank444.FixedQuadraticEncoding
