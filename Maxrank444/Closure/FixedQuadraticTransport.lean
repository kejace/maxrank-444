module

public import Maxrank444.Closure.FixedQuadratic

/-!
# Similarity and shift transport for quadratic fixed members

The pointwise calculation of §2.2 of `docs/research/step3_final_closure.md`,
transported from the normalized two-block Jordan frame. All coordinate changes
are explicit. The Jordan similarity is supplied as data; generic descent is separate.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.FixedQuadraticTransport

open scoped BigOperators

/-- Conjugation of a matrix into the chosen frame. -/
def inFrame (S : AssemblyMatrixˣ) (A : AssemblyMatrix) : AssemblyMatrix :=
  S.inv * A * S.val

/-- The same similarity applied to every slice. -/
def tensorInFrame (S : AssemblyMatrixˣ) (T : Tensor3 ℂ 4 4 4) : Tensor3 ℂ 4 4 4 :=
  fun i ↦ inFrame S (T i)

theorem combination_inFrame (S : AssemblyMatrixˣ) (T : Tensor3 ℂ 4 4 4)
    (c : AssemblyVector) :
    assemblyCombination (tensorInFrame S T) c = inFrame S (assemblyCombination T c) := by
  simp [assemblyCombination, tensorInFrame, inFrame, Matrix.mul_sum, Matrix.sum_mul]

theorem inFrame_one (S : AssemblyMatrixˣ) : inFrame S 1 = 1 := by
  simp [inFrame]

theorem inFrame_sub_smul_one (S : AssemblyMatrixˣ) (A : AssemblyMatrix) (θ : ℂ) :
    inFrame S (A - θ • 1) = inFrame S A - θ • 1 := by
  simp [inFrame, Matrix.mul_sub, Matrix.sub_mul]

theorem inFrame_det (S : AssemblyMatrixˣ) (A : AssemblyMatrix) :
    (inFrame S A).det = A.det := by
  unfold inFrame
  rw [Matrix.det_mul, Matrix.det_mul]
  calc
    S.inv.det * A.det * S.val.det = (S.inv.det * S.val.det) * A.det := by ring
    _ = A.det := by rw [← Matrix.det_mul, S.inv_val, Matrix.det_one, one_mul]

theorem quadratic_inFrame (S : AssemblyMatrixˣ) (T : Tensor3 ℂ 4 4 4)
    (Q : AssemblyMatrix) (hQ : Step3Quadratic T Q) :
    Step3Quadratic (tensorInFrame S T) Q := by
  exact ⟨hQ.1, hQ.2.1, fun c ↦ by rw [combination_inFrame, inFrame_det, hQ.2.2]⟩

/-- Pull a bilinear form back from the similarity frame. -/
def formFromFrame (S : AssemblyMatrixˣ) (σ : AssemblyMatrix) : AssemblyMatrix :=
  S.inv.transpose * σ * S.inv

private theorem transpose_cancel (S : AssemblyMatrixˣ) (A : AssemblyMatrix) :
    S.inv.transpose * (S.val.transpose * A) = A := by
  rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, S.val_inv,
    Matrix.transpose_one, Matrix.one_mul]

theorem form_symm (S : AssemblyMatrixˣ) (σ : AssemblyMatrix)
    (hσ : σ.transpose = σ) : (formFromFrame S σ).transpose = formFromFrame S σ := by
  simp [formFromFrame, Matrix.transpose_mul, hσ, Matrix.mul_assoc]

theorem symmetrizer_shift (M σ : AssemblyMatrix) (θ : ℂ)
    (hσ : Step3Symmetrizer (M - θ • 1) σ) : Step3Symmetrizer M σ := by
  refine ⟨hσ.1, ?_⟩
  have h := hσ.2
  simpa [Matrix.mul_sub, Matrix.transpose_sub, Matrix.sub_mul] using h

theorem symmetrizer_fromFrame (S : AssemblyMatrixˣ) (M σ : AssemblyMatrix)
    (hσ : Step3Symmetrizer (inFrame S M) σ) :
    Step3Symmetrizer M (formFromFrame S σ) := by
  refine ⟨form_symm S σ hσ.1, ?_⟩
  have h := congrArg (fun A : AssemblyMatrix ↦ S.inv.transpose * A * S.inv) hσ.2
  simpa only [inFrame, formFromFrame, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc, S.val_inv, Matrix.mul_one, transpose_cancel] using h

private theorem transpose_cancel_other (S : AssemblyMatrixˣ) (A : AssemblyMatrix) :
    S.val.transpose * (S.inv.transpose * A) = A := by
  rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, S.inv_val,
    Matrix.transpose_one, Matrix.one_mul]

theorem skew_inFrame (S : AssemblyMatrixˣ) (σ A : AssemblyMatrix) :
    S.val.transpose * assemblySkewFor (formFromFrame S σ) A * S.val =
      assemblySkewFor σ (inFrame S A) := by
  simp only [assemblySkewFor, formFromFrame, inFrame, Matrix.transpose_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, transpose_cancel_other,
    S.inv_val, Matrix.mul_one]

/-- For a symmetric form, the three restriction coordinates detect the entire
restricted alternating matrix. -/
theorem restriction_matrix_zero (E : Matrix (Fin 4) (Fin 3) ℂ)
    (σ A : AssemblyMatrix) (hσ : σ.transpose = σ)
    (h : step3Restriction E σ A = 0) :
    E.transpose * assemblySkewFor σ A * E = 0 := by
  let R := E.transpose * assemblySkewFor σ A * E
  have hskew : (assemblySkewFor σ A).transpose = -assemblySkewFor σ A := by
    simp [assemblySkewFor, Matrix.transpose_mul, hσ, neg_sub]
  have hR : R.transpose = -R := by
    simp [R, Matrix.transpose_mul, hskew, Matrix.mul_assoc]
  have hentry (i j : Fin 3) : R j i = -R i j := congrFun (congrFun hR i) j
  have hdiag (i : Fin 3) : R i i = 0 := CharZero.eq_neg_self_iff.mp (hentry i i)
  have h01 : R 0 1 = 0 := congrFun h 0
  have h02 : R 0 2 = 0 := congrFun h 1
  have h12 : R 1 2 = 0 := congrFun h 2
  have h10 : R 1 0 = 0 := by rw [hentry, h01, neg_zero]
  have h20 : R 2 0 = 0 := by rw [hentry, h02, neg_zero]
  have h21 : R 2 1 = 0 := by rw [hentry, h12, neg_zero]
  change R = 0
  ext i j
  fin_cases i <;> fin_cases j
  · exact hdiag 0
  · exact h01
  · exact h02
  · exact h10
  · exact hdiag 1
  · exact h12
  · exact h20
  · exact h21
  · exact hdiag 2

/-- Identifying the eigenrow kernel identifies the hyperplane embeddings up to
a change of their three coordinates. No chosen basis for that kernel is needed. -/
theorem hyperplane_factor (S : AssemblyMatrixˣ) (ρ : AssemblyVector)
    (E : Matrix (Fin 4) (Fin 3) ℂ)
    (hE : ∀ x, (∃ y, E.mulVec y = x) ↔ ρ ⬝ᵥ x = 0)
    (hker : ∀ x, ρ ⬝ᵥ S.val.mulVec x = 0 ↔ x 1 = 0) :
    ∃ F : Matrix (Fin 3) (Fin 3) ℂ, S.val * FixedQuadratic.hyperplane = E * F := by
  have hc (j : Fin 3) : ∃ y, E.mulVec y =
      S.val.mulVec (FixedQuadratic.hyperplane.transpose j) := by
    apply (hE _).mpr
    apply (hker _).mpr
    fin_cases j <;> rfl
  choose f hf using hc
  refine ⟨fun i j ↦ f j i, ?_⟩
  ext i j
  exact (congrFun (hf j) i).symm

/-- Restriction vanishing survives both the similarity and the scalar shift of
the cyclic matrix. This includes singular symmetrizers. -/
theorem restriction_fromFrame (S : AssemblyMatrixˣ) (M A : AssemblyMatrix)
    (θ : ℂ) (ρ : AssemblyVector) (E : Matrix (Fin 4) (Fin 3) ℂ)
    (hE : ∀ x, (∃ y, E.mulVec y = x) ↔ ρ ⬝ᵥ x = 0)
    (hker : ∀ x, ρ ⬝ᵥ S.val.mulVec x = 0 ↔ x 1 = 0)
    (hrestrict : ∀ σ, Step3Symmetrizer M σ → step3Restriction E σ A = 0)
    (σ : AssemblyMatrix) (hσ : Step3Symmetrizer (inFrame S (M - θ • 1)) σ) :
    step3Restriction FixedQuadratic.hyperplane σ (inFrame S A) = 0 := by
  obtain ⟨F, hF⟩ := hyperplane_factor S ρ E hE hker
  have hz := restriction_matrix_zero E (formFromFrame S σ) A
    (form_symm S σ hσ.1)
    (hrestrict _ (symmetrizer_shift M _ θ (symmetrizer_fromFrame S _ σ hσ)))
  have hm : FixedQuadratic.hyperplane.transpose *
      assemblySkewFor σ (inFrame S A) * FixedQuadratic.hyperplane = 0 := by
    rw [← skew_inFrame]
    calc
      _ = (S.val * FixedQuadratic.hyperplane).transpose *
          assemblySkewFor (formFromFrame S σ) A * (S.val * FixedQuadratic.hyperplane) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = F.transpose * (E.transpose * assemblySkewFor (formFromFrame S σ) A * E) * F := by
        rw [hF]
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hz]; simp
  simp [step3Restriction, hm]

theorem inFrame_rank (S : AssemblyMatrixˣ) (A : AssemblyMatrix) :
    (inFrame S A).rank = A.rank := by
  unfold inFrame
  rw [Matrix.rank_mul_eq_left_of_isUnit_det S.val (S.inv * A)
    (Matrix.isUnits_det_units S)]
  exact Matrix.rank_mul_eq_right_of_isUnit_det S.inv A (Matrix.isUnits_det_units S⁻¹)

theorem right_null_fromFrame (S : AssemblyMatrixˣ) (A : AssemblyMatrix)
    (e : AssemblyVector) (he : (inFrame S A).mulVec e = 0) :
    A.mulVec (S.val.mulVec e) = 0 := by
  have hA : A * S.val = S.val * inFrame S A := by
    simp only [inFrame, ← Matrix.mul_assoc, S.val_inv, Matrix.one_mul]
  rw [Matrix.mulVec_mulVec, hA, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_zero]

theorem left_null_fromFrame (S : AssemblyMatrixˣ) (A : AssemblyMatrix)
    (l : AssemblyVector) (hl : Matrix.vecMul l (inFrame S A) = 0) :
    Matrix.vecMul (Matrix.vecMul l S.inv) A = 0 := by
  have hA : S.inv * A = inFrame S A * S.inv := by
    simp only [inFrame, Matrix.mul_assoc, S.val_inv, Matrix.mul_one]
  rw [Matrix.vecMul_vecMul, hA, ← Matrix.vecMul_vecMul, hl, Matrix.zero_vecMul]

/-- Similarity transports the entire shared-null-line conclusion without
changing its coefficient vectors. Right vectors use `S`, and left rows `S⁻¹`. -/
theorem null_line_fromFrame (S : AssemblyMatrixˣ) (T : Tensor3 ℂ 4 4 4)
    (b : AssemblyVector)
    (h : (assemblyCombination (tensorInFrame S T) b).rank = 3 ∧
      ∃ d e l : AssemblyVector, LinearIndependent ℂ ![b, d] ∧ e ≠ 0 ∧ l ≠ 0 ∧
        (assemblyCombination (tensorInFrame S T) b).mulVec e = 0 ∧
        Matrix.vecMul l (assemblyCombination (tensorInFrame S T) b) = 0 ∧
        (assemblyCombination (tensorInFrame S T) d).mulVec e = 0 ∧
        Matrix.vecMul l (assemblyCombination (tensorInFrame S T) d) = 0) :
    (assemblyCombination T b).rank = 3 ∧ ∃ d e l : AssemblyVector,
      LinearIndependent ℂ ![b, d] ∧ e ≠ 0 ∧ l ≠ 0 ∧
        (assemblyCombination T b).mulVec e = 0 ∧
        Matrix.vecMul l (assemblyCombination T b) = 0 ∧
        (assemblyCombination T d).mulVec e = 0 ∧
        Matrix.vecMul l (assemblyCombination T d) = 0 := by
  obtain ⟨hr, d, e, l, hi, he, hl, hbe, hbl, hde, hdl⟩ := h
  rw [combination_inFrame, inFrame_rank] at hr
  rw [combination_inFrame] at hbe hbl hde hdl
  refine ⟨hr, d, S.val.mulVec e, Matrix.vecMul l S.inv, hi, ?_, ?_,
    right_null_fromFrame S _ e hbe, left_null_fromFrame S _ l hbl,
    right_null_fromFrame S _ e hde, left_null_fromFrame S _ l hdl⟩
  · intro hz
    apply he
    have hc := congrArg S.inv.mulVec hz
    simpa only [Matrix.mulVec_mulVec, S.inv_val, Matrix.one_mulVec,
      Matrix.mulVec_zero] using hc
  · intro hz
    apply hl
    have hc := congrArg (fun x ↦ Matrix.vecMul x S.val) hz
    simpa only [Matrix.vecMul_vecMul, S.inv_val, Matrix.vecMul_one,
      Matrix.zero_vecMul] using hc

theorem shifted_combination (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (c : AssemblyVector) (θ : ℂ) :
    assemblyCombination T (c - θ • Pi.single 0 1) =
      assemblyCombination T c - θ • 1 := by
  simpa [sub_eq_add_neg, assemblyCombination, hT] using
    FixedQuadratic.combination_add_smul T c (Pi.single 0 1) 1 (-θ)

/-- Shifting the middle element of a coefficient frame preserves independence. -/
theorem shifted_frame {V : Type*} [AddCommGroup V] [Module ℂ V]
    (u v w : V) (hi : LinearIndependent ℂ ![u, v, w]) (θ : ℂ) :
    LinearIndependent ℂ ![u, v - θ • u, w] := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  have hrel : ∑ j : Fin 3, ![a 0 - a 1 * θ, a 1, a 2] j • ![u, v, w] j = 0 := by
    calc
      _ = ∑ j : Fin 3, a j • ![u, v - θ • u, w] j := by
        simp [Fin.sum_univ_succ, smul_sub, sub_smul, smul_smul]
        abel
      _ = 0 := ha
  have hz := Fintype.linearIndependent_iff.mp hi _ hrel
  have h1 : a 1 = 0 := by simpa using hz 1
  fin_cases i
  · simpa [h1] using hz 0
  · exact h1
  · simpa using hz 2

/-- Transport `normalized_fixed_null_line` to a cyclic slice shifted by `θI`.
The eigenrow-kernel identification is invariant under scaling the eigenrow.
The conclusion is on the coefficient `c - θ e₀`, whose matrix is `M - θI`.
No cyclicity assumption beyond the supplied Jordan similarity is needed. -/
theorem similarity_shift_fixed_null_line (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : T 0 = 1) (hQ : Step3Quadratic T Q) (c a : AssemblyVector)
    (θ δ : ℂ) (hδ : δ ≠ 0) (S : AssemblyMatrixˣ)
    (hJ : S.inv * (assemblyCombination T c - θ • 1) * S.val = FixedQuadratic.jordan δ)
    (ρ : AssemblyVector) (E : Matrix (Fin 4) (Fin 3) ℂ)
    (hE : ∀ x, (∃ y, E.mulVec y = x) ↔ ρ ⬝ᵥ x = 0)
    (hker : ∀ x, ρ ⬝ᵥ S.val.mulVec x = 0 ↔ x 1 = 0)
    (hframe : LinearIndependent ℂ ![Pi.single 0 1, c, a])
    (hrestrict : ∀ σ, Step3Symmetrizer (assemblyCombination T c) σ →
      step3Restriction E σ (assemblyCombination T a) = 0) :
    (assemblyCombination T (c - θ • Pi.single 0 1)).rank = 3 ∧
      ∃ d e l : AssemblyVector,
        LinearIndependent ℂ ![c - θ • Pi.single 0 1, d] ∧ e ≠ 0 ∧ l ≠ 0 ∧
          (assemblyCombination T (c - θ • Pi.single 0 1)).mulVec e = 0 ∧
          Matrix.vecMul l (assemblyCombination T (c - θ • Pi.single 0 1)) = 0 ∧
          (assemblyCombination T d).mulVec e = 0 ∧
          Matrix.vecMul l (assemblyCombination T d) = 0 := by
  have hU : tensorInFrame S T 0 = 1 := by
    change inFrame S (T 0) = 1
    rw [hT, inFrame_one]
  have hB : assemblyCombination (tensorInFrame S T) (c - θ • Pi.single 0 1) =
      FixedQuadratic.jordan δ := by
    rw [combination_inFrame, shifted_combination T hT]
    exact hJ
  apply null_line_fromFrame S T
  apply FixedQuadratic.normalized_fixed_null_line (tensorInFrame S T) Q hU
    (quadratic_inFrame S T Q hQ) δ hδ (c - θ • Pi.single 0 1) a hB
    (shifted_frame _ _ _ hframe θ)
  intro σ hσ
  rw [combination_inFrame]
  apply restriction_fromFrame S (assemblyCombination T c) (assemblyCombination T a)
    θ ρ E hE hker hrestrict σ
  change Step3Symmetrizer (S.inv * (assemblyCombination T c - θ • 1) * S.val) σ
  rw [hJ]
  exact hσ

/-- A recorded fixed member gives the complete pointwise shared-null-line
conclusion in the original coordinates, with only the Jordan similarity and
the identification of its eigenrow kernel supplied by the coordinate step. -/
theorem fixed_member_shifted_point {T c ω} (D : Step3RestrictedData T c ω)
    (hfixed : Step3FixedMember D) (hT : T 0 = 1) (Q : AssemblyMatrix)
    (hQ : Step3Quadratic T Q) (δ : ℂ) (hδ : δ ≠ 0) (S : AssemblyMatrixˣ)
    (hJ : S.inv * (assemblyCombination T c - D.θ • 1) * S.val = FixedQuadratic.jordan δ)
    (hker : ∀ x, D.ρ ⬝ᵥ S.val.mulVec x = 0 ↔ x 1 = 0) :
    (assemblyCombination T (c - D.θ • Pi.single 0 1)).rank = 3 ∧
      ∃ d e l : AssemblyVector,
        LinearIndependent ℂ ![c - D.θ • Pi.single 0 1, d] ∧ e ≠ 0 ∧ l ≠ 0 ∧
          (assemblyCombination T (c - D.θ • Pi.single 0 1)).mulVec e = 0 ∧
          Matrix.vecMul l (assemblyCombination T (c - D.θ • Pi.single 0 1)) = 0 ∧
          (assemblyCombination T d).mulVec e = 0 ∧
          Matrix.vecMul l (assemblyCombination T d) = 0 := by
  obtain ⟨a, hframe, hrestrict⟩ := FixedQuadratic.fixed_member_independent D hfixed
  exact similarity_shift_fixed_null_line T Q hT hQ c a D.θ δ hδ S hJ D.ρ D.E
    D.hyperplane hker (FixedQuadratic.coefficient_frame_independent T hT c a hframe)
    hrestrict

end Maxrank444.FixedQuadraticTransport
