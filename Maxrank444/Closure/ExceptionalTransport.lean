module

public import Maxrank444.Closure.FixedQuadraticTransport
public import Maxrank444.Closure.HyperplanePairReduction

/-!
# Transport of the whole exceptional family

Coordinate changes for the exceptional alternative in §2.3 of
`docs/research/step1_omega_pfaffian.md` (lines 428–501). Similarity acts
on every slice, while scalar centering acts on the selected cyclic member.
All symmetrizers, including singular ones, are retained.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.ExceptionalTransport

open scoped BigOperators
open FixedQuadraticTransport
open Step1Closure.HyperplanePairReduction

/-- Pullback of the alternating pairing under similarity. -/
theorem pairing_inFrame (P : AssemblyMatrixˣ) (σ A : AssemblyMatrix)
    (x y : AssemblyVector) :
    x ⬝ᵥ (assemblySkewFor σ (inFrame P A)).mulVec y =
      P.val.mulVec x ⬝ᵥ (assemblySkewFor (formFromFrame P σ) A).mulVec
        (P.val.mulVec y) := by
  rw [← skew_inFrame]
  simp only [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Centering does not change which forms symmetrize the selected member. -/
theorem exceptionalSpace_center (M : AssemblyMatrix) (ρ : AssemblyVector) (δ : ℂ) :
    exceptionalSpace (M - δ • 1) ρ = exceptionalSpace M ρ := by
  ext A
  simp [exceptionalSpace, Matrix.mul_sub, Matrix.transpose_sub, Matrix.sub_mul]

/-- Similarity transports membership in the entire exceptional family. -/
theorem exceptional_toFrame (P : AssemblyMatrixˣ) (M A : AssemblyMatrix)
    (ρ : AssemblyVector) (hA : A ∈ exceptionalSpace M ρ) :
    inFrame P A ∈ exceptionalSpace (inFrame P M) (Matrix.vecMul ρ P.val) := by
  intro σ hσ hσM x hx y hy
  rw [pairing_inFrame]
  exact hA _ (form_symm P σ hσ)
    (symmetrizer_fromFrame P M σ ⟨hσ, hσM⟩).2 _
    (by simpa only [Matrix.dotProduct_mulVec] using hx) _
    (by simpa only [Matrix.dotProduct_mulVec] using hy)

theorem inFrame_inverse (P : AssemblyMatrixˣ) (A : AssemblyMatrix) :
    inFrame P⁻¹ (inFrame P A) = A := by
  change P.val * (P.inv * A * P.val) * P.inv = A
  simp only [← Matrix.mul_assoc, P.val_inv, Matrix.one_mul]
  rw [Matrix.mul_assoc, P.val_inv, Matrix.mul_one]

/-- Exceptional membership is invariant under similarity and scalar centering. -/
theorem exceptional_inFrame_iff (P : AssemblyMatrixˣ) (M A : AssemblyMatrix)
    (ρ : AssemblyVector) (δ : ℂ) :
    inFrame P A ∈ exceptionalSpace (inFrame P (M - δ • 1)) (Matrix.vecMul ρ P.val) ↔
      A ∈ exceptionalSpace M ρ := by
  rw [← exceptionalSpace_center M ρ δ]
  constructor
  · intro h
    have hb := exceptional_toFrame P⁻¹ _ _ _ h
    change inFrame P⁻¹ (inFrame P A) ∈
      exceptionalSpace (inFrame P⁻¹ (inFrame P (M - δ • 1)))
        (Matrix.vecMul (Matrix.vecMul ρ P.val) P.inv) at hb
    simpa only [inFrame_inverse, Matrix.vecMul_vecMul,
      P.val_inv, Matrix.vecMul_one] using hb
  · exact exceptional_toFrame P _ A ρ

/-- The full coefficient space is contained in the transported exceptional family. -/
theorem containment_toFrame (P : AssemblyMatrixˣ) (T : Tensor3 ℂ 4 4 4)
    (M : AssemblyMatrix) (ρ : AssemblyVector) (δ : ℂ)
    (h : ∀ a, assemblyCombination T a ∈ exceptionalSpace M ρ) :
    ∀ a, assemblyCombination (tensorInFrame P T) a ∈
      exceptionalSpace (inFrame P (M - δ • 1)) (Matrix.vecMul ρ P.val) := by
  intro a
  rw [combination_inFrame]
  exact (exceptional_inFrame_iff P M _ ρ δ).mpr (h a)

/-- The transformed row stays nonzero. -/
theorem row_ne_toFrame (P : AssemblyMatrixˣ) (ρ : AssemblyVector) (hρ : ρ ≠ 0) :
    Matrix.vecMul ρ P.val ≠ 0 := by
  intro hz
  apply hρ
  have hc := congrArg (fun x ↦ Matrix.vecMul x P.inv) hz
  simpa only [Matrix.vecMul_vecMul, P.val_inv, Matrix.vecMul_one,
    Matrix.zero_vecMul] using hc

/-- The eigenvalue is centered along with the selected matrix. -/
theorem eigenrow_toFrame (P : AssemblyMatrixˣ) (M : AssemblyMatrix)
    (ρ : AssemblyVector) (θ δ : ℂ) (h : Matrix.vecMul ρ M = θ • ρ) :
    Matrix.vecMul (Matrix.vecMul ρ P.val) (inFrame P (M - δ • 1)) =
      (θ - δ) • Matrix.vecMul ρ P.val := by
  have hc : P.val * inFrame P (M - δ • 1) = (M - δ • 1) * P.val := by
    simp only [inFrame, ← Matrix.mul_assoc, P.val_inv, Matrix.one_mul]
  rw [Matrix.vecMul_vecMul, hc, ← Matrix.vecMul_vecMul]
  simp only [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one, h,
    Matrix.sub_vecMul, Matrix.smul_vecMul, sub_smul]

/-- The selected repeated determinant factor keeps its coefficient functional. -/
theorem repeatedFactor_toFrame (P : AssemblyMatrixˣ) (T : Tensor3 ℂ 4 4 4)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (h : Step3RepeatedFactor T ell) :
    Step3RepeatedFactor (tensorInFrame P T) ell := by
  obtain ⟨he, Q, hQ⟩ := h
  exact ⟨he, Q, fun c ↦ by rw [combination_inFrame, inFrame_det, hQ]⟩

/-- The quadratic determinant identity and its rank are unchanged. -/
theorem quadratic_toFrame (P : AssemblyMatrixˣ) (T : Tensor3 ℂ 4 4 4)
    (Q : AssemblyMatrix) (h : Step3Quadratic T Q) :
    Step3Quadratic (tensorInFrame P T) Q :=
  quadratic_inFrame P T Q h

private def transposeUnit (P : AssemblyMatrixˣ) : AssemblyMatrixˣ where
  val := P.val.transpose
  inv := P.inv.transpose
  val_inv := by rw [← Matrix.transpose_mul, P.inv_val, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, P.val_inv, Matrix.transpose_one]

private theorem left_permute (L : AssemblyMatrix) (m : Fin 6)
    (T : Tensor3 ℂ 4 4 4) :
    (fun k ↦ L * assemblyPermute m T k) = assemblyPermute m
      (![fun k ↦ L * T k, fun k ↦ T k * L.transpose,
        fun k ↦ ∑ l, L k l • T l, fun k ↦ L * T k,
        fun k ↦ ∑ l, L k l • T l, fun k ↦ T k * L.transpose] m) := by
  fin_cases m <;> funext k i j <;>
    simp [assemblyPermute, modeA, modeB, Matrix.mul_apply, mul_comm]

private theorem right_permute (L : AssemblyMatrix) (m : Fin 6)
    (T : Tensor3 ℂ 4 4 4) :
    (fun k ↦ assemblyPermute m T k * L) = assemblyPermute m
      (![fun k ↦ T k * L, fun k ↦ ∑ l, L.transpose k l • T l,
        fun k ↦ L.transpose * T k, fun k ↦ ∑ l, L.transpose k l • T l,
        fun k ↦ T k * L, fun k ↦ L.transpose * T k] m) := by
  fin_cases m <;> funext k i j <;>
    simp [assemblyPermute, modeA, modeB, Matrix.mul_apply, mul_comm]

private theorem slice_basis_comp (L P Q R : AssemblyMatrix)
    (U : Tensor3 ℂ 4 4 4) (k : Fin 4) :
    (∑ l, L k l • (P * (∑ j, R l j • U j) * Q)) =
      P * (∑ j, (L * R) k j • U j) * Q := by
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

private theorem reduces_mulLeft (L : AssemblyMatrixˣ) {T U : Tensor3 ℂ 4 4 4}
    (h : AssemblyReducesTo T U) : AssemblyReducesTo (fun k ↦ L.val * T k) U := by
  obtain ⟨P, Q, R, m, h⟩ := h
  rw [h, left_permute]
  fin_cases m
  · exact ⟨L * P, Q, R, 0, by simp [Matrix.mul_assoc]⟩
  · exact ⟨P, Q * transposeUnit L, R, 1, by simp [transposeUnit, Matrix.mul_assoc]⟩
  · refine ⟨P, Q, L * R, 2, ?_⟩
    simp only [Units.val_mul]
    exact congrArg (assemblyPermute 2) (funext (slice_basis_comp L.val P.val Q.val R.val U))
  · exact ⟨L * P, Q, R, 3, by simp [Matrix.mul_assoc]⟩
  · refine ⟨P, Q, L * R, 4, ?_⟩
    simp only [Units.val_mul]
    exact congrArg (assemblyPermute 4) (funext (slice_basis_comp L.val P.val Q.val R.val U))
  · exact ⟨P, Q * transposeUnit L, R, 5, by simp [transposeUnit, Matrix.mul_assoc]⟩

private theorem reduces_mulRight (L : AssemblyMatrixˣ) {T U : Tensor3 ℂ 4 4 4}
    (h : AssemblyReducesTo T U) : AssemblyReducesTo (fun k ↦ T k * L.val) U := by
  obtain ⟨P, Q, R, m, h⟩ := h
  rw [h, right_permute]
  fin_cases m
  · exact ⟨P, Q * L, R, 0, by simp [Matrix.mul_assoc]⟩
  · refine ⟨P, Q, transposeUnit L * R, 1, ?_⟩
    simp only [Units.val_mul, transposeUnit]
    exact congrArg (assemblyPermute 1)
      (funext (slice_basis_comp L.val.transpose P.val Q.val R.val U))
  · exact ⟨transposeUnit L * P, Q, R, 2, by simp [transposeUnit, Matrix.mul_assoc]⟩
  · refine ⟨P, Q, transposeUnit L * R, 3, ?_⟩
    simp only [Units.val_mul, transposeUnit]
    exact congrArg (assemblyPermute 3)
      (funext (slice_basis_comp L.val.transpose P.val Q.val R.val U))
  · exact ⟨P, Q * L, R, 4, by simp [Matrix.mul_assoc]⟩
  · exact ⟨transposeUnit L * P, Q, R, 5, by simp [transposeUnit, Matrix.mul_assoc]⟩

/-- Similarity preserves an already recorded reduction, in all six factor orders. -/
theorem reduces_toFrame (P : AssemblyMatrixˣ) {T U : Tensor3 ℂ 4 4 4}
    (h : AssemblyReducesTo T U) : AssemblyReducesTo (tensorInFrame P T) U :=
  reduces_mulRight P (reduces_mulLeft P⁻¹ h)

theorem reduces_fromFrame (P : AssemblyMatrixˣ) {T U : Tensor3 ℂ 4 4 4}
    (h : AssemblyReducesTo (tensorInFrame P T) U) : AssemblyReducesTo T U := by
  have ht : tensorInFrame P⁻¹ (tensorInFrame P T) = T := by
    funext k
    exact inFrame_inverse P (T k)
  have hb := reduces_toFrame P⁻¹ h
  rw [ht] at hb
  exact hb

private theorem view_mulLeft (L : AssemblyMatrix) (m : Fin 3)
    (T : Tensor3 ℂ 4 4 4) :
    assemblyView m (fun k ↦ L * T k) =
      (![fun k ↦ L * T k, fun k ↦ ∑ l, L k l • modeA T l,
        fun k ↦ L * modeB T k] m) := by
  fin_cases m <;> funext k i j <;>
    simp [assemblyView, modeA, modeB, Matrix.mul_apply]

private theorem view_mulRight (L : AssemblyMatrix) (m : Fin 3)
    (T : Tensor3 ℂ 4 4 4) :
    assemblyView m (fun k ↦ T k * L) =
      (![fun k ↦ T k * L, fun k ↦ L.transpose * modeA T k,
        fun k ↦ ∑ l, L.transpose k l • modeB T l] m) := by
  fin_cases m <;> funext k i j <;>
    simp [assemblyView, modeA, modeB, Matrix.mul_apply, mul_comm]

private theorem combination_mulLeft (L : AssemblyMatrix) (T : Tensor3 ℂ 4 4 4)
    (c : AssemblyVector) :
    assemblyCombination (fun k ↦ L * T k) c = L * assemblyCombination T c := by
  simp [assemblyCombination, Matrix.mul_sum]

private theorem combination_mulRight (L : AssemblyMatrix) (T : Tensor3 ℂ 4 4 4)
    (c : AssemblyVector) :
    assemblyCombination (fun k ↦ T k * L) c = assemblyCombination T c * L := by
  simp [assemblyCombination, Matrix.sum_mul]

private theorem combination_sliceMap (L : AssemblyMatrix) (T : Tensor3 ℂ 4 4 4)
    (c : AssemblyVector) :
    assemblyCombination (fun k ↦ ∑ l, L k l • T l) c =
      assemblyCombination T (Matrix.vecMul c L) := by
  simp only [assemblyCombination, Finset.smul_sum, smul_smul, Matrix.vecMul,
    dotProduct, Finset.sum_smul]
  exact Finset.sum_comm

private theorem smallSlice_of_mulLeft (L : AssemblyMatrixˣ) {T : Tensor3 ℂ 4 4 4}
    (h : AssemblySmallSlice (fun k ↦ L.val * T k)) : AssemblySmallSlice T := by
  obtain ⟨m, c, hc, hr⟩ := h
  rw [view_mulLeft] at hr
  fin_cases m
  · change (assemblyCombination (fun k ↦ L.val * T k) c).rank ≤ 1 at hr
    rw [combination_mulLeft, Matrix.rank_mul_eq_right_of_isUnit_det L.val _
      (Matrix.isUnits_det_units L)] at hr
    exact ⟨0, c, hc, hr⟩
  · change (assemblyCombination (fun k ↦ ∑ l, L.val k l • modeA T l) c).rank ≤ 1 at hr
    rw [combination_sliceMap] at hr
    exact ⟨1, Matrix.vecMul c L.val, row_ne_toFrame L c hc, hr⟩
  · change (assemblyCombination (fun k ↦ L.val * modeB T k) c).rank ≤ 1 at hr
    rw [combination_mulLeft, Matrix.rank_mul_eq_right_of_isUnit_det L.val _
      (Matrix.isUnits_det_units L)] at hr
    exact ⟨2, c, hc, hr⟩

private theorem smallSlice_of_mulRight (L : AssemblyMatrixˣ) {T : Tensor3 ℂ 4 4 4}
    (h : AssemblySmallSlice (fun k ↦ T k * L.val)) : AssemblySmallSlice T := by
  obtain ⟨m, c, hc, hr⟩ := h
  rw [view_mulRight] at hr
  fin_cases m
  · change (assemblyCombination (fun k ↦ T k * L.val) c).rank ≤ 1 at hr
    rw [combination_mulRight, Matrix.rank_mul_eq_left_of_isUnit_det L.val _
      (Matrix.isUnits_det_units L)] at hr
    exact ⟨0, c, hc, hr⟩
  · change (assemblyCombination (fun k ↦ L.val.transpose * modeA T k) c).rank ≤ 1 at hr
    rw [combination_mulLeft, Matrix.rank_mul_eq_right_of_isUnit_det L.val.transpose _
      (by simpa only [Matrix.det_transpose] using Matrix.isUnits_det_units L)] at hr
    exact ⟨1, c, hc, hr⟩
  · change (assemblyCombination
      (fun k ↦ ∑ l, L.val.transpose k l • modeB T l) c).rank ≤ 1 at hr
    rw [combination_sliceMap] at hr
    exact ⟨2, Matrix.vecMul c L.val.transpose, row_ne_toFrame (transposeUnit L) c hc, hr⟩

/-- A small contraction in any transformed mode gives one in the original tensor. -/
theorem smallSlice_fromFrame (P : AssemblyMatrixˣ) {T : Tensor3 ℂ 4 4 4}
    (h : AssemblySmallSlice (tensorInFrame P T)) : AssemblySmallSlice T :=
  smallSlice_of_mulLeft P⁻¹ (smallSlice_of_mulRight P h)

/-- The identity slice and both standing exclusions survive similarity. -/
theorem standing_toFrame (P : AssemblyMatrixˣ) (T : Tensor3 ℂ 4 4 4)
    (hT : AssemblyStanding T) : AssemblyStanding (tensorInFrame P T) := by
  refine ⟨?_, fun h ↦ hT.2.1 (smallSlice_fromFrame P h), ?_⟩
  · change inFrame P (T 0) = 1
    rw [hT.1, inFrame_one]
  · rintro ⟨U, hred, hU, hd⟩
    exact hT.2.2 ⟨U, reduces_fromFrame P hred, hU, hd⟩

/-- Pull an eigenrow of the centered matrix back to the original coordinates. -/
theorem eigenrow_fromFrame (P : AssemblyMatrixˣ) (M : AssemblyMatrix)
    (σ : AssemblyVector) (θ δ : ℂ)
    (h : Matrix.vecMul σ (inFrame P (M - δ • 1)) = (θ - δ) • σ) :
    Matrix.vecMul (Matrix.vecMul σ P.inv) M = θ • Matrix.vecMul σ P.inv := by
  have hh := congrArg (fun r : AssemblyVector ↦ Matrix.vecMul r P.inv) h
  simp only [inFrame, Matrix.vecMul_vecMul, Matrix.mul_assoc, P.val_inv,
    Matrix.mul_one, Matrix.smul_vecMul] at hh
  rw [← Matrix.vecMul_vecMul, Matrix.vecMul_sub, Matrix.vecMul_smul,
    Matrix.vecMul_one] at hh
  simpa only [sub_smul, sub_add_cancel] using sub_eq_iff_eq_add.mp hh

/-- Any nonzero eigenrow with the centered eigenvalue defines the same
exceptional family as `ρ P`. Only cyclicity in the original frame is needed. -/
theorem exceptionalSpace_eq_of_transported_eigenrow (P : AssemblyMatrixˣ)
    (M : AssemblyMatrix) (hM : AssemblyCyclic M) (ρ σ : AssemblyVector) (θ δ : ℂ)
    (hρ : ρ ≠ 0) (hσ : σ ≠ 0) (hρM : Matrix.vecMul ρ M = θ • ρ)
    (hσM : Matrix.vecMul σ (inFrame P (M - δ • 1)) = (θ - δ) • σ) :
    exceptionalSpace (inFrame P (M - δ • 1)) (Matrix.vecMul ρ P.val) =
      exceptionalSpace (inFrame P (M - δ • 1)) σ := by
  have hσb : Matrix.vecMul σ P.inv ≠ 0 := row_ne_toFrame P⁻¹ σ hσ
  have he := exceptionalSpace_eq_of_eigenrows M hM ρ (Matrix.vecMul σ P.inv) θ
    hρ hσb hρM (eigenrow_fromFrame P M σ θ δ hσM)
  apply SetLike.ext
  intro A
  have hA : inFrame P (inFrame P⁻¹ A) = A := by
    simpa only [inv_inv] using inFrame_inverse P⁻¹ A
  have hrow : Matrix.vecMul (Matrix.vecMul σ P.inv) P.val = σ := by
    rw [Matrix.vecMul_vecMul, P.inv_val, Matrix.vecMul_one]
  have h₁ := exceptional_inFrame_iff P M (inFrame P⁻¹ A) ρ δ
  have h₂ := exceptional_inFrame_iff P M (inFrame P⁻¹ A) (Matrix.vecMul σ P.inv) δ
  rw [hA, he] at h₁
  rw [hA, hrow] at h₂
  exact h₁.trans h₂.symm

/-- Whole-space containment can use the chosen normalized eigenrow. -/
theorem containment_toFrame_eigenrow (P : AssemblyMatrixˣ) (T : Tensor3 ℂ 4 4 4)
    (M : AssemblyMatrix) (hM : AssemblyCyclic M) (ρ σ : AssemblyVector) (θ δ : ℂ)
    (hρ : ρ ≠ 0) (hσ : σ ≠ 0) (hρM : Matrix.vecMul ρ M = θ • ρ)
    (hσM : Matrix.vecMul σ (inFrame P (M - δ • 1)) = (θ - δ) • σ)
    (h : ∀ a, assemblyCombination T a ∈ exceptionalSpace M ρ) :
    ∀ a, assemblyCombination (tensorInFrame P T) a ∈
      exceptionalSpace (inFrame P (M - δ • 1)) σ := by
  rw [← exceptionalSpace_eq_of_transported_eigenrow P M hM ρ σ θ δ hρ hσ hρM hσM]
  exact containment_toFrame P T M ρ δ h

/-- Centering a selected member is a coefficient shift, leaving the tensor's
identity slice intact. The containment still covers every coefficient vector. -/
theorem centered_containment (P : AssemblyMatrixˣ) (T : Tensor3 ℂ 4 4 4)
    (hT : T 0 = 1) (c ρ : AssemblyVector) (δ : ℂ)
    (h : ∀ a, assemblyCombination T a ∈ exceptionalSpace (assemblyCombination T c) ρ) :
    ∀ a, assemblyCombination (tensorInFrame P T) a ∈
      exceptionalSpace
        (assemblyCombination (tensorInFrame P T) (c - δ • Pi.single 0 1))
        (Matrix.vecMul ρ P.val) := by
  intro a
  rw [combination_inFrame, combination_inFrame, shifted_combination T hT]
  exact (exceptional_inFrame_iff P (assemblyCombination T c) _ ρ δ).mpr (h a)

/-- The shifted coefficient records the centered eigenvalue. -/
theorem centered_eigenrow (P : AssemblyMatrixˣ) (T : Tensor3 ℂ 4 4 4)
    (hT : T 0 = 1) (c ρ : AssemblyVector) (θ δ : ℂ)
    (h : Matrix.vecMul ρ (assemblyCombination T c) = θ • ρ) :
    Matrix.vecMul (Matrix.vecMul ρ P.val)
        (assemblyCombination (tensorInFrame P T) (c - δ • Pi.single 0 1)) =
      (θ - δ) • Matrix.vecMul ρ P.val := by
  rw [combination_inFrame, shifted_combination T hT]
  exact eigenrow_toFrame P _ ρ θ δ h

/-- Transport the standing hypotheses, the selected repeated factor, and
whole exceptional containment together, in the centered coefficient frame. -/
theorem repeated_centered_containment (P : AssemblyMatrixˣ) (T : Tensor3 ℂ 4 4 4)
    (hT : AssemblyStanding T) (ell : AssemblyVector →ₗ[ℂ] ℂ)
    (hf : Step3RepeatedFactor T ell) (c ρ : AssemblyVector) (δ : ℂ)
    (h : ∀ a, assemblyCombination T a ∈ exceptionalSpace (assemblyCombination T c) ρ) :
    AssemblyStanding (tensorInFrame P T) ∧
      Step3RepeatedFactor (tensorInFrame P T) ell ∧
      ∀ a, assemblyCombination (tensorInFrame P T) a ∈
        exceptionalSpace
          (assemblyCombination (tensorInFrame P T) (c - δ • Pi.single 0 1))
          (Matrix.vecMul ρ P.val) :=
  ⟨standing_toFrame P T hT, repeatedFactor_toFrame P T ell hf,
    centered_containment P T hT.1 c ρ δ h⟩

/-- Transport the standing hypotheses, the quadratic determinant square,
and whole exceptional containment together. The same quadratic matrix is used. -/
theorem quadratic_centered_containment (P : AssemblyMatrixˣ) (T : Tensor3 ℂ 4 4 4)
    (hT : AssemblyStanding T) (Q : AssemblyMatrix) (hQ : Step3Quadratic T Q)
    (c ρ : AssemblyVector) (δ : ℂ)
    (h : ∀ a, assemblyCombination T a ∈ exceptionalSpace (assemblyCombination T c) ρ) :
    AssemblyStanding (tensorInFrame P T) ∧ Step3Quadratic (tensorInFrame P T) Q ∧
      ∀ a, assemblyCombination (tensorInFrame P T) a ∈
        exceptionalSpace
          (assemblyCombination (tensorInFrame P T) (c - δ • Pi.single 0 1))
          (Matrix.vecMul ρ P.val) :=
  ⟨standing_toFrame P T hT, quadratic_toFrame P T Q hQ,
    centered_containment P T hT.1 c ρ δ h⟩

end Maxrank444.ExceptionalTransport
