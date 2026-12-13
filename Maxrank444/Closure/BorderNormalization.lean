module

public import Maxrank444.Closure.SingularSliceReduction

/-!
# Coordinate changes for singular-slice border normalization

The coordinate changes here retain both the all-mode small-slice exclusion and
the identically singular frontal slice space. The rank normal form is reused
from `Schur443RankThreeFrame`, with the distinguished slice placed last.
-/

private lemma fin3_rec_aux {motive : Fin 3 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2) :
    ∀ i, motive i := by
  rintro ⟨_ | _ | _ | n, hn⟩; exacts [h0, h1, h2, by omega]

attribute [elab_as_elim] fin3_rec_aux

private lemma fin4_rec_aux {motive : Fin 4 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2)
    (h3 : motive 3) : ∀ i, motive i := by
  rintro ⟨_ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, by omega]

attribute [elab_as_elim] fin4_rec_aux

private lemma fin6_rec_aux {motive : Fin 6 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2)
    (h3 : motive 3) (h4 : motive 4) (h5 : motive 5) : ∀ i, motive i := by
  rintro ⟨_ | _ | _ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, h4, h5, by omega]

attribute [elab_as_elim] fin6_rec_aux

local macro "fc" x:ident : tactic =>
  `(tactic| (first | cases $x:term using fin3_rec_aux | cases $x:term using fin4_rec_aux | cases $x:term using fin6_rec_aux))

@[expose] public section

noncomputable section

namespace Maxrank444

open scoped BigOperators

/-- A coordinate contraction selects a single frontal slice. -/
theorem borderCombination_single (T : Tensor3 ℂ 4 4 4) (k : Fin 4) :
    assemblyCombination T (Pi.single k 1) = T k := by
  simp only [assemblyCombination, Pi.single_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A slice-coordinate change with the same row convention as `AssemblyReducesTo`. -/
def borderSliceChange (R : AssemblyMatrix) (T : Tensor3 ℂ 4 4 4) :
    Tensor3 ℂ 4 4 4 := fun k ↦ assemblyCombination T (R k)

/-- Arbitrary contraction after a slice-coordinate change. -/
theorem borderSliceChange_combination (R : AssemblyMatrix) (T : Tensor3 ℂ 4 4 4)
    (c : AssemblyVector) :
    assemblyCombination (borderSliceChange R T) c =
      assemblyCombination T (Matrix.vecMul c R) := by
  simp only [borderSliceChange, assemblyCombination, Finset.smul_sum, smul_smul,
    Matrix.vecMul, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]

/-- Cycling twice gives the transpose of the column contraction. -/
theorem borderCombination_modeA_modeA (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector) :
    assemblyCombination (modeA (modeA T)) c =
      (assemblyCombination (modeB T) c).transpose := by
  ext i j
  simp [assemblyCombination, modeA, modeB]

/-- The column view after cycling is the transposed frontal view. -/
theorem borderCombination_modeB_modeA (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector) :
    assemblyCombination (modeB (modeA T)) c = (assemblyCombination T c).transpose := by
  ext i j
  simp [assemblyCombination, modeA, modeB]

/-- Exchanging the last two factors transposes the row contraction. -/
theorem borderCombination_modeA_modeB (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector) :
    assemblyCombination (modeA (modeB T)) c =
      (assemblyCombination (modeA T) c).transpose := by
  ext i j
  simp [assemblyCombination, modeA, modeB]

/-- Small slices transport through a cyclic permutation of the factors. -/
theorem borderSmallSlice_of_modeA {T : Tensor3 ℂ 4 4 4}
    (h : AssemblySmallSlice (modeA T)) : AssemblySmallSlice T := by
  obtain ⟨m, c, hc, hr⟩ := h
  fc m
  · exact ⟨1, c, hc, hr⟩
  · refine ⟨2, c, hc, ?_⟩
    change (assemblyCombination (modeA (modeA T)) c).rank ≤ 1 at hr
    rwa [borderCombination_modeA_modeA, Matrix.rank_transpose] at hr
  · refine ⟨0, c, hc, ?_⟩
    change (assemblyCombination (modeB (modeA T)) c).rank ≤ 1 at hr
    rwa [borderCombination_modeB_modeA, Matrix.rank_transpose] at hr

/-- Small-slice exclusion is independent of the cyclic ordering of the factors. -/
theorem borderSmallSlice_modeA_iff (T : Tensor3 ℂ 4 4 4) :
    AssemblySmallSlice (modeA T) ↔ AssemblySmallSlice T := by
  refine ⟨borderSmallSlice_of_modeA, fun h ↦ ?_⟩
  have hcycle : modeA (modeA (modeA T)) = T := rfl
  rw [← hcycle] at h
  exact borderSmallSlice_of_modeA (borderSmallSlice_of_modeA h)

/-- Small-slice exclusion is independent of the exchange of the last two factors. -/
theorem borderSmallSlice_modeB_iff (T : Tensor3 ℂ 4 4 4) :
    AssemblySmallSlice (modeB T) ↔ AssemblySmallSlice T := by
  have hf (U : Tensor3 ℂ 4 4 4) (h : AssemblySmallSlice (modeB U)) :
      AssemblySmallSlice U := by
    obtain ⟨m, c, hc, hr⟩ := h
    fc m
    · exact ⟨2, c, hc, hr⟩
    · refine ⟨1, c, hc, ?_⟩
      change (assemblyCombination (modeA (modeB U)) c).rank ≤ 1 at hr
      rwa [borderCombination_modeA_modeB, Matrix.rank_transpose] at hr
    · exact ⟨0, c, hc, hr⟩
  exact ⟨hf T, fun h ↦ hf (modeB T) h⟩

/-- Every permutation in the reduction certificate preserves the all-mode predicate. -/
theorem borderSmallSlice_permute_iff (m : Fin 6) (T : Tensor3 ℂ 4 4 4) :
    AssemblySmallSlice (assemblyPermute m T) ↔ AssemblySmallSlice T := by
  fc m <;> simp [assemblyPermute, borderSmallSlice_modeA_iff,
    borderSmallSlice_modeB_iff]

/-- A frontal slice change acts on the columns of the row-mode contraction. -/
theorem borderSliceChange_row (R : AssemblyMatrix) (T : Tensor3 ℂ 4 4 4)
    (c : AssemblyVector) :
    assemblyCombination (modeA (borderSliceChange R T)) c =
      assemblyCombination (modeA T) c * R.transpose := by
  ext i j
  simp only [assemblyCombination, borderSliceChange, modeA, Matrix.of_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- A frontal slice change acts on the columns of the column-mode contraction. -/
theorem borderSliceChange_column (R : AssemblyMatrix) (T : Tensor3 ℂ 4 4 4)
    (c : AssemblyVector) :
    assemblyCombination (modeB (borderSliceChange R T)) c =
      assemblyCombination (modeB T) c * R.transpose := by
  ext i j
  simp only [assemblyCombination, borderSliceChange, modeB, Matrix.of_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- Undo a slice-coordinate change using its supplied inverse. -/
theorem borderSliceChange_inverse (R : AssemblyMatrixˣ) (T : Tensor3 ℂ 4 4 4) :
    borderSliceChange R.inv (borderSliceChange R.val T) = T := by
  funext k
  change assemblyCombination (borderSliceChange R.val T) (R.inv k) = T k
  rw [borderSliceChange_combination]
  have he : Matrix.vecMul (R.inv k) R.val = (1 : AssemblyMatrix) k := by
    change (R.inv * R.val) k = _
    rw [R.inv_val]
  rw [he]
  simp [assemblyCombination, Matrix.one_apply]

/-- An invertible slice change preserves small slices in all three modes. -/
theorem borderSmallSlice_sliceChange_iff (R : AssemblyMatrixˣ)
    (T : Tensor3 ℂ 4 4 4) :
    AssemblySmallSlice (borderSliceChange R.val T) ↔ AssemblySmallSlice T := by
  have hf (S : AssemblyMatrixˣ) (U : Tensor3 ℂ 4 4 4)
      (h : AssemblySmallSlice (borderSliceChange S.val U)) : AssemblySmallSlice U := by
    obtain ⟨m, c, hc, hr⟩ := h
    have hd : IsUnit S.val.transpose.det := by
      rw [Matrix.det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det S.val).mp S.isUnit
    fc m
    · refine ⟨0, Matrix.vecMul c S.val, ?_, ?_⟩
      · intro hz
        apply hc
        apply Matrix.vecMul_injective_of_isUnit S.isUnit
        simpa using hz
      · change (assemblyCombination (borderSliceChange S.val U) c).rank ≤ 1 at hr
        rwa [borderSliceChange_combination] at hr
    · refine ⟨1, c, hc, ?_⟩
      change (assemblyCombination (modeA (borderSliceChange S.val U)) c).rank ≤ 1 at hr
      rwa [borderSliceChange_row,
        Matrix.rank_mul_eq_left_of_isUnit_det S.val.transpose _ hd] at hr
    · refine ⟨2, c, hc, ?_⟩
      change (assemblyCombination (modeB (borderSliceChange S.val U)) c).rank ≤ 1 at hr
      rwa [borderSliceChange_column,
        Matrix.rank_mul_eq_left_of_isUnit_det S.val.transpose _ hd] at hr
  refine ⟨hf R T, fun h ↦ ?_⟩
  apply hf R⁻¹ (borderSliceChange R.val T)
  change AssemblySmallSlice (borderSliceChange R.inv (borderSliceChange R.val T))
  rwa [borderSliceChange_inverse]

/-- Transpose an invertible matrix, recording the reversed multiplication explicitly. -/
def borderTransposeUnit {n : ℕ} (Q : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    (Matrix (Fin n) (Fin n) ℂ)ˣ where
  val := Q.val.transpose
  inv := Q.inv.transpose
  val_inv := by rw [← Matrix.transpose_mul, Q.inv_val, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, Q.val_inv, Matrix.transpose_one]

/-- Left multiplication becomes a slice change after taking the row view. -/
theorem borderLeftChange_modeA (P : AssemblyMatrix) (T : Tensor3 ℂ 4 4 4) :
    modeA (fun k ↦ P * T k) = borderSliceChange P (modeA T) := by
  ext k i j
  simp [modeA, borderSliceChange, assemblyCombination, Matrix.mul_apply]

/-- Right multiplication becomes a transposed slice change in the column view. -/
theorem borderRightChange_modeB (Q : AssemblyMatrix) (T : Tensor3 ℂ 4 4 4) :
    modeB (fun k ↦ T k * Q) = borderSliceChange Q.transpose (modeB T) := by
  ext k i j
  simp [modeB, borderSliceChange, assemblyCombination, Matrix.mul_apply, mul_comm]

/-- An invertible row change preserves small slices in every mode. -/
theorem borderSmallSlice_left_iff (P : AssemblyMatrixˣ) (T : Tensor3 ℂ 4 4 4) :
    AssemblySmallSlice (fun k ↦ P.val * T k) ↔ AssemblySmallSlice T := by
  rw [← borderSmallSlice_modeA_iff (fun k ↦ P.val * T k), borderLeftChange_modeA,
    borderSmallSlice_sliceChange_iff, borderSmallSlice_modeA_iff]

/-- An invertible column change preserves small slices in every mode. -/
theorem borderSmallSlice_right_iff (Q : AssemblyMatrixˣ) (T : Tensor3 ℂ 4 4 4) :
    AssemblySmallSlice (fun k ↦ T k * Q.val) ↔ AssemblySmallSlice T := by
  rw [← borderSmallSlice_modeB_iff (fun k ↦ T k * Q.val), borderRightChange_modeB]
  exact (borderSmallSlice_sliceChange_iff (borderTransposeUnit Q) (modeB T)).trans
    (borderSmallSlice_modeB_iff T)

/-- Simultaneous basis changes, directed from the original tensor to the new coordinates. -/
def borderBasisChange (P Q R : AssemblyMatrix) (T : Tensor3 ℂ 4 4 4) :
    Tensor3 ℂ 4 4 4 := fun k ↦ P * borderSliceChange R T k * Q

/-- Full all-mode transport under three invertible basis changes. -/
theorem borderSmallSlice_basisChange_iff (P Q R : AssemblyMatrixˣ)
    (T : Tensor3 ℂ 4 4 4) :
    AssemblySmallSlice (borderBasisChange P.val Q.val R.val T) ↔ AssemblySmallSlice T :=
  (borderSmallSlice_right_iff Q _).trans ((borderSmallSlice_left_iff P _).trans
    (borderSmallSlice_sliceChange_iff R T))

/-- The frontal contraction formula for simultaneous changes. -/
theorem borderBasisChange_combination (P Q R : AssemblyMatrix)
    (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector) :
    assemblyCombination (borderBasisChange P Q R T) c =
      P * assemblyCombination T (Matrix.vecMul c R) * Q := by
  change assemblyCombination (fun k ↦ P * borderSliceChange R T k * Q) c = _
  rw [singularSliceCombination_map, borderSliceChange_combination]

/-- Identical singularity transports even through noninvertible coordinate changes. -/
theorem borderBasisChange_singular (P Q R : AssemblyMatrix) (T : Tensor3 ℂ 4 4 4)
    (hdet : ∀ c, (assemblyCombination T c).det = 0) :
    ∀ c, (assemblyCombination (borderBasisChange P Q R T) c).det = 0 := by
  intro c
  rw [borderBasisChange_combination, Matrix.det_mul, Matrix.det_mul, hdet]
  ring

/-- The three supplied inverse matrices undo a simultaneous basis change. -/
theorem borderBasisChange_inverse (P Q R : AssemblyMatrixˣ) (T : Tensor3 ℂ 4 4 4) :
    borderBasisChange P.inv Q.inv R.inv (borderBasisChange P.val Q.val R.val T) = T := by
  funext k
  change P.inv * assemblyCombination (borderBasisChange P.val Q.val R.val T)
    (R.inv k) * Q.inv = T k
  rw [borderBasisChange_combination]
  have he : Matrix.vecMul (R.inv k) R.val = (1 : AssemblyMatrix) k := by
    change (R.inv * R.val) k = _
    rw [R.inv_val]
  rw [he]
  simp only [assemblyCombination, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  calc
    P.inv * (P.val * T k * Q.val) * Q.inv =
        (P.inv * P.val) * T k * (Q.val * Q.inv) := by simp only [Matrix.mul_assoc]
    _ = T k := by rw [P.inv_val, Q.val_inv, Matrix.one_mul, Matrix.mul_one]

/-- Every forward basis change has a reduction certificate in the required reverse direction. -/
theorem borderBasisChange_reduces (P Q R : AssemblyMatrixˣ) (T : Tensor3 ℂ 4 4 4) :
    AssemblyReducesTo T (borderBasisChange P.val Q.val R.val T) := by
  refine ⟨P⁻¹, Q⁻¹, R⁻¹, 0, ?_⟩
  change T = borderBasisChange P.inv Q.inv R.inv (borderBasisChange P.val Q.val R.val T)
  exact (borderBasisChange_inverse P Q R T).symm

/-- The all-mode exclusion therefore transports through any recorded reduction. -/
theorem borderSmallSlice_reduces_iff {T U : Tensor3 ℂ 4 4 4}
    (h : AssemblyReducesTo T U) : AssemblySmallSlice T ↔ AssemblySmallSlice U := by
  obtain ⟨P, Q, R, m, rfl⟩ := h
  exact (borderSmallSlice_permute_iff m _).trans
    (borderSmallSlice_basisChange_iff P Q R U)

/-- Singularity is also an equivalence when all three changes are invertible. -/
theorem borderBasisChange_singular_iff (P Q R : AssemblyMatrixˣ)
    (T : Tensor3 ℂ 4 4 4) :
    (∀ c, (assemblyCombination (borderBasisChange P.val Q.val R.val T) c).det = 0) ↔
      ∀ c, (assemblyCombination T c).det = 0 := by
  refine ⟨fun h ↦ ?_, borderBasisChange_singular P.val Q.val R.val T⟩
  have hb := borderBasisChange_singular P.inv Q.inv R.inv _ h
  rwa [borderBasisChange_inverse] at hb

/-- Transposing the frontal matrices preserves the all-mode exclusion. -/
theorem borderSmallSlice_transpose_iff (T : Tensor3 ℂ 4 4 4) :
    AssemblySmallSlice (fun k ↦ (T k).transpose) ↔ AssemblySmallSlice T := by
  change AssemblySmallSlice (modeA (modeA (modeB T))) ↔ _
  rw [borderSmallSlice_modeA_iff, borderSmallSlice_modeA_iff, borderSmallSlice_modeB_iff]

/-- Transposition preserves identical singularity in the specified mode. -/
theorem borderTranspose_singular (T : Tensor3 ℂ 4 4 4)
    (hdet : ∀ c, (assemblyCombination T c).det = 0) :
    ∀ c, (assemblyCombination (fun k ↦ (T k).transpose) c).det = 0 := by
  intro c
  have he : assemblyCombination (fun k ↦ (T k).transpose) c =
      (assemblyCombination T c).transpose := by
    ext i j
    simp [assemblyCombination]
  rw [he, Matrix.det_transpose, hdet]

/-- Composing a recorded reduction with further coordinate changes retains its permutation. -/
theorem borderReduces_comp_basisChange {T U V : Tensor3 ℂ 4 4 4}
    (hTU : AssemblyReducesTo T U) (P Q R : AssemblyMatrixˣ)
    (hUV : U = borderBasisChange P.val Q.val R.val V) : AssemblyReducesTo T V := by
  obtain ⟨S, W, Z, m, hT⟩ := hTU
  refine ⟨S * P, Q * W, Z * R, m, hT.trans ?_⟩
  apply congrArg (assemblyPermute m)
  funext k
  change S.val * assemblyCombination U (Z.val k) * W.val = _
  rw [hUV, borderBasisChange_combination]
  have he : Matrix.vecMul (Z.val k) R.val = (Z.val * R.val) k := rfl
  rw [he]
  simp only [Units.val_mul, Matrix.mul_assoc, assemblyCombination]

/-- The diagonal convention used in the existing Schur frame agrees with the border convention. -/
theorem borderRankThree_diagonal :
    Matrix.diagonal (Fin.lastCases (0 : ℂ) (fun _ : Fin 3 ↦ 1)) =
      singularSliceRankThree := by
  ext i j
  fc i <;> fc j <;> rfl

/-- Put any specified rank-three slice last, using the checked Schur matrix normal form. -/
theorem border_rankThree_frame (T : Tensor3 ℂ 4 4 4) (k : Fin 4)
    (hk : (T k).rank = 3) :
    ∃ P Q R : AssemblyMatrixˣ,
      borderBasisChange P.val Q.val R.val T 3 = singularSliceRankThree := by
  classical
  obtain ⟨L, W, hL, hW, hn⟩ := exists_rankThree_normal_form443 (T k) hk
  obtain ⟨P, rfl⟩ := hL
  obtain ⟨Q, rfl⟩ := hW
  let e := Equiv.swap k (3 : Fin 4)
  let S : AssemblyMatrix := (1 : AssemblyMatrix).submatrix e id
  have hS : IsUnit S :=
    (Matrix.isUnit_submatrix_equiv e (Equiv.refl _)).mpr isUnit_one
  obtain ⟨R, hR⟩ := hS
  have hs : borderSliceChange R.val T 3 = T k := by
    simp [borderSliceChange, assemblyCombination, hR, S, Matrix.one_apply, e]
  refine ⟨P, Q, R, ?_⟩
  change P.val * borderSliceChange R.val T 3 * Q.val = _
  rw [hs, hn, borderRankThree_diagonal]

/-- Initial normalization, with both exclusions and the inverse certificate retained. -/
theorem border_exists_rankThree_frame (T : Tensor3 ℂ 4 4 4)
    (hsmall : ¬ AssemblySmallSlice T)
    (hdet : ∀ c, (assemblyCombination T c).det = 0) (hr : ∃ k, (T k).rank = 3) :
    ∃ U : Tensor3 ℂ 4 4 4, U 3 = singularSliceRankThree ∧
      AssemblyReducesTo T U ∧ ¬ AssemblySmallSlice U ∧
      ∀ c, (assemblyCombination U c).det = 0 := by
  obtain ⟨k, hk⟩ := hr
  obtain ⟨P, Q, R, hn⟩ := border_rankThree_frame T k hk
  exact ⟨borderBasisChange P.val Q.val R.val T, hn, borderBasisChange_reduces P Q R T,
    fun hs ↦ hsmall ((borderSmallSlice_basisChange_iff P Q R T).mp hs),
    borderBasisChange_singular P.val Q.val R.val T hdet⟩

private lemma sum_fin4 {α : Type*} [AddCommMonoid α] (f : Fin 4 → α) :
    (∑ i : Fin 4, f i) = (∑ i : Fin 3, f i.castSucc) + f 3 :=
  Fin.sum_univ_castSucc f

private lemma matrix4_ext {α : Type*} {M N : Matrix (Fin 4) (Fin 4) α}
    (h00 : ∀ i j : Fin 3, M i.castSucc j.castSucc = N i.castSucc j.castSucc)
    (h01 : ∀ i : Fin 3, M i.castSucc 3 = N i.castSucc 3)
    (h10 : ∀ j : Fin 3, M 3 j.castSucc = N 3 j.castSucc)
    (h11 : M 3 3 = N 3 3) : M = N := by
  ext i j
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · exact Fin.lastCases h11 h10 j
  · exact Fin.lastCases (h01 i) (h00 i) j

private lemma singularSliceRankThree_cc {K : Type*} [CommRing K] (i j : Fin 3) :
    (singularSliceRankThree : Matrix (Fin 4) (Fin 4) K) i.castSucc j.castSucc =
      (1 : Matrix (Fin 3) (Fin 3) K) i j := by
  fc i <;> fc j <;> simp [singularSliceRankThree]

private lemma singularSliceRankThree_c3 {K : Type*} [CommRing K] (i : Fin 3) :
    (singularSliceRankThree : Matrix (Fin 4) (Fin 4) K) i.castSucc 3 = 0 := by
  fc i <;> rfl

private lemma singularSliceRankThree_3c {K : Type*} [CommRing K] (j : Fin 3) :
    (singularSliceRankThree : Matrix (Fin 4) (Fin 4) K) 3 j.castSucc = 0 := by
  fc j <;> rfl

private lemma singularSliceRankThree_33 {K : Type*} [CommRing K] :
    (singularSliceRankThree : Matrix (Fin 4) (Fin 4) K) 3 3 = 0 := rfl

private lemma det3_shift_poly {K : Type*} [CommRing K]
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 t : K) :
    (Matrix.of ![![a00 + t, a01, a02], ![a10, a11 + t, a12], ![a20, a21, a22 + t]]).det =
      t ^ 3 + (a00 + a11 + a22) * t ^ 2 +
      (a00 * a11 + a00 * a22 + a11 * a22 - a01 * a10 - a02 * a20 - a12 * a21) * t +
      (Matrix.of ![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]]).det := by
  simp [Matrix.det_fin_three]; ring

private lemma det3_minor0_poly {K : Type*} [CommRing K]
    (a01 a02 a03 a11 a12 a13 a21 a22 a23 t : K) :
    (Matrix.of ![![a01, a02, a03], ![a11 + t, a12, a13], ![a21, a22 + t, a23]]).det =
      a03 * t ^ 2 + (a03 * (a11 + a22) - a01 * a13 - a02 * a23) * t +
      (Matrix.of ![![a01, a02, a03], ![a11, a12, a13], ![a21, a22, a23]]).det := by
  simp [Matrix.det_fin_three]; ring

private lemma det3_minor1_poly {K : Type*} [CommRing K]
    (a00 a02 a03 a10 a12 a13 a20 a22 a23 t : K) :
    (Matrix.of ![![a00 + t, a02, a03], ![a10, a12, a13], ![a20, a22 + t, a23]]).det =
      -a13 * t ^ 2 + (-a13 * (a00 + a22) + a03 * a10 + a12 * a23) * t +
      (Matrix.of ![![a00, a02, a03], ![a10, a12, a13], ![a20, a22, a23]]).det := by
  simp [Matrix.det_fin_three]; ring

private lemma det3_minor2_poly {K : Type*} [CommRing K]
    (a00 a01 a03 a10 a11 a13 a20 a21 a23 t : K) :
    (Matrix.of ![![a00 + t, a01, a03], ![a10, a11 + t, a13], ![a20, a21, a23]]).det =
      a23 * t ^ 2 + (a23 * (a00 + a11) - a03 * a20 - a13 * a21) * t +
      (Matrix.of ![![a00, a01, a03], ![a10, a11, a13], ![a20, a21, a23]]).det := by
  simp [Matrix.det_fin_three]; ring

private lemma border_det_add_smul_poly {K : Type*} [CommRing K]
    (B : Matrix (Fin 4) (Fin 4) K) :
    ∃ c₁ : K, ∀ t : K,
      (B + t • singularSliceRankThree).det =
        B 3 3 * t ^ 3 +
        (B 3 3 * (B 0 0 + B 1 1 + B 2 2) -
          (B 3 0 * B 0 3 + B 3 1 * B 1 3 + B 3 2 * B 2 3)) * t ^ 2 +
        c₁ * t + B.det := by
  refine ⟨-(B 3 0 * (B 0 3 * (B 1 1 + B 2 2) - B 0 1 * B 1 3 - B 0 2 * B 2 3)) +
      B 3 1 * (-B 1 3 * (B 0 0 + B 2 2) + B 0 3 * B 1 0 + B 1 2 * B 2 3) -
      B 3 2 * (B 2 3 * (B 0 0 + B 1 1) - B 0 3 * B 2 0 - B 1 3 * B 2 1) +
      B 3 3 * (B 0 0 * B 1 1 + B 0 0 * B 2 2 + B 1 1 * B 2 2 -
        B 0 1 * B 1 0 - B 0 2 * B 2 0 - B 1 2 * B 2 1), fun t ↦ ?_⟩
  have hsub0 : ∀ s : K, (B + s • singularSliceRankThree).submatrix (Fin.succAbove 3) (Fin.succAbove 0) =
      Matrix.of ![![B 0 1, B 0 2, B 0 3], ![B 1 1 + s, B 1 2, B 1 3], ![B 2 1, B 2 2 + s, B 2 3]] := by
    intro s; ext i j; fc i <;> fc j <;>
      simp [singularSliceRankThree, Fin.succAbove]
  have hsub1 : ∀ s : K, (B + s • singularSliceRankThree).submatrix (Fin.succAbove 3) (Fin.succAbove 1) =
      Matrix.of ![![B 0 0 + s, B 0 2, B 0 3], ![B 1 0, B 1 2, B 1 3], ![B 2 0, B 2 2 + s, B 2 3]] := by
    intro s; ext i j; fc i <;> fc j <;>
      simp [singularSliceRankThree, Fin.succAbove]
  have hsub2 : ∀ s : K, (B + s • singularSliceRankThree).submatrix (Fin.succAbove 3) (Fin.succAbove 2) =
      Matrix.of ![![B 0 0 + s, B 0 1, B 0 3], ![B 1 0, B 1 1 + s, B 1 3], ![B 2 0, B 2 1, B 2 3]] := by
    intro s; ext i j; fc i <;> fc j <;>
      simp [singularSliceRankThree, Fin.succAbove]
  have hsub3 : ∀ s : K, (B + s • singularSliceRankThree).submatrix (Fin.succAbove 3) (Fin.succAbove 3) =
      Matrix.of ![![B 0 0 + s, B 0 1, B 0 2], ![B 1 0, B 1 1 + s, B 1 2], ![B 2 0, B 2 1, B 2 2 + s]] := by
    intro s; ext i j; fc i <;> fc j <;>
      simp [singularSliceRankThree, Fin.succAbove]
  have hexp : ∀ s : K, (B + s • singularSliceRankThree).det =
      -(B 3 0 * ((B + s • singularSliceRankThree).submatrix (Fin.succAbove 3) (Fin.succAbove 0)).det) +
      B 3 1 * ((B + s • singularSliceRankThree).submatrix (Fin.succAbove 3) (Fin.succAbove 1)).det -
      B 3 2 * ((B + s • singularSliceRankThree).submatrix (Fin.succAbove 3) (Fin.succAbove 2)).det +
      B 3 3 * ((B + s • singularSliceRankThree).submatrix (Fin.succAbove 3) (Fin.succAbove 3)).det := by
    intro s
    rw [Matrix.det_succ_row (n := 3) _ 3]
    simp [Fin.sum_univ_four, singularSliceRankThree]
    ring
  have h0 : B.det =
      -(B 3 0 * (Matrix.of ![![B 0 1, B 0 2, B 0 3], ![B 1 1, B 1 2, B 1 3], ![B 2 1, B 2 2, B 2 3]]).det) +
      B 3 1 * (Matrix.of ![![B 0 0, B 0 2, B 0 3], ![B 1 0, B 1 2, B 1 3], ![B 2 0, B 2 2, B 2 3]]).det -
      B 3 2 * (Matrix.of ![![B 0 0, B 0 1, B 0 3], ![B 1 0, B 1 1, B 1 3], ![B 2 0, B 2 1, B 2 3]]).det +
      B 3 3 * (Matrix.of ![![B 0 0, B 0 1, B 0 2], ![B 1 0, B 1 1, B 1 2], ![B 2 0, B 2 1, B 2 2]]).det := by
    have := hexp 0
    rw [hsub0 0, hsub1 0, hsub2 0, hsub3 0] at this
    simpa only [zero_smul, add_zero] using this
  rw [hexp t, hsub0 t, hsub1 t, hsub2 t, hsub3 t,
    det3_minor0_poly, det3_minor1_poly, det3_minor2_poly, det3_shift_poly, h0]
  ring

/-- A third finite difference extracts the cubic coefficient of the rank-three pencil. -/
theorem border_det_third_difference {K : Type*} [CommRing K]
    (B : Matrix (Fin 4) (Fin 4) K) :
    (B + (3 : K) • singularSliceRankThree).det -
        3 * (B + (2 : K) • singularSliceRankThree).det +
        3 * (B + singularSliceRankThree).det - B.det = 6 * B 3 3 := by
  obtain ⟨c₁, hc⟩ := border_det_add_smul_poly B
  have h1 : (B + singularSliceRankThree).det = (B + (1 : K) • singularSliceRankThree).det := by
    rw [one_smul]
  rw [h1, hc 3, hc 2, hc 1]
  ring

/-- With the corner zero, the second difference extracts the border pairing. -/
theorem border_det_second_difference {K : Type*} [CommRing K]
    (B : Matrix (Fin 4) (Fin 4) K) (hB : B 3 3 = 0) :
    (B + singularSliceRankThree).det + (B - singularSliceRankThree).det - 2 * B.det =
      -2 * (B 3 0 * B 0 3 + B 3 1 * B 1 3 + B 3 2 * B 2 3) := by
  obtain ⟨c₁, hc⟩ := border_det_add_smul_poly B
  have h1 : (B + singularSliceRankThree).det = (B + (1 : K) • singularSliceRankThree).det := by
    rw [one_smul]
  have hn : (B - singularSliceRankThree).det = (B + (-1 : K) • singularSliceRankThree).det := by
    rw [neg_one_smul, sub_eq_add_neg]
  rw [h1, hn, hc 1, hc (-1), hB]
  ring

/-- Every affine shift by the normalized rank-three slice stays in the singular space. -/
theorem border_shift_singular (T : Tensor3 ℂ 4 4 4) (hT : T 3 = singularSliceRankThree)
    (hdet : ∀ c, (assemblyCombination T c).det = 0) (c : AssemblyVector) (t : ℂ) :
    (assemblyCombination T c + t • singularSliceRankThree).det = 0 := by
  have hs : assemblyCombination T (c + t • Pi.single 3 1) =
      assemblyCombination T c + t • T 3 := by
    simp [assemblyCombination, add_smul, Finset.sum_add_distrib, Pi.single_apply]
  rw [← hT, ← hs]
  exact hdet _

/-- The bottom right entry vanishes in every slice combination, without a coefficient assumption. -/
theorem border_corner_zero (T : Tensor3 ℂ 4 4 4) (hT : T 3 = singularSliceRankThree)
    (hdet : ∀ c, (assemblyCombination T c).det = 0) (c : AssemblyVector) :
    assemblyCombination T c 3 3 = 0 := by
  have h := border_det_third_difference (assemblyCombination T c)
  have h1 : (assemblyCombination T c + singularSliceRankThree).det = 0 := by
    simpa only [one_smul] using border_shift_singular T hT hdet c 1
  rw [border_shift_singular T hT hdet c 3, border_shift_singular T hT hdet c 2,
    h1, hdet c] at h
  linear_combination -h / 6

/-- The quadratic border pairing vanishes on the entire coefficient space. -/
theorem border_pairing_zero (T : Tensor3 ℂ 4 4 4) (hT : T 3 = singularSliceRankThree)
    (hdet : ∀ c, (assemblyCombination T c).det = 0) (c : AssemblyVector) :
    let B := assemblyCombination T c
    B 3 0 * B 0 3 + B 3 1 * B 1 3 + B 3 2 * B 2 3 = 0 := by
  have h := border_det_second_difference (assemblyCombination T c)
    (border_corner_zero T hT hdet c)
  have h1 : (assemblyCombination T c + singularSliceRankThree).det = 0 := by
    simpa only [one_smul] using border_shift_singular T hT hdet c 1
  have hn : (assemblyCombination T c - singularSliceRankThree).det = 0 := by
    simpa only [neg_one_smul, sub_eq_add_neg] using border_shift_singular T hT hdet c (-1)
  rw [h1, hn, hdet c] at h
  dsimp
  linear_combination h / 2

/-- An arbitrary zero-corner block, with its column and row borders explicit. -/
def borderRawBlock (M : Matrix (Fin 3) (Fin 3) ℂ) (u v : Fin 3 → ℂ) : AssemblyMatrix :=
  !![M 0 0, M 0 1, M 0 2, u 0;
     M 1 0, M 1 1, M 1 2, u 1;
     M 2 0, M 2 1, M 2 2, u 2;
     v 0, v 1, v 2, 0]

/-- The skew border pattern after the column map has been reduced to rank normal form. -/
def borderRawTensor (A : Tensor3 ℂ 3 3 3) (a b c d : ℂ) : Tensor3 ℂ 4 4 4 :=
  ![borderRawBlock (A 0) ![1, 0, 0] ![0, a, b],
    borderRawBlock (A 1) ![0, 1, 0] ![-a, 0, c],
    borderRawBlock (A 2) 0 ![0, 0, d], singularSliceRankThree]

/-- The zero alternating coefficient would give a rank-at-most-one row-mode slice. -/
theorem borderRawTensor_small_of_zero (A : Tensor3 ℂ 3 3 3) (b c d : ℂ) :
    AssemblySmallSlice (borderRawTensor A 0 b c d) := by
  refine ⟨1, Pi.single 3 1, by simp, ?_⟩
  rw [borderCombination_single]
  have he : assemblyCombination (assemblyView 1 (borderRawTensor A 0 b c d))
      (Pi.single 3 1) = Matrix.vecMulVec ![0, 0, 1, 0] ![b, c, d, 0] := by
    rw [borderCombination_single]
    ext i j
    fc i <;> fc j <;>
      simp [assemblyView, modeA, borderRawTensor, borderRawBlock, singularSliceRankThree]
  rw [borderCombination_single] at he
  rw [he]
  exact Matrix.rank_vecMulVec_le _ _

/-- A chosen rank-two column frame and the quadratic identity determine the entire opposite border. -/
theorem border_rawTensor_of_column_frame (T : Tensor3 ℂ 4 4 4)
    (hT : T 3 = singularSliceRankThree)
    (hdet : ∀ c, (assemblyCombination T c).det = 0)
    (hcol : ∀ k : Fin 3, ∀ i : Fin 3,
      T k.castSucc i.castSucc 3 = if i = k ∧ k ≠ 2 then 1 else 0) :
    ∃ (A : Tensor3 ℂ 3 3 3) (a b c d : ℂ), T = borderRawTensor A a b c d := by
  let A : Tensor3 ℂ 3 3 3 := fun k i j ↦ T k.castSucc i.castSucc j.castSucc
  have hu00 : T 0 0 3 = 1 := hcol 0 0
  have hu01 : T 0 1 3 = 0 := hcol 0 1
  have hu02 : T 0 2 3 = 0 := hcol 0 2
  have hu10 : T 1 0 3 = 0 := hcol 1 0
  have hu11 : T 1 1 3 = 1 := hcol 1 1
  have hu12 : T 1 2 3 = 0 := hcol 1 2
  have hu20 : T 2 0 3 = 0 := hcol 2 0
  have hu21 : T 2 1 3 = 0 := hcol 2 1
  have hu22 : T 2 2 3 = 0 := hcol 2 2
  have hc (k : Fin 4) : T k 3 3 = 0 := by
    simpa only [borderCombination_single] using
      border_corner_zero T hT hdet (Pi.single k 1)
  have h00 : T 0 3 0 = 0 := by
    simpa [assemblyCombination, Fin.sum_univ_succ, hu00, hu01, hu02] using
      border_pairing_zero T hT hdet ![1, 0, 0, 0]
  have h11 : T 1 3 1 = 0 := by
    simpa [assemblyCombination, Fin.sum_univ_succ, hu10, hu11, hu12] using
      border_pairing_zero T hT hdet ![0, 1, 0, 0]
  have h01 : T 1 3 0 = -T 0 3 1 := by
    have h := border_pairing_zero T hT hdet ![1, 1, 0, 0]
    simp [assemblyCombination, Fin.sum_univ_succ, hu00, hu01, hu02, hu10, hu11, hu12,
      h00, h11] at h
    linear_combination h
  have h20 : T 2 3 0 = 0 := by
    have h := border_pairing_zero T hT hdet ![1, 0, 1, 0]
    simpa [assemblyCombination, Fin.sum_univ_succ, hu00, hu01, hu02, hu20, hu21, hu22,
      h00] using h
  have h21 : T 2 3 1 = 0 := by
    have h := border_pairing_zero T hT hdet ![0, 1, 1, 0]
    simpa [assemblyCombination, Fin.sum_univ_succ, hu10, hu11, hu12, hu20, hu21, hu22,
      h11] using h
  refine ⟨A, T 0 3 1, T 0 3 2, T 1 3 2, T 2 3 2, ?_⟩
  funext k
  fc k
  · refine matrix4_ext (fun i j ↦ ?_) (fun i ↦ ?_) (fun j ↦ ?_) (hc 0)
    · fc i <;> fc j <;> rfl
    · fc i <;> simp [borderRawTensor, borderRawBlock, hu00, hu01, hu02]
    · fc j <;> simp [borderRawTensor, borderRawBlock, h00]
  · refine matrix4_ext (fun i j ↦ ?_) (fun i ↦ ?_) (fun j ↦ ?_) (hc 1)
    · fc i <;> fc j <;> rfl
    · fc i <;> simp [borderRawTensor, borderRawBlock, hu10, hu11, hu12]
    · fc j <;> simp [borderRawTensor, borderRawBlock, h11, h01]
  · refine matrix4_ext (fun i j ↦ ?_) (fun i ↦ ?_) (fun j ↦ ?_) (hc 2)
    · fc i <;> fc j <;> rfl
    · fc i <;> simp [borderRawTensor, borderRawBlock, hu20, hu21, hu22]
    · fc j <;> simp [borderRawTensor, borderRawBlock, h20, h21]
  · exact hT

/-- A shear within the rank-three support, together with scaling the last row. -/
def borderGaugeMatrix (s b c : ℂ) : AssemblyMatrix :=
  !![1, 0, c, 0; 0, 1, b, 0; 0, 0, 1, 0; 0, 0, 0, s]

theorem borderGaugeMatrix_mul (s b c t e f : ℂ) :
    borderGaugeMatrix s b c * borderGaugeMatrix t e f =
      borderGaugeMatrix (s * t) (b + e) (c + f) := by
  simp [borderGaugeMatrix, add_comm]

theorem borderGaugeMatrix_one : borderGaugeMatrix 1 0 0 = 1 := by
  simp [borderGaugeMatrix, ← Matrix.ext_iff, Fin.forall_fin_succ, Matrix.one_apply]

/-- The shear and last-row scaling have an explicit inverse. -/
def borderGaugeUnit (s : ℂˣ) (b c : ℂ) : AssemblyMatrixˣ where
  val := borderGaugeMatrix s.val b c
  inv := borderGaugeMatrix s.inv (-b) (-c)
  val_inv := by rw [borderGaugeMatrix_mul, s.val_inv]; simp [borderGaugeMatrix_one]
  inv_val := by rw [borderGaugeMatrix_mul, s.inv_val]; simp [borderGaugeMatrix_one]

/-- The corresponding three-dimensional shear on the top block. -/
def borderGaugeThree (b c : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, c; 0, 1, b; 0, 0, 1]

private lemma borderRawBlock_cc (M : Matrix (Fin 3) (Fin 3) ℂ) (u v : Fin 3 → ℂ) (i j : Fin 3) :
    borderRawBlock M u v i.castSucc j.castSucc = M i j := by
  fc i <;> fc j <;> rfl

private lemma borderRawBlock_c3 (M : Matrix (Fin 3) (Fin 3) ℂ) (u v : Fin 3 → ℂ) (i : Fin 3) :
    borderRawBlock M u v i.castSucc 3 = u i := by
  fc i <;> rfl

private lemma borderRawBlock_3c (M : Matrix (Fin 3) (Fin 3) ℂ) (u v : Fin 3 → ℂ) (j : Fin 3) :
    borderRawBlock M u v 3 j.castSucc = v j := by
  fc j <;> rfl

private lemma borderRawBlock_33 (M : Matrix (Fin 3) (Fin 3) ℂ) (u v : Fin 3 → ℂ) :
    borderRawBlock M u v 3 3 = 0 := rfl

private lemma borderGaugeMatrix_cc (s b c : ℂ) (i j : Fin 3) :
    borderGaugeMatrix s b c i.castSucc j.castSucc = borderGaugeThree b c i j := by
  fc i <;> fc j <;> rfl

private lemma borderGaugeMatrix_c3 (s b c : ℂ) (i : Fin 3) :
    borderGaugeMatrix s b c i.castSucc 3 = 0 := by
  fc i <;> rfl

private lemma borderGaugeMatrix_3c (s b c : ℂ) (j : Fin 3) :
    borderGaugeMatrix s b c 3 j.castSucc = 0 := by
  fc j <;> rfl

private lemma borderGaugeMatrix_33 (s b c : ℂ) :
    borderGaugeMatrix s b c 3 3 = s := rfl

private lemma borderGaugeThree_mul (b c e f : ℂ) :
    borderGaugeThree b c * borderGaugeThree e f = borderGaugeThree (b + e) (c + f) := by
  ext i j
  fc i <;> fc j <;>
    simp [borderGaugeThree, Matrix.mul_apply, Fin.sum_univ_three, add_comm]

private lemma borderGaugeThree_one : borderGaugeThree 0 0 = 1 := by
  ext i j
  fc i <;> fc j <;> simp [borderGaugeThree]

private lemma singularSliceRankThree_eq_rawBlock :
    (singularSliceRankThree : AssemblyMatrix) = borderRawBlock 1 0 0 :=
  matrix4_ext (fun i j ↦ (singularSliceRankThree_cc i j).trans (borderRawBlock_cc 1 0 0 i j).symm)
    (fun i ↦ (singularSliceRankThree_c3 i).trans (borderRawBlock_c3 1 0 0 i).symm)
    (fun j ↦ (singularSliceRankThree_3c j).trans (borderRawBlock_3c 1 0 0 j).symm)
    rfl

private lemma blockDiag4_mul_rawBlock {P Q : AssemblyMatrix}
    {L R : Matrix (Fin 3) (Fin 3) ℂ} {s t : ℂ}
    (hPcc : ∀ i j : Fin 3, P i.castSucc j.castSucc = L i j)
    (hPc3 : ∀ i : Fin 3, P i.castSucc 3 = 0)
    (hP3c : ∀ j : Fin 3, P 3 j.castSucc = 0)
    (hP33 : P 3 3 = s)
    (hQcc : ∀ i j : Fin 3, Q i.castSucc j.castSucc = R i j)
    (hQc3 : ∀ i : Fin 3, Q i.castSucc 3 = 0)
    (hQ3c : ∀ j : Fin 3, Q 3 j.castSucc = 0)
    (hQ33 : Q 3 3 = t)
    (M : Matrix (Fin 3) (Fin 3) ℂ) (u v : Fin 3 → ℂ) :
    P * borderRawBlock M u v * Q =
      borderRawBlock (L * M * R) (t • L.mulVec u) (s • Matrix.vecMul v R) := by
  have hPM_cc : ∀ i j : Fin 3, (P * borderRawBlock M u v) i.castSucc j.castSucc = (L * M) i j := by
    intro i j
    rw [Matrix.mul_apply, sum_fin4]
    simp only [Matrix.mul_apply, hPcc, hPc3, borderRawBlock_cc, zero_mul, add_zero]
  have hPM_c3 : ∀ i : Fin 3, (P * borderRawBlock M u v) i.castSucc 3 = L.mulVec u i := by
    intro i
    rw [Matrix.mul_apply, sum_fin4]
    simp only [Matrix.mulVec, dotProduct, hPcc, hPc3, borderRawBlock_c3, zero_mul, add_zero]
  have hPM_3c : ∀ j : Fin 3, (P * borderRawBlock M u v) 3 j.castSucc = s * v j := by
    intro j
    rw [Matrix.mul_apply, sum_fin4]
    simp only [hP3c, hP33, borderRawBlock_3c, zero_mul, Finset.sum_const_zero, zero_add]
  have hPM_33 : (P * borderRawBlock M u v) 3 3 = 0 := by
    rw [Matrix.mul_apply, sum_fin4]
    simp only [hP3c, hP33, borderRawBlock_33, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  refine matrix4_ext (fun i j ↦ ?_) (fun i ↦ ?_) (fun j ↦ ?_) ?_
  · rw [Matrix.mul_apply, sum_fin4]
    simp only [Matrix.mul_apply, hPM_cc, hQcc, hQ3c, borderRawBlock_cc, mul_zero, add_zero]
  · rw [Matrix.mul_apply, sum_fin4]
    simp only [hPM_c3, hQc3, hQ33, borderRawBlock_c3, Pi.smul_apply, smul_eq_mul, mul_zero,
      Finset.sum_const_zero, zero_add]
    exact mul_comm _ _
  · rw [Matrix.mul_apply, sum_fin4]
    simp only [Matrix.vecMul, dotProduct, hPM_3c, hPM_33, hQcc, hQ3c, borderRawBlock_3c,
      Pi.smul_apply, smul_eq_mul, mul_zero, add_zero, Finset.mul_sum, mul_assoc]
  · rw [Matrix.mul_apply, sum_fin4]
    simp only [hPM_33, hQc3, borderRawBlock_33, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]

/-- A symbolic block calculation records every effect of the shear on both borders. -/
theorem borderRawBlock_gauge (M : Matrix (Fin 3) (Fin 3) ℂ) (u v : Fin 3 → ℂ)
    (s b c : ℂ) :
    borderGaugeMatrix s b c * borderRawBlock M u v * borderGaugeMatrix 1 (-b) (-c) =
      borderRawBlock (borderGaugeThree b c * M * borderGaugeThree (-b) (-c))
        ((borderGaugeThree b c).mulVec u)
        (s • Matrix.vecMul v (borderGaugeThree (-b) (-c))) := by
  simpa only [one_smul] using blockDiag4_mul_rawBlock
    (borderGaugeMatrix_cc s b c) (borderGaugeMatrix_c3 s b c)
    (borderGaugeMatrix_3c s b c) (borderGaugeMatrix_33 s b c)
    (borderGaugeMatrix_cc 1 (-b) (-c)) (borderGaugeMatrix_c3 1 (-b) (-c))
    (borderGaugeMatrix_3c 1 (-b) (-c)) (borderGaugeMatrix_33 1 (-b) (-c)) M u v

/-- The same gauge preserves the distinguished rank-three slice exactly. -/
theorem borderRankThree_gauge (s b c : ℂ) :
    borderGaugeMatrix s b c * singularSliceRankThree * borderGaugeMatrix 1 (-b) (-c) =
      singularSliceRankThree := by
  rw [singularSliceRankThree_eq_rawBlock, borderRawBlock_gauge, Matrix.mul_one,
    borderGaugeThree_mul, add_neg_cancel, add_neg_cancel, borderGaugeThree_one,
    Matrix.mulVec_zero, Matrix.zero_vecMul, smul_zero]

/-- An identity change of slice coordinates acts as the identity. -/
theorem borderSliceChange_one (T : Tensor3 ℂ 4 4 4) : borderSliceChange 1 T = T := by
  funext k
  simp [borderSliceChange, assemblyCombination, Matrix.one_apply]

/-- Removing the two free border coefficients leaves only the scalar `d/a`. -/
theorem borderRawTensor_gauge (A : Tensor3 ℂ 3 3 3) (a b c d : ℂ) (ha : a ≠ 0) :
    ∃ A' : Tensor3 ℂ 3 3 3,
      borderBasisChange (borderGaugeMatrix a⁻¹ (b / a) (-c / a))
        (borderGaugeMatrix 1 (-(b / a)) (-(-c / a))) 1 (borderRawTensor A a b c d) =
          singularSliceNormalized A' (d / a) := by
  let B := b / a
  let C := -c / a
  let S := borderGaugeThree B C
  let W := borderGaugeThree (-B) (-C)
  let A' : Tensor3 ℂ 3 3 3 := fun k ↦ S * A k * W
  have hu0 : S.mulVec ![1, 0, 0] = ![1, 0, 0] := by
    ext i
    fc i <;> simp [S, borderGaugeThree, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hu1 : S.mulVec ![0, 1, 0] = ![0, 1, 0] := by
    ext i
    fc i <;> simp [S, borderGaugeThree, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hv0 : a⁻¹ • Matrix.vecMul ![0, a, b] W = ![0, 1, 0] := by
    ext i
    fc i <;>
      simp [W, B, C, borderGaugeThree, ha]
    field_simp [ha]; ring
  have hv1 : a⁻¹ • Matrix.vecMul ![-a, 0, c] W = ![-1, 0, 0] := by
    ext i
    fc i <;>
      simp [W, B, C, borderGaugeThree, ha]
    field_simp [ha]; ring
  have hv2 : a⁻¹ • Matrix.vecMul ![0, 0, d] W = ![0, 0, d / a] := by
    ext i
    fc i <;>
      simp [W, borderGaugeThree, div_eq_mul_inv, mul_comm]
  refine ⟨A', ?_⟩
  funext k
  change borderGaugeMatrix a⁻¹ B C * borderSliceChange 1 (borderRawTensor A a b c d) k *
    borderGaugeMatrix 1 (-B) (-C) = _
  rw [borderSliceChange_one]
  fc k
  · change borderGaugeMatrix a⁻¹ B C * borderRawBlock (A 0) ![1, 0, 0] ![0, a, b] *
      borderGaugeMatrix 1 (-B) (-C) = _
    rw [borderRawBlock_gauge, hu0, hv0]
    simp [singularSliceNormalized, singularSliceBorder, borderRawBlock, A', S, W]
  · change borderGaugeMatrix a⁻¹ B C * borderRawBlock (A 1) ![0, 1, 0] ![-a, 0, c] *
      borderGaugeMatrix 1 (-B) (-C) = _
    rw [borderRawBlock_gauge, hu1, hv1]
    simp [singularSliceNormalized, singularSliceBorder, borderRawBlock, A', S, W]
  · change borderGaugeMatrix a⁻¹ B C * borderRawBlock (A 2) 0 ![0, 0, d] *
      borderGaugeMatrix 1 (-B) (-C) = _
    rw [borderRawBlock_gauge, hv2, Matrix.mulVec_zero]
    simp [singularSliceNormalized, singularSliceBorder, borderRawBlock, A', S, W]
  · exact borderRankThree_gauge a⁻¹ B C

/-- Diagonal changes with individually certified nonzero entries. -/
def borderDiagonalUnit (s : Fin 4 → ℂˣ) : AssemblyMatrixˣ where
  val := Matrix.diagonal (fun i ↦ (s i).val)
  inv := Matrix.diagonal (fun i ↦ (s i).inv)
  val_inv := by simp only [Matrix.diagonal_mul_diagonal, Units.val_inv, Matrix.diagonal_one]
  inv_val := by simp only [Matrix.diagonal_mul_diagonal, Units.inv_val, Matrix.diagonal_one]

private lemma borderSliceChange_diagonal (s : Fin 4 → ℂ) (T : Tensor3 ℂ 4 4 4) (k : Fin 4) :
    borderSliceChange (Matrix.diagonal s) T k = s k • T k := by
  simp only [borderSliceChange, assemblyCombination, Matrix.diagonal_apply, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private lemma smul_singularSliceBorder (e : ℂ) (M : Matrix (Fin 3) (Fin 3) ℂ) (x y z : ℂ) :
    e • singularSliceBorder M x y z = singularSliceBorder (e • M) (e * x) (e * y) (e * z) := by
  refine matrix4_ext (fun i j ↦ ?_) (fun i ↦ ?_) (fun j ↦ ?_) ?_
  · fc i <;> fc j <;> rfl
  · fc i <;> simp [singularSliceBorder]
  · fc j <;> simp [singularSliceBorder]
  · simp [singularSliceBorder]

/-- Rescaling only the third slice changes the last border parameter by the same factor. -/
theorem borderNormalized_scale (A : Tensor3 ℂ 3 3 3) (d e : ℂ) :
    borderSliceChange (Matrix.diagonal ![1, 1, e, 1]) (singularSliceNormalized A d) =
      singularSliceNormalized ![A 0, A 1, e • A 2] (e * d) := by
  funext k
  rw [borderSliceChange_diagonal]
  fc k
  · simp [singularSliceNormalized]
  · simp [singularSliceNormalized]
  · simp [singularSliceNormalized, smul_singularSliceBorder]
  · simp [singularSliceNormalized]

/-- Every value of the last border parameter reduces to exactly zero or one. -/
theorem borderNormalized_parameter_cases (A : Tensor3 ℂ 3 3 3) (d : ℂ) :
    ∃ (A' : Tensor3 ℂ 3 3 3) (e : ℂ) (R : AssemblyMatrixˣ), (e = 0 ∨ e = 1) ∧
      borderSliceChange R.val (singularSliceNormalized A d) = singularSliceNormalized A' e := by
  classical
  by_cases hd : d = 0
  · subst d
    exact ⟨A, 0, 1, Or.inl rfl, borderSliceChange_one _⟩
  · let s : ℂˣ := Units.mk0 d hd
    let R := borderDiagonalUnit ![1, 1, s⁻¹, 1]
    have hR : R.val = Matrix.diagonal ![1, 1, d⁻¹, 1] := by
      ext i j
      fc i <;> fc j <;> simp [R, borderDiagonalUnit, s, Matrix.diagonal]
    refine ⟨![A 0, A 1, d⁻¹ • A 2], 1, R, Or.inr rfl, ?_⟩
    rw [hR, borderNormalized_scale, inv_mul_cancel₀ hd]

/-- The explicit two-border normalization, starting from the skew border pattern. -/
theorem borderRawTensor_normalize (A : Tensor3 ℂ 3 3 3) (a b c d : ℂ)
    (hsmall : ¬ AssemblySmallSlice (borderRawTensor A a b c d))
    (hdet : ∀ v, (assemblyCombination (borderRawTensor A a b c d) v).det = 0) :
    ∃ (A' : Tensor3 ℂ 3 3 3) (e : ℂ), (e = 0 ∨ e = 1) ∧
      AssemblyReducesTo (borderRawTensor A a b c d) (singularSliceNormalized A' e) ∧
      (∃ P Q R : AssemblyMatrixˣ,
        borderRawTensor A a b c d = borderBasisChange P.val Q.val R.val
          (singularSliceNormalized A' e)) ∧
      ¬ AssemblySmallSlice (singularSliceNormalized A' e) ∧
      ∀ v, (assemblyCombination (singularSliceNormalized A' e) v).det = 0 := by
  classical
  have ha : a ≠ 0 := by
    rintro rfl
    exact hsmall (borderRawTensor_small_of_zero A b c d)
  let s : ℂˣ := Units.mk0 a ha
  let P := borderGaugeUnit s⁻¹ (b / a) (-c / a)
  let Q := borderGaugeUnit 1 (-(b / a)) (-(-c / a))
  obtain ⟨B, hB⟩ := borderRawTensor_gauge A a b c d ha
  change borderBasisChange P.val Q.val 1
    (borderRawTensor A a b c d) = singularSliceNormalized B (d / a) at hB
  obtain ⟨C, e, R, he, hR⟩ := borderNormalized_parameter_cases B (d / a)
  have hg : borderBasisChange P.val Q.val R.val (borderRawTensor A a b c d) =
      singularSliceNormalized C e := by
    calc
      _ = borderSliceChange R.val
          (borderBasisChange P.val Q.val 1 (borderRawTensor A a b c d)) := by
        funext k
        change _ = assemblyCombination
          (borderBasisChange P.val Q.val 1 (borderRawTensor A a b c d)) (R.val k)
        rw [borderBasisChange_combination, Matrix.vecMul_one]
        rfl
      _ = singularSliceNormalized C e := by rw [hB, hR]
  have hred := borderBasisChange_reduces P Q R (borderRawTensor A a b c d)
  have hs := borderSmallSlice_basisChange_iff P Q R (borderRawTensor A a b c d)
  have hd := borderBasisChange_singular P.val Q.val R.val (borderRawTensor A a b c d) hdet
  have hback := borderBasisChange_inverse P Q R (borderRawTensor A a b c d)
  rw [hg] at hback
  rw [hg] at hred hs hd
  exact ⟨C, e, he, hred, ⟨P⁻¹, Q⁻¹, R⁻¹, hback.symm⟩, fun h ↦ hsmall (hs.mp h), hd⟩

/-- The coefficient matrix of the last-column border. -/
def borderColumnCoefficients (T : Tensor3 ℂ 4 4 4) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i k ↦ T k.castSucc i.castSucc 3

/-- The coefficient matrix of the last-row border. -/
def borderRowCoefficients (T : Tensor3 ℂ 4 4 4) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i k ↦ T k.castSucc 3 i.castSucc

/-- Polarization of a vanishing quadratic form gives a skew matrix. -/
theorem border_skew_of_quadratic_zero (C : Matrix (Fin 3) (Fin 3) ℂ)
    (h : ∀ x : Fin 3 → ℂ, x ⬝ᵥ C.mulVec x = 0) : C.transpose = -C := by
  have hd (i : Fin 3) : C i i = 0 := by
    simpa [Matrix.mulVec] using h (Pi.single i 1)
  ext i j
  have hij := h (Pi.single i 1 + Pi.single j 1)
  simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct,
    one_mul, Matrix.mulVec_single_one, Matrix.col_apply] at hij
  change C j i = -C i j
  linear_combination hij - hd i - hd j

/-- Orthogonality makes the product of the two border maps skew. -/
theorem border_coefficient_product_skew (T : Tensor3 ℂ 4 4 4)
    (hT : T 3 = singularSliceRankThree)
    (hdet : ∀ c, (assemblyCombination T c).det = 0) :
    ((borderRowCoefficients T).transpose * borderColumnCoefficients T).transpose =
      -((borderRowCoefficients T).transpose * borderColumnCoefficients T) := by
  apply border_skew_of_quadratic_zero
  intro x
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  convert border_pairing_zero T hT hdet ![x 0, x 1, x 2, 0] using 1
  simp [borderColumnCoefficients, borderRowCoefficients, assemblyCombination,
    Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

/-- A skew matrix of odd order has zero determinant, in characteristic zero. -/
theorem border_skew_three_det (C : Matrix (Fin 3) (Fin 3) ℂ)
    (hC : C.transpose = -C) : C.det = 0 := by
  have h := congrArg Matrix.det hC
  rw [Matrix.det_transpose, Matrix.det_neg] at h
  norm_num at h
  linear_combination h / 2

/-- At least one of the two border coefficient maps is singular. -/
theorem border_coefficient_det_cases (T : Tensor3 ℂ 4 4 4)
    (hT : T 3 = singularSliceRankThree)
    (hdet : ∀ c, (assemblyCombination T c).det = 0) :
    (borderColumnCoefficients T).det = 0 ∨ (borderRowCoefficients T).det = 0 := by
  have h := border_skew_three_det _ (border_coefficient_product_skew T hT hdet)
  rw [Matrix.det_mul, Matrix.det_transpose] at h
  exact (mul_eq_zero.mp h).symm

/-- Adding a zero row and column cannot increase the rank of the remaining corner. -/
theorem border_rank_le_corner (C : AssemblyMatrix)
    (hr : ∀ i, C i 3 = 0) (hc : ∀ j, C 3 j = 0) :
    C.rank ≤ (C.submatrix Fin.castSucc Fin.castSucc).rank := by
  let E : Matrix (Fin 4) (Fin 3) ℂ := !![1, 0, 0; 0, 1, 0; 0, 0, 1; 0, 0, 0]
  have he : C = E * C.submatrix Fin.castSucc Fin.castSucc * E.transpose := by
    ext i j
    fc i <;> fc j <;>
      simp [E, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, hr, hc]
  calc
    C.rank = (E * C.submatrix Fin.castSucc Fin.castSucc * E.transpose).rank :=
      congrArg Matrix.rank he
    _ ≤ (E * C.submatrix Fin.castSucc Fin.castSucc).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (C.submatrix Fin.castSucc Fin.castSucc).rank := Matrix.rank_mul_le_right _ _

/-- Small-slice exclusion forces both border coefficient maps to have rank at least two. -/
theorem border_coefficient_rank_lower (T : Tensor3 ℂ 4 4 4)
    (hT : T 3 = singularSliceRankThree) (hsmall : ¬ AssemblySmallSlice T)
    (hdet : ∀ c, (assemblyCombination T c).det = 0) :
    2 ≤ (borderColumnCoefficients T).rank ∧ 2 ≤ (borderRowCoefficients T).rank := by
  have hz (k : Fin 4) : T k 3 3 = 0 := by
    simpa only [borderCombination_single] using
      border_corner_zero T hT hdet (Pi.single k 1)
  have hl (m : Fin 3) : 2 ≤ (assemblyView m T 3).rank := by
    by_contra h
    exact hsmall ⟨m, Pi.single 3 1, by simp, by
      rw [borderCombination_single]
      omega⟩
  constructor
  · have h := border_rank_le_corner (modeB T 3)
      (fun i ↦ by fc i <;> simp [modeB, hT, singularSliceRankThree]) (fun j ↦ hz j)
    exact (hl 2).trans h
  · have h := border_rank_le_corner (modeA T 3)
      (fun i ↦ by fc i <;> simp [modeA, hT, singularSliceRankThree]) (fun j ↦ hz j)
    exact (hl 1).trans h

/-- The border-map rank dichotomy used before selecting a column frame. -/
theorem border_coefficient_rank_two_cases (T : Tensor3 ℂ 4 4 4)
    (hT : T 3 = singularSliceRankThree) (hsmall : ¬ AssemblySmallSlice T)
    (hdet : ∀ c, (assemblyCombination T c).det = 0) :
    (borderColumnCoefficients T).rank = 2 ∨ (borderRowCoefficients T).rank = 2 := by
  obtain ⟨hu, hv⟩ := border_coefficient_rank_lower T hT hsmall hdet
  rcases border_coefficient_det_cases T hT hdet with h | h
  · exact Or.inl (le_antisymm (matrix_rank_le_of_det_eq_zero _ h) hu)
  · exact Or.inr (le_antisymm (matrix_rank_le_of_det_eq_zero _ h) hv)

/-- Extend a change on the rank-three support by the identity on its complement. -/
def borderSupportMatrix (G : Matrix (Fin 3) (Fin 3) ℂ) : AssemblyMatrix :=
  !![G 0 0, G 0 1, G 0 2, 0; G 1 0, G 1 1, G 1 2, 0;
     G 2 0, G 2 1, G 2 2, 0; 0, 0, 0, 1]

private lemma borderSupportMatrix_cc (G : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
    borderSupportMatrix G i.castSucc j.castSucc = G i j := by
  fc i <;> fc j <;> rfl

private lemma borderSupportMatrix_c3 (G : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) :
    borderSupportMatrix G i.castSucc 3 = 0 := by
  fc i <;> rfl

private lemma borderSupportMatrix_3c (G : Matrix (Fin 3) (Fin 3) ℂ) (j : Fin 3) :
    borderSupportMatrix G 3 j.castSucc = 0 := by
  fc j <;> rfl

private lemma borderSupportMatrix_33 (G : Matrix (Fin 3) (Fin 3) ℂ) :
    borderSupportMatrix G 3 3 = 1 := rfl

theorem borderSupportMatrix_mul (G H : Matrix (Fin 3) (Fin 3) ℂ) :
    borderSupportMatrix G * borderSupportMatrix H = borderSupportMatrix (G * H) := by
  refine matrix4_ext (fun i j ↦ ?_) (fun i ↦ ?_) (fun j ↦ ?_) ?_
  · rw [Matrix.mul_apply, sum_fin4]
    simp only [Matrix.mul_apply, borderSupportMatrix_cc, borderSupportMatrix_c3, zero_mul, add_zero]
  · rw [Matrix.mul_apply, sum_fin4]
    simp only [borderSupportMatrix_c3, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  · rw [Matrix.mul_apply, sum_fin4]
    simp only [borderSupportMatrix_3c, zero_mul, mul_zero, Finset.sum_const_zero, zero_add]
  · rw [Matrix.mul_apply, sum_fin4]
    simp only [borderSupportMatrix_3c, borderSupportMatrix_33, zero_mul, Finset.sum_const_zero,
      zero_add, mul_one]

theorem borderSupportMatrix_one : borderSupportMatrix 1 = 1 := by
  refine matrix4_ext (fun i j ↦ ?_) (fun i ↦ ?_) (fun j ↦ ?_) ?_
  · simp [borderSupportMatrix_cc, Matrix.one_apply]
  · have h : i.castSucc ≠ (3 : Fin 4) := by fc i <;> decide
    simp [borderSupportMatrix_c3, h]
  · have h : (3 : Fin 4) ≠ j.castSucc := by fc j <;> decide
    simp [borderSupportMatrix_3c, h]
  · simp [borderSupportMatrix_33]

def borderSupportUnit (G : (Matrix (Fin 3) (Fin 3) ℂ)ˣ) : AssemblyMatrixˣ where
  val := borderSupportMatrix G.val
  inv := borderSupportMatrix G.inv
  val_inv := by rw [borderSupportMatrix_mul, G.val_inv, borderSupportMatrix_one]
  inv_val := by rw [borderSupportMatrix_mul, G.inv_val, borderSupportMatrix_one]

/-- Inverse changes on the support preserve the normalized rank-three slice. -/
theorem borderSupport_rankThree (G : (Matrix (Fin 3) (Fin 3) ℂ)ˣ) :
    borderSupportMatrix G.val * singularSliceRankThree * borderSupportMatrix G.inv =
      singularSliceRankThree := by
  rw [singularSliceRankThree_eq_rawBlock, blockDiag4_mul_rawBlock
    (borderSupportMatrix_cc G.val) (borderSupportMatrix_c3 G.val)
    (borderSupportMatrix_3c G.val) (borderSupportMatrix_33 G.val)
    (borderSupportMatrix_cc G.inv) (borderSupportMatrix_c3 G.inv)
    (borderSupportMatrix_3c G.inv) (borderSupportMatrix_33 G.inv),
    Matrix.mul_one, G.val_inv, Matrix.mulVec_zero, Matrix.zero_vecMul, one_smul]

/-- The border coefficient matrix transforms by ordinary left and right multiplication. -/
theorem borderSupport_columnCoefficients (P Q R : Matrix (Fin 3) (Fin 3) ℂ)
    (T : Tensor3 ℂ 4 4 4) :
    borderColumnCoefficients (borderBasisChange (borderSupportMatrix P)
      (borderSupportMatrix Q) (borderSupportMatrix R) T) =
        P * borderColumnCoefficients T * R.transpose := by
  ext i k
  have h1 : (borderBasisChange (borderSupportMatrix P) (borderSupportMatrix Q)
      (borderSupportMatrix R) T) k.castSucc i.castSucc 3 =
      ∑ a : Fin 3, P i a * (borderSliceChange (borderSupportMatrix R) T k.castSucc) a.castSucc 3 := by
    change ((borderSupportMatrix P * borderSliceChange (borderSupportMatrix R) T k.castSucc) *
      borderSupportMatrix Q) i.castSucc 3 = _
    rw [Matrix.mul_apply, sum_fin4]
    simp only [borderSupportMatrix_c3, borderSupportMatrix_33, mul_zero, Finset.sum_const_zero,
      zero_add, mul_one]
    rw [Matrix.mul_apply, sum_fin4]
    simp only [borderSupportMatrix_cc, borderSupportMatrix_c3, zero_mul, add_zero]
  have h2 : ∀ a : Fin 3, (borderSliceChange (borderSupportMatrix R) T k.castSucc) a.castSucc 3 =
      ∑ b : Fin 3, R k b * T b.castSucc a.castSucc 3 := by
    intro a
    simp only [borderSliceChange, assemblyCombination, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [sum_fin4]
    simp only [borderSupportMatrix_cc, borderSupportMatrix_c3, zero_mul, add_zero]
  simp only [borderColumnCoefficients, Matrix.of_apply, h1, h2, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro a _
  ring

/-- The finite rank normal form, with its two nonzero entries in prescribed coordinates.
This is the same reindexing argument as `exists_rankThree_normal_form443`. -/
theorem border_rankTwo_normal_form (M : Matrix (Fin 3) (Fin 3) ℂ) (hM : M.rank = 2) :
    ∃ L W : Matrix (Fin 3) (Fin 3) ℂ, IsUnit L ∧ IsUnit W ∧
      L * M * W = !![1, 0, 0; 0, 1, 0; 0, 0, 0] := by
  classical
  have hn : ∃ (L W : Matrix (Fin 3) (Fin 3) ℂ) (e : Fin 3 ≃ Fin 2 ⊕ Fin 1),
      IsUnit L ∧ IsUnit W ∧
      L * M * W = (Matrix.fromBlocks 1 0 0 0).submatrix e e := by
    have hn := Matrix.exists_rank_normal_form M
    rw [hM] at hn
    obtain ⟨L, W, e, hL, hW, hn⟩ := hn
    exact ⟨L, W, e, hL, hW, hn⟩
  obtain ⟨L, W, e, hL, hW, hn⟩ := hn
  let f : Fin 2 ⊕ Fin 1 ≃ Fin 3 := finSumFinEquiv
  let s := e.trans f
  let E : Matrix (Fin 3) (Fin 3) ℂ := (1 : Matrix (Fin 3) (Fin 3) ℂ).submatrix s.symm id
  let F : Matrix (Fin 3) (Fin 3) ℂ := (1 : Matrix (Fin 3) (Fin 3) ℂ).submatrix id s.symm
  have hE : IsUnit E := (Matrix.isUnit_submatrix_equiv s.symm (Equiv.refl _)).mpr isUnit_one
  have hF : IsUnit F := (Matrix.isUnit_submatrix_equiv (Equiv.refl _) s.symm).mpr isUnit_one
  refine ⟨E * L, W * F, hE.mul hL, hW.mul hF, ?_⟩
  have he : e ∘ s.symm = f.symm := by funext i; simp [s]
  calc
    (E * L) * M * (W * F) = E * (L * M * W) * F := by simp only [Matrix.mul_assoc]
    _ = ((Matrix.fromBlocks 1 0 0 0).submatrix e e).submatrix s.symm s.symm := by
      rw [hn]
      change (1 : Matrix (Fin 3) (Fin 3) ℂ).submatrix s.symm (Equiv.refl _) *
        (Matrix.fromBlocks 1 0 0 0).submatrix e e *
        (1 : Matrix (Fin 3) (Fin 3) ℂ).submatrix (Equiv.refl _) s.symm = _
      rw [Matrix.one_submatrix_mul s.symm (Equiv.refl _),
        Matrix.mul_submatrix_one (Equiv.refl _) s.symm]
      rfl
    _ = (Matrix.fromBlocks 1 0 0 0).submatrix f.symm f.symm := by
      rw [Matrix.submatrix_submatrix, he]
    _ = _ := by ext i j; fc i <;> fc j <;> rfl

/-- A rank-two column border has an explicit frame preserving the distinguished slice. -/
theorem border_rankTwo_column_frame (T : Tensor3 ℂ 4 4 4)
    (hT : T 3 = singularSliceRankThree) (hr : (borderColumnCoefficients T).rank = 2) :
    ∃ P Q R : AssemblyMatrixˣ,
      borderBasisChange P.val Q.val R.val T 3 = singularSliceRankThree ∧
      ∀ k i : Fin 3, borderBasisChange P.val Q.val R.val T k.castSucc i.castSucc 3 =
        if i = k ∧ k ≠ 2 then 1 else 0 := by
  obtain ⟨L, W, hL, hW, hn⟩ := border_rankTwo_normal_form (borderColumnCoefficients T) hr
  obtain ⟨G, rfl⟩ := hL
  obtain ⟨H, rfl⟩ := hW
  let P := borderSupportUnit G
  let Q := borderSupportUnit G⁻¹
  let R := borderSupportUnit (borderTransposeUnit H)
  refine ⟨P, Q, R, ?_, ?_⟩
  · have hs : borderSliceChange R.val T 3 = T 3 := by
      simp [R, borderSupportUnit, borderSliceChange, assemblyCombination,
        borderSupportMatrix, Fin.sum_univ_succ]
    change P.val * borderSliceChange R.val T 3 * Q.val = _
    rw [hs, hT]
    exact borderSupport_rankThree G
  · have hm := borderSupport_columnCoefficients G.val G.inv H.val.transpose T
    rw [Matrix.transpose_transpose, hn] at hm
    intro k i
    have he := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M i k) hm
    fc k <;> fc i <;>
      simpa [P, Q, R, borderSupportUnit, borderTransposeUnit, borderColumnCoefficients] using he

/-- Transposition composes with the six factor permutations by this fixed table. -/
theorem borderPermute_transpose (m : Fin 6) (X : Tensor3 ℂ 4 4 4) :
    assemblyPermute m (fun k ↦ (X k).transpose) =
      assemblyPermute (![5, 3, 4, 1, 2, 0] m) X := by
  fc m <;> rfl

/-- Transposing the canonical tensor in a reduction swaps the row and column changes.
The six-entry table records the resulting factor permutation. -/
theorem borderReduces_transpose {T U : Tensor3 ℂ 4 4 4} (h : AssemblyReducesTo T U) :
    AssemblyReducesTo T (fun k ↦ (U k).transpose) := by
  obtain ⟨P, Q, R, m, hT⟩ := h
  let V : Tensor3 ℂ 4 4 4 := fun k ↦ (U k).transpose
  let X := borderBasisChange (borderTransposeUnit Q).val (borderTransposeUnit P).val R.val V
  have he : borderBasisChange P.val Q.val R.val U = fun k ↦ (X k).transpose := by
    funext k
    have hc : assemblyCombination V (R.val k) = (assemblyCombination U (R.val k)).transpose := by
      ext i j
      simp [V, assemblyCombination]
    change P.val * assemblyCombination U (R.val k) * Q.val =
      (Q.val.transpose * assemblyCombination V (R.val k) * P.val.transpose).transpose
    rw [hc, Matrix.transpose_mul, Matrix.transpose_mul]
    simp only [Matrix.transpose_transpose, Matrix.mul_assoc]
  refine ⟨borderTransposeUnit Q, borderTransposeUnit P, R, ![5, 3, 4, 1, 2, 0] m, hT.trans ?_⟩
  change assemblyPermute m (borderBasisChange P.val Q.val R.val U) =
    assemblyPermute (![5, 3, 4, 1, 2, 0] m) X
  rw [he]
  exact borderPermute_transpose m X

/-- Choose the orientation in which the last-column border has rank two. -/
theorem border_exists_oriented_frame (T : Tensor3 ℂ 4 4 4)
    (hsmall : ¬ AssemblySmallSlice T)
    (hdet : ∀ c, (assemblyCombination T c).det = 0) (hr : ∃ k, (T k).rank = 3) :
    ∃ U : Tensor3 ℂ 4 4 4, U 3 = singularSliceRankThree ∧ AssemblyReducesTo T U ∧
      ¬ AssemblySmallSlice U ∧ (∀ c, (assemblyCombination U c).det = 0) ∧
      (borderColumnCoefficients U).rank = 2 := by
  obtain ⟨U, hU, hTU, hs, hd⟩ := border_exists_rankThree_frame T hsmall hdet hr
  rcases border_coefficient_rank_two_cases U hU hs hd with hc | hc
  · exact ⟨U, hU, hTU, hs, hd, hc⟩
  · let V : Tensor3 ℂ 4 4 4 := fun k ↦ (U k).transpose
    have hV : V 3 = singularSliceRankThree := by
      change (U 3).transpose = _
      rw [hU]
      ext i j
      fc i <;> fc j <;> rfl
    exact ⟨V, hV, borderReduces_transpose hTU,
      fun h ↦ hs ((borderSmallSlice_transpose_iff U).mp h), borderTranspose_singular U hd, hc⟩

/-- Unconditional rank-three and two-border normalization, including every transport obligation. -/
theorem gap_singularSliceBorderNormalization : Gap_SingularSliceBorderNormalization := by
  intro T hsmall hdet hr
  obtain ⟨U, hU, hTU, hsU, hdU, hrU⟩ := border_exists_oriented_frame T hsmall hdet hr
  obtain ⟨P, Q, R, hV, hcol⟩ := border_rankTwo_column_frame U hU hrU
  let V := borderBasisChange P.val Q.val R.val U
  have hUV : U = borderBasisChange (P⁻¹).val (Q⁻¹).val (R⁻¹).val V :=
    (borderBasisChange_inverse P Q R U).symm
  have hTV := borderReduces_comp_basisChange hTU P⁻¹ Q⁻¹ R⁻¹ hUV
  have hsV : ¬ AssemblySmallSlice V :=
    fun h ↦ hsU ((borderSmallSlice_basisChange_iff P Q R U).mp h)
  have hdV : ∀ c, (assemblyCombination V c).det = 0 :=
    borderBasisChange_singular P.val Q.val R.val U hdU
  obtain ⟨A, a, b, c, d, hraw⟩ := border_rawTensor_of_column_frame V hV hdV hcol
  rw [hraw] at hTV hsV hdV
  obtain ⟨B, e, he, _, ⟨S, W, Z, hback⟩, hsB, hdB⟩ :=
    borderRawTensor_normalize A a b c d hsV hdV
  exact ⟨B, e, he, borderReduces_comp_basisChange hTV S W Z hback, hsB, hdB⟩

/-- Both normalized border cases now apply to arbitrary singular input. -/
theorem gap_singularSliceReduction : Gap_SingularSliceReduction :=
  gap_singularSliceReduction_of_borderNormalization gap_singularSliceBorderNormalization

end Maxrank444
