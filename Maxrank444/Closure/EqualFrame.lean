module

public import Maxrank444.Closure.EqualTransport

/-!
# Common parameter frames for equal characteristic-polynomial blocks

Frame extraction for Lemma `lem:block` of `docs/paper/maxrank444.tex`,
Step 1 §1.2 and the independent Part A audit. All changes of parameters
are common to the two diagonal blocks; their vector space bases may differ.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step1Closure.EqualFrame

open scoped BigOperators Matrix

@[elab_as_elim]
private lemma fin2_rec {motive : Fin 2 → Prop} (h0 : motive 0) (h1 : motive 1) :
    ∀ i, motive i := by
  rintro ⟨_ | _ | n, hn⟩; exacts [h0, h1, by omega]

@[elab_as_elim]
private lemma fin4_rec {motive : Fin 4 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2)
    (h3 : motive 3) : ∀ i, motive i := by
  rintro ⟨_ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, by omega]

private lemma vec4_0 {α} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
private lemma vec4_1 {α} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
private lemma vec4_2 {α} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
private lemma vec4_3 {α} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

private lemma mul_apply_fin2 (A B : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private lemma mul_apply_fin4 (A B : AssemblyMatrix) (i j : Fin 4) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

/-- The discriminant, written in entries to keep the certificates elementary. -/
def disc (A : Mat) : ℂ := (A 0 0 - A 1 1) ^ 2 + 4 * A 0 1 * A 1 0

private lemma disc_eigenvector_aux {a b c d a' b' c' d' : ℂ} (hb : b ≠ 0)
    (hx : (a - d) ^ 2 + 4 * b * c = 0)
    (hxy : (a + a' - (d + d')) ^ 2 + 4 * (b + b') * (c + c') = 0)
    (hy : (a' - d') ^ 2 + 4 * b' * c' = 0) :
    (c' * (2 * b) + d' * (d - a)) * (2 * b) =
      (a' + b' * (d - a) / (2 * b)) * (d - a) * (2 * b) := by
  have h2b : (2 : ℂ) * b ≠ 0 := mul_ne_zero two_ne_zero hb
  rw [add_mul, add_mul, add_mul, mul_right_comm (_ / _), div_mul_cancel₀ _ h2b]
  linear_combination b * (hxy - hx - hy) - b' * hx

/-- A linear family consisting of repeated-root matrices has a common eigenline.
The vector is constructed from any nonzero upper-right entry. -/
theorem commonEigenline_of_disc_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F : V →ₗ[ℂ] Mat) (h : ∀ x, disc (F x) = 0) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ x, ∃ a : ℂ, (F x).mulVec v = a • v := by
  classical
  by_cases hu : ∀ x, F x 0 1 = 0
  · refine ⟨![0, 1], by simp, fun x ↦ ⟨F x 1 1, ?_⟩⟩
    ext i
    cases i using fin2_rec <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hu]
  · push Not at hu
    obtain ⟨x, hx⟩ := hu
    let v : Fin 2 → ℂ := ![2 * F x 0 1, F x 1 1 - F x 0 0]
    have hv : v ≠ 0 := by
      intro hz
      have hz₀ := congrFun hz 0
      simp only [v, Matrix.cons_val_zero, Pi.zero_apply, mul_eq_zero,
        OfNat.ofNat_ne_zero, false_or] at hz₀
      exact hx hz₀
    refine ⟨v, hv, fun y ↦ ⟨F y 0 0 +
      F y 0 1 * (F x 1 1 - F x 0 0) / (2 * F x 0 1), ?_⟩⟩
    have hxy := h (x + y)
    simp only [map_add, disc, Matrix.add_apply] at hxy
    have h2x : (2 : ℂ) * F x 0 1 ≠ 0 := mul_ne_zero two_ne_zero hx
    ext i
    cases i using fin2_rec
    · dsimp [Matrix.mulVec, dotProduct, v]
      rw [Fin.sum_univ_two, add_mul, div_mul_cancel₀ _ h2x]; rfl
    · dsimp [Matrix.mulVec, dotProduct, v]
      rw [Fin.sum_univ_two]
      dsimp
      exact mul_right_cancel₀ h2x (disc_eigenvector_aux hx (h x) hxy (h y))

/-- Excluding common eigenlines forces a split direction with distinct roots. -/
theorem exists_disc_ne_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F : V →ₗ[ℂ] Mat)
    (h : ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ x, ∃ a : ℂ,
      (F x).mulVec v = a • v) : ∃ x, disc (F x) ≠ 0 := by
  by_contra! hz
  exact h (commonEigenline_of_disc_zero F hz)

/-- The diagonal block map on the common four-dimensional parameter space. -/
def combination (X : Tensor3 ℂ 2 2 4) : AssemblyVector →ₗ[ℂ] Mat where
  toFun a := ∑ k, a k • X k
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum, smul_smul]

@[simp] theorem combination_single (X : Tensor3 ℂ 2 2 4) (k : Fin 4) :
    combination X (Pi.single k 1) = X k := by
  classical
  simp [combination, Pi.single_apply, ite_smul]

/-- The standing small-slice exclusion rules out a common right eigenline. -/
theorem no_common_right (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (P : AssemblyMatrixˣ) (X Y Z : Tensor3 ℂ 2 2 4)
    (hblocks : ∀ k, T k = P.val * blockUpper (X k) (Y k) (Z k) * P.inv) :
    ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ a, ∃ c : ℂ,
      (combination X a).mulVec v = c • v := by
  rintro ⟨v, hv, he⟩
  have hs (k : Fin 4) : ∃ c : ℂ, (X k).mulVec v = c • v := by
    simpa using he (Pi.single k 1)
  choose c hc using hs
  exact hT.2.1 (EqualBlock.smallSlice_of_block_right_eigenvector T P X Y Z
    hblocks v hv c hc)

/-- In particular the first diagonal image contains a distinct-root direction. -/
theorem split_direction (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (P : AssemblyMatrixˣ) (X Y Z : Tensor3 ℂ 2 2 4)
    (hblocks : ∀ k, T k = P.val * blockUpper (X k) (Y k) (Z k) * P.inv) :
    ∃ a, disc (combination X a) ≠ 0 :=
  exists_disc_ne_zero (combination X) (no_common_right T hT P X Y Z hblocks)

private lemma quad_root_aux {a b c d s : ℂ} (hs : s ^ 2 = (a - d) ^ 2 + 4 * b * c) :
    ((a + d + s) / 2) ^ 2 - (a + d) * ((a + d + s) / 2) + (a * d - b * c) = 0 := by
  apply mul_right_cancel₀ (by norm_num : (4 : ℂ) ≠ 0)
  have h4 : (2 : ℂ) ^ 2 = 4 := by norm_num
  have h24 : (4 : ℂ) = 2 * 2 := by norm_num
  rw [add_mul, sub_mul, div_pow, h4, div_mul_cancel₀ _ (by norm_num : (4 : ℂ) ≠ 0),
    mul_assoc (a + d), h24, ← mul_assoc _ 2 2, div_mul_cancel₀ _ two_ne_zero, zero_mul]
  linear_combination hs

private lemma isRoot_charpoly_fin2 (A : Mat) (s : ℂ) (hs : s ^ 2 = disc A) :
    A.charpoly.IsRoot ((A 0 0 + A 1 1 + s) / 2) := by
  rw [Polynomial.IsRoot, Matrix.charpoly_fin_two]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Matrix.trace_fin_two, Matrix.det_fin_two]
  exact quad_root_aux hs

/-- Nonzero discriminant supplies two explicitly distinct characteristic roots. -/
theorem distinct_roots (A : Mat) (hA : disc A ≠ 0) :
    ∃ r t : ℂ, r ≠ t ∧ A.charpoly.IsRoot r ∧ A.charpoly.IsRoot t := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (disc A) zero_lt_two
  have hs0 : s ≠ 0 := by
    intro hz
    exact hA (by simpa [hz] using hs.symm)
  refine ⟨(A 0 0 + A 1 1 + s) / 2, (A 0 0 + A 1 1 - s) / 2, ?_,
    isRoot_charpoly_fin2 A s hs, ?_⟩
  · intro he
    apply hs0
    linear_combination he
  · simpa only [sub_eq_add_neg] using isRoot_charpoly_fin2 A (-s) (by rw [neg_sq]; exact hs)

/-- Independently choose an eigenbasis with a prescribed ordering of distinct roots. -/
theorem diagonalize_roots (A : Mat) (r t : ℂ) (hrt : r ≠ t)
    (hr : A.charpoly.IsRoot r) (ht : A.charpoly.IsRoot t) :
    ∃ S : Matˣ, A * S.val = S.val * Matrix.diagonal ![r, t] := by
  classical
  let d : Fin 2 → ℂ := ![r, t]
  have hd : Function.Injective d := by
    intro i j hij
    cases i using fin2_rec <;> cases j using fin2_rec <;> simp_all [d]
  have he (i : Fin 2) : Module.End.HasEigenvalue A.toLin' (d i) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    cases i using fin2_rec
    · exact hr
    · exact ht
  choose v hv using fun i ↦ (he i).exists_hasEigenvector
  let b := basisOfPiSpaceOfLinearIndependent
    (Module.End.eigenvectors_linearIndependent' A.toLin' d hd v hv)
  let b₀ := Pi.basisFun ℂ (Fin 2)
  let S := b₀.toMatrix b
  let V := b.toMatrix b₀
  have hSV : S * V = 1 := b₀.toMatrix_mul_toMatrix_flip b
  have hVS : V * S = 1 := b.toMatrix_mul_toMatrix_flip b₀
  refine ⟨⟨S, V, hSV, hVS⟩, ?_⟩
  ext i j
  rw [Matrix.mul_diagonal]
  have hij := congrFun (hv j).apply_eq_smul i
  simpa [S, b₀, b, d, Module.Basis.toMatrix_apply, Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm] using hij

/-- Equal characteristic polynomials align the ordered eigenvalues, with separate
eigenbases in the two blocks. -/
theorem diagonalize_pair (A B : Mat) (heq : A.charpoly = B.charpoly)
    (hA : disc A ≠ 0) :
    ∃ (r t : ℂ) (S U : Matˣ), r ≠ t ∧
      A * S.val = S.val * Matrix.diagonal ![r, t] ∧
      B * U.val = U.val * Matrix.diagonal ![r, t] := by
  obtain ⟨r, t, hrt, hr, ht⟩ := distinct_roots A hA
  obtain ⟨S, hS⟩ := diagonalize_roots A r t hrt hr ht
  obtain ⟨U, hU⟩ := diagonalize_roots B r t hrt (heq ▸ hr) (heq ▸ ht)
  exact ⟨r, t, S, U, hrt, hS, hU⟩

/-- The block frame change as a linear map on the unchanged parameters. -/
def conjugate {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F : V →ₗ[ℂ] Mat) (S : Matˣ) : V →ₗ[ℂ] Mat where
  toFun x := S.inv * F x * S.val
  map_add' x y := by simp [mul_add, add_mul]
  map_smul' c x := by simp

/-- Changing the vector space basis preserves the absence of common eigenlines. -/
theorem no_common_conjugate {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F : V →ₗ[ℂ] Mat) (S : Matˣ)
    (h : ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ x, ∃ a : ℂ,
      (F x).mulVec v = a • v) :
    ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ x, ∃ a : ℂ,
      (conjugate F S x).mulVec v = a • v := by
  rintro ⟨v, hv, he⟩
  apply h
  have hSv : S.val.mulVec v ≠ 0 := by
    intro hz
    apply hv
    have hh := congrArg (fun w ↦ S.inv.mulVec w) hz
    simpa only [Matrix.mulVec_mulVec, S.inv_val, Matrix.one_mulVec,
      Matrix.mulVec_zero] using hh
  refine ⟨S.val.mulVec v, hSv, fun x ↦ ?_⟩
  obtain ⟨a, ha⟩ := he x
  refine ⟨a, ?_⟩
  have hh := congrArg (fun w ↦ S.val.mulVec w) ha
  simpa only [conjugate, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec_mulVec,
    ← Matrix.mul_assoc, S.val_inv, Matrix.one_mul, Matrix.mulVec_smul] using hh

/-- Avoid the two coordinate eigenlines at once. The sum of witnesses suffices. -/
theorem exists_offdiagonal_ne_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F : V →ₗ[ℂ] Mat)
    (h : ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ x, ∃ a : ℂ,
      (F x).mulVec v = a • v) :
    ∃ x, F x 0 1 ≠ 0 ∧ F x 1 0 ≠ 0 := by
  classical
  have hu : ∃ x, F x 0 1 ≠ 0 := by
    by_contra! hz
    apply h
    refine ⟨![0, 1], by simp, fun x ↦ ⟨F x 1 1, ?_⟩⟩
    ext i
    cases i using fin2_rec <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hz]
  have hl : ∃ x, F x 1 0 ≠ 0 := by
    by_contra! hz
    apply h
    refine ⟨![1, 0], by simp, fun x ↦ ⟨F x 0 0, ?_⟩⟩
    ext i
    cases i using fin2_rec <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hz]
  obtain ⟨x, hx⟩ := hu
  obtain ⟨y, hy⟩ := hl
  by_cases hxl : F x 1 0 = 0
  · by_cases hyu : F y 0 1 = 0
    · exact ⟨x + y, by simpa [hxl, hyu] using hx, by simpa [hxl, hyu] using hy⟩
    · exact ⟨y, hyu, hy⟩
  · exact ⟨x, hx, hxl⟩

/-- Two distinct ordered eigenvalues yield the same normalized split direction. -/
theorem conjugate_normalized {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F : V →ₗ[ℂ] Mat) (e c : V) (he : F e = 1) (r t : ℂ) (hrt : r ≠ t)
    (S : Matˣ) (hS : F c * S.val = S.val * Matrix.diagonal ![r, t]) :
    conjugate F S ((2 / (r - t)) • c - ((r + t) / (r - t)) • e) =
      EqualBlock.splitDiagonal := by
  have hc : S.inv * F c * S.val = Matrix.diagonal ![r, t] := by
    rw [Matrix.mul_assoc, hS, ← Matrix.mul_assoc, S.inv_val, Matrix.one_mul]
  have hi : S.inv * (1 : Mat) * S.val = 1 := by simp
  change S.inv * F _ * S.val = _
  rw [map_sub, map_smul, map_smul, he, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, hc, hi]
  have hne : r - t ≠ 0 := sub_ne_zero.mpr hrt
  ext i j
  cases i using fin2_rec <;> cases j using fin2_rec <;>
    simp [EqualBlock.splitDiagonal]
  · apply mul_right_cancel₀ hne
    rw [sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hne, div_mul_cancel₀ _ hne]; ring
  · apply mul_right_cancel₀ hne
    rw [sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hne, div_mul_cancel₀ _ hne]; ring

/-- Similarity leaves the characteristic polynomial unchanged. -/
theorem conjugate_charpoly {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F : V →ₗ[ℂ] Mat) (S : Matˣ) (x : V) :
    (conjugate F S x).charpoly = (F x).charpoly := by
  change (S.inv * F x * S.val).charpoly = _
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, S.val_inv, Matrix.one_mul]

/-- The radical and three independent diagonal directions form a parameter basis. -/
theorem independent_frame (F : AssemblyVector →ₗ[ℂ] Mat)
    (e c a b : AssemblyVector) (hb : b ≠ 0)
    (he : F e = 1) (hc : F c = EqualBlock.splitDiagonal)
    (ha : F a 0 1 ≠ 0) (hzero : F b = 0) :
    LinearIndependent ℂ ![e, c, a, b] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hm := congrArg F hg
  simp only [map_sum, map_smul, map_zero] at hm
  simp only [Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Matrix.cons_val_fin_one, he, hc, hzero, smul_zero] at hm
  have h01 := congrFun (congrFun hm 0) 1
  have h00 := congrFun (congrFun hm 0) 0
  have h11 := congrFun (congrFun hm 1) 1
  simp [EqualBlock.splitDiagonal] at h01 h00 h11
  have hg2 : g 2 = 0 := h01.resolve_right ha
  rw [hg2, zero_mul, add_zero] at h00 h11
  have hg0 : g 0 = 0 := by
    have h2 : (2 : ℂ) * g 0 = 0 := by
      rw [two_mul]
      calc g 0 + g 0 = (g 0 + g 1) + (g 0 + -g 1) := by abel
        _ = 0 := by rw [h00, h11, add_zero]
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hg1 : g 1 = 0 := by rwa [hg0, zero_add] at h00
  have hg3 : g 3 = 0 := by
    rw [Fin.sum_univ_four] at hg
    simp only [vec4_0, vec4_1, vec4_2, vec4_3, hg0, hg1, hg2, zero_smul, zero_add] at hg
    exact (smul_eq_zero.mp hg).resolve_right hb
  cases i using fin4_rec <;> assumption

/-- Algebraic frame extraction: the fourth row is the specified radical,
and independent block similarities align the first three parameter directions. -/
theorem aligned_frame (F G : AssemblyVector →ₗ[ℂ] Mat) (e b : AssemblyVector)
    (hb : b ≠ 0) (hFe : F e = 1) (hGe : G e = 1)
    (hFb : F b = 0) (hGb : G b = 0)
    (heq : ∀ x, (F x).charpoly = (G x).charpoly)
    (hirr : ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ x, ∃ a : ℂ,
      (F x).mulVec v = a • v) :
    ∃ (R : AssemblyMatrixˣ) (S U : Matˣ) (A B : Mat),
      R.val 0 = e ∧ R.val 3 = b ∧
      (∀ k, conjugate F S (R.val k) = ![1, EqualBlock.splitDiagonal, A, 0] k) ∧
      (∀ k, conjugate G U (R.val k) = ![1, EqualBlock.splitDiagonal, B, 0] k) ∧
      A 0 1 ≠ 0 ∧ A 1 0 ≠ 0 ∧ B 0 1 ≠ 0 ∧ B 1 0 ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_disc_ne_zero F hirr
  obtain ⟨r, t, S, U, hrt, hS, hU⟩ := diagonalize_pair (F c) (G c) (heq c) hc
  let d := (2 / (r - t)) • c - ((r + t) / (r - t)) • e
  have hFd : conjugate F S d = EqualBlock.splitDiagonal :=
    conjugate_normalized F e c hFe r t hrt S hS
  have hGd : conjugate G U d = EqualBlock.splitDiagonal :=
    conjugate_normalized G e c hGe r t hrt U hU
  have hFe' : conjugate F S e = 1 := by simp [conjugate, hFe]
  have hGe' : conjugate G U e = 1 := by simp [conjugate, hGe]
  have hFb' : conjugate F S b = 0 := by simp [conjugate, hFb]
  have hGb' : conjugate G U b = 0 := by simp [conjugate, hGb]
  obtain ⟨a, hau, hal⟩ := exists_offdiagonal_ne_zero (conjugate F S)
    (no_common_conjugate F S hirr)
  have heq' (x) : (conjugate F S x).charpoly = (conjugate G U x).charpoly := by
    rw [conjugate_charpoly, conjugate_charpoly, heq]
  have hp := (EqualBlock.entries_of_charpoly_eq_splitShift _ _ (heq' a)
    (by simpa only [map_add, hFd, hGd] using heq' (d + a))).2.2
  have hBu : conjugate G U a 0 1 ≠ 0 := by
    intro hz
    exact mul_ne_zero hau hal (by simpa [hz] using hp)
  have hBl : conjugate G U a 1 0 ≠ 0 := by
    intro hz
    exact mul_ne_zero hau hal (by simpa [hz] using hp)
  have hli := independent_frame (conjugate F S) e d a b hb hFe' hFd hau hFb'
  change LinearIndependent ℂ (Matrix.row ![e, d, a, b]) at hli
  obtain ⟨R, hR⟩ := Matrix.linearIndependent_row_iff_isUnit.mp hli
  refine ⟨R, S, U, conjugate F S a, conjugate G U a, ?_, ?_, ?_, ?_,
    hau, hal, hBu, hBl⟩
  · rw [hR]; rfl
  · rw [hR]; rfl
  · intro k
    rw [hR]
    cases k using fin4_rec
    · exact hFe'
    · exact hFd
    · rfl
    · exact hFb'
  · intro k
    rw [hR]
    cases k using fin4_rec
    · exact hGe'
    · exact hGd
    · rfl
    · exact hGb'

private lemma blockUpper_one : blockUpper (1 : Mat) 0 1 = 1 := by
  ext i j
  cases i using fin4_rec <;> cases j using fin4_rec <;> rfl

/-- Multiplication in block coordinates, used only for the frame change. -/
theorem blockUpper_mul (X Y Z U V W : Mat) :
    blockUpper X Y Z * blockUpper U V W =
      blockUpper (X * U) (X * V + Y * W) (Z * W) := by
  ext i j
  rw [mul_apply_fin4]
  cases i using fin4_rec <;> cases j using fin4_rec <;>
    (dsimp [blockUpper, vec4_0, vec4_1, vec4_2, vec4_3];
     simp only [mul_apply_fin2, zero_mul, mul_zero, add_zero, zero_add, add_assoc])

/-- The three blocks can be recovered from their ambient matrix. -/
theorem blockUpper_injective (X Y Z U V W : Mat)
    (h : blockUpper X Y Z = blockUpper U V W) : X = U ∧ Y = V ∧ Z = W := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    cases i using fin2_rec <;> cases j using fin2_rec
    · exact congrFun (congrFun h 0) 0
    · exact congrFun (congrFun h 0) 1
    · exact congrFun (congrFun h 1) 0
    · exact congrFun (congrFun h 1) 1
  · ext i j
    cases i using fin2_rec <;> cases j using fin2_rec
    · exact congrFun (congrFun h 0) 2
    · exact congrFun (congrFun h 0) 3
    · exact congrFun (congrFun h 1) 2
    · exact congrFun (congrFun h 1) 3
  · ext i j
    cases i using fin2_rec <;> cases j using fin2_rec
    · exact congrFun (congrFun h 2) 2
    · exact congrFun (congrFun h 2) 3
    · exact congrFun (congrFun h 3) 2
    · exact congrFun (congrFun h 3) 3

/-- Slice combinations commute with the fixed block embedding. -/
theorem blockUpper_combination (X Y Z : Tensor3 ℂ 2 2 4) (a : AssemblyVector) :
    (∑ k, a k • blockUpper (X k) (Y k) (Z k)) =
      blockUpper (combination X a) (combination Y a) (combination Z a) := by
  ext i j
  rw [Matrix.sum_apply]
  cases i using fin4_rec <;> cases j using fin4_rec <;>
    (dsimp [blockUpper, combination, vec4_0, vec4_1, vec4_2, vec4_3];
     simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_zero,
       Finset.sum_const_zero])

/-- Undo the ambient similarity without changing slice parameters. -/
theorem undo_similarity (P : AssemblyMatrixˣ) (M : AssemblyMatrix) :
    P.inv * (P.val * M * P.inv) * P.val = M := by
  calc
    _ = (P.inv * P.val) * M * (P.inv * P.val) := by noncomm_ring
    _ = M := by rw [P.inv_val, Matrix.one_mul, Matrix.mul_one]

/-- Every slice combination has exactly the corresponding three blocks. -/
theorem combination_blocks (T : Tensor3 ℂ 4 4 4) (P : AssemblyMatrixˣ)
    (X Y Z : Tensor3 ℂ 2 2 4)
    (hblocks : ∀ k, T k = P.val * blockUpper (X k) (Y k) (Z k) * P.inv)
    (a : AssemblyVector) :
    P.inv * assemblyCombination T a * P.val =
      blockUpper (combination X a) (combination Y a) (combination Z a) := by
  have hh : assemblyCombination T a =
      P.val * (∑ k, a k • blockUpper (X k) (Y k) (Z k)) * P.inv := by
    simp only [assemblyCombination, hblocks, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  rw [hh, undo_similarity, blockUpper_combination]

/-- Extract a common parameter basis from a specified equal-block witness.
The first row is the identity parameter; the last is exactly the given radical.
The two ordered eigenbases are independent. -/
theorem frame_of_witness (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (P : AssemblyMatrixˣ) (X Y Z : Tensor3 ℂ 2 2 4)
    (b : AssemblyVector) (H : Mat) (hH : IsUnit H.det)
    (hblocks : ∀ k, T k = P.val * blockUpper (X k) (Y k) (Z k) * P.inv)
    (hrad : assemblyCombination T b = P.val * blockUpper 0 H 0 * P.inv)
    (heq : ∀ a, (combination X a).charpoly = (combination Z a).charpoly) :
    ∃ (R : AssemblyMatrixˣ) (S U : Matˣ) (A B : Mat),
      R.val 0 = Pi.single 0 1 ∧ R.val 3 = b ∧
      (∀ k, conjugate (combination X) S (R.val k) =
        ![1, EqualBlock.splitDiagonal, A, 0] k) ∧
      (∀ k, conjugate (combination Z) U (R.val k) =
        ![1, EqualBlock.splitDiagonal, B, 0] k) ∧
      combination Y b = H ∧
      A.charpoly = B.charpoly ∧
      (EqualBlock.splitDiagonal + A).charpoly = (EqualBlock.splitDiagonal + B).charpoly ∧
      A 0 1 ≠ 0 ∧ A 1 0 ≠ 0 ∧ B 0 1 ≠ 0 ∧ B 1 0 ≠ 0 := by
  have hzero : blockUpper (X 0) (Y 0) (Z 0) = blockUpper 1 0 1 := by
    have hh := congrArg (fun M ↦ P.inv * M * P.val) (hblocks 0)
    rw [hT.1, Matrix.mul_one, P.inv_val, undo_similarity] at hh
    exact hh.symm.trans blockUpper_one.symm
  obtain ⟨hX0, hY0, hZ0⟩ := blockUpper_injective _ _ _ _ _ _ hzero
  have hrad' : blockUpper (combination X b) (combination Y b) (combination Z b) =
      blockUpper 0 H 0 := by
    rw [← combination_blocks T P X Y Z hblocks b, hrad, undo_similarity]
  obtain ⟨hXb, hYb, hZb⟩ := blockUpper_injective _ _ _ _ _ _ hrad'
  have hb : b ≠ 0 := by
    intro hz
    have hH0 : H = 0 := by simpa [hz] using hYb.symm
    exact hH.ne_zero (by simp [hH0])
  obtain ⟨R, S, U, A, B, hR0, hR3, hX, hZ, hau, hal, hbu, hbl⟩ :=
    aligned_frame (combination X) (combination Z) (Pi.single 0 1) b hb
      (by simpa using hX0) (by simpa using hZ0) hXb hZb heq
      (no_common_right T hT P X Y Z hblocks)
  have heq' (a) : (conjugate (combination X) S a).charpoly =
      (conjugate (combination Z) U a).charpoly := by
    rw [conjugate_charpoly, conjugate_charpoly, heq]
  have hAB : A.charpoly = B.charpoly := by
    simpa [hX, hZ] using heq' (R.val 2)
  have hshift : (EqualBlock.splitDiagonal + A).charpoly =
      (EqualBlock.splitDiagonal + B).charpoly := by
    simpa [hX, hZ]
      using heq' (R.val 1 + R.val 2)
  exact ⟨R, S, U, A, B, hR0, hR3, hX, hZ, hYb, hAB, hshift, hau, hal, hbu, hbl⟩

/-- Independent block similarities combine into an ambient similarity. -/
def diagonalUnit (S U : Matˣ) : AssemblyMatrixˣ where
  val := blockUpper S.val 0 U.val
  inv := blockUpper S.inv 0 U.inv
  val_inv := by
    rw [blockUpper_mul]
    simp only [S.val_inv, U.val_inv, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    exact blockUpper_one
  inv_val := by
    rw [blockUpper_mul]
    simp only [S.inv_val, U.inv_val, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    exact blockUpper_one

/-- Undo both changes of basis; this is an identity of actual tensors. -/
theorem reconstruct_of_frame (T V : Tensor3 ℂ 4 4 4) (C R : AssemblyMatrixˣ)
    (h : ∀ k, C.inv * assemblyCombination T (R.val k) * C.val = V k) (k : Fin 4) :
    T k = C.val * (∑ l, R.inv k l • V l) * C.inv := by
  have hsum : (∑ l, R.inv k l • assemblyCombination T (R.val l)) = T k := by
    calc
      _ = ∑ j, (R.inv * R.val) k j • T j := by
        simp only [assemblyCombination, Finset.smul_sum, smul_smul,
          Matrix.mul_apply, Finset.sum_smul]
        exact Finset.sum_comm
      _ = T k := by simp [Matrix.one_apply]
  have hsum' : (∑ l, R.inv k l • V l) =
      C.inv * (∑ l, R.inv k l • assemblyCombination T (R.val l)) * C.val := by
    simp only [← h, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hsum', hsum]
  exact (undo_similarity C⁻¹ (T k)).symm

/-- The full frame for a specified witness, retaining its radical parameter.
The third diagonal members have nonzero off-diagonal entries in both blocks,
and the transformed radical still has an invertible upper-right block. -/
theorem aligned_slices_of_witness (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (P : AssemblyMatrixˣ) (X Y Z : Tensor3 ℂ 2 2 4)
    (b : AssemblyVector) (H : Mat) (hH : IsUnit H.det)
    (hblocks : ∀ k, T k = P.val * blockUpper (X k) (Y k) (Z k) * P.inv)
    (hrad : assemblyCombination T b = P.val * blockUpper 0 H 0 * P.inv)
    (heq : ∀ a, (combination X a).charpoly = (combination Z a).charpoly) :
    ∃ (C R : AssemblyMatrixˣ) (A B : Mat) (Y' : Tensor3 ℂ 2 2 4),
      R.val 0 = Pi.single 0 1 ∧ R.val 3 = b ∧
      (∀ k, C.inv * assemblyCombination T (R.val k) * C.val =
        blockUpper (![1, EqualBlock.splitDiagonal, A, 0] k) (Y' k)
          (![1, EqualBlock.splitDiagonal, B, 0] k)) ∧
      (∀ k, T k = C.val * (∑ l, R.inv k l •
        blockUpper (![1, EqualBlock.splitDiagonal, A, 0] l) (Y' l)
          (![1, EqualBlock.splitDiagonal, B, 0] l)) * C.inv) ∧
      IsUnit (Y' 3).det ∧ A.charpoly = B.charpoly ∧
      (EqualBlock.splitDiagonal + A).charpoly = (EqualBlock.splitDiagonal + B).charpoly ∧
      A 0 1 ≠ 0 ∧ A 1 0 ≠ 0 ∧ B 0 1 ≠ 0 ∧ B 1 0 ≠ 0 := by
  obtain ⟨R, S, U, A, B, hR0, hR3, hX, hZ, hYb, hAB, hshift, hau, hal, hbu, hbl⟩ :=
    frame_of_witness T hT P X Y Z b H hH hblocks hrad heq
  let C := P * diagonalUnit S U
  let Y' : Tensor3 ℂ 2 2 4 := fun k ↦ S.inv * combination Y (R.val k) * U.val
  have hdet : IsUnit (Y' 3).det := by
    change IsUnit (S.inv * combination Y (R.val 3) * U.val).det
    rw [hR3, hYb, Matrix.det_mul, Matrix.det_mul]
    exact ((Matrix.isUnit_det_of_right_inverse S.inv_val).mul hH).mul
      (Matrix.isUnits_det_units U)
  have hframe (k : Fin 4) : C.inv * assemblyCombination T (R.val k) * C.val =
      blockUpper (![1, EqualBlock.splitDiagonal, A, 0] k) (Y' k)
        (![1, EqualBlock.splitDiagonal, B, 0] k) := by
    change (blockUpper S.inv 0 U.inv * P.inv) *
      assemblyCombination T (R.val k) * (P.val * blockUpper S.val 0 U.val) = _
    calc
      _ = blockUpper S.inv 0 U.inv *
          (P.inv * assemblyCombination T (R.val k) * P.val) *
          blockUpper S.val 0 U.val := by noncomm_ring
      _ = _ := by
        rw [combination_blocks T P X Y Z hblocks, blockUpper_mul, blockUpper_mul]
        simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero]
        change blockUpper (conjugate (combination X) S (R.val k)) (Y' k)
          (conjugate (combination Z) U (R.val k)) = _
        rw [hX, hZ]
  exact ⟨C, R, A, B, Y', hR0, hR3, hframe, reconstruct_of_frame T _ C R hframe,
    hdet, hAB, hshift, hau, hal, hbu, hbl⟩

/-- Frame extraction from precisely the hypotheses of `Gap_EqualCharpolyBlockRank`.
This theorem stops at the aligned frame, before symmetrization or the rank certificate. -/
theorem exists_aligned_slices (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (hblocks : EqualCharpolyBlocks T) :
    ∃ (C R : AssemblyMatrixˣ) (A B : Mat) (Y : Tensor3 ℂ 2 2 4),
      R.val 0 = Pi.single 0 1 ∧
      (∀ k, C.inv * assemblyCombination T (R.val k) * C.val =
        blockUpper (![1, EqualBlock.splitDiagonal, A, 0] k) (Y k)
          (![1, EqualBlock.splitDiagonal, B, 0] k)) ∧
      (∀ k, T k = C.val * (∑ l, R.inv k l •
        blockUpper (![1, EqualBlock.splitDiagonal, A, 0] l) (Y l)
          (![1, EqualBlock.splitDiagonal, B, 0] l)) * C.inv) ∧
      IsUnit (Y 3).det ∧ A.charpoly = B.charpoly ∧
      (EqualBlock.splitDiagonal + A).charpoly = (EqualBlock.splitDiagonal + B).charpoly ∧
      A 0 1 ≠ 0 ∧ A 1 0 ≠ 0 ∧ B 0 1 ≠ 0 ∧ B 1 0 ≠ 0 := by
  obtain ⟨P, X, Y, Z, b, H, hH, hrep, hrad, heq⟩ := hblocks
  obtain ⟨C, R, A, B, Y', hR0, _, hf, hr, hd, hab, hs, hau, hal, hbu, hbl⟩ :=
    aligned_slices_of_witness T hT P X Y Z b H hH hrep hrad heq
  exact ⟨C, R, A, B, Y', hR0, hf, hr, hd, hab, hs, hau, hal, hbu, hbl⟩

end Maxrank444.Step1Closure.EqualFrame

namespace Maxrank444.Step1Closure

open scoped BigOperators Matrix

@[elab_as_elim]
private lemma fin2_rec {motive : Fin 2 → Prop} (h0 : motive 0) (h1 : motive 1) :
    ∀ i, motive i := by
  rintro ⟨_ | _ | n, hn⟩; exacts [h0, h1, by omega]

@[elab_as_elim]
private lemma fin4_rec {motive : Fin 4 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2)
    (h3 : motive 3) : ∀ i, motive i := by
  rintro ⟨_ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, by omega]

private lemma vec4_0 {α} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
private lemma vec4_1 {α} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
private lemma vec4_2 {α} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
private lemma vec4_3 {α} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

private lemma mul_apply_fin2 (A B : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private lemma mul_apply_fin4 (A B : AssemblyMatrix) (i j : Fin 4) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]

/-- Transport the aligned six-plus-two certificate back to the original slices. -/
theorem gap_equalCharpolyBlockRank : Gap_EqualCharpolyBlockRank := by
  intro T hT hblocks
  obtain ⟨C, R, A, B, Y, _, _, hrec, hd, hab, hs, hu, hl, _, _⟩ :=
    EqualFrame.exists_aligned_slices T hT hblocks
  let U : Tensor3 ℂ 4 4 4 := fun k ↦
    blockUpper (![1, EqualBlock.splitDiagonal, A, 0] k) (Y k)
      (![1, EqualBlock.splitDiagonal, B, 0] k)
  have hU := EqualTransport.hasRankLe_of_aligned_slices U A B Y (fun _ ↦ rfl)
    hab hs hu hl hd.ne_zero
  have he : T = fun k ↦ C.val * (∑ l, R.inv k l • U l) * C.inv := funext hrec
  rw [he]
  exact hasRankLe_mul_right C.inv (hasRankLe_mul_left C.val
    (hasRankLe_slice_map R.inv hU))

end Maxrank444.Step1Closure
