module

public import Maxrank444.Foundations.TensorRank
public import Maxrank444.UpperBound.TStarCert
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Structural certificates for Step 0

The elementary matrix-space and compression arguments of
`docs/research/step0_audit.md`, §§4–6. All pairings are bilinear, with no complex conjugation.
The normal-form change includes a change of frontal-slice coordinates as well as similarity.
-/

@[expose] public section

namespace Maxrank444

open Matrix

noncomputable section

/-- The arrow-shaped matrix in Subcase 5b, including its scalar parameter. -/
def derogatoryArrow (ell : Fin 3 → ℂ) (C : Matrix (Fin 3) (Fin 3) ℂ)
    (t : ℂ) (x : Fin 3 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![t + ell ⬝ᵥ x, x 0, x 1, x 2;
    C.mulVec x 0, t, 0, 0; C.mulVec x 1, 0, t, 0; C.mulVec x 2, 0, 0, t]

@[elab_as_elim]
private lemma fin3_rec {motive : Fin 3 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2) :
    ∀ i, motive i := by
  rintro ⟨_ | _ | _ | n, hn⟩; exacts [h0, h1, h2, by omega]

@[elab_as_elim]
private lemma fin4_rec {motive : Fin 4 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2)
    (h3 : motive 3) : ∀ i, motive i := by
  rintro ⟨_ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, by omega]

private lemma fin3_0 {α} (a b c : α) : ![a, b, c] 0 = a := rfl
private lemma fin3_1 {α} (a b c : α) : ![a, b, c] 1 = b := rfl
private lemma fin3_2 {α} (a b c : α) : ![a, b, c] 2 = c := rfl
private lemma fin4_0 {α} (a b c d : α) : ![a, b, c, d] 0 = a := rfl
private lemma fin4_1 {α} (a b c d : α) : ![a, b, c, d] 1 = b := rfl
private lemma fin4_2 {α} (a b c d : α) : ![a, b, c, d] 2 = c := rfl
private lemma fin4_3 {α} (a b c d : α) : ![a, b, c, d] 3 = d := rfl

/-- The determinant identity does not require invertibility or a nonzero scalar parameter. -/
theorem derogatoryArrow_det (ell : Fin 3 → ℂ) (C : Matrix (Fin 3) (Fin 3) ℂ)
    (t : ℂ) (x : Fin 3 → ℂ) :
    (derogatoryArrow ell C t x).det =
      t ^ 2 * (t ^ 2 + (ell ⬝ᵥ x) * t - x ⬝ᵥ C.mulVec x) := by
  unfold derogatoryArrow
  simp only [dotProduct, Fin.sum_univ_three]
  generalize ell 0 * x 0 + ell 1 * x 1 + ell 2 * x 2 = s
  generalize C.mulVec x = y
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.val_zero, Fin.val_one,
    Fin.val_two, h3, pow_zero, pow_one, one_mul, neg_one_sq]
  have hs0 : (0 : Fin 4).succAbove 0 = 1 := rfl
  have hs1 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have hs2 : (0 : Fin 4).succAbove 2 = 3 := rfl
  have ht0 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have ht1 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have ht2 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have hu0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have hu1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have hu2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  have hv0 : (3 : Fin 4).succAbove 0 = 0 := rfl
  have hv1 : (3 : Fin 4).succAbove 1 = 1 := rfl
  have hv2 : (3 : Fin 4).succAbove 2 = 2 := rfl
  have fs0 : Fin.succ (0 : Fin 3) = 1 := rfl
  have fs1 : Fin.succ (1 : Fin 3) = 2 := rfl
  have fs2 : Fin.succ (2 : Fin 3) = 3 := rfl
  simp only [hs0, hs1, hs2, ht0, ht1, ht2, hu0, hu1, hu2, hv0, hv1, hv2, fs0, fs1, fs2]
  dsimp only [Matrix.of_apply, fin4_0, fin4_1, fin4_2, fin4_3]
  ring

/-- Polarization of the identically zero discriminant, with the factor of two explicit. -/
theorem derogatory_discriminant_symmetric (ell : Fin 3 → ℂ)
    (C : Matrix (Fin 3) (Fin 3) ℂ)
    (h : ∀ x, (ell ⬝ᵥ x) ^ 2 + 4 * (x ⬝ᵥ C.mulVec x) = 0) :
    C + C.transpose = (- (1 / 2 : ℂ)) • Matrix.vecMulVec ell ell := by
  ext i j
  have hi := h (Pi.single i 1)
  have hj := h (Pi.single j 1)
  have hij := h (Pi.single i 1 + Pi.single j 1)
  simp [Matrix.mulVec_add, dotProduct_add, add_dotProduct,
    dotProduct_single, single_dotProduct] at hi hj hij
  change C i j + C j i = -(1 / 2 : ℂ) * (ell i * ell j)
  linear_combination (hij - hi - hj) / 4

/-- The skew part in the vanishing-discriminant branch. -/
def derogatorySkewPart (ell : Fin 3 → ℂ) (C : Matrix (Fin 3) (Fin 3) ℂ) :=
  C + (1 / 4 : ℂ) • Matrix.vecMulVec ell ell

/-- The symmetric rank-one correction and alternating part recover `C` exactly. -/
theorem derogatorySkewPart_decomposition (ell : Fin 3 → ℂ)
    (C : Matrix (Fin 3) (Fin 3) ℂ) :
    C = (-(1 / 4 : ℂ)) • Matrix.vecMulVec ell ell + derogatorySkewPart ell C := by
  ext i j
  change C i j = -(1 / 4 : ℂ) * (ell i * ell j) +
    (C i j + (1 / 4 : ℂ) * (ell i * ell j))
  ring

theorem derogatorySkewPart_transpose (ell : Fin 3 → ℂ)
    (C : Matrix (Fin 3) (Fin 3) ℂ)
    (h : C + C.transpose = (- (1 / 2 : ℂ)) • Matrix.vecMulVec ell ell) :
    (derogatorySkewPart ell C).transpose = -derogatorySkewPart ell C := by
  ext i j
  have hij := congrFun (congrFun h i) j
  change C i j + C j i = -(1 / 2 : ℂ) * (ell i * ell j) at hij
  change C j i + (1 / 4 : ℂ) * (ell j * ell i) =
    -(C i j + (1 / 4 : ℂ) * (ell i * ell j))
  linear_combination hij

/-- An odd-dimensional alternating matrix is singular (here in dimension three). -/
theorem skew_three_det_zero (K : Matrix (Fin 3) (Fin 3) ℂ)
    (hK : K.transpose = -K) : K.det = 0 := by
  have h := congrArg Matrix.det hK
  rw [Matrix.det_transpose, Matrix.det_neg] at h
  norm_num at h
  linear_combination h / 2

/-- Every two-by-two minor of a matrix of rank at most one vanishes. -/
theorem rank_le_one_minor {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (hA : A.rank ≤ 1) (i k : Fin m) (j l : Fin n) :
    A i j * A k l - A i l * A k j = 0 := by
  let B := A.submatrix ![i, k] ![j, l]
  have hr : B.rank ≤ 1 := (Matrix.rank_submatrix_le A _ _).trans hA
  have hd : B.det = 0 := by
    by_contra hd
    have := Matrix.rank_of_det_ne_zero hd
    simp only [Fintype.card_fin] at this
    omega
  change (!![A i j, A i l; A k j, A k l]).det = 0 at hd
  simpa [Matrix.det_fin_two] using hd

/-- Rank at most one is equivalent to an outer-product factorization, including the zero matrix. -/
theorem rank_le_one_factor {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (hA : A.rank ≤ 1) : ∃ s w, A = Matrix.vecMulVec s w := by
  classical
  by_cases hzero : A = 0
  · exact ⟨0, 0, by simp [hzero]⟩
  obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! h
    exact hzero (by ext i j; exact h i j)
  refine ⟨fun k ↦ A k j, fun l ↦ A i l / A i j, ?_⟩
  ext k l
  have h := rank_le_one_minor A hA k i l j
  change A k l = A k j * (A i l / A i j)
  rw [← mul_div_assoc]
  apply (eq_div_iff hij).mpr
  linear_combination h

private def Parallel {n : ℕ} (u v : Fin n → ℂ) : Prop :=
  ∀ i j, u i * v j = v i * u j

private theorem parallel_symm {n : ℕ} {u v : Fin n → ℂ}
    (h : Parallel u v) : Parallel v u := fun i j ↦ (h i j).symm

private theorem parallel_factor {n : ℕ} {u v : Fin n → ℂ}
    (hu : u ≠ 0) (h : Parallel u v) : ∃ a : ℂ, v = a • u := by
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! hn
    exact hu (funext hn)
  refine ⟨v i / u i, ?_⟩
  ext j
  change v j = (v i / u i) * u j
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hi).mpr
  linear_combination h i j

private theorem parallel_smul {n : ℕ} (u : Fin n → ℂ) (a : ℂ) :
    Parallel u (a • u) := by
  intro i j
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private theorem parallel_trans {n : ℕ} {u v w : Fin n → ℂ}
    (hv : v ≠ 0) (huv : Parallel u v) (hvw : Parallel v w) : Parallel u w := by
  obtain ⟨a, rfl⟩ := parallel_factor hv (parallel_symm huv)
  obtain ⟨b, rfl⟩ := parallel_factor hv hvw
  intro i j
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private theorem outer_add_dichotomy {m n : ℕ}
    (s u : Fin m → ℂ) (w v : Fin n → ℂ)
    (h : (Matrix.vecMulVec s w + Matrix.vecMulVec u v).rank ≤ 1) :
    Parallel s u ∨ Parallel w v := by
  classical
  by_cases hs : Parallel s u
  · exact Or.inl hs
  right
  obtain ⟨i, k, hik⟩ : ∃ i k, s i * u k ≠ u i * s k := by
    simpa only [Parallel, not_forall] using hs
  intro j l
  have hm := rank_le_one_minor _ h i k j l
  simp only [Matrix.add_apply, Matrix.vecMulVec_apply] at hm
  have hp : (s i * u k - u i * s k) * (w j * v l - v j * w l) = 0 := by
    linear_combination hm
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hik))

/-- Lemma R1: a linear space consisting of matrices of rank at most one has a fixed left
factor or a fixed right factor. No positivity assumptions on `m` or `n` are needed. -/
theorem rank_le_one_space {m n : ℕ}
    (L : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ))
    (hL : ∀ A ∈ L, Matrix.rank A ≤ 1) :
    (∃ s, ∀ A ∈ L, ∃ w, A = Matrix.vecMulVec s w) ∨
      (∃ w, ∀ A ∈ L, ∃ s, A = Matrix.vecMulVec s w) := by
  classical
  by_cases hz : ∀ A ∈ L, A = 0
  · exact Or.inl ⟨0, fun A hA ↦ ⟨0, by simp [hz A hA]⟩⟩
  obtain ⟨A, hA⟩ := not_forall.mp hz
  obtain ⟨hA, hAz⟩ := not_imp.mp hA
  obtain ⟨s, w, rfl⟩ := rank_le_one_factor A (hL A hA)
  have hs : s ≠ 0 := by intro h; exact hAz (by simp [h])
  have hw : w ≠ 0 := by intro h; exact hAz (by simp [h])
  by_cases hc : ∀ B ∈ L, ∃ v, B = Matrix.vecMulVec s v
  · exact Or.inl ⟨s, hc⟩
  right
  refine ⟨w, ?_⟩
  obtain ⟨B, hB⟩ := not_forall.mp hc
  obtain ⟨hB, hBc⟩ := not_imp.mp hB
  obtain ⟨u, v, rfl⟩ := rank_le_one_factor B (hL B hB)
  have hsu : ¬ Parallel s u := by
    intro hp
    obtain ⟨a, rfl⟩ := parallel_factor hs hp
    exact hBc ⟨a • v, by ext i j; simp [Matrix.vecMulVec, mul_left_comm, mul_assoc]⟩
  have hv : v ≠ 0 := by
    intro h
    exact hBc ⟨0, by simp [h]⟩
  have hwv : Parallel w v :=
    (outer_add_dichotomy s u w v (hL _ (L.add_mem hA hB))).resolve_left hsu
  intro D hD
  obtain ⟨c, d, rfl⟩ := rank_le_one_factor D (hL D hD)
  by_cases hc0 : c = 0
  · exact ⟨0, by simp [hc0]⟩
  have hwd : Parallel w d := by
    rcases outer_add_dichotomy s c w d (hL _ (L.add_mem hA hD)) with hsc | hwd
    · rcases outer_add_dichotomy u c v d (hL _ (L.add_mem hB hD)) with huc | hvd
      · exact False.elim (hsu (parallel_trans hc0 hsc (parallel_symm huc)))
      · exact parallel_trans hv hwv hvd
    · exact hwd
  obtain ⟨a, rfl⟩ := parallel_factor hw hwd
  exact ⟨a • c, by ext i j; simp [Matrix.vecMulVec, mul_left_comm, mul_assoc]⟩

private theorem exists_unit_with_row {n : ℕ} (w : Fin n → ℂ) (hw : w ≠ 0) :
    ∃ (P : (Matrix (Fin n) (Fin n) ℂ)ˣ) (r : Fin n), ∀ j, P.val r j = w j := by
  classical
  obtain ⟨r, hr⟩ : ∃ r, w r ≠ 0 := by
    by_contra! hn
    exact hw (funext hn)
  let A := (1 : Matrix (Fin n) (Fin n) ℂ).updateRow r w
  have hd : A.det = w r := by
    have he : (∑ k, w k • (1 : Matrix (Fin n) (Fin n) ℂ) k) = w := by
      ext j
      simp [Matrix.one_apply]
    simpa only [he, Matrix.det_one, smul_eq_mul, mul_one] using
      Matrix.det_updateRow_sum (1 : Matrix (Fin n) (Fin n) ℂ) r w
  refine ⟨A.nonsingInvUnit (isUnit_iff_ne_zero.mpr (hd ▸ hr)), r, ?_⟩
  intro j
  change A r j = w j
  simp [A]

/-- A common left eigenvector gives a rank-at-most-one row slice after an invertible
change in the row mode. The two other mode changes can be the identity. -/
theorem common_left_eigenvector_rank_one_row (T : Tensor3 ℂ 4 4 4)
    (w : Fin 4 → ℂ) (hw : w ≠ 0) (a : Fin 4 → ℂ)
    (h : ∀ k, Matrix.vecMul w (T k) = a k • w) :
    ∃ (P : (Matrix (Fin 4) (Fin 4) ℂ)ˣ) (r : Fin 4),
      modeA (fun k ↦ P.val * T k) r = Matrix.vecMulVec w a ∧
        (modeA (fun k ↦ P.val * T k) r).rank ≤ 1 := by
  obtain ⟨P, r, hP⟩ := exists_unit_with_row w hw
  have he : modeA (fun k ↦ P.val * T k) r = Matrix.vecMulVec w a := by
    ext j k
    have hk := congrFun (h k) j
    simpa [modeA, Matrix.mul_apply, Matrix.vecMul, dotProduct, hP,
      Matrix.vecMulVec, mul_comm] using hk
  exact ⟨P, r, he, he ▸ Matrix.rank_vecMulVec_le w a⟩

/-- Step 4, common left kernel branch. The identity slice ensures the exhibited row is nonzero. -/
theorem common_left_kernel_rank_one_row (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (w : Fin 4 → ℂ) (hw : w ≠ 0)
    (h : ∀ k : Fin 4, k ≠ 0 → Matrix.vecMul w (T k) = 0) :
    ∃ (P : (Matrix (Fin 4) (Fin 4) ℂ)ˣ) (r : Fin 4),
      modeA (fun k ↦ P.val * T k) r = Matrix.vecMulVec w (Pi.single 0 1) ∧
        (modeA (fun k ↦ P.val * T k) r).rank ≤ 1 := by
  apply common_left_eigenvector_rank_one_row T w hw
  intro k
  by_cases hk : k = 0
  · subst k
    simp [hT]
  · simp [h k hk, hk]

/-- Step 4, common right kernel branch, obtained by transposition. -/
theorem common_right_kernel_rank_one_column (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (v : Fin 4 → ℂ) (hv : v ≠ 0)
    (h : ∀ k : Fin 4, k ≠ 0 → (T k).mulVec v = 0) :
    ∃ (Q : (Matrix (Fin 4) (Fin 4) ℂ)ˣ) (r : Fin 4),
      (modeB (fun k ↦ T k * Q.val) r).rank ≤ 1 := by
  obtain ⟨P, r, _, hr⟩ := common_left_kernel_rank_one_row (fun k ↦ (T k).transpose)
    (by simp [hT]) v hv (by intro k hk; simpa [Matrix.vecMul_transpose] using h k hk)
  let Q : (Matrix (Fin 4) (Fin 4) ℂ)ˣ :=
    ⟨P.val.transpose, P.inv.transpose,
      by rw [← Matrix.transpose_mul, P.inv_val, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, P.val_inv, Matrix.transpose_one]⟩
  refine ⟨Q, r, ?_⟩
  have he : modeB (fun k ↦ T k * Q.val) r =
      modeA (fun k ↦ P.val * (T k).transpose) r := by
    ext i k
    change (T k * P.val.transpose) i r = (P.val * (T k).transpose) r i
    simp [Matrix.mul_apply, mul_comm]
  exact he ▸ hr

private theorem kernel_pairing_proportional {n : ℕ} (v f : Fin n → ℂ) (hv : v ≠ 0)
    (h : ∀ y, v ⬝ᵥ y = 0 → f ⬝ᵥ y = 0) : ∃ a : ℂ, f = a • v := by
  obtain ⟨r, hr⟩ : ∃ r, v r ≠ 0 := by
    by_contra! hn
    exact hv (funext hn)
  refine ⟨f r / v r, ?_⟩
  ext j
  have hy : v ⬝ᵥ (Pi.single j 1 - (v j / v r) • Pi.single r 1) = 0 := by
    simp [dotProduct_sub, dotProduct_smul, dotProduct_single, hr]
  have hf := h _ hy
  simp [dotProduct_sub, dotProduct_smul, dotProduct_single] at hf
  change f j = f r / v r * v j
  field_simp
  field_simp at hf
  linear_combination hf

/-- Subcase 5a in invariant form: compression sends `ker vᵀ` into `ℂu`, with `vᵀu=0`.
The covector `v` becomes a common left eigenvector, producing a rank-one row slice. -/
theorem compression_incident_rank_one_row (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (u v : Fin 4 → ℂ) (hv : v ≠ 0) (hvu : v ⬝ᵥ u = 0)
    (h : ∀ k : Fin 4, k ≠ 0 → ∀ y, v ⬝ᵥ y = 0 →
      ∃ c : ℂ, (T k).mulVec y = c • u) :
    ∃ (P : (Matrix (Fin 4) (Fin 4) ℂ)ˣ) (r : Fin 4),
      (modeA (fun k ↦ P.val * T k) r).rank ≤ 1 := by
  have he : ∀ k, ∃ a : ℂ, Matrix.vecMul v (T k) = a • v := by
    intro k
    by_cases hk : k = 0
    · subst k
      exact ⟨1, by simp [hT]⟩
    apply kernel_pairing_proportional v _ hv
    intro y hy
    obtain ⟨c, hc⟩ := h k hk y hy
    rw [← Matrix.dotProduct_mulVec, hc, dotProduct_smul, hvu, smul_zero]
  choose a ha using he
  obtain ⟨P, r, _, hr⟩ := common_left_eigenvector_rank_one_row T v hv a ha
  exact ⟨P, r, hr⟩

/-- The alternating matrix with axial vector `k`; its kernel contains `k`. -/
def skewThree (k : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, -k 2, k 1; k 2, 0, -k 0; -k 1, k 0, 0]

private theorem skewThree_representation (K : Matrix (Fin 3) (Fin 3) ℂ)
    (hK : K.transpose = -K) : K = skewThree ![K 2 1, K 0 2, K 1 0] := by
  have h (i j : Fin 3) : K j i = -K i j := congrFun (congrFun hK i) j
  ext i j
  cases i using fin3_rec <;> cases j using fin3_rec <;>
    dsimp only [skewThree, Matrix.of_apply, fin3_0, fin3_1, fin3_2] <;>
    first | linear_combination h 0 0 / 2 | linear_combination h 1 1 / 2 |
      linear_combination h 2 2 / 2 | exact h 1 0 | exact h 2 1 | exact h 0 2

/-- The determinant certificate behind the nondegeneracy condition in patch G5. -/
theorem skew_rank_one_det (ell k : Fin 3 → ℂ) :
    (skewThree k - (1 / 4 : ℂ) • Matrix.vecMulVec ell ell).det =
      -(k ⬝ᵥ ell) ^ 2 / 4 := by
  simp only [Matrix.det_fin_three, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_three]
  dsimp only [skewThree, Matrix.of_apply, fin3_0, fin3_1, fin3_2]
  ring

private theorem skewThree_null (k : Fin 3 → ℂ) :
    Matrix.vecMul k (skewThree k) = 0 := by
  ext i
  rw [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  cases i using fin3_rec <;>
    dsimp only [skewThree, Matrix.of_apply, Pi.zero_apply, fin3_0, fin3_1, fin3_2] <;>
    ring

/-- In particular the covector is outside the image of the alternating part. -/
theorem skewThree_not_mem_range (ell k : Fin 3 → ℂ) (h : k ⬝ᵥ ell ≠ 0) :
    ell ∉ LinearMap.range (skewThree k).mulVecLin := by
  rintro ⟨y, hy⟩
  apply h
  change (skewThree k).mulVec y = ell at hy
  rw [← hy, Matrix.dotProduct_mulVec, skewThree_null, zero_dotProduct]

/-- The denominator-free polynomial base for the `r = 0` chart. -/
private def skewNormalBase0 (ell k : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![k 0, k 1, k 2; -ell 1, ell 0, 0; -ell 2, 0, ell 0]

/-- The `r = 0` coordinate chart for the explicit matrix in patch G5. -/
private def skewNormalChart0 (ell k : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![2 / (k ⬝ᵥ ell), (ell 0)⁻¹, (k ⬝ᵥ ell)⁻¹] * skewNormalBase0 ell k

private theorem skewNormalChart0_det (ell k : Fin 3 → ℂ)
    (h0 : ell 0 ≠ 0) (hh : k ⬝ᵥ ell ≠ 0) :
    (skewNormalChart0 ell k).det = 2 / (k ⬝ᵥ ell) := by
  have hb : (skewNormalBase0 ell k).det = ell 0 * (k ⬝ᵥ ell) := by
    simp only [Matrix.det_fin_three, dotProduct, Fin.sum_univ_three]
    dsimp only [skewNormalBase0, Matrix.of_apply, fin3_0, fin3_1, fin3_2]
    ring
  rw [skewNormalChart0, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_three, hb]
  dsimp only [fin3_0, fin3_1, fin3_2]
  rw [show 2 / (k ⬝ᵥ ell) * (ell 0)⁻¹ * (k ⬝ᵥ ell)⁻¹ * (ell 0 * (k ⬝ᵥ ell)) =
      2 / (k ⬝ᵥ ell) * ((ell 0)⁻¹ * ell 0) * ((k ⬝ᵥ ell)⁻¹ * (k ⬝ᵥ ell)) by ring,
    inv_mul_cancel₀ h0, inv_mul_cancel₀ hh, mul_one, mul_one]

private theorem skewNormalChart0_ell (ell k : Fin 3 → ℂ)
    (_h0 : ell 0 ≠ 0) (hh : k ⬝ᵥ ell ≠ 0) :
    (skewNormalChart0 ell k).mulVec ell = ![2, 0, 0] := by
  have hb : (skewNormalBase0 ell k).mulVec ell = ![k ⬝ᵥ ell, 0, 0] := by
    ext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    cases i using fin3_rec <;>
      dsimp only [skewNormalBase0, Matrix.of_apply, fin3_0, fin3_1, fin3_2]
    · simp only [dotProduct, Fin.sum_univ_three]
    · ring
    · ring
  rw [skewNormalChart0, ← Matrix.mulVec_mulVec, hb]
  ext i
  rw [Matrix.mulVec_diagonal]
  cases i using fin3_rec <;> dsimp only [fin3_0, fin3_1, fin3_2]
  · exact div_mul_cancel₀ 2 hh
  · exact mul_zero _
  · exact mul_zero _

private theorem skewNormalChart0_skew (ell k : Fin 3 → ℂ)
    (h0 : ell 0 ≠ 0) (hh : k ⬝ᵥ ell ≠ 0) :
    skewNormalChart0 ell k * skewThree k * (skewNormalChart0 ell k).transpose =
      skewThree ![1, 0, 0] := by
  let D := Matrix.diagonal (![2 / (k ⬝ᵥ ell), (ell 0)⁻¹, (k ⬝ᵥ ell)⁻¹] : Fin 3 → ℂ)
  let B := skewNormalBase0 ell k
  let A := skewNormalChart0 ell k
  let M := A * skewThree k * A.transpose
  have hK : (skewThree k).transpose = -skewThree k := by
    ext i j
    cases i using fin3_rec <;> cases j using fin3_rec <;>
      dsimp only [Matrix.transpose_apply, Matrix.neg_apply, skewThree, Matrix.of_apply,
        fin3_0, fin3_1, fin3_2] <;> ring
  have hMskew : M.transpose = -M := by
    dsimp only [M]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hK,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have hMsym (i j : Fin 3) : M j i = -M i j := congrFun (congrFun hMskew i) j
  have hBK0 (j : Fin 3) : (B * skewThree k) 0 j = 0 := by
    have hrow : B 0 = k := by
      ext c; cases c using fin3_rec <;> rfl
    change (∑ c, B 0 c * skewThree k c j) = 0
    simp only [hrow]
    exact congrFun (skewThree_null k) j
  have hM0 (j : Fin 3) : M 0 j = 0 := by
    have hAK0 : ∀ c, (A * skewThree k) 0 c = 0 := by
      intro c
      change ((D * B) * skewThree k) 0 c = 0
      rw [Matrix.mul_assoc, Matrix.diagonal_mul]
      simp only [hBK0, mul_zero]
    change (∑ c, (A * skewThree k) 0 c * A.transpose c j) = 0
    simp only [hAK0, zero_mul, Finset.sum_const_zero]
  have hM12 : M 1 2 = -1 := by
    have hB12 : (B * skewThree k * B.transpose) 1 2 = -(ell 0 * (k ⬝ᵥ ell)) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Fin.sum_univ_three]
      dsimp only [B, skewNormalBase0, skewThree, Matrix.of_apply, fin3_0, fin3_1, fin3_2]
      ring
    have hM_eq : M = D * (B * skewThree k * B.transpose) * D := by
      change (D * B) * skewThree k * (D * B).transpose = _
      rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
      simp only [Matrix.mul_assoc]; rfl
    rw [hM_eq, Matrix.mul_diagonal, Matrix.diagonal_mul, hB12]
    dsimp only [fin3_1, fin3_2]
    rw [show (ell 0)⁻¹ * -(ell 0 * (k ⬝ᵥ ell)) * (k ⬝ᵥ ell)⁻¹ =
        -(((ell 0)⁻¹ * ell 0) * ((k ⬝ᵥ ell) * (k ⬝ᵥ ell)⁻¹)) by ring,
      inv_mul_cancel₀ h0, mul_inv_cancel₀ hh, mul_one]
  change M = skewThree ![1, 0, 0]
  ext i j
  cases i using fin3_rec <;> cases j using fin3_rec <;>
    dsimp only [skewThree, Matrix.of_apply, fin3_0, fin3_1, fin3_2]
  · exact hM0 0
  · rw [hM0 1, neg_zero]
  · exact hM0 2
  · rw [hMsym 0 1, hM0 1, neg_zero]
  · linear_combination hMsym 1 1 / 2
  · exact hM12
  · rw [hMsym 0 2, hM0 2, neg_zero]
  · rw [hMsym 1 2, hM12, neg_neg]
  · linear_combination hMsym 2 2 / 2

private def cycPerm3 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0; 0, 0, 1; 1, 0, 0]

private theorem cycPerm3_mul_transpose : cycPerm3 * cycPerm3.transpose = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  cases i using fin3_rec <;> cases j using fin3_rec <;>
    dsimp only [cycPerm3, Matrix.transpose_apply, Matrix.of_apply, fin3_0, fin3_1, fin3_2] <;>
    simp only [Matrix.one_apply, ite_true, ite_false, Fin.reduceEq, mul_zero,
      mul_one, add_zero, zero_add]

private theorem cycPerm3_transpose_mul : cycPerm3.transpose * cycPerm3 = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  cases i using fin3_rec <;> cases j using fin3_rec <;>
    dsimp only [cycPerm3, Matrix.transpose_apply, Matrix.of_apply, fin3_0, fin3_1, fin3_2] <;>
    simp only [Matrix.one_apply, ite_true, ite_false, Fin.reduceEq, mul_zero,
      mul_one, add_zero, zero_add]

private def cycPerm3Unit : (Matrix (Fin 3) (Fin 3) ℂ)ˣ :=
  ⟨cycPerm3, cycPerm3.transpose, cycPerm3_mul_transpose, cycPerm3_transpose_mul⟩

private theorem cycPerm3_mulVec (v : Fin 3 → ℂ) :
    cycPerm3.mulVec v = ![v 1, v 2, v 0] := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  cases i using fin3_rec <;>
    dsimp only [cycPerm3, Matrix.of_apply, fin3_0, fin3_1, fin3_2] <;> ring

private theorem cycPerm3_dot (u v : Fin 3 → ℂ) :
    cycPerm3.mulVec u ⬝ᵥ cycPerm3.mulVec v = u ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
    cycPerm3_transpose_mul, Matrix.vecMul_one]

private theorem cycPerm3_skew (k : Fin 3 → ℂ) :
    cycPerm3 * skewThree k * cycPerm3.transpose = skewThree (cycPerm3.mulVec k) := by
  rw [cycPerm3_mulVec]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply]
  cases i using fin3_rec <;> cases j using fin3_rec <;>
    dsimp only [cycPerm3, skewThree, Matrix.of_apply, fin3_0, fin3_1, fin3_2] <;> ring

private theorem exists_skew_normal_form_zero (ell k : Fin 3 → ℂ)
    (h0 : ell 0 ≠ 0) (hh : k ⬝ᵥ ell ≠ 0) :
    ∃ G : (Matrix (Fin 3) (Fin 3) ℂ)ˣ,
      G.val.mulVec ell = ![2, 0, 0] ∧
        G.val * skewThree k * G.val.transpose = skewThree ![1, 0, 0] := by
  let A := skewNormalChart0 ell k
  have hA : A.det ≠ 0 := by
    rw [skewNormalChart0_det ell k h0 hh]
    exact div_ne_zero (by norm_num) hh
  exact ⟨A.nonsingInvUnit (isUnit_iff_ne_zero.mpr hA),
    skewNormalChart0_ell ell k h0 hh, skewNormalChart0_skew ell k h0 hh⟩

private theorem skew_normal_form_step {ell k : Fin 3 → ℂ}
    (h : ∃ G : (Matrix (Fin 3) (Fin 3) ℂ)ˣ,
      G.val.mulVec (cycPerm3.mulVec ell) = ![2, 0, 0] ∧
        G.val * skewThree (cycPerm3.mulVec k) * G.val.transpose = skewThree ![1, 0, 0]) :
    ∃ G : (Matrix (Fin 3) (Fin 3) ℂ)ˣ,
      G.val.mulVec ell = ![2, 0, 0] ∧
        G.val * skewThree k * G.val.transpose = skewThree ![1, 0, 0] := by
  obtain ⟨G, hGe, hGK⟩ := h
  refine ⟨G * cycPerm3Unit, ?_, ?_⟩
  · change (G.val * cycPerm3).mulVec ell = ![2, 0, 0]
    rw [← Matrix.mulVec_mulVec, hGe]
  · change (G.val * cycPerm3) * skewThree k * (G.val * cycPerm3).transpose = skewThree ![1, 0, 0]
    calc
      (G.val * cycPerm3) * skewThree k * (G.val * cycPerm3).transpose =
          G.val * (cycPerm3 * skewThree k * cycPerm3.transpose) * G.val.transpose := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = skewThree ![1, 0, 0] := by rw [cycPerm3_skew, hGK]

/-- The explicit transitivity construction: `G ell = 2e₀` and `G K Gᵀ` is the standard
alternating block. Only rational operations with stated nonzero denominators are used. -/
theorem exists_skew_normal_form (ell k : Fin 3 → ℂ) (hh : k ⬝ᵥ ell ≠ 0) :
    ∃ G : (Matrix (Fin 3) (Fin 3) ℂ)ˣ,
      G.val.mulVec ell = ![2, 0, 0] ∧
        G.val * skewThree k * G.val.transpose = skewThree ![1, 0, 0] := by
  obtain ⟨r, hr⟩ : ∃ r, ell r ≠ 0 := by
    by_contra! hz
    exact hh (by simp [funext hz])
  cases r using fin3_rec
  · exact exists_skew_normal_form_zero ell k hr hh
  · apply skew_normal_form_step
    apply exists_skew_normal_form_zero
    · rw [cycPerm3_mulVec]; exact hr
    · rw [cycPerm3_dot]; exact hh
  · apply skew_normal_form_step
    apply skew_normal_form_step
    apply exists_skew_normal_form_zero
    · rw [cycPerm3_mulVec, cycPerm3_mulVec]; exact hr
    · rw [cycPerm3_dot, cycPerm3_dot]; exact hh

private theorem standard_skew_rank : (skewThree ![1, 0, 0]).rank = 2 := by
  let K := skewThree ![1, 0, 0]
  have hu : K.rank ≤ 2 := by
    have h := Matrix.rank_le_card_of_support_subset K ({1, 2} : Finset (Fin 3))
      (by
        intro i hi
        cases i using fin3_rec
        · exfalso
          apply hi
          ext j
          cases j using fin3_rec <;>
            dsimp only [K, Matrix.row, skewThree, Matrix.of_apply, Pi.zero_apply,
              fin3_0, fin3_1, fin3_2]
          exact neg_zero
        · simp
        · simp)
    simpa using h
  have hd : (K.submatrix ![1, 2] ![1, 2]).det ≠ 0 := by
    norm_num [K, skewThree, Matrix.submatrix, Matrix.det_fin_two]
  have hl := Matrix.rank_submatrix_le K ![1, 2] ![1, 2]
  rw [Matrix.rank_of_det_ne_zero hd] at hl
  simpa using Nat.le_antisymm hu hl

/-- The canonical `C` for the all-derogatory tensor. -/
def derogatoryCanonicalC : Matrix (Fin 3) (Fin 3) ℂ :=
  !![-1, 0, 0; 0, 0, -1; 0, 1, 0]

private theorem outer_congruence (G : Matrix (Fin 3) (Fin 3) ℂ) (ell : Fin 3 → ℂ) :
    G * Matrix.vecMulVec ell ell * G.transpose =
      Matrix.vecMulVec (G.mulVec ell) (G.mulVec ell) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

/-- Patch G5, including both structural consequences of invertibility and the explicit
congruence to the canonical pair. -/
theorem derogatory_normal_form (ell : Fin 3 → ℂ) (C : Matrix (Fin 3) (Fin 3) ℂ)
    (hC : C.det ≠ 0)
    (hd : ∀ x, (ell ⬝ᵥ x) ^ 2 + 4 * (x ⬝ᵥ C.mulVec x) = 0) :
    (derogatorySkewPart ell C).rank = 2 ∧
      ell ∉ LinearMap.range (derogatorySkewPart ell C).mulVecLin ∧
      ∃ G : (Matrix (Fin 3) (Fin 3) ℂ)ˣ,
        G.val.mulVec ell = ![2, 0, 0] ∧ G.val * C * G.val.transpose = derogatoryCanonicalC := by
  let K := derogatorySkewPart ell C
  have hKt : K.transpose = -K :=
    derogatorySkewPart_transpose ell C (derogatory_discriminant_symmetric ell C hd)
  let k := ![K 2 1, K 0 2, K 1 0]
  have hK : K = skewThree k := skewThree_representation K hKt
  have he : C = skewThree k - (1 / 4 : ℂ) • Matrix.vecMulVec ell ell := by
    rw [← hK]
    ext i j
    change C i j = C i j + (1 / 4 : ℂ) * (ell i * ell j) -
      (1 / 4 : ℂ) * (ell i * ell j)
    ring
  have hh : k ⬝ᵥ ell ≠ 0 := by
    intro hz
    apply hC
    rw [he, skew_rank_one_det, hz]
    norm_num
  obtain ⟨G, hGe, hGK⟩ := exists_skew_normal_form ell k hh
  have hr : K.rank = 2 := by
    have h := congrArg Matrix.rank hGK
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _
      (by simpa only [Matrix.det_transpose] using Matrix.isUnits_det_units G),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnits_det_units G),
      standard_skew_rank, ← hK] at h
    exact h
  refine ⟨hr, ?_, G, hGe, ?_⟩
  · change ell ∉ LinearMap.range K.mulVecLin
    rw [hK]
    exact skewThree_not_mem_range ell k hh
  · rw [he, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      hGK, outer_congruence, hGe]
    ext i j
    cases i using fin3_rec <;> cases j using fin3_rec <;>
      dsimp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
        skewThree, derogatoryCanonicalC, Matrix.of_apply, fin3_0, fin3_1, fin3_2] <;>
      norm_num

/-- Extend a three-dimensional coordinate change by the identity on the scalar coordinate. -/
def derogatoryBlock (G : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0; 0, G 0 0, G 0 1, G 0 2;
    0, G 1 0, G 1 1, G 1 2; 0, G 2 0, G 2 1, G 2 2]

@[simp] private theorem derogatoryBlock_zero_zero (G : Matrix (Fin 3) (Fin 3) ℂ) :
    derogatoryBlock G 0 0 = 1 := rfl

@[simp] private theorem derogatoryBlock_zero_succ (G : Matrix (Fin 3) (Fin 3) ℂ)
    (j : Fin 3) : derogatoryBlock G 0 j.succ = 0 := by cases j using fin3_rec <;> rfl

@[simp] private theorem derogatoryBlock_succ_zero (G : Matrix (Fin 3) (Fin 3) ℂ)
    (i : Fin 3) : derogatoryBlock G i.succ 0 = 0 := by cases i using fin3_rec <;> rfl

@[simp] private theorem derogatoryBlock_succ_succ (G : Matrix (Fin 3) (Fin 3) ℂ)
    (i j : Fin 3) : derogatoryBlock G i.succ j.succ = G i j := by
  cases i using fin3_rec <;> cases j using fin3_rec <;> rfl

@[simp] private theorem derogatoryArrow_zero_zero (ell : Fin 3 → ℂ)
    (C : Matrix (Fin 3) (Fin 3) ℂ) (t : ℂ) (x : Fin 3 → ℂ) :
    derogatoryArrow ell C t x 0 0 = t + ell ⬝ᵥ x := rfl

@[simp] private theorem derogatoryArrow_zero_succ (ell : Fin 3 → ℂ)
    (C : Matrix (Fin 3) (Fin 3) ℂ) (t : ℂ) (x : Fin 3 → ℂ) (j : Fin 3) :
    derogatoryArrow ell C t x 0 j.succ = x j := by cases j using fin3_rec <;> rfl

@[simp] private theorem derogatoryArrow_succ_zero (ell : Fin 3 → ℂ)
    (C : Matrix (Fin 3) (Fin 3) ℂ) (t : ℂ) (x : Fin 3 → ℂ) (i : Fin 3) :
    derogatoryArrow ell C t x i.succ 0 = C.mulVec x i := by cases i using fin3_rec <;> rfl

@[simp] private theorem derogatoryArrow_succ_succ (ell : Fin 3 → ℂ)
    (C : Matrix (Fin 3) (Fin 3) ℂ) (t : ℂ) (x : Fin 3 → ℂ) (i j : Fin 3) :
    derogatoryArrow ell C t x i.succ j.succ = if i = j then t else 0 := by
  cases i using fin3_rec <;> cases j using fin3_rec <;>
    (simp only [Fin.reduceEq, ite_true, ite_false]; rfl)

@[simp] private theorem derogatoryBlock_mul_zero (G : Matrix (Fin 3) (Fin 3) ℂ)
    (M : Matrix (Fin 4) (Fin 4) ℂ) (j : Fin 4) :
    (derogatoryBlock G * M) 0 j = M 0 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ]

@[simp] private theorem derogatoryBlock_mul_succ (G : Matrix (Fin 3) (Fin 3) ℂ)
    (M : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 3) (j : Fin 4) :
    (derogatoryBlock G * M) i.succ j = ∑ a, G i a * M a.succ j := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp

@[simp] private theorem mul_derogatoryBlock_zero (G : Matrix (Fin 3) (Fin 3) ℂ)
    (M : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 4) :
    (M * derogatoryBlock G) i 0 = M i 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ]

@[simp] private theorem mul_derogatoryBlock_succ (G : Matrix (Fin 3) (Fin 3) ℂ)
    (M : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 4) (j : Fin 3) :
    (M * derogatoryBlock G) i j.succ = ∑ a, M i a.succ * G a j := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp

private theorem derogatoryBlock_mul (G H : Matrix (Fin 3) (Fin 3) ℂ) :
    derogatoryBlock G * derogatoryBlock H = derogatoryBlock (G * H) := by
  ext i j
  refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun b ↦ ?_) j
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_succ]

private theorem derogatoryBlock_one : derogatoryBlock (1 : Matrix (Fin 3) (Fin 3) ℂ) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun b ↦ ?_) j
  all_goals simp [Matrix.one_apply, eq_comm]

/-- The corresponding `GL₄` element, with its inverse certified by block multiplication. -/
def derogatoryBlockUnit (G : (Matrix (Fin 3) (Fin 3) ℂ)ˣ) :
    (Matrix (Fin 4) (Fin 4) ℂ)ˣ where
  val := derogatoryBlock G.val
  inv := derogatoryBlock G.inv
  val_inv := by rw [derogatoryBlock_mul, G.val_inv, derogatoryBlock_one]
  inv_val := by rw [derogatoryBlock_mul, G.inv_val, derogatoryBlock_one]

/-- Similarity and the simultaneous change `x = Gᵀx'`. -/
theorem derogatoryArrow_covariance (ell : Fin 3 → ℂ) (C G H : Matrix (Fin 3) (Fin 3) ℂ)
    (hGH : G * H = 1) (t : ℂ) (x : Fin 3 → ℂ) :
    derogatoryBlock G * derogatoryArrow ell C t (G.transpose.mulVec x) * derogatoryBlock H =
      derogatoryArrow (G.mulVec ell) (G * C * G.transpose) t x := by
  ext i j
  refine Fin.cases ?_ (fun a ↦ ?_) i
  · refine Fin.cases ?_ (fun b ↦ ?_) j
    · simp only [mul_derogatoryBlock_zero, derogatoryBlock_mul_zero,
        derogatoryArrow_zero_zero]
      rw [Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
    · simp only [mul_derogatoryBlock_succ, derogatoryBlock_mul_zero,
        derogatoryArrow_zero_succ]
      change Matrix.vecMul (G.transpose.mulVec x) H b = x b
      rw [Matrix.mulVec_transpose, Matrix.vecMul_vecMul, hGH, Matrix.vecMul_one]
  · refine Fin.cases ?_ (fun b ↦ ?_) j
    · simp only [mul_derogatoryBlock_zero, derogatoryBlock_mul_succ,
        derogatoryArrow_succ_zero]
      change (G.mulVec (C.mulVec (G.transpose.mulVec x))) a =
        ((G * C * G.transpose).mulVec x) a
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    · simp only [mul_derogatoryBlock_succ, derogatoryBlock_mul_succ,
        derogatoryArrow_succ_succ]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have h := congrFun (congrFun hGH a) b
      change (∑ c, G a c * H c b) = if a = b then 1 else 0 at h
      calc
        _ = t * (∑ c, G a c * H c b) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro c _
          ring
        _ = _ := by rw [h]; simp [mul_ite]

/-- The four frontal slices whose linear combination is `derogatoryArrow ell C t x`. -/
def derogatoryTensor (ell : Fin 3 → ℂ) (C : Matrix (Fin 3) (Fin 3) ℂ) :
    Tensor3 ℂ 4 4 4 :=
  ![1, derogatoryArrow ell C 0 (Pi.single 0 1),
    derogatoryArrow ell C 0 (Pi.single 1 1), derogatoryArrow ell C 0 (Pi.single 2 1)]

@[simp] private theorem derogatoryTensor_zero (ell : Fin 3 → ℂ)
    (C : Matrix (Fin 3) (Fin 3) ℂ) : derogatoryTensor ell C 0 = 1 := rfl

@[simp] private theorem derogatoryTensor_succ (ell : Fin 3 → ℂ)
    (C : Matrix (Fin 3) (Fin 3) ℂ) (k : Fin 3) :
    derogatoryTensor ell C k.succ = derogatoryArrow ell C 0 (Pi.single k 1) := by
  cases k using fin3_rec <;> rfl

/-- The exact linearization of the arrow family. -/
theorem derogatoryArrow_combination (ell : Fin 3 → ℂ) (C : Matrix (Fin 3) (Fin 3) ℂ)
    (t : ℂ) (x : Fin 3 → ℂ) :
    t • derogatoryTensor ell C 0 + (∑ a : Fin 3, x a • derogatoryTensor ell C a.succ) =
      derogatoryArrow ell C t x := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    derogatoryTensor_zero, derogatoryTensor_succ]
  refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun b ↦ ?_) j
  · simp only [derogatoryArrow_zero_zero, Matrix.one_apply_eq, mul_one, zero_add,
      dotProduct_single]
    simp only [dotProduct, mul_comm]
  · simp only [derogatoryArrow_zero_succ, Matrix.one_apply_ne (Fin.succ_ne_zero b).symm,
      mul_zero, zero_add, Pi.single_apply, mul_ite, mul_one, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  · simp only [derogatoryArrow_succ_zero, Matrix.one_apply_ne (Fin.succ_ne_zero a),
      mul_zero, zero_add, Matrix.mulVec, dotProduct_single, mul_one]
    simp only [dotProduct, mul_comm]
  · simp [Matrix.one_apply, mul_ite]

/-- The congruence of pairs gives the full three-mode tensor transformation. -/
theorem derogatoryTensor_covariance (ell : Fin 3 → ℂ) (C : Matrix (Fin 3) (Fin 3) ℂ)
    (G : (Matrix (Fin 3) (Fin 3) ℂ)ˣ) :
    (fun k ↦ derogatoryBlock G.val *
      (∑ l : Fin 4, derogatoryBlock G.val k l • derogatoryTensor ell C l) *
      derogatoryBlock G.inv) =
      derogatoryTensor (G.val.mulVec ell) (G.val * C * G.val.transpose) := by
  funext k
  refine Fin.cases ?_ (fun a ↦ ?_) k
  · simp [Fin.sum_univ_succ, derogatoryBlock_mul, derogatoryBlock_one]
  · rw [Fin.sum_univ_succ]
    simp only [derogatoryBlock_succ_zero, zero_smul, zero_add,
      derogatoryBlock_succ_succ, derogatoryTensor_succ]
    have hx : G.val.transpose.mulVec (Pi.single a 1) = fun b ↦ G.val a b := by
      ext b
      simp [Matrix.mulVec, dotProduct_single]
    have hc := derogatoryArrow_combination ell C 0 (fun b ↦ G.val a b)
    simp only [zero_smul, zero_add, derogatoryTensor_succ] at hc
    rw [← hx] at hc
    rw [hc]
    exact derogatoryArrow_covariance ell C G.val G.inv G.val_inv 0 (Pi.single a 1)

/-- The canonical pair is exactly the tensor certified in `TStarCert`. -/
theorem derogatoryTensor_canonical :
    derogatoryTensor ![2, 0, 0] derogatoryCanonicalC = tstarTensor ℂ := by
  have he (a : Fin 3) : (![2, 0, 0] : Fin 3 → ℂ) ⬝ᵥ Pi.single a 1 = ![2, 0, 0] a := by
    rw [dotProduct_single, mul_one]
  have hc (a i : Fin 3) :
      derogatoryCanonicalC.mulVec (Pi.single a 1) i = derogatoryCanonicalC i a := by
    rw [Matrix.mulVec, dotProduct_single, mul_one]
  funext k
  ext i j
  cases k using fin4_rec
  · cases i using fin4_rec <;> cases j using fin4_rec <;>
      dsimp only [derogatoryTensor, tstarTensor, tstarSlices, Matrix.of_apply,
        fin4_0, fin4_1, fin4_2, fin4_3] <;>
      simp only [Matrix.one_apply, ite_true, ite_false, Fin.reduceEq, Int.cast_zero, Int.cast_one]
  · change derogatoryArrow ![2, 0, 0] derogatoryCanonicalC 0 (Pi.single 0 1) i j =
      (tstarSlices 1 i j : ℂ)
    cases i using fin4_rec <;> cases j using fin4_rec <;>
      dsimp only [derogatoryArrow, tstarSlices, Matrix.of_apply,
        fin4_0, fin4_1, fin4_2, fin4_3] <;>
      (try simp only [he, hc]) <;>
      (try dsimp only [derogatoryCanonicalC, Matrix.of_apply, fin3_0, fin3_1, fin3_2]) <;>
      simp only [Pi.single_apply, Fin.reduceEq, ite_true, ite_false, zero_add,
        Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat]
  · change derogatoryArrow ![2, 0, 0] derogatoryCanonicalC 0 (Pi.single 1 1) i j =
      (tstarSlices 2 i j : ℂ)
    cases i using fin4_rec <;> cases j using fin4_rec <;>
      dsimp only [derogatoryArrow, tstarSlices, Matrix.of_apply,
        fin4_0, fin4_1, fin4_2, fin4_3] <;>
      (try simp only [he, hc]) <;>
      (try dsimp only [derogatoryCanonicalC, Matrix.of_apply, fin3_0, fin3_1, fin3_2]) <;>
      simp only [Pi.single_apply, Fin.reduceEq, ite_true, ite_false, zero_add,
        Int.cast_zero, Int.cast_one]
  · change derogatoryArrow ![2, 0, 0] derogatoryCanonicalC 0 (Pi.single 2 1) i j =
      (tstarSlices 3 i j : ℂ)
    cases i using fin4_rec <;> cases j using fin4_rec <;>
      dsimp only [derogatoryArrow, tstarSlices, Matrix.of_apply,
        fin4_0, fin4_1, fin4_2, fin4_3] <;>
      (try simp only [he, hc]) <;>
      (try dsimp only [derogatoryCanonicalC, Matrix.of_apply, fin3_0, fin3_1, fin3_2]) <;>
      simp only [Pi.single_apply, Fin.reduceEq, ite_true, ite_false, zero_add,
        Int.cast_zero, Int.cast_one, Int.cast_neg]

/-- Subcase 5b is explicitly in the `GL₄³` orbit of the certified all-derogatory tensor.
The first and third mode matrices are the same block extension of `G`. -/
theorem derogatoryTensor_equivalence (ell : Fin 3 → ℂ) (C : Matrix (Fin 3) (Fin 3) ℂ)
    (hC : C.det ≠ 0)
    (hd : ∀ x, (ell ⬝ᵥ x) ^ 2 + 4 * (x ⬝ᵥ C.mulVec x) = 0) :
    ∃ P Q R : (Matrix (Fin 4) (Fin 4) ℂ)ˣ,
      (fun k ↦ P.val * (∑ l : Fin 4, R.val k l • derogatoryTensor ell C l) * Q.val) =
        tstarTensor ℂ := by
  obtain ⟨_, _, G, he, hc⟩ := derogatory_normal_form ell C hC hd
  refine ⟨derogatoryBlockUnit G, derogatoryBlockUnit G⁻¹, derogatoryBlockUnit G, ?_⟩
  change (fun k ↦ derogatoryBlock G.val *
    (∑ l, derogatoryBlock G.val k l • derogatoryTensor ell C l) * derogatoryBlock G.inv) = _
  rw [derogatoryTensor_covariance, he, hc, derogatoryTensor_canonical]

/-- The eight-term certificate transports back through the inverse coordinate changes. -/
theorem derogatoryTensor_hasRankLe_eight (ell : Fin 3 → ℂ)
    (C : Matrix (Fin 3) (Fin 3) ℂ) (hC : C.det ≠ 0)
    (hd : ∀ x, (ell ⬝ᵥ x) ^ 2 + 4 * (x ⬝ᵥ C.mulVec x) = 0) :
    HasRankLe (derogatoryTensor ell C) 8 := by
  obtain ⟨_, _, G, he, hc⟩ := derogatory_normal_form ell C hC hd
  have he' : G.inv.mulVec ![2, 0, 0] = ell := by
    rw [← he, Matrix.mulVec_mulVec, G.inv_val, Matrix.one_mulVec]
  have hc' : G.inv * derogatoryCanonicalC * G.inv.transpose = C := by
    rw [← hc]
    calc
      _ = (G.inv * G.val) * C * (G.val.transpose * G.inv.transpose) := by
        simp only [Matrix.mul_assoc]
      _ = C := by
        rw [← Matrix.transpose_mul, G.inv_val, Matrix.transpose_one,
          Matrix.one_mul, Matrix.mul_one]
  have h := hasRankLe_mul_right (derogatoryBlock G.val)
    (hasRankLe_mul_left (derogatoryBlock G.inv)
      (hasRankLe_slice_map (derogatoryBlock G.inv) (tstarTensor_hasRankLe_eight (K := ℂ))))
  have hcov := derogatoryTensor_covariance ![2, 0, 0] derogatoryCanonicalC G⁻¹
  change (fun k ↦ derogatoryBlock G.inv *
    (∑ l, derogatoryBlock G.inv k l • derogatoryTensor ![2, 0, 0] derogatoryCanonicalC l) *
    derogatoryBlock G.val) =
      derogatoryTensor (G.inv.mulVec ![2, 0, 0])
        (G.inv * derogatoryCanonicalC * G.inv.transpose) at hcov
  rw [he', hc', derogatoryTensor_canonical] at hcov
  exact hcov ▸ h

end

end Maxrank444
