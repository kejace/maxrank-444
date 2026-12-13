module

public import Maxrank444.Closure.Step1Pfaffian

/-!
# Exact certificates for equal characteristic-polynomial blocks

The source is Lemma `lem:block` of `docs/paper/maxrank444.tex`,
Step 1 §1.2, and its independent audit in `step1_audit_partA.md`.
The finite certificates come from `TStarCert`. The linear solver and
six diagonal lifts follow the existing proofs in `Closure/Step3Quadratic`;
this module uses only the Step 1 import and the shared `blockUpper` interface.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step1Closure.EqualBlock

open scoped BigOperators Matrix

@[elab_as_elim]
private lemma fin2_rec {motive : Fin 2 → Prop} (h0 : motive 0) (h1 : motive 1) : ∀ i, motive i := by
  rintro ⟨_ | _ | n, hn⟩; exacts [h0, h1, by omega]

@[elab_as_elim]
private lemma fin3_rec {motive : Fin 3 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2) :
    ∀ i, motive i := by
  rintro ⟨_ | _ | _ | n, hn⟩; exacts [h0, h1, h2, by omega]

@[elab_as_elim]
private lemma fin4_rec {motive : Fin 4 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2)
    (h3 : motive 3) : ∀ i, motive i := by
  rintro ⟨_ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, by omega]

/-- The allowed twelve lift columns of the block construction, over `ℂ`. -/
def liftMatrix : Matrix (Fin 12) (Fin 12) ℂ :=
  blockCertMat.map (fun q ↦ (q : ℂ))

/-- The single obstruction to solving with the six diagonal lifts alone. -/
def obstruction : Fin 12 → ℂ := fun i ↦ (blockNullVec i : ℂ)

/-- The certified leading minor solves every right-hand side killed by the
left-null functional. This is the linear system in Step 1, §1.2. -/
theorem solve (y : Fin 12 → ℂ)
    (hy : obstruction ⬝ᵥ y = 0) :
    ∃ x, liftMatrix.mulVec x = y := by
  let z := (blockCertLeadingInv.map (fun q ↦ (q : ℂ))).mulVec
    (fun i : Fin 11 ↦ y i.castSucc)
  let x : Fin 12 → ℂ := Fin.lastCases 0 z
  have hfirst (i : Fin 11) : (liftMatrix.mulVec x) i.castSucc =
      y i.castSucc := by
    have h := congrFun
      (Matrix.mulVec_mulVec (fun i : Fin 11 ↦ y i.castSucc)
        (blockCertLeading.map (fun q ↦ (q : ℂ)))
        (blockCertLeadingInv.map (fun q ↦ (q : ℂ)))) i
    rw [blockCertLeading_cast_mul_inv, Matrix.one_mulVec] at h
    change (blockCertLeading.map (fun q ↦ (q : ℂ))).mulVec z i = y i.castSucc at h
    change (∑ j : Fin 12, liftMatrix i.castSucc j * x j) = y i.castSucc
    rw [Fin.sum_univ_castSucc]
    simpa only [x, Fin.lastCases_castSucc, Fin.lastCases_last, mul_zero, add_zero,
      liftMatrix, blockCertLeading, Matrix.map_apply, Matrix.submatrix_apply,
      Matrix.mulVec, dotProduct] using h
  have hnull : obstruction ⬝ᵥ liftMatrix.mulVec x = 0 := by
    rw [Matrix.dotProduct_mulVec, show Matrix.vecMul obstruction
      liftMatrix = 0 from blockNullVec_cast_mul, zero_dotProduct]
  refine ⟨x, funext (Fin.lastCases ?_ hfirst)⟩
  have heq : obstruction (Fin.last 11) *
      ((liftMatrix.mulVec x) (Fin.last 11) - y (Fin.last 11)) = 0 := by
    have hsub := sub_eq_zero.mpr (hnull.trans hy.symm)
    simpa [dotProduct, Fin.sum_univ_castSucc, hfirst, mul_sub] using hsub
  have hlast : obstruction (Fin.last 11) ≠ 0 := by
    norm_num [obstruction, blockNullVec, blockNullMat]
  exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hlast)

/-- A single additional allowed direction outside the certified hyperplane
makes the block linear system surjective. -/
theorem solve_with_direction (d y : Fin 12 → ℂ)
    (hd : obstruction ⬝ᵥ d ≠ 0) :
    ∃ (x : Fin 12 → ℂ) (a : ℂ), liftMatrix.mulVec x + a • d = y := by
  let a := (obstruction ⬝ᵥ y) / (obstruction ⬝ᵥ d)
  have hz : obstruction ⬝ᵥ (y - a • d) = 0 := by
    rw [dotProduct_sub, dotProduct_smul]
    simp only [smul_eq_mul, a, div_mul_cancel₀ _ hd, sub_self]
  obtain ⟨x, hx⟩ := solve (y - a • d) hz
  exact ⟨x, a, by rw [hx, sub_add_cancel]⟩


/-- A symmetric equal-block tensor in the three diagonal coordinates and the radical. -/
def symmetricTensor (Y : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (H : Matrix (Fin 2) (Fin 2) ℂ) : Tensor3 ℂ 4 4 4 :=
  ![blockUpper !![1, 0; 0, 0] (Y 0) !![1, 0; 0, 0],
    blockUpper !![0, 1; 1, 0] (Y 1) !![0, 1; 1, 0],
    blockUpper !![0, 0; 0, 1] (Y 2) !![0, 0; 0, 1], blockUpper 0 H 0]

private lemma blockUpper_add (X Y Z X' Y' Z' : Matrix (Fin 2) (Fin 2) ℂ) :
    blockUpper X Y Z + blockUpper X' Y' Z' = blockUpper (X + X') (Y + Y') (Z + Z') := by
  ext i j
  cases i using fin4_rec <;> cases j using fin4_rec <;> simp [blockUpper]

private lemma smul_blockUpper (c : ℂ) (X Y Z : Matrix (Fin 2) (Fin 2) ℂ) :
    c • blockUpper X Y Z = blockUpper (c • X) (c • Y) (c • Z) := by
  ext i j
  cases i using fin4_rec <;> cases j using fin4_rec <;> simp [blockUpper]

private lemma symmetricTensor_eq_piecewise (v : Fin 12 → ℂ) :
    symmetricTensor (fun a i j ↦ v ⟨4 * a.val + 2 * i.val + j.val, by omega⟩) 0 =
      (fun (k i j : Fin 4) ↦
        if hk : k.val < 3 then
          if hi : i.val < 2 then
            if hj : j.val < 2 then
              if k.val = i.val + j.val then (1 : ℂ) else 0
            else
              v ⟨4 * k.val + 2 * i.val + (j.val - 2), by omega⟩
          else
            if _hj : j.val < 2 then 0
            else if k.val = (i.val - 2) + (j.val - 2) then (1 : ℂ) else 0
        else 0) := by
  funext k i j
  cases k using fin4_rec <;> cases i using fin4_rec <;> cases j using fin4_rec <;> rfl

/-- The twelve certified lift parameters are realized by six rank-one tensors. -/
theorem six_lifts (x : Fin 12 → ℂ) :
    HasRankLe (symmetricTensor
      (fun a i j ↦ liftMatrix.mulVec x
        ⟨4 * a.val + 2 * i.val + j.val, by omega⟩) 0) 6 := by
  rw [symmetricTensor_eq_piecewise (liftMatrix.mulVec x)]
  exact blockCert_six_lifts (K := ℂ) x

private lemma rankOne_slice_eq (u v w : AssemblyVector) (k : Fin 4) :
    rankOne u v w k = w k • Matrix.vecMulVec u v := by
  ext i j
  simp only [rankOne, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
  ring

private lemma symmetricTensor_decomp
    (Y Z : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (H : Matrix (Fin 2) (Fin 2) ℂ)
    (a : Fin 3) (α : ℂ)
    (hY : ∀ (k : Fin 3) (i j : Fin 2),
      Y k i j = Z k i j + α *
        (if k = a then H i 0 * (if j = 0 then 1 else 0) else 0)) :
    symmetricTensor Y H = symmetricTensor Z 0 +
      (rankOne ![H 0 0, H 1 0, 0, 0] ![0, 0, 1, 0]
          ![if (0 : Fin 3) = a then α else 0, if (1 : Fin 3) = a then α else 0,
            if (2 : Fin 3) = a then α else 0, 1] +
        rankOne ![H 0 1, H 1 1, 0, 0] ![0, 0, 0, 1] ![0, 0, 0, 1]) := by
  have hr0 : Matrix.vecMulVec ![H 0 0, H 1 0, 0, 0] ![0, 0, 1, 0] =
      blockUpper 0 !![H 0 0, 0; H 1 0, 0] 0 := by
    ext i j; cases i using fin4_rec <;> cases j using fin4_rec <;> simp [Matrix.vecMulVec, blockUpper]
  have hr1 : Matrix.vecMulVec ![H 0 1, H 1 1, 0, 0] ![0, 0, 0, 1] =
      blockUpper 0 !![0, H 0 1; 0, H 1 1] 0 := by
    ext i j; cases i using fin4_rec <;> cases j using fin4_rec <;> simp [Matrix.vecMulVec, blockUpper]
  have hcol (k : Fin 3) :
      Y k = Z k + (if k = a then α else 0) • !![H 0 0, 0; H 1 0, 0] := by
    ext i j
    rw [hY k i j]
    by_cases hk : k = a <;> cases i using fin2_rec <;> cases j using fin2_rec <;> simp [hk]
  have hslice (k : Fin 3) (D : Matrix (Fin 2) (Fin 2) ℂ) :
      blockUpper D (Y k) D = blockUpper D (Z k) D +
        ((if k = a then α else 0) • Matrix.vecMulVec ![H 0 0, H 1 0, 0, 0] ![0, 0, 1, 0] +
         (0 : ℂ) • Matrix.vecMulVec ![H 0 1, H 1 1, 0, 0] ![0, 0, 0, 1]) := by
    rw [zero_smul, add_zero, hr0, smul_blockUpper, blockUpper_add, smul_zero, add_zero, hcol k]
  funext k
  simp only [Pi.add_apply, rankOne_slice_eq]
  cases k using fin4_rec
  · exact hslice 0 !![1, 0; 0, 0]
  · exact hslice 1 !![0, 1; 1, 0]
  · exact hslice 2 !![0, 0; 0, 1]
  · change blockUpper 0 H 0 = blockUpper 0 0 0 +
      ((1 : ℂ) • Matrix.vecMulVec ![H 0 0, H 1 0, 0, 0] ![0, 0, 1, 0] +
       (1 : ℂ) • Matrix.vecMulVec ![H 0 1, H 1 1, 0, 0] ![0, 0, 0, 1])
    rw [one_smul, one_smul, hr0, hr1, blockUpper_add, blockUpper_add]
    congr 1; simp; ext i j; cases i using fin2_rec <;> cases j using fin2_rec <;> simp; simp


/-- Six diagonal lifts and the two column terms of `H` span the normalized block family. -/
theorem symmetricTensor_sixPlusTwo
    (Y : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (H : Matrix (Fin 2) (Fin 2) ℂ)
    (hH : H.det ≠ 0) : SixPlusTwo (symmetricTensor Y H) := by
  let d (a : Fin 3) (r : Fin 12) : ℂ :=
    if r.val / 4 = a.val then
      H ⟨r.val % 4 / 2, by omega⟩ 0 * (if r.val % 2 = 0 then 1 else 0)
    else 0
  have hdir : ∃ a : Fin 3, obstruction ⬝ᵥ d a ≠ 0 := by
    by_contra! hall
    have hsum0 : obstruction ⬝ᵥ d 0 = 71 * H 0 0 - 21 * H 1 0 := by
      have hsub : ∀ i ∈ (Finset.univ : Finset (Fin 12)), i ∉ ({0, 2} : Finset (Fin 12)) →
          obstruction i * d 0 i = 0 := by
        intro i _ hi
        have : d 0 i = 0 := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hi
          dsimp only [d]
          by_cases h4 : i.val / 4 = 0
          · have h2 : i.val % 2 ≠ 0 := by omega
            simp [h4, h2]
          · simp [h4]
        rw [this, mul_zero]
      rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ {0, 2}) hsub,
        Finset.sum_pair (by decide)]
      have h0 : obstruction 0 = 71 := by norm_num [obstruction, blockNullVec, blockNullMat]
      have h2 : obstruction 2 = -21 := by norm_num [obstruction, blockNullVec, blockNullMat]
      simp only [h0, h2, d, Fin.val_zero, Fin.val_two]; norm_num; ring
    have hsum1 : obstruction ⬝ᵥ d 1 = 231 * H 0 0 - 71 * H 1 0 := by
      have hsub : ∀ i ∈ (Finset.univ : Finset (Fin 12)), i ∉ ({4, 6} : Finset (Fin 12)) →
          obstruction i * d 1 i = 0 := by
        intro i _ hi
        have : d 1 i = 0 := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hi
          dsimp only [d]
          by_cases h4 : i.val / 4 = 1
          · have h2 : i.val % 2 ≠ 0 := by omega
            simp [h4, h2]
          · simp [h4]
        rw [this, mul_zero]
      rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ {4, 6}) hsub,
        Finset.sum_pair (by decide)]
      have h4 : obstruction 4 = 231 := by norm_num [obstruction, blockNullVec, blockNullMat]
      have h6 : obstruction 6 = -71 := by norm_num [obstruction, blockNullVec, blockNullMat]
      simp only [h4, h6, d]; norm_num; ring
    have h₀ : 71 * H 0 0 - 21 * H 1 0 = 0 := hsum0.symm.trans (hall 0)
    have h₁ : 231 * H 0 0 - 71 * H 1 0 = 0 := hsum1.symm.trans (hall 1)
    have ha : H 0 0 = 0 := by linear_combination (71 * h₀ - 21 * h₁) / 190
    have hb : H 1 0 = 0 := by linear_combination (231 * h₀ - 71 * h₁) / 190
    exact hH (by simp [Matrix.det_fin_two, ha, hb])
  obtain ⟨a, ha⟩ := hdir
  let y (r : Fin 12) : ℂ :=
    Y ⟨r.val / 4, by omega⟩ ⟨r.val % 4 / 2, by omega⟩ ⟨r.val % 2, by omega⟩
  obtain ⟨x, α, hx⟩ := solve_with_direction (d a) y ha
  let Z : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun k i j ↦ liftMatrix.mulVec x
    ⟨4 * k.val + 2 * i.val + j.val, by omega⟩
  have hY (k : Fin 3) (i j : Fin 2) :
      Y k i j = Z k i j + α *
        (if k = a then H i 0 * (if j = 0 then 1 else 0) else 0) := by
    have hk : (4 * k.val + 2 * i.val + j.val) / 4 = k.val := by omega
    have hi : (4 * k.val + 2 * i.val + j.val) % 4 / 2 = i.val := by omega
    have hj : (4 * k.val + 2 * i.val + j.val) % 2 = j.val := by omega
    have hh := congrFun hx ⟨4 * k.val + 2 * i.val + j.val, by omega⟩
    change liftMatrix.mulVec x ⟨4 * k.val + 2 * i.val + j.val, by omega⟩ +
      α * d a ⟨4 * k.val + 2 * i.val + j.val, by omega⟩ =
        y ⟨4 * k.val + 2 * i.val + j.val, by omega⟩ at hh
    dsimp only [d, y] at hh
    simp only [hk, hi, hj, Fin.eta] at hh
    simpa only [Z, Fin.ext_iff, Fin.val_zero] using hh.symm
  let w : AssemblyVector :=
    ![if (0 : Fin 3) = a then α else 0, if (1 : Fin 3) = a then α else 0,
      if (2 : Fin 3) = a then α else 0, 1]
  let R : Tensor3 ℂ 4 4 4 :=
    rankOne ![H 0 0, H 1 0, 0, 0] ![0, 0, 1, 0] w +
      rankOne ![H 0 1, H 1 1, 0, 0] ![0, 0, 0, 1] ![0, 0, 0, 1]
  have hZ : HasRankLe (symmetricTensor Z 0) 6 := six_lifts x
  have heq : symmetricTensor Y H = symmetricTensor Z 0 + R :=
    symmetricTensor_decomp Y Z H a α hY
  refine ⟨symmetricTensor Z 0, ![H 0 0, H 1 0, 0, 0], ![0, 0, 1, 0],
    ![H 0 1, H 1 1, 0, 0], ![0, 0, 0, 1], w, ![0, 0, 0, 1], hZ, ?_⟩
  simpa only [R, add_assoc] using heq

/-- The exact normalized block family has rank at most eight. -/
theorem hasRankLe_symmetricTensor
    (Y : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (H : Matrix (Fin 2) (Fin 2) ℂ)
    (hH : H.det ≠ 0) : HasRankLe (symmetricTensor Y H) 8 :=
  hasRankLe_of_sixPlusTwo (symmetricTensor_sixPlusTwo Y H hH)

/-- The certificate transports through arbitrary row, column, and slice maps.
In particular this is the conclusion needed after simultaneous normalization. -/
theorem hasRankLe_of_normalized_slices (T : Tensor3 ℂ 4 4 4)
    (P Q R : AssemblyMatrix) (Y : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (H : Matrix (Fin 2) (Fin 2) ℂ) (hH : H.det ≠ 0)
    (hT : ∀ k, T k = P * (∑ l, R k l • symmetricTensor Y H l) * Q) :
    HasRankLe T 8 := by
  have he : T = fun k ↦ P * (∑ l, R k l • symmetricTensor Y H l) * Q :=
    funext hT
  rw [he]
  exact hasRankLe_mul_right Q (hasRankLe_mul_left P
    (hasRankLe_slice_map R (hasRankLe_symmetricTensor Y H hH)))

/-- A common right eigenline in the first diagonal block gives a forbidden
small slice, including after the ambient change of basis. -/
theorem smallSlice_of_block_right_eigenvector (T : Tensor3 ℂ 4 4 4)
    (P : AssemblyMatrixˣ) (X Y Z : Tensor3 ℂ 2 2 4)
    (hT : ∀ k, T k = P.val * blockUpper (X k) (Y k) (Z k) * P.inv)
    (v : Fin 2 → ℂ) (hv : v ≠ 0) (a : AssemblyVector)
    (h : ∀ k, (X k).mulVec v = a k • v) : AssemblySmallSlice T := by
  let w : AssemblyVector := ![v 0, v 1, 0, 0]
  have hw : w ≠ 0 := by
    intro hw
    apply hv
    ext i
    cases i using fin2_rec
    · exact congrFun hw 0
    · exact congrFun hw 1
  have hPw : P.val.mulVec w ≠ 0 := by
    intro hz
    apply hw
    have hh := congrArg (fun z ↦ P.inv.mulVec z) hz
    simpa only [Matrix.mulVec_mulVec, P.inv_val, Matrix.one_mulVec,
      Matrix.mulVec_zero] using hh
  apply smallSlice_of_right_eigenvector T (P.val.mulVec w) hPw a
  intro k
  have hk : (blockUpper (X k) (Y k) (Z k)).mulVec w = a k • w := by
    have h₀ := congrFun (h k) 0
    have h₁ := congrFun (h k) 1
    ext i
    cases i using fin4_rec
    · simpa [blockUpper, w, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using h₀
    · simpa [blockUpper, w, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using h₁
    · simp [blockUpper, w, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    · simp [blockUpper, w, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  rw [hT, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec w P.inv P.val, P.inv_val, Matrix.one_mulVec, hk,
    Matrix.mulVec_smul]

/-- The dual exit uses a common left eigenline of the last diagonal block. -/
theorem smallSlice_of_block_left_eigenvector (T : Tensor3 ℂ 4 4 4)
    (P : AssemblyMatrixˣ) (X Y Z : Tensor3 ℂ 2 2 4)
    (hT : ∀ k, T k = P.val * blockUpper (X k) (Y k) (Z k) * P.inv)
    (v : Fin 2 → ℂ) (hv : v ≠ 0) (a : AssemblyVector)
    (h : ∀ k, v ᵥ* Z k = a k • v) : AssemblySmallSlice T := by
  let w : AssemblyVector := ![0, 0, v 0, v 1]
  have hw : w ≠ 0 := by
    intro hw
    apply hv
    ext i
    cases i using fin2_rec
    · exact congrFun hw 2
    · exact congrFun hw 3
  have hwP : w ᵥ* P.inv ≠ 0 := by
    intro hz
    apply hw
    have hh := congrArg (fun z ↦ z ᵥ* P.val) hz
    simpa only [Matrix.vecMul_vecMul, P.inv_val, Matrix.vecMul_one,
      Matrix.zero_vecMul] using hh
  apply smallSlice_of_left_eigenvector T (w ᵥ* P.inv) hwP a
  intro k
  have hk : w ᵥ* blockUpper (X k) (Y k) (Z k) = a k • w := by
    have h₀ := congrFun (h k) 0
    have h₁ := congrFun (h k) 1
    ext i
    cases i using fin4_rec
    · simp [blockUpper, w, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
    · simp [blockUpper, w, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
    · simpa [blockUpper, w, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] using h₀
    · simpa [blockUpper, w, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] using h₁
  rw [hT, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
    Matrix.vecMul_vecMul w P.inv P.val, P.inv_val, Matrix.vecMul_one, hk,
    Matrix.smul_vecMul]

/-- The traceless diagonal member used to align the two block frames. -/
def splitDiagonal : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Equal characteristic polynomials identify trace and determinant exactly. -/
theorem trace_det_of_charpoly_eq (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (h : A.charpoly = B.charpoly) : A.trace = B.trace ∧ A.det = B.det := by
  constructor
  · rw [Matrix.trace_eq_neg_charpoly_coeff, Matrix.trace_eq_neg_charpoly_coeff, h]
  · rw [Matrix.det_eq_sign_charpoly_coeff, Matrix.det_eq_sign_charpoly_coeff, h]

/-- After aligning a member with distinct eigenvalues, its polarization
identifies both diagonal entries and the off-diagonal product. -/
theorem entries_of_charpoly_eq_splitShift (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (h : A.charpoly = B.charpoly)
    (hshift : (splitDiagonal + A).charpoly = (splitDiagonal + B).charpoly) :
    A 0 0 = B 0 0 ∧ A 1 1 = B 1 1 ∧ A 0 1 * A 1 0 = B 0 1 * B 1 0 := by
  obtain ⟨ht, hd⟩ := trace_det_of_charpoly_eq A B h
  have hs := (trace_det_of_charpoly_eq _ _ hshift).2
  simp only [Matrix.trace_fin_two] at ht
  simp only [Matrix.det_fin_two] at hd
  norm_num [Matrix.det_fin_two, splitDiagonal] at hs
  have h₀ : A 0 0 = B 0 0 := by linear_combination (ht - hs + hd) / 2
  have h₁ : A 1 1 = B 1 1 := by linear_combination ht - h₀
  refine ⟨h₀, h₁, ?_⟩
  rw [h₀, h₁] at hd
  linear_combination -hd

/-- An explicit change of frame symmetrizes a two-by-two matrix after
choosing the square root of its off-diagonal product. -/
theorem right_diagonal_symmetrizer (A : Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ)
    (hs : s ^ 2 = A 0 1 * A 1 0) :
    A * !![A 0 1, 0; 0, s] =
      !![A 0 1, 0; 0, s] * !![A 0 0, s; s, A 1 1] := by
  ext i j
  cases i using fin2_rec <;> cases j using fin2_rec <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ]
  · ring
  · simpa only [pow_two, mul_comm] using hs.symm
  · ring

/-- Simultaneous normalization of an aligned pair. The frame changes are
explicit diagonal matrices, preserve `splitDiagonal`, and produce the same
symmetric third member. No orthogonal-group classification is assumed. -/
theorem simultaneous_symmetrize_pair (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (h : A.charpoly = B.charpoly)
    (hshift : (splitDiagonal + A).charpoly = (splitDiagonal + B).charpoly)
    (hupper : A 0 1 ≠ 0) (hlower : A 1 0 ≠ 0) :
    ∃ P Q S : Matrix (Fin 2) (Fin 2) ℂ,
      IsUnit P.det ∧ IsUnit Q.det ∧ S.transpose = S ∧
      A * P = P * S ∧ B * Q = Q * S ∧
      splitDiagonal * P = P * splitDiagonal ∧
      splitDiagonal * Q = Q * splitDiagonal := by
  obtain ⟨h₀, h₁, hprod⟩ := entries_of_charpoly_eq_splitShift A B h hshift
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (A 0 1 * A 1 0) zero_lt_two
  have hs0 : s ≠ 0 := by
    intro hz
    exact mul_ne_zero hupper hlower (by simpa [hz] using hs.symm)
  have hf0 : B 0 1 ≠ 0 := by
    intro hf
    exact mul_ne_zero hupper hlower (by simpa [hf] using hprod)
  refine ⟨!![A 0 1, 0; 0, s], !![B 0 1, 0; 0, s], !![B 0 0, s; s, B 1 1],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply isUnit_iff_ne_zero.mpr
    simpa [Matrix.det_fin_two] using mul_ne_zero hupper hs0
  · apply isUnit_iff_ne_zero.mpr
    simpa [Matrix.det_fin_two] using mul_ne_zero hf0 hs0
  · ext i j
    cases i using fin2_rec <;> cases j using fin2_rec <;> rfl
  · simpa only [h₀, h₁] using right_diagonal_symmetrizer A s hs
  · exact right_diagonal_symmetrizer B s (hs.trans hprod)
  · ext i j
    cases i using fin2_rec <;> cases j using fin2_rec <;>
      simp [splitDiagonal, Matrix.mul_apply, Fin.sum_univ_succ]
  · ext i j
    cases i using fin2_rec <;> cases j using fin2_rec <;>
      simp [splitDiagonal, Matrix.mul_apply, Fin.sum_univ_succ]

end Maxrank444.Step1Closure.EqualBlock
