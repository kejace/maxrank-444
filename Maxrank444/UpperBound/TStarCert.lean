module

public import Maxrank444.Foundations.TensorRank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.NormNum
public import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Exact certificates for the all-derogatory tensor and the block construction

The eight rank-one terms are those of `docs/research/step0_audit.md`, §7, independently
checked entrywise over `ℚ` before transport to any characteristic-zero field. The block
certificate follows `docs/research/step1_omega_pfaffian.md`, §1.2: input coordinates are
`X₁₁, X₁₂, X₂₂`, output matrices are flattened by rows, and columns are ordered by
`b, i, j`. All finite certificates are checked by kernel reduction.
-/

@[expose] public section

namespace Maxrank444

/-- The four integral frontal slices `I₄`, `2E₀₀ + E₀₁ - E₁₀`, `E₀₂ + E₃₀`,
and `E₀₃ - E₂₀`. -/
def tstarSlices : Tensor3 ℤ 4 4 4 :=
  ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1],
    !![2, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
    !![0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0],
    !![0, 0, 0, 1; 0, 0, 0, 0; -1, 0, 0, 0; 0, 0, 0, 0]]

/-- The all-derogatory obstruction tensor, with the integral slices cast into `K`. -/
def tstarTensor (K : Type*) [Ring K] : Tensor3 K 4 4 4 :=
  fun k i j ↦ (tstarSlices k i j : K)

/-- Left factors of the eight terms in the exact rational decomposition. -/
def tstarLeft : Fin 8 → Fin 4 → ℚ :=
  ![![-10, 0, -3, 24], ![-12, 0, -9, 0], ![-6, 0, 9, 0], ![1, -1, 0, 0],
    ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

/-- Right factors of the eight terms in the exact rational decomposition. -/
def tstarRight : Fin 8 → Fin 4 → ℚ :=
  ![![1 / 24, 0, 0, 1 / 8], ![-7 / 36, 0, -1 / 6, -1 / 12],
    ![-13 / 72, 0, 1 / 6, -1 / 24], ![1, 1, 0, 0],
    ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

/-- Slice coefficients, one row per rank-one term and one column per frontal slice. -/
def tstarCoeff : Fin 8 → Fin 4 → ℚ :=
  ![![0, 0, 1, 0], ![0, 0, 1, 2 / 3], ![0, 0, 1, 4 / 3], ![0, 1, 0, 0],
    ![1, 1, -3, -3], ![1, 1, 0, 0], ![1, 0, -3, -3], ![1, 0, -3, 0]]

/-- All 64 entries of the rational eight-term decomposition. -/
theorem tstarTensor_decomposition :
    ∀ k i j : Fin 4, tstarTensor ℚ k i j =
      ∑ l : Fin 8, tstarLeft l i * tstarRight l j * tstarCoeff l k := by
  unfold tstarTensor
  decide +kernel

/-- The exact rational certificate works over every characteristic-zero field. -/
theorem tstarTensor_hasRankLe_eight {K : Type*} [Field K] [CharZero K] :
    HasRankLe (tstarTensor K) 8 := by
  refine ⟨fun l i ↦ (tstarLeft l i : K), fun l j ↦ (tstarRight l j : K),
    fun l k ↦ (tstarCoeff l k : K), ?_⟩
  intro k i j
  have h := congrArg (fun q : ℚ ↦ (q : K)) (tstarTensor_decomposition k i j)
  simpa only [tstarTensor, Rat.cast_intCast, Rat.cast_sum, Rat.cast_mul] using h

/-- Inverses of the Vandermonde matrices with rows `(1, i, i²)` for `i = 1..3`
and `i = 4..6`, respectively. -/
def blockInterp : Fin 2 → Matrix (Fin 3) (Fin 3) ℚ :=
  ![!![3, -3, 1; -5 / 2, 4, -3 / 2; 1 / 2, -1, 1 / 2],
    !![15, -24, 10; -11 / 2, 10, -9 / 2; 1 / 2, -1, 1 / 2]]

/-- The Vandermonde matrices whose inverses supply the lift coefficients. -/
def blockVandermonde (b : Fin 2) : Matrix (Fin 3) (Fin 3) ℚ :=
  fun i a ↦ ((1 + 3 * b.val + i.val : ℕ) : ℚ) ^ a.val

theorem blockInterp_mul_vandermonde :
    ∀ b, blockInterp b * blockVandermonde b = 1 := by
  decide +kernel

theorem blockVandermonde_mul_interp :
    ∀ b, blockVandermonde b * blockInterp b = 1 := by
  decide +kernel

/-- The twelve allowed changes from the six rank-one lifts in Step 1, §1.2. -/
def blockCertMat : Matrix (Fin 12) (Fin 12) ℚ :=
  !![3, 0, -3, 0, 1, 0, 15, 0, -24, 0, 10, 0;
      0, 3, 0, -3, 0, 1, 60, 0, -120, 0, 60, 0;
      3, 0, -6, 0, 3, 0, 0, 15, 0, -24, 0, 10;
      0, 3, 0, -6, 0, 3, 0, 60, 0, -120, 0, 60;
      -5 / 2, 0, 4, 0, -3 / 2, 0, -11 / 2, 0, 10, 0, -9 / 2, 0;
      0, -5 / 2, 0, 4, 0, -3 / 2, -22, 0, 50, 0, -27, 0;
      -5 / 2, 0, 8, 0, -9 / 2, 0, 0, -11 / 2, 0, 10, 0, -9 / 2;
      0, -5 / 2, 0, 8, 0, -9 / 2, 0, -22, 0, 50, 0, -27;
      1 / 2, 0, -1, 0, 1 / 2, 0, 1 / 2, 0, -1, 0, 1 / 2, 0;
      0, 1 / 2, 0, -1, 0, 1 / 2, 2, 0, -5, 0, 3, 0;
      1 / 2, 0, -2, 0, 3 / 2, 0, 0, 1 / 2, 0, -1, 0, 1 / 2;
      0, 1 / 2, 0, -2, 0, 3 / 2, 0, 2, 0, -5, 0, 3]

/-- Each column is `U_b[:,i] ⊗ vec(vᵢ eⱼᵀ)` for the first triple, or
`U_b[:,i] ⊗ vec(eⱼ vᵢᵀ)` for the second, where `vᵢ = (1, i)`. -/
theorem blockCertMat_column :
    ∀ (b : Fin 2) (i a : Fin 3) (j x y : Fin 2),
      blockCertMat ⟨4 * a.val + 2 * x.val + y.val, by omega⟩
          ⟨6 * b.val + 2 * i.val + j.val, by omega⟩ =
        blockInterp b a i *
          (if b = 0 then
            (![1, ((1 + 3 * b.val + i.val : ℕ) : ℚ)] x) * (if y = j then 1 else 0)
          else
            (if x = j then 1 else 0) * (![1, ((1 + 3 * b.val + i.val : ℕ) : ℚ)] y)) := by
  decide +kernel

/-- The leading eleven rows and columns. -/
def blockCertLeading : Matrix (Fin 11) (Fin 11) ℚ :=
  blockCertMat.submatrix Fin.castSucc Fin.castSucc

/-- An explicit inverse of the leading `11 × 11` minor. -/
def blockCertLeadingInv : Matrix (Fin 11) (Fin 11) ℚ :=
  !![0, -25 / 426, 23 / 213, 65 / 852, -40 / 213, 0, 1, 25 / 426, 300 / 71, 40 / 213, 253 / 213;
      -1, -169 / 426, -262 / 213, 695 / 852, -2443 / 213, 1, 1, 595 / 426, -3581 / 71,
        2443 / 213, 2443 / 213;
      0, -1 / 426, 35 / 213, 31 / 852, 41 / 213, 0, 1, 1 / 426, 225 / 71, -41 / 213, 385 / 213;
      -2, 98 / 213, -44 / 213, 157 / 426, -1646 / 213, 2, 2, 115 / 213, -1642 / 71, 1646 / 213,
        1646 / 213;
      0, 2 / 213, 25 / 142, 3 / 142, 49 / 213, 0, 1, -2 / 213, 165 / 71, -49 / 213, 590 / 213;
      -3, 127 / 142, 28 / 71, 39 / 284, -663 / 71, 3, 3, 15 / 142, -1803 / 71, 663 / 71, 663 / 71;
      1, 5 / 213, -61 / 426, -13 / 426, 868 / 213, 0, -1, -5 / 213, 1016 / 71, -16 / 213,
        -868 / 213;
      0, -17 / 426, 125 / 426, -41 / 852, -155 / 213, 0, 0, 17 / 426, -435 / 71, 155 / 213,
        155 / 213;
      1, 43 / 426, -14 / 213, -55 / 852, 1219 / 213, 0, -1, -43 / 426, 1685 / 71, -154 / 213,
        -1219 / 213;
      0, -13 / 426, 29 / 213, -23 / 852, -106 / 213, 0, 0, 13 / 426, -270 / 71, 106 / 213,
        106 / 213;
      1, 95 / 426, 4 / 71, -35 / 284, 1643 / 213, 0, -1, -95 / 426, 2481 / 71, -365 / 213,
        -1643 / 213]

/-- Right-inverse certificate, checked in exact rational arithmetic. -/
theorem blockCertLeading_mul_inv : blockCertLeading * blockCertLeadingInv = 1 := by
  decide +kernel

/-- Left-inverse certificate, checked in exact rational arithmetic. -/
theorem blockCertLeading_inv_mul : blockCertLeadingInv * blockCertLeading = 1 := by
  decide +kernel

/-- In particular, the leading minor is nonzero. -/
theorem blockCertLeading_det_ne_zero : blockCertLeading.det ≠ 0 := by
  have h := congrArg Matrix.det blockCertLeading_mul_inv
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact left_ne_zero_of_mul_eq_one h

/-- The explicit left-null functional, written as a `3 × 4` matrix. -/
def blockNullMat : Matrix (Fin 3) (Fin 4) ℚ :=
  !![71, -21, -21, 6; 231, -71, -71, 21; 731, -231, -231, 71]

/-- Row flattening of the left-null functional. -/
def blockNullVec : Fin 12 → ℚ :=
  fun r ↦ blockNullMat ⟨r.val / 4, by omega⟩ ⟨r.val % 4, by omega⟩

/-- The null functional kills each of the twelve allowed lift columns. -/
theorem blockNullVec_mul : Matrix.vecMul blockNullVec blockCertMat = 0 := by
  decide +kernel

/-- The minor obtained by deleting the third column (one-based numbering). -/
def blockNullMinor : Matrix (Fin 3) (Fin 3) ℚ :=
  blockNullMat.submatrix id ![0, 1, 3]

/-- The null functional has full row rank: its displayed minor has determinant `-200`. -/
theorem blockNullMinor_det : blockNullMinor.det = -200 := by
  rw [Matrix.det_fin_three]
  norm_num [blockNullMinor, blockNullMat, Matrix.submatrix]

theorem blockNullMinor_det_ne_zero : blockNullMinor.det ≠ 0 := by
  rw [blockNullMinor_det]
  norm_num

/-- Both certificates for the block construction, packaged together. -/
theorem blockCert_certificate :
    blockCertLeading * blockCertLeadingInv = 1 ∧
      Matrix.vecMul blockNullVec blockCertMat = 0 ∧ blockNullMinor.det = -200 :=
  ⟨blockCertLeading_mul_inv, blockNullVec_mul, blockNullMinor_det⟩

/-- The leading inverse certificate also holds after casting to any characteristic-zero field. -/
theorem blockCertLeading_cast_mul_inv {K : Type*} [Field K] [CharZero K] :
    (blockCertLeading.map fun q ↦ (q : K)) *
      (blockCertLeadingInv.map fun q ↦ (q : K)) = 1 := by
  simpa only [map_mul, map_one, RingHom.mapMatrix_apply, Rat.coe_castHom] using
    congrArg (Rat.castHom K).mapMatrix blockCertLeading_mul_inv

/-- The leading minor remains nonzero over every characteristic-zero field. -/
theorem blockCertLeading_cast_det_ne_zero {K : Type*} [Field K] [CharZero K] :
    (blockCertLeading.map fun q ↦ (q : K)).det ≠ 0 := by
  have h := congrArg Matrix.det (blockCertLeading_cast_mul_inv (K := K))
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact left_ne_zero_of_mul_eq_one h

/-- The same null functional kills all columns over any characteristic-zero field. -/
theorem blockNullVec_cast_mul {K : Type*} [Field K] [CharZero K] :
    Matrix.vecMul (fun r ↦ (blockNullVec r : K)) (blockCertMat.map fun q ↦ (q : K)) = 0 := by
  funext j
  have h := congrArg (fun v : Fin 12 → ℚ ↦ (v j : K)) blockNullVec_mul
  simpa only [Matrix.vecMul, dotProduct, Rat.cast_sum, Rat.cast_mul, Matrix.map_apply,
    Pi.zero_apply, Rat.cast_zero] using h

/-- The displayed null-functional minor has the same determinant after casting. -/
theorem blockNullMinor_cast_det {K : Type*} [Field K] [CharZero K] :
    (blockNullMinor.map fun q ↦ (q : K)).det = -200 := by
  rw [← Rat.cast_det, blockNullMinor_det]
  norm_num

theorem blockNullMinor_cast_det_ne_zero {K : Type*} [Field K] [CharZero K] :
    (blockNullMinor.map fun q ↦ (q : K)).det ≠ 0 := by
  rw [blockNullMinor_cast_det]
  norm_num

private theorem blockLift_diag_cert :
    ∀ (b : Fin 2) (a : Fin 3) (i j : Fin 2),
      (∑ m : Fin 3,
        (![1, ((1 + 3 * b.val + m.val : ℕ) : ℚ)] i) *
        (![1, ((1 + 3 * b.val + m.val : ℕ) : ℚ)] j) *
        blockInterp b a m) =
        (if a.val = i.val + j.val then 1 else 0) := by
  decide +kernel

private theorem blockLift_upperRight_cert :
    ∀ (a : Fin 3) (i j : Fin 2) (m : Fin 3) (p : Fin 2),
      blockCertMat ⟨4 * a.val + 2 * i.val + j.val, by omega⟩
          ⟨2 * m.val + p.val, by omega⟩ =
        (![1, ((1 + m.val : ℕ) : ℚ)] i) * (if p = j then 1 else 0) * blockInterp 0 a m ∧
      blockCertMat ⟨4 * a.val + 2 * i.val + j.val, by omega⟩
          ⟨6 + 2 * m.val + p.val, by omega⟩ =
        (if p = i then 1 else 0) * (![1, ((4 + m.val : ℕ) : ℚ)] j) * blockInterp 1 a m := by
  decide +kernel

/-- Exact six-term decomposition realizing any parameter vector `x : Fin 12 → K` through
`blockCertMat`, proved symbolically from the `ℚ` kernel certificates above. -/
theorem blockCert_six_lifts {K : Type*} [Field K] [CharZero K] (x : Fin 12 → K) :
    HasRankLe
      (fun (k i j : Fin 4) ↦
        if hk : k.val < 3 then
          if hi : i.val < 2 then
            if hj : j.val < 2 then
              if k.val = i.val + j.val then (1 : K) else 0
            else
              (blockCertMat.map (fun q ↦ (q : K))).mulVec x
                ⟨4 * k.val + 2 * i.val + (j.val - 2), by omega⟩
          else
            if _hj : j.val < 2 then 0
            else if k.val = (i.val - 2) + (j.val - 2) then (1 : K) else 0
        else 0) 6 := by
  let u : Fin 6 → Fin 4 → K := fun l i ↦
    if hl : l.val < 3 then
      if hi : i.val < 2 then ((![1, ((1 + l.val : ℕ) : ℚ)] ⟨i.val, hi⟩ : ℚ) : K) else 0
    else
      if hi : i.val < 2 then x ⟨6 + 2 * (l.val - 3) + i.val, by omega⟩
      else ((![1, ((4 + (l.val - 3) : ℕ) : ℚ)] ⟨i.val - 2, by omega⟩ : ℚ) : K)
  let v : Fin 6 → Fin 4 → K := fun l j ↦
    if hl : l.val < 3 then
      if hj : j.val < 2 then ((![1, ((1 + l.val : ℕ) : ℚ)] ⟨j.val, hj⟩ : ℚ) : K)
      else x ⟨2 * l.val + (j.val - 2), by omega⟩
    else
      if hj : j.val < 2 then 0
      else ((![1, ((4 + (l.val - 3) : ℕ) : ℚ)] ⟨j.val - 2, by omega⟩ : ℚ) : K)
  let w : Fin 6 → Fin 4 → K := fun l k ↦
    if hk : k.val < 3 then
      if hl : l.val < 3 then (blockInterp 0 ⟨k.val, hk⟩ ⟨l.val, hl⟩ : K)
      else (blockInterp 1 ⟨k.val, hk⟩ ⟨l.val - 3, by omega⟩ : K)
    else 0
  refine ⟨u, v, w, fun k i j ↦ ?_⟩
  by_cases hk : k.val < 3
  · have hsplit (f : Fin 6 → K) :
        (∑ l : Fin 6, f l) =
          (∑ m : Fin 3, f ⟨m.val, by omega⟩) +
          (∑ m : Fin 3, f ⟨m.val + 3, by omega⟩) := by
      simp [Fin.sum_univ_succ]
      ring
    rw [hsplit]
    by_cases hi : i.val < 2
    · by_cases hj : j.val < 2
      · have h0 := congrArg (fun q : ℚ ↦ (q : K))
          (blockLift_diag_cert 0 ⟨k.val, hk⟩ ⟨i.val, hi⟩ ⟨j.val, hj⟩)
        rw [Rat.cast_sum, apply_ite (fun q : ℚ ↦ (q : K)), Rat.cast_one, Rat.cast_zero] at h0
        have hright : (∑ m : Fin 3, u ⟨m.val + 3, by omega⟩ i *
            v ⟨m.val + 3, by omega⟩ j * w ⟨m.val + 3, by omega⟩ k) = 0 :=
          Finset.sum_eq_zero fun m _ ↦ by
            have hv0 : v ⟨m.val + 3, by omega⟩ j = 0 := by
              dsimp only [v]; rw [dite_eq_right (by omega), dite_eq_left hj]
            simp [hv0]
        rw [hright, add_zero]
        simp only [hk, hi, hj, dite_true]
        rw [← h0]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [u, v, w, hk, hi, hj, m.isLt, dite_true, Rat.cast_mul, Fin.val_zero,
          Nat.mul_zero, add_zero]
      · simp only [hk, hi, hj, dite_true, dite_false]
        let a : Fin 3 := ⟨k.val, hk⟩
        let i' : Fin 2 := ⟨i.val, hi⟩
        let j' : Fin 2 := ⟨j.val - 2, by omega⟩
        let r : Fin 12 := ⟨4 * a.val + 2 * i'.val + j'.val, by omega⟩
        change ∑ c : Fin 12, (blockCertMat r c : K) * x c = _
        have h12 (g : Fin 12 → K) :
            (∑ c : Fin 12, g c) =
              (∑ m : Fin 3, ∑ p : Fin 2, g ⟨2 * m.val + p.val, by omega⟩) +
              (∑ m : Fin 3, ∑ p : Fin 2, g ⟨6 + 2 * m.val + p.val, by omega⟩) := by
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
          change g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + (g 7 + (g 8 + (g 9 + (g 10 + g 11)))))))))) =
            ((g 0 + g 1) + ((g 2 + g 3) + (g 4 + g 5))) +
            ((g 6 + g 7) + ((g 8 + g 9) + (g 10 + g 11)))
          ring
        rw [h12]
        congr 1
        · refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hp (p : Fin 2) : (blockCertMat r ⟨2 * m.val + p.val, by omega⟩ : K) =
              ((![1, ((1 + m.val : ℕ) : ℚ)] i' : ℚ) : K) * (if p = j' then 1 else 0) *
                (blockInterp 0 a m : K) := by
            have hq := congrArg (fun q : ℚ ↦ (q : K)) (blockLift_upperRight_cert a i' j' m p).1
            rw [Rat.cast_mul, Rat.cast_mul, apply_ite (fun q : ℚ ↦ (q : K)),
              Rat.cast_one, Rat.cast_zero] at hq
            exact hq
          have hsum2 : (∑ p : Fin 2, (blockCertMat r ⟨2 * m.val + p.val, by omega⟩ : K) *
              x ⟨2 * m.val + p.val, by omega⟩) =
              ((![1, ((1 + m.val : ℕ) : ℚ)] i' : ℚ) : K) * x ⟨2 * m.val + j'.val, by omega⟩ *
                (blockInterp 0 a m : K) := by
            simp only [hp]
            rw [Finset.sum_eq_single j']
            · simp; ring
            · intro p _ hpj; simp [hpj]
            · intro h; exact absurd (Finset.mem_univ j') h
          rw [hsum2]
          simp only [u, v, w, hk, hi, hj, m.isLt, dite_true, dite_false, a, i', j']
        · refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hp (p : Fin 2) : (blockCertMat r ⟨6 + 2 * m.val + p.val, by omega⟩ : K) =
              (if p = i' then 1 else 0) * ((![1, ((4 + m.val : ℕ) : ℚ)] j' : ℚ) : K) *
                (blockInterp 1 a m : K) := by
            have hq := congrArg (fun q : ℚ ↦ (q : K)) (blockLift_upperRight_cert a i' j' m p).2
            rw [Rat.cast_mul, Rat.cast_mul, apply_ite (fun q : ℚ ↦ (q : K)),
              Rat.cast_one, Rat.cast_zero] at hq
            exact hq
          have hsum2 : (∑ p : Fin 2, (blockCertMat r ⟨6 + 2 * m.val + p.val, by omega⟩ : K) *
              x ⟨6 + 2 * m.val + p.val, by omega⟩) =
              x ⟨6 + 2 * m.val + i'.val, by omega⟩ *
                ((![1, ((4 + m.val : ℕ) : ℚ)] j' : ℚ) : K) * (blockInterp 1 a m : K) := by
            simp only [hp]
            rw [Finset.sum_eq_single i']
            · simp; ring
            · intro p _ hpi; simp [hpi]
            · intro h; exact absurd (Finset.mem_univ i') h
          rw [hsum2]
          simp only [u, v, w, hk, hi, hj, show ¬ m.val + 3 < 3 by omega,
            dite_true, dite_false, Nat.add_sub_cancel, a, i', j']
    · by_cases hj : j.val < 2
      · simp only [hk, hi, hj, dite_true, dite_false]
        have hleft : (∑ m : Fin 3, u ⟨m.val, by omega⟩ i *
            v ⟨m.val, by omega⟩ j * w ⟨m.val, by omega⟩ k) = 0 :=
          Finset.sum_eq_zero fun m _ ↦ by
            have hu0 : u ⟨m.val, by omega⟩ i = 0 := by
              dsimp only [u]; rw [dite_eq_left m.isLt, dite_eq_right hi]
            simp [hu0]
        have hright : (∑ m : Fin 3, u ⟨m.val + 3, by omega⟩ i *
            v ⟨m.val + 3, by omega⟩ j * w ⟨m.val + 3, by omega⟩ k) = 0 :=
          Finset.sum_eq_zero fun m _ ↦ by
            have hv0 : v ⟨m.val + 3, by omega⟩ j = 0 := by
              dsimp only [v]; rw [dite_eq_right (by omega), dite_eq_left hj]
            simp [hv0]
        rw [hleft, hright, add_zero]
      · have h1 := congrArg (fun q : ℚ ↦ (q : K))
          (blockLift_diag_cert 1 ⟨k.val, hk⟩ ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩)
        rw [Rat.cast_sum, apply_ite (fun q : ℚ ↦ (q : K)), Rat.cast_one, Rat.cast_zero] at h1
        have hleft : (∑ m : Fin 3, u ⟨m.val, by omega⟩ i *
            v ⟨m.val, by omega⟩ j * w ⟨m.val, by omega⟩ k) = 0 :=
          Finset.sum_eq_zero fun m _ ↦ by
            have hu0 : u ⟨m.val, by omega⟩ i = 0 := by
              dsimp only [u]; rw [dite_eq_left m.isLt, dite_eq_right hi]
            simp [hu0]
        rw [hleft, zero_add]
        simp only [hk, hi, hj, dite_true, dite_false]
        rw [← h1]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [u, v, w, hk, hi, hj, show ¬ m.val + 3 < 3 by omega,
          dite_true, dite_false, Nat.add_sub_cancel, Rat.cast_mul, Fin.val_one]
  · simp only [hk, dite_false, w, mul_zero, Finset.sum_const_zero]

end Maxrank444
