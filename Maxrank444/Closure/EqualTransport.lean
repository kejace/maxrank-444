module

public import Maxrank444.Closure.EqualBlock

/-!
# Transport from aligned equal blocks to the six-plus-two certificate

This is the part of Lemma `lem:block` of `docs/paper/maxrank444.tex`
after choosing the aligned block frame. See Step 1 §1.2 and its Part A
audit. The frame extraction is separate: here the diagonal slices are
already `1`, `splitDiagonal`, a third member, and zero.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step1Closure.EqualTransport

open scoped BigOperators Matrix
open EqualBlock

@[elab_as_elim]
private lemma fin2_rec {motive : Fin 2 → Prop} (h0 : motive 0) (h1 : motive 1) : ∀ i, motive i := by
  rintro ⟨_ | _ | n, hn⟩; exacts [h0, h1, by omega]

@[elab_as_elim]
private lemma fin4_rec {motive : Fin 4 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2)
    (h3 : motive 3) : ∀ i, motive i := by
  rintro ⟨_ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, by omega]

/-- Multiplication in the fixed upper triangular block coordinates. -/
theorem blockUpper_mul (X Y Z U V W : Matrix (Fin 2) (Fin 2) ℂ) :
    blockUpper X Y Z * blockUpper U V W =
      blockUpper (X * U) (X * V + Y * W) (Z * W) := by
  ext i j
  cases i using fin4_rec <;> cases j using fin4_rec <;>
    simp [blockUpper, Matrix.mul_apply, Fin.sum_univ_succ, add_assoc]

/-- Commuting with the split diagonal forces a change of frame to be diagonal. -/
theorem frame_offDiagonal_zero (P : Matrix (Fin 2) (Fin 2) ℂ)
    (hP : splitDiagonal * P = P * splitDiagonal) : P 0 1 = 0 ∧ P 1 0 = 0 := by
  have h₀ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hP
  have h₁ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) hP
  norm_num [splitDiagonal, Matrix.mul_apply, Fin.sum_univ_succ] at h₀ h₁
  constructor
  · linear_combination h₀ / 2
  · linear_combination -h₁ / 2

/-- The symmetric third slice still spans the off-diagonal coordinate. -/
theorem symmetric_offDiagonal_ne_zero (A P S : Matrix (Fin 2) (Fin 2) ℂ)
    (hP : IsUnit P.det) (hAP : A * P = P * S)
    (hDP : splitDiagonal * P = P * splitDiagonal) (hA : A 0 1 ≠ 0) :
    S 0 1 ≠ 0 := by
  obtain ⟨h₀, h₁⟩ := frame_offDiagonal_zero P hDP
  have hd : P 0 0 * P 1 1 ≠ 0 := by
    simpa [Matrix.det_fin_two, h₀, h₁] using isUnit_iff_ne_zero.mp hP
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hAP
  simp [Matrix.mul_apply, Fin.sum_univ_succ, h₀] at he
  intro hz
  exact mul_ne_zero hA (mul_ne_zero_iff.mp hd).2 (by simpa [hz] using he)

/-- Slice combinations of the certificate use the standard three symmetric coordinates. -/
theorem symmetricTensor_combination
    (Y : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (H : Matrix (Fin 2) (Fin 2) ℂ)
    (r : AssemblyVector) :
    (∑ l, r l • symmetricTensor Y H l) =
      blockUpper !![r 0, r 1; r 1, r 2]
        (r 0 • Y 0 + r 1 • Y 1 + r 2 • Y 2 + r 3 • H)
        !![r 0, r 1; r 1, r 2] := by
  ext i j
  cases i using fin4_rec <;> cases j using fin4_rec <;>
    simp [symmetricTensor, blockUpper, Fin.sum_univ_succ, add_assoc]

/-- The old slices `1,D,S,0` in the certificate's symmetric coordinates. -/
def sliceCoordinates (S : Matrix (Fin 2) (Fin 2) ℂ) : AssemblyMatrix :=
  !![1, 0, 1, 0; 1, 0, -1, 0; S 0 0, S 0 1, S 1 1, 0; 0, 0, 0, 1]

/-- The upper right blocks lifted from the three standard symmetric matrices. -/
def coordinateLifts (S : Matrix (Fin 2) (Fin 2) ℂ)
    (Y : Tensor3 ℂ 2 2 4) : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![(2 : ℂ)⁻¹ • (Y 0 + Y 1),
    (S 0 1)⁻¹ • (Y 2 - S 0 0 • ((2 : ℂ)⁻¹ • (Y 0 + Y 1)) -
      S 1 1 • ((2 : ℂ)⁻¹ • (Y 0 - Y 1))),
    (2 : ℂ)⁻¹ • (Y 0 - Y 1)]

/-- Changing symmetric slice coordinates also changes the arbitrary upper right blocks. -/
theorem coordinateLifts_reconstruct (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hS : S.transpose = S) (hs : S 0 1 ≠ 0) (Y : Tensor3 ℂ 2 2 4) (k : Fin 4) :
    blockUpper (![1, splitDiagonal, S, 0] k) (Y k)
        (![1, splitDiagonal, S, 0] k) =
      ∑ l, sliceCoordinates S k l • symmetricTensor (coordinateLifts S Y) (Y 3) l := by
  rw [symmetricTensor_combination]
  have hs₁₀ : S 1 0 = S 0 1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hS
  have hd : !![sliceCoordinates S k 0, sliceCoordinates S k 1;
      sliceCoordinates S k 1, sliceCoordinates S k 2] =
      ![1, splitDiagonal, S, 0] k := by
    ext i j
    cases k using fin4_rec <;> cases i using fin2_rec <;> cases j using fin2_rec <;>
      simp [sliceCoordinates, splitDiagonal, hs₁₀]
  rw [hd]
  congr 1
  ext i j
  cases k using fin4_rec <;> simp [sliceCoordinates, coordinateLifts] <;> field_simp <;> ring

/-- Undo simultaneous diagonal-block frame changes, retaining the arbitrary off-block. -/
theorem blockUpper_frame (P Q X Y Z S : Matrix (Fin 2) (Fin 2) ℂ)
    (hP : IsUnit P.det) (hQ : IsUnit Q.det)
    (hX : X * P = P * S) (hZ : Z * Q = Q * S) :
    blockUpper X Y Z =
      blockUpper P 0 Q * blockUpper S (P⁻¹ * Y * Q) S * blockUpper P⁻¹ 0 Q⁻¹ := by
  rw [blockUpper_mul, blockUpper_mul]
  simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero]
  rw [← hX, ← hZ, Matrix.mul_nonsing_inv_cancel_right P X hP,
    Matrix.mul_nonsing_inv_cancel_right Q Z hQ]
  congr 1
  simp [← Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP,
    Matrix.mul_nonsing_inv_cancel_right Q Y hQ]

/-- The aligned normalized equal-characteristic-polynomial blocks have rank at most eight.
The two characteristic-polynomial hypotheses and the nonzero off-diagonal entries
are exactly the inputs to `simultaneous_symmetrize_pair`. No frame extraction or
standing-exclusion hypothesis is used here. -/
theorem hasRankLe_of_aligned_slices (T : Tensor3 ℂ 4 4 4)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) (Y : Tensor3 ℂ 2 2 4)
    (hT : ∀ k, T k = blockUpper (![1, splitDiagonal, A, 0] k) (Y k)
      (![1, splitDiagonal, B, 0] k))
    (h : A.charpoly = B.charpoly)
    (hshift : (splitDiagonal + A).charpoly = (splitDiagonal + B).charpoly)
    (hupper : A 0 1 ≠ 0) (hlower : A 1 0 ≠ 0) (hY : (Y 3).det ≠ 0) :
    HasRankLe T 8 := by
  obtain ⟨P, Q, S, hP, hQ, hS, hAP, hBQ, hDP, hDQ⟩ :=
    simultaneous_symmetrize_pair A B h hshift hupper hlower
  have hs : S 0 1 ≠ 0 := symmetric_offDiagonal_ne_zero A P S hP hAP hDP hupper
  let Y' : Tensor3 ℂ 2 2 4 := fun k ↦ P⁻¹ * Y k * Q
  have hY' : (Y' 3).det ≠ 0 := by
    dsimp only [Y']
    rw [Matrix.det_mul, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero (Matrix.isUnit_nonsing_inv_det P hP).ne_zero hY)
      hQ.ne_zero
  have hX (k : Fin 4) : (![1, splitDiagonal, A, 0] k) * P =
      P * (![1, splitDiagonal, S, 0] k) := by
    cases k using fin4_rec
    · simp
    · exact hDP
    · exact hAP
    · simp
  have hZ (k : Fin 4) : (![1, splitDiagonal, B, 0] k) * Q =
      Q * (![1, splitDiagonal, S, 0] k) := by
    cases k using fin4_rec
    · simp
    · exact hDQ
    · exact hBQ
    · simp
  apply hasRankLe_of_normalized_slices T (blockUpper P 0 Q)
    (blockUpper P⁻¹ 0 Q⁻¹) (sliceCoordinates S) (coordinateLifts S Y') (Y' 3) hY'
  intro k
  rw [hT k, ← coordinateLifts_reconstruct S hS hs Y' k]
  exact blockUpper_frame P Q _ _ _ _ hP hQ (hX k) (hZ k)

end Maxrank444.Step1Closure.EqualTransport
