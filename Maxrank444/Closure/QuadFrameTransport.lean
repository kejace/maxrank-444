module

public import Maxrank444.Closure.QuadBlock

/-!
# Transport to the invariant-plane block frame

The coordinate extraction in §4.1 of `docs/research/step3_final_closure.md`,
checked in §4 of `docs/research/step3_audit.md`. The determinant product is
recorded before any factorization into the two quadratic determinants.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.QuadFrameTransport

open scoped BigOperators

/-- Slice combinations in a fixed similarity frame depend linearly on the coefficients. -/
def frameMap (T : Tensor3 ℂ 4 4 4) (S : AssemblyMatrixˣ) :
    AssemblyVector →ₗ[ℂ] AssemblyMatrix where
  toFun := step3InFrame T S
  map_add' c d := by
    simp only [step3InFrame, assemblyCombination, Pi.add_apply, add_smul,
      Finset.sum_add_distrib, Matrix.mul_add, Matrix.add_mul]
  map_smul' a c := by
    simp only [step3InFrame, assemblyCombination, Pi.smul_apply, smul_eq_mul,
      mul_smul, ← Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- A chosen two-by-two submatrix of the similarity frame, as a linear map. -/
def blockMap (T : Tensor3 ℂ 4 4 4) (S : AssemblyMatrixˣ)
    (r s : Fin 2 → Fin 4) : AssemblyVector →ₗ[ℂ] Step3Matrix2 where
  toFun c := (frameMap T S c).submatrix r s
  map_add' c d := by
    exact congrArg (fun M : AssemblyMatrix ↦ M.submatrix r s) (map_add (frameMap T S) c d)
  map_smul' a c := by
    exact congrArg (fun M : AssemblyMatrix ↦ M.submatrix r s) (map_smul (frameMap T S) a c)

@[simp] theorem frameMap_apply (T : Tensor3 ℂ 4 4 4) (S : AssemblyMatrixˣ)
    (c : AssemblyVector) : frameMap T S c = step3InFrame T S c := rfl

@[simp] theorem blockMap_apply (T : Tensor3 ℂ 4 4 4) (S : AssemblyMatrixˣ)
    (r s : Fin 2 → Fin 4) (c : AssemblyVector) :
    blockMap T S r s c = (frameMap T S c).submatrix r s := rfl

/-- Leading two coordinate indices. -/
def leading (i : Fin 2) : Fin 4 := ⟨i.val, by omega⟩

/-- Trailing two coordinate indices. -/
def trailing (i : Fin 2) : Fin 4 := ⟨i.val + 2, by omega⟩

/-- The explicit upper block triangular matrix used by the radical-corner lemma. -/
def upperBlock (P Z Y : Step3Matrix2) : AssemblyMatrix :=
  !![P 0 0, P 0 1, Y 0 0, Y 0 1;
     P 1 0, P 1 1, Y 1 0, Y 1 1;
     0, 0, Z 0 0, Z 0 1;
     0, 0, Z 1 0, Z 1 1]

/-- Determinant of the explicit triangular block matrix. -/
theorem upperBlock_det (P Z Y : Step3Matrix2) :
    (upperBlock P Z Y).det = P.det * Z.det := by
  rw [Matrix.det_succ_row_zero]
  simp [upperBlock, Matrix.det_fin_three, Matrix.det_fin_two, Fin.sum_univ_succ,
    Matrix.submatrix, Fin.succAbove]
  ring

/-- The zeroth coefficient vector is the identity in every similarity frame. -/
theorem frame_identity (T : Tensor3 ℂ 4 4 4) (S : AssemblyMatrixˣ)
    (hT : T 0 = 1) : frameMap T S (Pi.single 0 1) = 1 := by
  simp only [frameMap_apply, step3InFrame, assemblyCombination, Pi.single_apply, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hT,
    Matrix.mul_one, S.inv_val]

/-- Both diagonal blocks share the identity parameter; the corner vanishes there. -/
theorem block_identity (T : Tensor3 ℂ 4 4 4) (S : AssemblyMatrixˣ)
    (hT : T 0 = 1) :
    blockMap T S leading leading (Pi.single 0 1) = 1 ∧
      blockMap T S trailing trailing (Pi.single 0 1) = 1 ∧
      blockMap T S leading trailing (Pi.single 0 1) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [blockMap_apply, frame_identity T S hT, leading, trailing, Matrix.one_apply]

/-- The zero lower-left block identifies all entries of the matrix in the frame. -/
theorem frame_blocks (T : Tensor3 ℂ 4 4 4) (S : AssemblyMatrixˣ)
    (hzero : ∀ (c : AssemblyVector) (i j : Fin 2),
      step3InFrame T S c ⟨i.val + 2, by omega⟩ ⟨j.val, by omega⟩ = 0)
    (c : AssemblyVector) :
    frameMap T S c = upperBlock (blockMap T S leading leading c)
      (blockMap T S trailing trailing c) (blockMap T S leading trailing c) := by
  have h20 : step3InFrame T S c 2 0 = 0 := hzero c 0 0
  have h21 : step3InFrame T S c 2 1 = 0 := hzero c 0 1
  have h30 : step3InFrame T S c 3 0 = 0 := hzero c 1 0
  have h31 : step3InFrame T S c 3 1 = 0 := hzero c 1 1
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [upperBlock, blockMap_apply, Matrix.submatrix_apply, leading, trailing,
      h20, h21, h30, h31]

/-- Undo the similarity without changing the coefficient parameter. -/
theorem unframe (T : Tensor3 ℂ 4 4 4) (S : AssemblyMatrixˣ) (c : AssemblyVector) :
    assemblyCombination T c = S.val * frameMap T S c * S.inv :=
  calc
    assemblyCombination T c =
        (S.val * S.inv) * assemblyCombination T c * (S.val * S.inv) := by
      simp only [S.val_inv, Matrix.one_mul, Matrix.mul_one]
    _ = S.val * frameMap T S c * S.inv := by
      simp only [frameMap_apply, step3InFrame, Matrix.mul_assoc]

/-- Similarity preserves the determinant before the diagonal factors are separated. -/
theorem frame_det (T : Tensor3 ℂ 4 4 4) (S : AssemblyMatrixˣ) (c : AssemblyVector) :
    (frameMap T S c).det = (assemblyCombination T c).det :=
  Matrix.det_units_conj' S (assemblyCombination T c)

/-- Extract the linear diagonal and corner maps from an invariant plane.
The block equation is in precisely the form used by
`quadBlock_invertible_radical_corner`. Only the determinant product is asserted:
identifying the individual quadratic determinants is a separate step. -/
theorem invariant_frame (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : AssemblyStanding T) (hQ : Step3Quadratic T Q)
    (hinv : Step3InvariantPlane T) :
    ∃ (S : AssemblyMatrixˣ) (P Z Y : AssemblyVector →ₗ[ℂ] Step3Matrix2)
      (e : AssemblyVector),
      e = Pi.single 0 1 ∧ P e = 1 ∧ Z e = 1 ∧ Y e = 0 ∧
      (∀ c, assemblyCombination T c = S.val *
        !![(P c) 0 0, (P c) 0 1, (Y c) 0 0, (Y c) 0 1;
           (P c) 1 0, (P c) 1 1, (Y c) 1 0, (Y c) 1 1;
           0, 0, (Z c) 0 0, (Z c) 0 1;
           0, 0, (Z c) 1 0, (Z c) 1 1] * S.inv) ∧
      ∀ c, (P c).det * (Z c).det = (c ⬝ᵥ Q.mulVec c) ^ 2 :=
  (quadBlock_invariant_frame T hinv).elim fun S hS ↦
    let P := blockMap T S leading leading
    let Z := blockMap T S trailing trailing
    let Y := blockMap T S leading trailing
    let hI := block_identity T S hT.1
    ⟨S, P, Z, Y, Pi.single 0 1, rfl, hI.1, hI.2.1, hI.2.2,
      (fun c ↦ (unframe T S c).trans
        (congrArg (fun M : AssemblyMatrix ↦ S.val * M * S.inv)
          (frame_blocks T S hS c))),
      fun c ↦ calc
        (P c).det * (Z c).det = (upperBlock (P c) (Z c) (Y c)).det :=
          (upperBlock_det (P c) (Z c) (Y c)).symm
        _ = (frameMap T S c).det := congrArg Matrix.det (frame_blocks T S hS c).symm
        _ = (assemblyCombination T c).det := frame_det T S c
        _ = (c ⬝ᵥ Q.mulVec c) ^ 2 := hQ.2.2 c⟩

end Maxrank444.QuadFrameTransport
