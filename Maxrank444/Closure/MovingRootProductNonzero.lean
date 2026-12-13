module

public import Maxrank444.Closure.MovingRootCorrection

/-!
# Nonzero kernel-image product for a moving-root correction

A zero product makes the kernel and image orthogonal for every form
self-adjoint for the cyclic generator. A nonzero skew Pfaffian excludes
this for a rank-two affine correction.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.MovingRootProductNonzero

open Step1Closure Step1Closure.CoefficientCyclicModel
open UpperBound.Step1Pfaffian
open scoped Matrix

/-- A zero transported product annihilates every self-adjoint pairing. -/
theorem pairing_zero_of_product_eq_bot (M ω : AssemblyMatrix) (C : Model M)
    (hself : ω * M = M.transpose * ω) (K U : Submodule ℂ AssemblyVector)
    (hzero : C.plane K * C.plane U = ⊥)
    (x : AssemblyVector) (hx : x ∈ K) (y : AssemblyVector) (hy : y ∈ U) :
    x ⬝ᵥ ω.mulVec y = 0 := by
  exact (C.form_apply_image ω x y).symm.trans
    ((C.form_eq_multiplication ω hself (C.e x) (C.e y)).trans
      ((congrArg (C.functional ω) ((Submodule.mem_bot ℂ).mp
        (hzero ▸ Submodule.mul_mem_mul
          ((C.image_mem_plane K x).mpr hx) ((C.image_mem_plane U y).mpr hy)))).trans
        (map_zero (C.functional ω))))

/-- Symmetry turns kernel-image orthogonality into transpose annihilation. -/
theorem transpose_kills_kernel_of_product_eq_bot (M ω B : AssemblyMatrix)
    (C : Model M) (hsymm : ω.transpose = ω)
    (hself : ω * M = M.transpose * ω)
    (hzero : C.plane (LinearMap.ker B.mulVecLin) *
      C.plane (LinearMap.range B.mulVecLin) = ⊥)
    (x : AssemblyVector) (hx : x ∈ LinearMap.ker B.mulVecLin) :
    B.transpose.mulVec (ω.mulVec x) = 0 := by
  exact dotProduct_eq_zero _ (fun y ↦ calc
    B.transpose.mulVec (ω.mulVec x) ⬝ᵥ y =
        y ⬝ᵥ B.transpose.mulVec (ω.mulVec x) := dotProduct_comm _ _
    _ = ω.mulVec x ⬝ᵥ B.mulVec y :=
      Matrix.dotProduct_transpose_mulVec B y (ω.mulVec x)
    _ = B.mulVec y ⬝ᵥ ω.mulVec x := dotProduct_comm _ _
    _ = x ⬝ᵥ ω.transpose.mulVec (B.mulVec y) :=
      (Matrix.dotProduct_transpose_mulVec ω x (B.mulVec y)).symm
    _ = x ⬝ᵥ ω.mulVec (B.mulVec y) :=
      congrArg (fun W : AssemblyMatrix ↦ x ⬝ᵥ W.mulVec (B.mulVec y)) hsymm
    _ = 0 := pairing_zero_of_product_eq_bot M ω C hself _ _ hzero
      x hx (B.mulVec y) ⟨y, rfl⟩)

/-- A zero kernel-image product forces the skew form to kill the kernel. -/
theorem skew_kills_kernel_of_product_eq_bot (M ω B : AssemblyMatrix)
    (C : Model M) (hsymm : ω.transpose = ω)
    (hself : ω * M = M.transpose * ω)
    (hzero : C.plane (LinearMap.ker B.mulVecLin) *
      C.plane (LinearMap.range B.mulVecLin) = ⊥)
    (x : AssemblyVector) (hx : x ∈ LinearMap.ker B.mulVecLin) :
    (assemblySkewFor ω B).mulVec x = 0 := by
  simpa only [assemblySkewFor, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
    show B.mulVec x = 0 from hx, Matrix.mulVec_zero, sub_zero, zero_sub, neg_zero]
    using congrArg Neg.neg
      (transpose_kills_kernel_of_product_eq_bot M ω B C hsymm hself hzero x hx)

/-- A nonzero skew Pfaffian excludes a zero product for a rank-two matrix. -/
theorem product_ne_bot_of_pfaffian_ne_zero (M ω B : AssemblyMatrix)
    (C : Model M) (hsymm : ω.transpose = ω)
    (hself : ω * M = M.transpose * ω) (hB : B.rank = 2)
    (hpf : assemblyPfaffian (assemblySkewFor ω B) ≠ 0) :
    C.plane (LinearMap.ker B.mulVecLin) *
      C.plane (LinearMap.range B.mulVecLin) ≠ ⊥ := by
  exact fun hzero ↦
    have hdet : (assemblySkewFor ω B).det ≠ 0 :=
      (det_eq_pf4_sq _ (Ω_transpose ω B hsymm)).trans_ne (pow_ne_zero 2 hpf)
    have hinj : Function.Injective (assemblySkewFor ω B).mulVec :=
      Matrix.mulVec_injective_of_isUnit
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
    have hker : LinearMap.ker B.mulVecLin = ⊥ :=
      le_antisymm (fun x hx ↦ (Submodule.mem_bot ℂ).mpr
        (hinj ((skew_kills_kernel_of_product_eq_bot M ω B C hsymm hself hzero x hx).trans
          (Matrix.mulVec_zero _).symm))) bot_le
    have hdim : Module.finrank ℂ (LinearMap.ker B.mulVecLin) = 2 :=
      MovingRootCoefficientTest.kernel_finrank_two B hB
    Nat.succ_ne_zero 1 (hdim.symm.trans
      ((congrArg (fun K : Submodule ℂ AssemblyVector ↦ Module.finrank ℂ K) hker).trans
        (finrank_bot ℂ AssemblyVector)))

/-- The nonzero product has nonzero dimension in the finite cyclic model. -/
theorem product_finrank_ne_zero_of_pfaffian_ne_zero (M ω B : AssemblyMatrix)
    (C : Model M) (hsymm : ω.transpose = ω)
    (hself : ω * M = M.transpose * ω) (hB : B.rank = 2)
    (hpf : assemblyPfaffian (assemblySkewFor ω B) ≠ 0) :
    Module.finrank ℂ (C.plane (LinearMap.ker B.mulVecLin) *
      C.plane (LinearMap.range B.mulVecLin)) ≠ 0 := by
  exact
    letI : Module.Finite ℂ (AdjoinRoot C.m) := C.e.finiteDimensional
    fun hzero ↦ product_ne_bot_of_pfaffian_ne_zero M ω B C hsymm hself hB hpf
      (Submodule.finrank_eq_zero.mp hzero)

/-- Removing an affine member of the cyclic pencil preserves the skew. -/
theorem skew_affine_correction (M ω A B : AssemblyMatrix) (α β : ℂ)
    (hself : ω * M = M.transpose * ω)
    (hBdef : B = A - (α • 1 + β • M)) :
    assemblySkewFor ω B = assemblySkewFor ω A := by
  exact (Ω_add_affine ω M B hself α β).symm.trans
    (congrArg (Ω ω)
      ((congrArg (fun D : AssemblyMatrix ↦ D + (α • 1 + β • M)) hBdef).trans
        (sub_add_cancel A (α • 1 + β • M))))

/-- A rank-two affine correction has nonzero kernel-image product dimension
whenever the original representative has a nonzero skew Pfaffian. -/
theorem product_finrank_ne_zero (M A B : AssemblyMatrix) (C : Model M)
    (α β : ℂ) (hBdef : B = A - (α • 1 + β • M)) (hB : B.rank = 2)
    (ω : AssemblyMatrix) (hsymm : ω.transpose = ω)
    (hself : ω * M = M.transpose * ω)
    (hpf : assemblyPfaffian (assemblySkewFor ω A) ≠ 0) :
    Module.finrank ℂ (C.plane (LinearMap.ker B.mulVecLin) *
      C.plane (LinearMap.range B.mulVecLin)) ≠ 0 := by
  exact product_finrank_ne_zero_of_pfaffian_ne_zero M ω B C hsymm hself hB
    ((congrArg assemblyPfaffian (skew_affine_correction M ω A B α β hself hBdef)).trans_ne hpf)

/-- Existential-witness interface: one symmetric self-adjoint form with
nonzero skew Pfaffian suffices. -/
theorem product_finrank_ne_zero_of_exists_symmetrizer
    (M A B : AssemblyMatrix) (C : Model M) (α β : ℂ)
    (hBdef : B = A - (α • 1 + β • M)) (hB : B.rank = 2)
    (hω : ∃ ω : AssemblyMatrix, ω.transpose = ω ∧
      ω * M = M.transpose * ω ∧ assemblyPfaffian (assemblySkewFor ω A) ≠ 0) :
    Module.finrank ℂ (C.plane (LinearMap.ker B.mulVecLin) *
      C.plane (LinearMap.range B.mulVecLin)) ≠ 0 := by
  exact hω.elim (fun ω hω ↦
    product_finrank_ne_zero M A B C α β hBdef hB ω hω.1 hω.2.1 hω.2.2)

end Maxrank444.MovingRootProductNonzero
