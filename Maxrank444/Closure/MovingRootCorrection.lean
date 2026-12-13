module

public import Maxrank444.Closure.MovingRootCoefficientTest
public import Maxrank444.Closure.MovingProductEigenline
public import Maxrank444.Closure.NormalizedRootBridge
public import Maxrank444.Closure.CoefficientCyclicModel

/-!
# Pointwise moving-root correction

This is the algebraic bridge after (11) in §5 of
`docs/research/step1_omega_pfaffian.md`. The additional input is the
dimension of the product of the transported skew kernel and its orthogonal
plane. A single failed coefficient test does not supply this dimension:
the finite-lift and hyperplane argument preceding (11) is still needed.
No selection along a pencil is performed here.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.MovingRootCorrection

open Step1Closure
open Step1Closure.CoefficientCyclicModel
open scoped Matrix

/-- Orthogonality annihilates the entire span of products, not just its
decomposable elements. -/
theorem functional_zero_on_product (M ω : AssemblyMatrix) (C : Model M)
    (hself : ω * M = M.transpose * ω) (K U : Submodule ℂ AssemblyVector)
    (horth : ∀ x ∈ K, ∀ y ∈ U, x ⬝ᵥ ω.mulVec y = 0)
    (v : AdjoinRoot C.m) (hv : v ∈ C.plane K * C.plane U) :
    C.functional ω v = 0 := by
  exact Submodule.mul_induction_on hv
    (fun x hx y hy ↦ (C.form_eq_multiplication ω hself x y).symm.trans
      ((C.form_apply ω x y).trans
        (horth _ ((C.mem_plane_iff K x).mp hx) _ ((C.mem_plane_iff U y).mp hy))))
    (fun x y hx hy ↦ (map_add (C.functional ω) x y).trans
      ((congrArg₂ (· + ·) hx hy).trans (add_zero 0)))

/-- A nonzero product annihilated by a nondegenerate multiplication pairing
cannot be an ideal. Thus nonideality need not be assumed separately. -/
theorem product_line_not_ideal (M ω : AssemblyMatrix) (C : Model M)
    (hdet : ω.det ≠ 0) (hself : ω * M = M.transpose * ω)
    (K U : Submodule ℂ AssemblyVector)
    (horth : ∀ x ∈ K, ∀ y ∈ U, x ⬝ᵥ ω.mulVec y = 0)
    (hprod : Module.finrank ℂ (C.plane K * C.plane U) = 1) :
    ¬ ∃ I : Ideal (AdjoinRoot C.m),
      I.restrictScalars ℂ = C.plane K * C.plane U := by
  exact fun ⟨I, hI⟩ ↦
    have hbot : I.restrictScalars ℂ = ⊥ :=
      le_antisymm
        (fun v hv ↦ (Submodule.mem_bot ℂ).mpr
          (C.multiplication_nondegenerate ω hdet hself v (fun w ↦
            functional_zero_on_product M ω C hself K U horth (v * w)
              (hI ▸ I.mul_mem_right w hv)))) bot_le
    have hz : Module.finrank ℂ (C.plane K * C.plane U) = 0 :=
      (congrArg (fun P : Submodule ℂ (AdjoinRoot C.m) ↦ Module.finrank ℂ P)
        (hI.symm.trans hbot)).trans (finrank_bot ℂ _)
    Nat.one_ne_zero (hprod.symm.trans hz)

/-- Transport the quartic product-plane theorem back to the original matrix
coordinates. The output vector is nonzero and belongs to the specified plane. -/
theorem eigenvector_of_product_line (M : AssemblyMatrix) (C : Model M)
    (K U : Submodule ℂ AssemblyVector)
    (hK : Module.finrank ℂ K = 2) (hU : Module.finrank ℂ U = 2)
    (hprod : Module.finrank ℂ (C.plane K * C.plane U) = 1)
    (hnot : ¬ ∃ I : Ideal (AdjoinRoot C.m),
      I.restrictScalars ℂ = C.plane K * C.plane U) :
    ∃ (μ : ℂ) (v : AssemblyVector),
      v ∈ K ∧ v ≠ 0 ∧ M.mulVec v = μ • v := by
  exact (MovingProductEigenline.quartic_product_contains_eigenvector C.m C.monic
    C.degree (C.plane K) (C.plane U)
    ((C.plane_finrank K).trans hK) ((C.plane_finrank U).trans hU) hprod hnot).elim
    (fun μ hμ ↦ hμ.elim fun v hv ↦
      ⟨μ, C.e.symm v, (C.mem_plane_iff K v).mp hv.1,
        fun hz ↦ hv.2.1 (C.e.symm.injective (hz.trans (map_zero C.e.symm).symm)),
        C.e.injective (by simpa only [C.intertwines, C.e.apply_symm_apply,
          map_smul] using hv.2.2)⟩)

/-- The product-line criterion for an actual rank-two lift. Its image and
kernel are the two planes occurring in (11). -/
theorem rankTwo_kernel_contains_eigenvector (M ω B : AssemblyMatrix) (C : Model M)
    (hdet : ω.det ≠ 0) (hself : ω * M = M.transpose * ω) (hB : B.rank = 2)
    (horth : ∀ x ∈ LinearMap.ker B.mulVecLin, ∀ y : AssemblyVector,
      x ⬝ᵥ (ω * B).mulVec y = 0)
    (hprod : Module.finrank ℂ
      (C.plane (LinearMap.ker B.mulVecLin) *
        C.plane (LinearMap.range B.mulVecLin)) = 1) :
    ∃ (μ : ℂ) (v : AssemblyVector),
      B.mulVec v = 0 ∧ v ≠ 0 ∧ M.mulVec v = μ • v := by
  exact eigenvector_of_product_line M C
    (LinearMap.ker B.mulVecLin) (LinearMap.range B.mulVecLin)
    (MovingRootCoefficientTest.kernel_finrank_two B hB) hB hprod
    (product_line_not_ideal M ω C hdet hself _ _
      (fun x hx y ⟨z, hz⟩ ↦
        (congrArg (fun w : AssemblyVector ↦ x ⬝ᵥ ω.mulVec w) hz).symm.trans
          ((congrArg (fun w : AssemblyVector ↦ x ⬝ᵥ w)
            (Matrix.mulVec_mulVec z ω B)).trans (horth x hx z))) hprod)

/-- The eigenvalue of the original root representative is explicit. -/
theorem affine_eigenvalue (M A B : AssemblyMatrix) (α β μ : ℂ)
    (v : AssemblyVector) (hA : A = α • 1 + β • M + B)
    (hB : B.mulVec v = 0) (hM : M.mulVec v = μ • v) :
    A.mulVec v = (α + β * μ) • v := by
  simp only [hA, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    hB, hM, add_zero, smul_smul, add_smul]

/-- Pointwise moving-root bridge for a fixed cyclic model. The sole extra
product-space input is `hprod`: the skew kernel times its orthogonal plane
is a line. In §5 this comes from choosing one lift on a root hyperplane
and then excluding the zero product. It is not inferred from `hno` here.

The result records an actual slice combination for the corrected matrix,
its rank and both planes, and a nonzero common eigenvector of `M` and the
root representative. These are pointwise inputs for a later finite cover.
-/
theorem correction_of_failed_test (helim : Gap_CoefficientElimination)
    (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (c a d : AssemblyVector) (ω : AssemblyMatrix) (hc : AssemblyCyclicData T c ω)
    (C : Model (assemblyCombination T c))
    (hrank : (assemblySkewFor ω (assemblyCombination T a)).rank = 2)
    (hroot : assemblyPfaffian (assemblySkewFor ω (assemblyCombination T a)) = 0)
    (hlinear : assemblyPfaffianLinear
      (assemblySkewFor ω (assemblyCombination T a))
      (assemblySkewFor ω (assemblyCombination T d)) = 0)
    (htransverse : assemblyPfaffian (assemblySkewFor ω (assemblyCombination T d)) ≠ 0)
    (hno : ¬ AssemblyCoefficientTest (assemblyCombination T c) ω
      (assemblyCombination T a) (assemblyCombination T d))
    (hprod : Module.finrank ℂ
      (C.plane (LinearMap.ker (assemblySkewFor ω (assemblyCombination T a)).mulVecLin) *
        C.plane (ω.toBilin'.orthogonal
          (LinearMap.ker (assemblySkewFor ω (assemblyCombination T a)).mulVecLin))) = 1) :
    ∃ (α β : ℂ) (B : AssemblyMatrix),
      assemblyCombination T (a - (α • Pi.single 0 1 + β • c)) = B ∧
      assemblyCombination T a = α • 1 + β • assemblyCombination T c + B ∧
      B.rank = 2 ∧
      LinearMap.ker B.mulVecLin =
        LinearMap.ker (assemblySkewFor ω (assemblyCombination T a)).mulVecLin ∧
      LinearMap.range B.mulVecLin = ω.toBilin'.orthogonal
        (LinearMap.ker (assemblySkewFor ω (assemblyCombination T a)).mulVecLin) ∧
      ∃ (μ : ℂ) (v : AssemblyVector), v ≠ 0 ∧ B.mulVec v = 0 ∧
        (assemblyCombination T c).mulVec v = μ • v ∧
        (assemblyCombination T a).mulVec v = (α + β * μ) • v := by
  exact
    let K := LinearMap.ker (assemblySkewFor ω (assemblyCombination T a)).mulVecLin
    have hdim : Module.finrank ℂ K = 2 :=
      MovingRootCoefficientTest.kernel_finrank_two _ hrank
    have hvan : CoefficientVanishes (assemblyCombination T c) ω (assemblyCombination T a) K :=
      coefficientVanishes_of_failed_test (assemblyCombination T c) ω
        (assemblyCombination T a) (assemblyCombination T d) K hc.1 hc.2.1
        hc.2.2.1 hc.2.2.2 hdim (fun _ hx ↦ hx)
        hrank hroot hlinear htransverse hno
    match MovingRootCoefficientTest.rankTwo_lift_of_vanishing
      helim T hT c a ω hc hrank hvan with
    | ⟨α, β, B, hA, hB, hker, horth⟩ =>
      have hrange : LinearMap.range B.mulVecLin = ω.toBilin'.orthogonal K :=
        MovingRootCoefficientTest.range_eq_orthogonal ω B hc.2.2.1 hB K hdim
          (fun x hx y ↦ horth x (hker.symm ▸ hx) y)
      have hspace : C.plane (LinearMap.ker B.mulVecLin) *
          C.plane (LinearMap.range B.mulVecLin) =
          C.plane K * C.plane (ω.toBilin'.orthogonal K) :=
        congrArg₂ (fun P Q : Submodule ℂ AssemblyVector ↦ C.plane P * C.plane Q)
          hker hrange
      have hpB : Module.finrank ℂ
          (C.plane (LinearMap.ker B.mulVecLin) *
            C.plane (LinearMap.range B.mulVecLin)) = 1 :=
        (congrArg (fun P : Submodule ℂ (AdjoinRoot C.m) ↦ Module.finrank ℂ P)
          hspace).trans hprod
      have hcorrection : assemblyCombination T (a - (α • Pi.single 0 1 + β • c)) = B :=
        (MovingRootCoefficientTest.corrected_combination T hT.1 c a α β).trans
          (by rw [hA, add_sub_cancel_left])
      match rankTwo_kernel_contains_eigenvector (assemblyCombination T c) ω B C
        hc.2.2.1 hc.2.2.2 hB horth hpB with
      | ⟨μ, v, hv, hv₀, hMv⟩ =>
        ⟨α, β, B, hcorrection, hA, hB, hker, hrange, μ, v, hv₀, hv, hMv,
          affine_eigenvalue _ _ B α β μ v hA hv hMv⟩

end Maxrank444.MovingRootCorrection
