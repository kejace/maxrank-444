module

public import Maxrank444.Real.M2CHatDuality
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exact certificates on the imaginary parameter line

Certificate III uses rational frames with denominator fifteen. Certificate II
uses algebraic square roots and independent upper and lower block coefficients.
The realification convention is the interleaved convention of `realify₂`.
-/

@[expose] public section

namespace Maxrank444.Real

open Matrix
open scoped Complex.SMul

/-- The normal form evaluated at arbitrary complex parameters. -/
noncomputable def normalMatrix (f₁ f₂ τ z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![f₁ * z + f₂ * star z, star τ; (τ.im : ℂ), z]

/-- Generators at `(τ,z) = (1,0), (i,0), (0,1), (0,i)`. -/
noncomputable def W_nf (f₁ f₂ : ℂ) : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![normalMatrix f₁ f₂ 1 0, normalMatrix f₁ f₂ Complex.I 0,
    normalMatrix f₁ f₂ 0 1, normalMatrix f₁ f₂ 0 Complex.I]

/-- The explicitly stated residual space `[[a-ib,c+id],[-c+id,ib]]`. -/
def astraResidual : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; 0, 0], !![-Complex.I, 0; 0, Complex.I],
    !![0, 1; -1, 0], !![0, Complex.I; Complex.I, 0]]

/-- The exact upper/lower block normal form, with no angle parameter. -/
def verticalHat (c s ξ₀ ξ₁ σ τ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![ξ₀*c, ξ₀*s, 0, 0; ξ₁*c, -ξ₁*s, 0, 0;
     σ, 0, 0, 0; τ, -σ, 0, 0]

/-- The left orientation preserving normalization from Astra §6.1. -/
noncomputable def verticalP : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 1, 0, 0;
     0, 0, 1 / Real.sqrt 2, -1 / Real.sqrt 2;
     0, 0, 1 / Real.sqrt 2, 1 / Real.sqrt 2]

/-- The right orientation preserving normalization from Astra §6.1. -/
noncomputable def verticalQ : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 / Real.sqrt 2, -1 / Real.sqrt 2, 0, 0;
     1 / Real.sqrt 2, 1 / Real.sqrt 2, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- First rational frame in Certificate III. -/
noncomputable def residualR : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 15 : ℝ) • !![3, 4, -10, -10; 6, 8, -5, 10;
    6, 8, 10, -5; 12, -9, 0, 0]

/-- Second rational frame in Certificate III. -/
noncomputable def residualT : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 15 : ℝ) • !![3, -4, 10, 10; 6, -8, 5, -10;
    6, -8, -10, 5; -12, -9, 0, 0]

/-- Exact first diagonal coefficient vector. -/
noncomputable def residualDR (ξ₀ ξ₁ σ τ : ℝ) : Fin 4 → ℝ :=
  ![5*ξ₀/2, 5*ξ₁/4, 5*σ/4, 5*σ/6+5*τ/8]

/-- Exact second diagonal coefficient vector. -/
noncomputable def residualDT (ξ₀ ξ₁ σ τ : ℝ) : Fin 4 → ℝ :=
  ![5*ξ₀/2, 5*ξ₁/4, 5*σ/4, 5*σ/6-5*τ/8]

/-- Four negatively oriented frames; rows two and three are normalized by `h`. -/
noncomputable def doublingFrames (c s t h : ℝ) :
    Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![!![c, s, 0, 0; 0, 0, 1, 0;
       -2*s/h, 2*c/h, 0, -t/h; -t*s/h, t*c/h, 0, 2/h],
    !![c, s, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1; -s, c, 0, 0],
    !![0, 0, -1, 0; c, -s, 0, 0;
       2*s/h, 2*c/h, 0, t/h; -t*s/h, -t*c/h, 0, 2/h],
    !![0, 0, 1, 0; c, -s, 0, 0; 0, 0, 0, 1; s, c, 0, 0]]

/-- Both Certificate III frames are orthogonal with positive determinant. -/
theorem residual_frames_orthogonal :
    residualRᵀ * residualR = 1 ∧ residualTᵀ * residualT = 1 ∧
      residualR.det = 1 ∧ residualT.det = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [residualR, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [residualT, Matrix.mul_apply, Fin.sum_univ_four]
  · norm_num [residualR, Matrix.det_smul, Matrix.det_succ_row_zero,
      Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two]
  · norm_num [residualT, Matrix.det_smul, Matrix.det_succ_row_zero,
      Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two]

/-- Rational recovery of the entire limiting vertical space. -/
theorem residual_frame_recovery (ξ₀ ξ₁ σ τ : ℝ) :
    diagonal (residualDR ξ₀ ξ₁ σ τ) * residualR +
      diagonal (residualDT ξ₀ ξ₁ σ τ) * residualT = verticalHat 1 0 ξ₀ ξ₁ σ τ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [residualDR, residualDT, residualR, residualT, verticalHat,
      Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private theorem vertical_normalization :
    verticalPᵀ * verticalP = 1 ∧ verticalQᵀ * verticalQ = 1 ∧
      verticalP.det = 1 ∧ verticalQ.det = 1 := by
  have hn : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [verticalP, Matrix.mul_apply, Fin.sum_univ_four] <;>
      field_simp [hn] <;> nlinarith
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [verticalQ, Matrix.mul_apply, Fin.sum_univ_four] <;>
      field_simp [hn] <;> nlinarith
  · rw [Matrix.det_succ_row_zero]
    norm_num [verticalP, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two]
    field_simp [hn]
    nlinarith
  · rw [Matrix.det_succ_row_zero]
    norm_num [verticalQ, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two]
    field_simp [hn]
    nlinarith

/-- The four exact negatively oriented orthogonal matrices of Certificate II. -/
theorem doubling_frames_orthogonal (c s t h : ℝ) (hc : c^2+s^2 = 1)
    (hh : h^2 = 4+t^2) (hn : h ≠ 0) :
    ∀ m, (doublingFrames c s t h m)ᵀ * doublingFrames c s t h m = 1 ∧
      (doublingFrames c s t h m).det = -1 := by
  have hct := congrArg (fun x : ℝ => x * t^2) hc
  intro m
  constructor
  · apply mul_eq_one_comm.mp
    fin_cases m <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [doublingFrames, Matrix.mul_apply, Fin.sum_univ_four] <;>
      field_simp [hn] <;> nlinarith
  · fin_cases m <;> rw [Matrix.det_succ_row_zero] <;>
      norm_num [doublingFrames, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two] <;>
      field_simp [hn] <;> nlinarith

private theorem limiting_vertical_rank (ξ₀ ξ₁ σ τ : Fin 4 → ℝ) :
    HasRankLe (fun k => unhat (verticalHat 1 0 (ξ₀ k) (ξ₁ k) (σ k) (τ k))) 8 := by
  apply hasRankLe_eight_of_two_frames _ residualR residualT
    residual_frames_orthogonal.1 residual_frames_orthogonal.2.1
  intro k
  refine ⟨residualDR (ξ₀ k) (ξ₁ k) (σ k) (τ k),
    residualDT (ξ₀ k) (ξ₁ k) (σ k) (τ k), ?_⟩
  rw [hat_unhat]
  exact (residual_frame_recovery _ _ _ _).symm

private theorem doubling_vertical_rank (c s : ℝ) (hu : c^2+s^2 = 1)
    (hc : c ≠ 0) (hs : s ≠ 0) (ξ₀ ξ₁ σ τ : Fin 4 → ℝ) :
    HasRankLe (fun k => unhat (verticalHat c s (ξ₀ k) (ξ₁ k) (σ k) (τ k))) 8 := by
  let t := s/c
  let h := Real.sqrt (4+t^2)
  have hn : h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hh : h^2 = 4+t^2 := Real.sq_sqrt (by positivity)
  have ho := doubling_frames_orthogonal c s t h hu hh hn
  apply hasRankLe_eight_of_hat_doubling _ (doublingFrames c s t h)
    (fun m => (ho m).1) (fun m => (ho m).2)
  · intro k
    rw [hat_unhat]
    apply (Submodule.mem_span_range_iff_exists_fun ℝ).mpr
    refine ⟨![(ξ₀ k)/2, (ξ₀ k)/2, (ξ₁ k)/2, (ξ₁ k)/2], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [topRows, doublingFrames, verticalHat, Fin.sum_univ_four] <;> ring
  · intro k
    rw [hat_unhat]
    apply (Submodule.mem_span_range_iff_exists_fun ℝ).mpr
    refine ⟨![-σ k*h/(4*s), -(τ k+σ k*t/2)/(2*s),
      σ k*h/(4*s), (τ k-σ k*t/2)/(2*s)], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [bottomRows, doublingFrames, verticalHat, Fin.sum_univ_four, t] <;>
      field_simp [hs, hc, hn] <;> ring

private theorem scale_tensor {T : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ} {r : ℕ}
    (ht : HasRankLe T r) (c : ℝ) : HasRankLe (fun k => c • T k) r := by
  obtain ⟨u, v, w, hw⟩ := ht
  refine ⟨u, v, fun m k => c * w m k, ?_⟩
  intro k i j
  change c * T k i j = _
  rw [hw, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  ring

private theorem realify_rank_of_quaternion
    (F : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (ht : HasRankLe (fun k => Xquaternion (F k)) 8) :
    HasRankLe (fun k => realify₂ (F k)) 8 := by
  have hcc : C₀ * C₀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [C₀, Matrix.mul_apply, Fin.sum_univ_four]
  have he : (fun k => C₀ * Xquaternion (F k) * C₀) = fun k => realify₂ (F k) := by
    funext k
    rw [Xquaternion_eq_realify₂]
    calc
      _ = (C₀ * C₀) * realify₂ (F k) * (C₀ * C₀) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hcc, one_mul, Matrix.mul_one]
  have hr := hasRankLe_mul_right C₀ (hasRankLe_mul_left C₀ ht)
  rwa [he] at hr

private theorem realify_rank_of_normalized_hat
    (F : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (ht : HasRankLe (fun k => unhat ((1 / Real.sqrt 2 : ℝ) •
      (verticalP * hat (Xquaternion (F k)) * verticalQ))) 8) :
    HasRankLe (fun k => realify₂ (F k)) 8 := by
  have hn : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have he : (fun k => Real.sqrt 2 • unhat ((1 / Real.sqrt 2 : ℝ) •
      (verticalP * hat (Xquaternion (F k)) * verticalQ))) =
      fun k => hatTransform verticalP verticalQ (Xquaternion (F k)) := by
    funext k
    change Real.sqrt 2 • hatEquiv.symm ((1 / Real.sqrt 2 : ℝ) • _) = _
    rw [map_smul, smul_smul]
    simp [hn, hatTransform, hatEquiv]
  have hr := scale_tensor ht (Real.sqrt 2)
  rw [he] at hr
  apply realify_rank_of_quaternion F
  exact (hat_left_right_orth_preserves_rank verticalP verticalQ
    vertical_normalization.1 vertical_normalization.2.1
    (by rw [vertical_normalization.2.2.1, vertical_normalization.2.2.2]; norm_num)
    _ 8).mp hr

private theorem normal_hat_formula (q r : ℝ) (τ z : ℂ) :
    hat (Xquaternion (normalMatrix (Complex.I*q) (Complex.I*r) τ z)) =
      !![((r-q)*z.im+z.re)/2, ((q+r)*z.re+z.im)/2, 0, 0;
         ((q+r)*z.re-z.im)/2, (z.re-(r-q)*z.im)/2, 0, 0;
         (τ.im-τ.re)/2, τ.im/2, 0, 0;
         τ.im/2, (τ.re+τ.im)/2, 0, 0] := by
  rw [hat_Xquaternion]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quaternionCoeffs, normalMatrix, Complex.div_re, Complex.div_im] <;> ring

private theorem normalized_hat_formula (q r : ℝ) (τ z : ℂ) :
    (1 / Real.sqrt 2 : ℝ) •
      (verticalP * hat (Xquaternion (normalMatrix (Complex.I*q) (Complex.I*r) τ z)) *
        verticalQ) =
    !![((q+r+1)*z.re+(r-q+1)*z.im)/4, ((q+r-1)*z.re+(1-r+q)*z.im)/4, 0, 0;
       ((q+r+1)*z.re-(r-q+1)*z.im)/4, ((1-q-r)*z.re+(1-r+q)*z.im)/4, 0, 0;
       -τ.re/(2*Real.sqrt 2), 0, 0, 0;
       τ.im/Real.sqrt 2, τ.re/(2*Real.sqrt 2), 0, 0] := by
  have hn : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hh : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [normal_hat_formula]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [verticalP, verticalQ] <;>
    field_simp [hn] <;> ring_nf <;> norm_num [hh] <;> ring

private theorem normalized_hat_limit (τ z : ℂ) :
    (1 / Real.sqrt 2 : ℝ) •
      (verticalP * hat (Xquaternion (normalMatrix (Complex.I*(0 : ℝ)) (Complex.I*(1 : ℝ)) τ z)) *
        verticalQ) = verticalHat 1 0 ((z.re+z.im)/2) ((z.re-z.im)/2)
          (-τ.re/(2*Real.sqrt 2)) (τ.im/Real.sqrt 2) := by
  rw [normalized_hat_formula]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [verticalHat] <;> ring

private theorem normalized_hat_vertical (q r d : ℝ) (hqr : r^2-q^2 = 1)
    (hd : d ≠ 0) (τ z : ℂ) :
    (1 / Real.sqrt 2 : ℝ) •
      (verticalP * hat (Xquaternion (normalMatrix (Complex.I*q) (Complex.I*r) τ z)) *
        verticalQ) =
      verticalHat ((1+(r-q))/d) ((1-(r-q))/d)
        (d*((q+r)*z.re+z.im)/4) (d*((q+r)*z.re-z.im)/4)
        (-τ.re/(2*Real.sqrt 2)) (τ.im/Real.sqrt 2) := by
  have hr : r^2 = q^2+1 := by linarith
  rw [normalized_hat_formula]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [verticalHat] <;>
    field_simp [hd] <;> ring_nf <;> norm_num [hr] <;> ring

private def normalTau : Fin 4 → ℂ := ![1, Complex.I, 0, 0]
private def normalZ : Fin 4 → ℂ := ![0, 0, 1, Complex.I]

private theorem W_nf_eval (f₁ f₂ : ℂ) (k : Fin 4) :
    W_nf f₁ f₂ k = normalMatrix f₁ f₂ (normalTau k) (normalZ k) := by
  fin_cases k <;> rfl

/-- Certificate III for the actual four normal-form generators `W(0,i)`. -/
theorem w0_realify_rank_le_eight :
    HasRankLe (fun k => realify₂ (W_nf 0 Complex.I k)) 8 := by
  apply realify_rank_of_normalized_hat
  have ht := limiting_vertical_rank
    (fun k => ((normalZ k).re+(normalZ k).im)/2)
    (fun k => ((normalZ k).re-(normalZ k).im)/2)
    (fun k => -(normalTau k).re/(2*Real.sqrt 2))
    (fun k => (normalTau k).im/Real.sqrt 2)
  have he : (fun k => unhat ((1 / Real.sqrt 2 : ℝ) •
      (verticalP * hat (Xquaternion (W_nf 0 Complex.I k)) * verticalQ))) =
      (fun k => unhat (verticalHat 1 0
        (((normalZ k).re+(normalZ k).im)/2) (((normalZ k).re-(normalZ k).im)/2)
        (-(normalTau k).re/(2*Real.sqrt 2)) ((normalTau k).im/Real.sqrt 2))) := by
    funext k
    rw [W_nf_eval]
    simpa only [Complex.ofReal_zero, Complex.ofReal_one, mul_zero, mul_one] using
      congrArg unhat (normalized_hat_limit (normalTau k) (normalZ k))
  rwa [he]

private def residualPermutation : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]

/-- The residual generators recover Astra's explicitly stated real four-space. -/
theorem astraResidual_expansion (a b c d : ℝ) :
    (∑ k, (![a,b,c,d] k : ℝ) • astraResidual k) =
      !![(a : ℂ)-Complex.I*b, (c : ℂ)+Complex.I*d;
         -(c : ℂ)+Complex.I*d, Complex.I*b] := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [astraResidual, Fin.sum_univ_four]

/-- Certificate III also covers the separate residual space with its original signs. -/
theorem astraResidual_realify_rank_le_eight :
    HasRankLe (fun k => realify₂ (astraResidual k)) 8 := by
  apply realify_rank_of_quaternion
  have hp : residualPermutationᵀ * residualPermutation = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [residualPermutation, Matrix.mul_apply, Fin.sum_univ_four]
  have hd : residualPermutation.det = 1 := by
    norm_num [residualPermutation, Matrix.det_succ_row_zero, Matrix.det_fin_three,
      Matrix.submatrix, Fin.succAbove, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two]
  let V := fun k => unhat (verticalHat 1 0
    (![0,0,-1,0] k) (![0,0,0,-1] k) (![1/2,0,0,0] k) (![0,-1,0,0] k))
  have ht : HasRankLe V 8 := limiting_vertical_rank _ _ _ _
  have hr := (hat_left_right_orth_preserves_rank residualPermutation 1 hp (by simp)
    (by simpa using hd) V 8).mpr ht
  have he : (fun k => hatTransform residualPermutation 1 (V k)) =
      fun k => Xquaternion (astraResidual k) := by
    funext k
    apply hatEquiv.injective
    change hat (unhat (residualPermutation * hat (V k) * 1)) =
      hat (Xquaternion (astraResidual k))
    rw [hat_unhat, Matrix.mul_one, hat_Xquaternion]
    change residualPermutation * hat (unhat _) = _
    rw [hat_unhat]
    fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [residualPermutation, verticalHat, quaternionCoeffs, astraResidual,
        Matrix.mul_apply, Fin.sum_univ_four, Complex.div_re, Complex.div_im] <;> ring
  rwa [he] at hr

private theorem imaginary_unit_rank (q r : ℝ) (hq : q ≠ 0)
    (hunit : r^2-q^2 = 1) :
    HasRankLe (fun k => realify₂ (W_nf (Complex.I*q) (Complex.I*r) k)) 8 := by
  let B := r-q
  let d := Real.sqrt (2*(1+B^2))
  have hdpos : 0 < d := Real.sqrt_pos.mpr (by positivity)
  have hd : d ≠ 0 := ne_of_gt hdpos
  have hdsq : d^2 = 2*(1+B^2) := Real.sq_sqrt (by positivity)
  let c := (1+B)/d
  let s := (1-B)/d
  have hc : c ≠ 0 := div_ne_zero (by
    intro hz
    apply hq
    have hr : r = q-1 := by dsimp [B] at hz; linarith
    rw [hr] at hunit
    nlinarith) hd
  have hs : s ≠ 0 := div_ne_zero (by
    intro hz
    apply hq
    have hr : r = q+1 := by dsimp [B] at hz; linarith
    rw [hr] at hunit
    nlinarith) hd
  have hu : c^2+s^2 = 1 := by
    dsimp [c, s]
    field_simp [hd]
    nlinarith
  apply realify_rank_of_normalized_hat
  have ht := doubling_vertical_rank c s hu hc hs
    (fun k => d*((q+r)*(normalZ k).re+(normalZ k).im)/4)
    (fun k => d*((q+r)*(normalZ k).re-(normalZ k).im)/4)
    (fun k => -(normalTau k).re/(2*Real.sqrt 2))
    (fun k => (normalTau k).im/Real.sqrt 2)
  have he : (fun k => unhat ((1 / Real.sqrt 2 : ℝ) •
      (verticalP * hat (Xquaternion (W_nf (Complex.I*q) (Complex.I*r) k)) * verticalQ))) =
      (fun k => unhat (verticalHat c s
        (d*((q+r)*(normalZ k).re+(normalZ k).im)/4)
        (d*((q+r)*(normalZ k).re-(normalZ k).im)/4)
        (-(normalTau k).re/(2*Real.sqrt 2)) ((normalTau k).im/Real.sqrt 2))) := by
    funext k
    rw [W_nf_eval, normalized_hat_vertical q r d hunit hd]
  rwa [he]

/-- Certificate II, with its exact algebraic normalization and no trigonometry. -/
theorem w_imag_line_realify_rank_le_eight (q r : ℝ) (hq : 0 < q) (_hqr : q < r)
    (hunit : r^2-q^2 = 1) :
    HasRankLe (fun k => realify₂ (W_nf (Complex.I*q) (Complex.I*r) k)) 8 :=
  imaginary_unit_rank q r (ne_of_gt hq) hunit

/-- Scaling Certificate II covers either sign and every strict imaginary parameter pair. -/
theorem w_imag_line_scaled_realify_rank_le_eight (q r : ℝ) (hq : q ≠ 0)
    (hgap : |q| < |r|) :
    HasRankLe (fun k => realify₂ (W_nf (Complex.I*q) (Complex.I*r) k)) 8 := by
  have hpos : 0 < r^2-q^2 := sub_pos.mpr (sq_lt_sq.mpr hgap)
  let n := Real.sqrt (r^2-q^2)
  have hnpos : 0 < n := Real.sqrt_pos.mpr hpos
  have hn : n ≠ 0 := ne_of_gt hnpos
  have hnq : n^2 = r^2-q^2 := Real.sq_sqrt hpos.le
  have hu : (r/n)^2-(q/n)^2 = 1 := by
    field_simp [hn]
    nlinarith
  have ht := imaginary_unit_rank (q/n) (r/n) (div_ne_zero hq hn) hu
  let a := Real.sqrt n
  have hapos : 0 < a := Real.sqrt_pos.mpr hnpos
  have ha : a ≠ 0 := ne_of_gt hapos
  have haq : a^2 = n := Real.sq_sqrt hnpos.le
  let coeff : Fin 4 → ℝ := fun k => if k.val < 2 then a⁻¹ else 1
  let A : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![a,a,1,1]
  have hs : HasRankLe
      (fun k => coeff k • realify₂ (W_nf (Complex.I*(q/n)) (Complex.I*(r/n)) k)) 8 := by
    simpa [Matrix.diagonal, ite_smul] using hasRankLe_slice_map (diagonal coeff) ht
  have hr := hasRankLe_mul_right A (hasRankLe_mul_left A hs)
  have he : (fun k => A *
      (coeff k • realify₂ (W_nf (Complex.I*(q/n)) (Complex.I*(r/n)) k)) * A) =
      fun k => realify₂ (W_nf (Complex.I*q) (Complex.I*r) k) := by
    ext k i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [A, coeff, W_nf, normalMatrix, realify₂, Matrix.mul_apply, Fin.sum_univ_four] <;>
      field_simp [hn, ha] <;> ring_nf <;> norm_num [haq] <;> ring
  rwa [he] at hr

end Maxrank444.Real
