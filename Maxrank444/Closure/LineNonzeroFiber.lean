module

public import Maxrank444.Closure.RepeatedLineNonzeroZ

/-!
# An explicit special fiber for the one-row, nonzero-z branch

The free linear forms below implement equation (8) of
`docs/research/step3_final_closure.md`, §3.2 (checked in §3 of
`docs/research/step3_audit.md`). All changes of parameters and all free
linear forms are explicit; specialization is supplied by the imported module.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.LineNonzeroFiber

open scoped BigOperators Polynomial
open RepeatedLineNonzeroZ

@[elab_as_elim]
private lemma fin2_rec {motive : Fin 2 → Prop} (h0 : motive 0) (h1 : motive 1) : ∀ i, motive i := by
  rintro ⟨_ | _ | n, hn⟩; exacts [h0, h1, by omega]

@[elab_as_elim]
private lemma fin4_rec {motive : Fin 4 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2)
    (h3 : motive 3) : ∀ i, motive i := by
  rintro ⟨_ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, by omega]

/-- The coordinates of the new vector in the original basis of U. -/
def point (v : Step3Vector2) (xi eta : ℂ) : Step3Vector2 :=
  ![xi - v 1 / v 0 * eta, eta]

/-- Pull back a pair of free linear forms to the original coordinates. -/
def forms (v : Step3Vector2) (a : Step3Matrix2) : Step3Matrix2 :=
  fun i ↦ ![a i 0, a i 1 + v 1 / v 0 * a i 0]

theorem forms_point (v : Step3Vector2) (a : Step3Matrix2)
    (xi eta : ℂ) (i : Fin 2) :
    forms v a i ⬝ᵥ point v xi eta = a i ⬝ᵥ ![xi, eta] := by
  simp [forms, point, dotProduct, Fin.sum_univ_succ]
  ring

theorem upper_point (v : Step3Vector2) (A : Step3Matrix2) (xi eta : ℂ)
    (i : Fin 2) :
    A i ⬝ᵥ point v xi eta = (A * frame v) i ⬝ᵥ ![xi, eta] := by
  simp [point, frame, Matrix.mul_apply, dotProduct, Fin.sum_univ_succ, neg_div]
  ring

theorem row_point (v : Step3Vector2) (hv : v 0 ≠ 0) (xi eta : ℂ) :
    v ⬝ᵥ point v xi eta = v 0 * xi := by
  simp [point, dotProduct, Fin.sum_univ_succ]
  field_simp
  ring

def normalP (L : Fin 3 → Step3Vector2) (k : ℂ) : Fin 3 → Step3Matrix2 :=
  ![!![L 0 0, 0; L 0 1, k], !![L 1 0, -k; L 1 1, 0],
    !![L 2 0, 0; L 2 1, 0]]

/-- The matrix on the special fiber; the scaled entries vanish. -/
def fiber (L : Fin 3 → Step3Vector2) (t : Fin 3 → ℂ) (k : ℂ)
    (a g : Step3Matrix2) (xi eta : ℂ) : AssemblyMatrix :=
  !![a 0 ⬝ᵥ ![xi, eta], L 0 0 * xi, L 1 0 * xi - k * eta, L 2 0 * xi;
     a 1 ⬝ᵥ ![xi, eta], L 0 1 * xi + k * eta, L 1 1 * xi, L 2 1 * xi;
     0, g 0 ⬝ᵥ ![xi, eta], g 1 ⬝ᵥ ![xi, eta], 0;
     0, t 0 * xi, t 1 * xi, t 2 * xi]

theorem special_matrix (P : Fin 3 → Step3Matrix2) (h r : Fin 3 → Step3Vector2)
    (tau : Fin 3 → ℂ) (v : Step3Vector2) (L : Fin 3 → Step3Vector2) (k : ℂ)
    (hv : v 0 ≠ 0) (hr : ∀ u, r u = tau u • v)
    (hP : ∀ u, P u * frame v = normalP L k u)
    (a g : Step3Matrix2) (xi eta : ℂ) :
    deformation 0 (step3RepeatedResidual P h r (forms v a) (forms v g)
      (point v xi eta)) = fiber L (fun u ↦ tau u * v 0) k a g xi eta := by
  have hu (u : Fin 3) (i : Fin 2) : P u i ⬝ᵥ point v xi eta =
      normalP L k u i ⬝ᵥ ![xi, eta] := by
    rw [upper_point, hP]
  have hrw (u : Fin 3) : r u ⬝ᵥ point v xi eta = tau u * v 0 * xi := by
    rw [hr, smul_dotProduct, row_point v hv]
    simp [smul_eq_mul, mul_assoc]
  unfold deformation step3RepeatedResidual fiber
  dsimp only
  simp_rw [forms_point, hu, hrw]
  ext i j
  cases i using fin4_rec <;> cases j using fin4_rec <;>
    simp [normalP, dotProduct, Fin.sum_univ_succ, sub_eq_add_neg]

/-- Equation (8), selecting the second free entry of g. -/
theorem fiber_det (L : Fin 3 → Step3Vector2) (t : Fin 3 → ℂ) (k : ℂ)
    (a : Step3Matrix2) (b d xi eta : ℂ) :
    (fiber L t k a !![0, 0; b, d] xi eta).det =
      (b * xi + d * eta) * xi *
        ((a 0 ⬝ᵥ ![xi, eta]) *
            (t 2 * k * eta + (t 2 * L 0 1 - t 0 * L 2 1) * xi) -
          (a 1 ⬝ᵥ ![xi, eta]) * (t 2 * L 0 0 - t 0 * L 2 0) * xi) := by
  rw [Matrix.det_succ_row_zero]
  simp [fiber, Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix,
    Fin.succAbove, dotProduct]
  ring

theorem fiber_linear (L : Fin 3 → Step3Vector2) (t : Fin 3 → ℂ) (k : ℂ)
    (a g : Step3Matrix2) (xi eta : ℂ) :
    xi • fiber L t k a g 1 0 + eta • fiber L t k a g 0 1 =
      fiber L t k a g xi eta := by
  ext i j
  cases i using fin4_rec <;> cases j using fin4_rec <;>
    simp [fiber, dotProduct, Fin.sum_univ_succ] <;> ring

/-- Rows select B and A + (alpha - 1) B in the original coordinates. -/
def parameterBasis (v : Step3Vector2) (alpha : ℂ) : Step3Matrix2ˣ :=
  Units.mkOfMulEqOne
    !![-v 1 / v 0, 1; 1 - v 1 / v 0 * (alpha - 1), alpha - 1]
    !![1 - alpha, 1; 1 - v 1 / v 0 * (alpha - 1), v 1 / v 0]
    (by
      ext i j
      cases i using fin2_rec <;> cases j using fin2_rec <;>
        simp [Matrix.mul_apply, Fin.sum_univ_succ, neg_div] <;> ring)

theorem parameterBasis_zero (v : Step3Vector2) (alpha : ℂ) :
    (parameterBasis v alpha).val 0 = point v 0 1 := by
  ext i
  cases i using fin2_rec <;> simp [parameterBasis, point, neg_div]

theorem parameterBasis_one (v : Step3Vector2) (alpha : ℂ) :
    (parameterBasis v alpha).val 1 = point v 1 (alpha - 1) := rfl

/-- An explicit quartic on the fiber supplies the original spectral witness. -/
theorem spectral_of_factorization (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2) (tau : Fin 3 → ℂ) (v : Step3Vector2)
    (L : Fin 3 → Step3Vector2) (k : ℂ) (hv : v 0 ≠ 0)
    (hr : ∀ u, r u = tau u • v)
    (hP : ∀ u, P u * frame v = normalP L k u)
    (a g : Step3Matrix2) (c alpha : ℂ) (hc : c ≠ 0)
    (hfactor : ∀ xi eta : ℂ,
      (fiber L (fun u ↦ tau u * v 0) k a g xi eta).det =
        c * xi * (eta - alpha * xi) * (eta - (alpha + 1) * xi) *
          (eta - (alpha + 2) * xi)) :
    Step3RepeatedSpectral P h r := by
  obtain ⟨hd, hs⟩ := spectral_of_four_factors
    (fiber L (fun u ↦ tau u * v 0) k a g 1 0)
    (fiber L (fun u ↦ tau u * v 0) k a g 0 1) c alpha hc
    (fun xi eta ↦ by rw [fiber_linear, hfactor])
  have he : fiber L (fun u ↦ tau u * v 0) k a g 1 0 +
      (alpha - 1) • fiber L (fun u ↦ tau u * v 0) k a g 0 1 =
      fiber L (fun u ↦ tau u * v 0) k a g 1 (alpha - 1) := by
    simpa only [one_smul] using
      fiber_linear L (fun u ↦ tau u * v 0) k a g 1 (alpha - 1)
  apply spectral_of_special_fiber P h r (forms v a) (forms v g)
    (parameterBasis v alpha)
  · simpa only [parameterBasis_one, special_matrix P h r tau v L k hv hr hP, he]
      using hd
  · simpa only [parameterBasis_one, parameterBasis_zero,
      special_matrix P h r tau v L k hv hr hP, he] using hs

/-- The first free column is supported in its first coordinate. -/
def freeA (d : ℂ) : Step3Matrix2 := !![d + 1, 1; 0, 0]

/-- Only the second entry of g is used in equation (8). -/
def freeG (d : ℂ) : Step3Matrix2 := !![0, 0; d + 2, 1]

/-- A uniform choice works regardless of dependence of the two vectors in (8).
The parameter shift d is the ratio of the two coefficients of its second row. -/
theorem shifted_fiber_det (L : Fin 3 → Step3Vector2) (t : Fin 3 → ℂ)
    (k d : ℂ) (hd : t 2 * L 0 1 - t 0 * L 2 1 = d * (t 2 * k))
    (xi eta : ℂ) :
    (fiber L t k (freeA d) (freeG d) xi eta).det =
      (t 2 * k) * xi * (eta - (-d - 2) * xi) *
        (eta - ((-d - 2) + 1) * xi) * (eta - ((-d - 2) + 2) * xi) := by
  rw [freeG, fiber_det]
  simp [freeA, dotProduct, Fin.sum_univ_succ, hd]
  ring

/-- Construct the special fiber from the normalized upper blocks. The shift
divides only by the nonzero coefficient t_z kappa. -/
theorem spectral_of_first_coordinate (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2) (tau : Fin 3 → ℂ) (v : Step3Vector2)
    (hcond : Step3RepeatedConditions P h r)
    (hr : ∀ u, r u = tau u • v) (hz : r 2 ≠ 0) (hv : v 0 ≠ 0) :
    Step3RepeatedSpectral P h r := by
  obtain ⟨k, hk, hP⟩ := normalized_upper_blocks P h r tau v hcond hr hz hv
  let L : Fin 3 → Step3Vector2 := fun u ↦ ![P u 0 0, P u 1 0]
  let t : Fin 3 → ℂ := fun u ↦ tau u * v 0
  have hnormalized (u : Fin 3) : P u * frame v = normalP L k u :=
    congrFun hP u
  have ht : t 2 * k ≠ 0 :=
    mul_ne_zero (mul_ne_zero (tau_z_ne_zero r tau v hr hz) hv) hk
  let d := (t 2 * L 0 1 - t 0 * L 2 1) / (t 2 * k)
  have hd : t 2 * L 0 1 - t 0 * L 2 1 = d * (t 2 * k) :=
    (div_mul_cancel₀ _ ht).symm
  exact spectral_of_factorization P h r tau v L k hv hr hnormalized
    (freeA d) (freeG d) (t 2 * k) (-d - 2) ht
    (shifted_fiber_det L t k d hd)

/-- The exact hypotheses of `Gap_Step3RepeatedLineNonzeroZ`, together with
nonvanishing of the first coordinate of the common row direction. -/
theorem spectral (T : Tensor3 ℂ 4 4 4) (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2) (tau : Fin 3 → ℂ) (v : Step3Vector2)
    (_hT : AssemblyStanding T)
    (_hred : AssemblyReducesTo T (step3RepeatedTensor P h r))
    (hcond : Step3RepeatedConditions P h r) (_htau : tau ≠ 0) (_hv : v ≠ 0)
    (hr : ∀ u, r u = tau u • v) (hz : r 2 ≠ 0) (hv0 : v 0 ≠ 0) :
    Step3RepeatedSpectral P h r :=
  spectral_of_first_coordinate P h r tau v hcond hr hz hv0

end Maxrank444.LineNonzeroFiber
