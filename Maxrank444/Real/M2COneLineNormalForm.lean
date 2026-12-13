module

public import Maxrank444.Real.M2CSingularReduction
import Maxrank444.Real.M2CDefiniteReduction
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

/-!
# The one-line normal form and the universal real rank bound

All dimensions and tensor ranks in this module are over the real numbers.
The coordinates in `realify₂` are the interleaved complex coordinates.
-/

namespace Maxrank444.Real

open Matrix Set

private theorem nonvanishing_sign {V : Type*} [TopologicalSpace V] [PreconnectedSpace V]
    (v₀ : V) (f : V → ℝ) (hf : Continuous f)
    (hz : ∀ z, f z ≠ 0) : (∀ z, 0 < f z) ∨ (∀ z, f z < 0) := by
  rcases lt_or_gt_of_ne (hz v₀) with h | h
  · right
    intro z
    by_contra! hn
    obtain ⟨w, hw⟩ := intermediate_value_univ v₀ z hf ⟨h.le, hn⟩
    exact hz w hw
  · left
    intro z
    by_contra! hn
    obtain ⟨w, hw⟩ := intermediate_value_univ z v₀ hf ⟨hn, h.le⟩
    exact hz w hw

private theorem normalMatrix_mem_span (f₁ f₂ τ z : ℂ) :
    normalMatrix f₁ f₂ τ z ∈ Submodule.span ℝ (Set.range (W_nf f₁ f₂)) := by
  apply (Submodule.mem_span_range_iff_exists_fun ℝ).mpr
  refine ⟨![τ.re, τ.im, z.re, z.im], ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [W_nf, normalMatrix, Fin.sum_univ_four, Complex.mul_re, Complex.mul_im] <;> ring

private noncomputable def oneLineChart (a b c : ℂ) (d e f s t x y : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![a * t + b * x + c * y, (s : ℂ) + Complex.I * (d * t + e * x + f * y);
    (t : ℂ), (x : ℂ) + Complex.I * y]

private theorem chart_det_im (a b c : ℂ) (d e f s t x y : ℝ) :
    (oneLineChart a b c d e f s t x y).det.im =
      b.im * x ^ 2 + (b.re + c.im) * x * y + c.re * y ^ 2 +
        (a.im - e) * t * x + (a.re - f) * t * y - d * t ^ 2 := by
  simp [oneLineChart, Matrix.det_fin_two, Complex.mul_re, Complex.mul_im]
  ring

private theorem chart_quadratic_ne_zero (a b c : ℂ) (d e f : ℝ)
    (hsing : ∀ s t x y : ℝ,
      (oneLineChart a b c d e f s t x y).det = 0 → t = 0) (x y : ℝ) :
    b.im * x ^ 2 + (b.re + c.im) * x * y + c.re * y ^ 2 +
      (a.im - e) * x + (a.re - f) * y - d ≠ 0 := by
  intro hz
  let s := ((a + b * x + c * y) * ((x : ℂ) + Complex.I * y)).re
  have hd : (oneLineChart a b c d e f s 1 x y).det = 0 := by
    apply Complex.ext
    · simp [oneLineChart, Matrix.det_fin_two, s, Complex.mul_re, Complex.mul_im]
    · simpa only [chart_det_im, one_pow, mul_one, one_mul, Complex.zero_im] using hz
  have := hsing s 1 x y hd
  norm_num at this

private theorem quadratic_pos_coeff (a b c : ℝ)
    (h : ∀ x : ℝ, 0 < a * x ^ 2 + 2 * b * x + c) :
    0 ≤ a ∧ (a = 0 → b = 0) := by
  have hc := h 0
  have hd := discrim_le_zero (a := a) (b := 2 * b) (c := c)
    (fun x => by simpa [pow_two] using (h x).le)
  dsimp [discrim] at hd
  constructor
  · nlinarith [sq_nonneg b]
  · intro ha
    rw [ha] at hd
    nlinarith [sq_nonneg b]

private theorem quadratic_minimizer (a b c : ℝ)
    (hp : ∀ x : ℝ, 0 < a * x ^ 2 + 2 * b * x + c) : ∃ v, a * v = b ∧ 0 < c - b * v := by
  by_cases hz : a = 0
  · have hb := (quadratic_pos_coeff a b c hp).2 hz
    exact ⟨0, by simp [hz, hb], by simpa using hp 0⟩
  · refine ⟨b / a, by field_simp, ?_⟩
    have hh := hp (-b / a)
    have heq : a * (-b / a) ^ 2 + 2 * b * (-b / a) + c = c - b * (b / a) := by
      field_simp; ring
    rwa [heq] at hh

private theorem complete_square (a b c d e h : ℝ)
    (hp : ∀ x y : ℝ, 0 < a * x ^ 2 + 2 * b * x * y + c * y ^ 2 +
      2 * d * x + 2 * e * y + h) :
    ∃ vx vy : ℝ, a * vx + b * vy = d ∧ b * vx + c * vy = e ∧
      0 < h - d * vx - e * vy := by
  have ha := quadratic_pos_coeff a d h (by intro x; simpa using hp x 0)
  by_cases hz : a = 0
  · have hd : d = 0 := ha.2 hz
    have hb : b = 0 := by
      have hh := (quadratic_pos_coeff a (b + d) (c + 2 * e + h)
        (by intro x; nlinarith [hp x 1])).2 hz
      linarith
    obtain ⟨vy, hy, hh⟩ := quadratic_minimizer c e h (by intro y; simpa using hp 0 y)
    exact ⟨0, vy, by simp [hz, hd, hb], by simpa using hy, by simpa using hh⟩
  · have hap : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm hz)
    let D := a * c - b ^ 2
    let E := a * e - b * d
    have hr (y : ℝ) : 0 < D * y ^ 2 + 2 * E * y + (a * h - d ^ 2) := by
      have hh := mul_pos hap (hp (-(b * y + d) / a) y)
      have heq : a * (a * (-(b * y + d) / a) ^ 2 + 2 * b * (-(b * y + d) / a) * y + c * y ^ 2 +
          2 * d * (-(b * y + d) / a) + 2 * e * y + h) =
          D * y ^ 2 + 2 * E * y + (a * h - d ^ 2) := by
        dsimp [D, E]; field_simp; ring
      rwa [heq] at hh
    obtain ⟨vy, hvy, _⟩ := quadratic_minimizer D E (a * h - d ^ 2) hr
    let vx := (d - b * vy) / a
    have hx : a * vx + b * vy = d := by dsimp [vx]; field_simp; ring
    have hy : b * vx + c * vy = e := by
      have hx' := congrArg (fun z : ℝ => z * b) hx
      dsimp [D, E] at hvy
      nlinarith
    refine ⟨vx, vy, hx, hy, ?_⟩
    have hh := hp (-vx) (-vy)
    nlinarith [congrArg (fun z : ℝ => z * vx) hx, congrArg (fun z : ℝ => z * vy) hy]

private theorem norm_le_im (f g : ℂ)
    (hq : ∀ z : ℂ, 0 ≤ (f * z ^ 2 + g * (Complex.normSq z : ℂ)).im) :
    ‖f‖ ≤ g.im := by
  have h₁ := hq 1
  have hI := hq Complex.I
  simp [Complex.normSq_apply] at h₁ hI
  have hnonneg : 0 ≤ g.im := by linarith
  have hd := discrim_le_zero (a := g.im + f.im) (b := 2 * f.re)
    (c := g.im - f.im) (by
      intro x
      have hh := hq ((x : ℂ) + Complex.I)
      simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.normSq_apply, pow_two] at hh
      nlinarith)
  dsimp [discrim] at hd
  apply (sq_le_sq₀ (norm_nonneg f) hnonneg).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith

private theorem row_pair_det_ne (b c : ℂ)
    (hi : ∀ x y : ℝ, b * x + c * y = 0 → x = 0 ∧ y = 0) :
    b.re * c.im - b.im * c.re ≠ 0 := by
  intro hz
  have h₁ := hi c.re (-b.re) (by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> nlinarith)
  have h₂ := hi c.im (-b.im) (by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> nlinarith)
  have hb : b = 0 := by apply Complex.ext <;> simp <;> linarith [h₁.2, h₂.2]
  have := hi 1 0 (by simp [hb])
  linarith [this.1]

private theorem normalized_mod_diff (b c : ℂ) (r h : ℝ) :
    Complex.normSq (((r : ℂ) * b + Complex.I * (r : ℂ) * c) / ((2 * h : ℝ) : ℂ)) -
      Complex.normSq (((r : ℂ) * b - Complex.I * (r : ℂ) * c) / ((2 * h : ℝ) : ℂ)) =
      (r / h) ^ 2 * (b.im * c.re - b.re * c.im) := by
  simp only [Complex.normSq_apply, Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
    Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  field_simp; ring

private theorem chart_orientation (a b c : ℂ) (d e f : ℝ)
    (hsing : ∀ s t x y : ℝ,
      (oneLineChart a b c d e f s t x y).det = 0 → t = 0) :
    ∃ r : ℝ, r ≠ 0 ∧ ∀ x y : ℝ,
      0 < r * (b.im * x ^ 2 + (b.re + c.im) * x * y + c.re * y ^ 2 +
        (a.im - e) * x + (a.re - f) * y - d) := by
  let q : ℝ × ℝ → ℝ := fun z ↦ b.im * z.1 ^ 2 + (b.re + c.im) * z.1 * z.2 +
    c.re * z.2 ^ 2 + (a.im - e) * z.1 + (a.re - f) * z.2 - d
  have hc : Continuous q := by dsimp [q]; fun_prop
  have hz : ∀ z, q z ≠ 0 := fun z ↦ chart_quadratic_ne_zero a b c d e f hsing z.1 z.2
  rcases nonvanishing_sign (0 : ℝ × ℝ) q hc hz with hp | hn
  · exact ⟨1, one_ne_zero, fun x y ↦ by simpa [q] using hp (x, y)⟩
  · exact ⟨-1, neg_ne_zero.mpr one_ne_zero, fun x y ↦ by
      have := hn (x, y)
      dsimp [q] at this
      linarith⟩

private theorem quadratic_leading_nonneg (a b c d e h : ℝ)
    (hp : ∀ x y : ℝ, 0 < a * x ^ 2 + 2 * b * x * y + c * y ^ 2 +
      2 * d * x + 2 * e * y + h) (x y : ℝ) :
    0 ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
  apply (quadratic_pos_coeff _ (d * x + e * y) h ?_).1
  intro t
  have := hp (t * x) (t * y)
  nlinarith

private theorem chart_injective (a b c : ℂ) (d e f : ℝ)
    (hsing : ∀ s t x y : ℝ,
      (oneLineChart a b c d e f s t x y).det = 0 → t = 0 ∧ x = 0 ∧ y = 0)
    (x y : ℝ) (hz : b * x + c * y = 0) : x = 0 ∧ y = 0 := by
  apply (hsing 0 0 x y ?_).2
  simp [oneLineChart, Matrix.det_fin_two, hz]

private theorem shear_normalize (a b c : ℂ) (d e f r vx vy h s t x y : ℝ)
    (hh : h ≠ 0)
    (hx : (r * b.im) * vx + (r * (b.re + c.im)) / 2 * vy = r * (a.im - e) / 2)
    (hy : (r * (b.re + c.im)) / 2 * vx + (r * c.re) * vy = r * (a.re - f) / 2)
    (hval : h = -r * d - r * (a.im - e) / 2 * vx - r * (a.re - f) / 2 * vy) :
    let κ := (vx : ℂ) + Complex.I * vy
    let P := (r : ℂ) * b * vx + (r : ℂ) * c * vy
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![(r : ℂ) / h, (P - r * a) / h; 0, 1]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, κ; 0, 1]
    let X := A * oneLineChart a b c d e f s t x y * B
    let z := (x + vx * t : ℂ) + Complex.I * (y + vy * t)
    let f₁ := ((r : ℂ) * b - Complex.I * (r : ℂ) * c) / ((2 * h : ℝ) : ℂ)
    let f₂ := ((r : ℂ) * b + Complex.I * (r : ℂ) * c) / ((2 * h : ℝ) : ℂ)
    X 0 0 = f₁ * z + f₂ * star z ∧ (X 0 1).im = -t ∧ X 1 0 = t ∧ X 1 1 = z := by
  dsimp
  constructor
  · simp [oneLineChart, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp; ring_nf
    simp [Complex.I_sq]
  constructor
  · simp [oneLineChart, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im,
      Complex.div_ofReal_re, Complex.div_ofReal_im]
    field_simp
    nlinarith [congrArg (fun q : ℝ => q * x) hx, congrArg (fun q : ℝ => q * y) hy,
      congrArg (fun q : ℝ => q * (vx * t)) hx, congrArg (fun q : ℝ => q * (vy * t)) hy,
      congrArg (fun q : ℝ => q * t) hval]
  constructor
  · simp [oneLineChart, Matrix.mul_apply, Fin.sum_univ_two]
  · apply Complex.ext <;>
      simp [oneLineChart, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> ring

private theorem top_row_of_lower_zero (X : Matrix (Fin 2) (Fin 2) ℂ)
    (h : m2cLowerRow X = 0) : m2cTopRow (X 0) = X := by
  ext i j; fin_cases i
  · rfl
  · exact (congrFun h j).symm

private theorem top_kernel_finrank (W : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ)) :
    Module.finrank ℝ (LinearMap.ker (m2cLowerRow.domRestrict W)) =
      Module.finrank ℝ (W.comap m2cTopRow) := by
  let F := m2cLowerRow.domRestrict W
  let E := W.comap m2cTopRow
  let R : E →ₗ[ℝ] LinearMap.ker F :=
    { toFun β := ⟨⟨m2cTopRow β.val, β.property⟩, by rfl⟩
      map_add' _ _ := by ext i j; exact congrFun (congrFun (map_add m2cTopRow _ _) i) j
      map_smul' _ _ := by ext i j; exact congrFun (congrFun (map_smul m2cTopRow _ _) i) j }
  have hR : Function.Bijective R := by
    constructor
    · intro β γ he
      apply Subtype.val_injective
      exact congrArg (fun X : LinearMap.ker F => X.val.val 0) he
    · intro X
      have hrow := top_row_of_lower_zero X.val.val X.property
      refine ⟨⟨X.val.val 0, ?_⟩, ?_⟩
      · change m2cTopRow (X.val.val 0) ∈ W
        rw [hrow]
        exact X.val.property
      · apply Subtype.val_injective
        apply Subtype.val_injective
        exact hrow
  exact (LinearEquiv.ofBijective R hR).finrank_eq.symm

private theorem lower_rank (W : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ))
    (hW : Module.finrank ℝ W = 4) (hZ : Module.finrank ℝ (W.comap m2cTopRow) = 1) :
    Module.finrank ℝ (LinearMap.range (m2cLowerRow.domRestrict W)) = 3 := by
  have hk := top_kernel_finrank W
  have hh := (m2cLowerRow.domRestrict W).finrank_range_add_finrank_ker
  omega

private theorem im_dual (L : (Fin 2 → ℂ) →ₗ[ℝ] ℝ) :
    ∃ v : Fin 2 → ℂ, ∀ z, (dotProduct z v).im = L z := by
  let v : Fin 2 → ℂ :=
    ![(L ![Complex.I, 0] : ℂ) + Complex.I * L ![1, 0],
      (L ![0, Complex.I] : ℂ) + Complex.I * L ![0, 1]]
  refine ⟨v, ?_⟩
  intro z
  have he : z = (z 0).re • (![1, 0] : Fin 2 → ℂ) +
      (z 0).im • (![Complex.I, 0] : Fin 2 → ℂ) +
      (z 1).re • (![0, 1] : Fin 2 → ℂ) +
      (z 1).im • (![0, Complex.I] : Fin 2 → ℂ) := by
    ext j; fin_cases j <;> apply Complex.ext <;> simp
  have hh := congrArg L he
  simp only [map_add, map_smul, smul_eq_mul] at hh
  simp [dotProduct, Fin.sum_univ_two, v, Complex.mul_im]
  linear_combination -hh

private theorem beta_in_line (W : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ))
    (hW : Module.finrank ℝ W = 4)
    (hsing : ∀ X ∈ W, X.det = 0 → m2cLowerRow X = 0)
    (β : Fin 2 → ℂ) (hβ : ∀ γ ∈ W.comap m2cTopRow, ∃ s : ℝ, s • β = γ)
    (v : Fin 2 → ℂ) (hv : v ≠ 0)
    (hIm : ∀ X ∈ W, (dotProduct (m2cLowerRow X) v).im = 0) :
    dotProduct β v = 0 := by
  by_contra hne
  let F : W →ₗ[ℝ] (Fin 2 → ℂ) :=
    { toFun X := X.val *ᵥ v
      map_add' _ _ := Matrix.add_mulVec _ _ _
      map_smul' _ _ := Matrix.smul_mulVec _ _ _ }
  have hinj : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro X hX
    have hd : X.val.det = 0 := by
      by_contra hd
      have hi := Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det X.val).mpr (isUnit_iff_ne_zero.mpr hd))
      exact hv (hi (by simpa [F] using hX))
    have hl := hsing X.val X.property hd
    have he := top_row_of_lower_zero X.val hl
    have hm : X.val 0 ∈ W.comap m2cTopRow := by
      change m2cTopRow (X.val 0) ∈ W
      rw [he]
      exact X.property
    obtain ⟨s, hs⟩ := hβ (X.val 0) hm
    have hz : (s : ℂ) * dotProduct β v = 0 := by
      have hh := congrFun hX 0
      change dotProduct (X.val 0) v = 0 at hh
      rw [← hs, smul_dotProduct] at hh
      exact hh
    have hs0 : s = 0 := by exact_mod_cast (mul_eq_zero.mp hz).resolve_right hne
    apply Subtype.val_injective
    rw [← he]
    have : X.val 0 = 0 := by simpa [hs0] using hs.symm
    simp [this]
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simpa [Module.finrank_pi_fintype] using hW) (f := F)).mp hinj
  obtain ⟨X, hX⟩ := hsur ![0, Complex.I]
  have hh := hIm X.val X.property
  have hy := congrArg (fun w : Fin 2 → ℂ => (w 1).im) hX
  change (dotProduct (m2cLowerRow X.val) v).im = Complex.I.im at hy
  rw [Complex.I_im] at hy
  exact zero_ne_one (hh.symm.trans hy)

private theorem column_frame (β v : Fin 2 → ℂ) (hβ : β ≠ 0) (hv : v ≠ 0)
    (horth : dotProduct β v = 0) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℂ, IsUnit B.det ∧
      (∀ i, B i 0 = v i) ∧ β ᵥ* B = ![0, 1] := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, β j ≠ 0 := Function.ne_iff.mp hβ
  let w : Fin 2 → ℂ := Pi.single j (β j)⁻¹
  have hw : dotProduct β w = 1 := by
    rw [show w = Pi.single j (β j)⁻¹ from rfl, dotProduct_single]
    exact mul_inv_cancel₀ hj
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![v 0, w 0; v 1, w 1]
  have hb : B.det ≠ 0 := by
    intro hz
    apply hv
    rw [Matrix.det_fin_two] at hz
    change v 0 * w 1 - w 0 * v 1 = 0 at hz
    simp only [dotProduct, Fin.sum_univ_two] at hw horth
    ext i; fin_cases i
    · change v 0 = 0
      linear_combination -v 0 * hw + w 0 * horth + β 1 * hz
    · change v 1 = 0
      linear_combination -v 1 * hw + w 1 * horth - β 0 * hz
  refine ⟨B, isUnit_iff_ne_zero.mpr hb, ?_, ?_⟩
  · intro i
    fin_cases i <;> rfl
  · ext i; fin_cases i
    · exact horth
    · exact hw

private theorem normalized_line (W : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ))
    (hW : Module.finrank ℝ W = 4)
    (hZ : Module.finrank ℝ (W.comap m2cTopRow) = 1)
    (hsing : ∀ X ∈ W, X.det = 0 → m2cLowerRow X = 0) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℂ, IsUnit B.det ∧
      (∀ X ∈ W, ((X * B) 1 0).im = 0) ∧
      (∃ X ∈ W, X * B = !![0, 1; 0, 0]) ∧
      (∀ X ∈ W, X.det = 0 → ∃ s : ℝ, X * B = !![0, (s : ℂ); 0, 0]) := by
  classical
  let E := W.comap m2cTopRow
  have : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by simp [E, hZ] : 0 < Module.finrank ℝ E)
  obtain ⟨β, hβ⟩ := exists_ne (0 : E)
  have hb : β.val ≠ 0 := by intro he; apply hβ; exact Subtype.val_injective he
  have hgen : ∀ γ ∈ E, ∃ s : ℝ, s • β.val = γ := by
    intro γ hγ
    obtain ⟨s, hs⟩ := exists_smul_eq_of_finrank_eq_one hZ hβ (⟨γ, hγ⟩ : E)
    exact ⟨s, congrArg Subtype.val hs⟩
  let H := LinearMap.range (m2cLowerRow.domRestrict W)
  have hH : H < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro ht
    have hh := lower_rank W hW hZ
    change Module.finrank ℝ H = 3 at hh
    rw [ht] at hh
    norm_num [Module.finrank_pi_fintype] at hh
  obtain ⟨L, hL, hHL⟩ := H.exists_le_ker_of_lt_top hH
  obtain ⟨v, hv⟩ := im_dual L
  have hv0 : v ≠ 0 := by
    intro hz
    apply hL
    apply LinearMap.ext
    intro z
    simpa [hz] using (hv z).symm
  have hIm : ∀ X ∈ W, (dotProduct (m2cLowerRow X) v).im = 0 := by
    intro X hX
    rw [hv]
    exact hHL (LinearMap.mem_range_self (m2cLowerRow.domRestrict W) ⟨X, hX⟩)
  have horth := beta_in_line W hW hsing β.val hgen v hv0 hIm
  obtain ⟨B, hB, hcol, hrow⟩ := column_frame β.val v hb hv0 horth
  have htop : m2cTopRow β.val * B = !![0, 1; 0, 0] := by
    ext i j; fin_cases i
    · exact congrFun hrow j
    · fin_cases j <;> change (∑ k : Fin 2, (0 : ℂ) * B k _) = 0 <;> simp
  refine ⟨B, hB, ?_, ⟨m2cTopRow β.val, β.property, htop⟩, ?_⟩
  · intro X hX
    have hh := hIm X hX
    change (dotProduct (X 1) v).im = 0 at hh
    simpa [Matrix.mul_apply, dotProduct, Fin.sum_univ_two, hcol] using hh
  · intro X hX hd
    have hl := hsing X hX hd
    have he := top_row_of_lower_zero X hl
    have hm : X 0 ∈ E := by
      change m2cTopRow (X 0) ∈ W
      rwa [he]
    obtain ⟨s, hs⟩ := hgen (X 0) hm
    refine ⟨s, ?_⟩
    rw [← he, ← hs, map_smul, Matrix.smul_mul, htop]
    ext i j; fin_cases i <;> fin_cases j <;> simp

private noncomputable def frame (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (ha : IsUnit A.det) (hb : IsUnit B.det) :
    Matrix (Fin 2) (Fin 2) ℂ ≃ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  (A.nonsingInvUnit ha).mulLeftLinearEquiv ℝ _ ≪≫ₗ
    (B.nonsingInvUnit hb).mulRightLinearEquiv ℝ

private theorem normalized_chart (W : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ))
    (hW : Module.finrank ℝ W = 4)
    (hZ : Module.finrank ℝ (W.comap m2cTopRow) = 1)
    (hsing : ∀ X ∈ W, X.det = 0 → m2cLowerRow X = 0) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℂ, IsUnit B.det ∧
      ∃ a b c : ℂ, ∃ d e f : ℝ,
      (∀ X ∈ W, ∃ s t x y : ℝ, X * B = oneLineChart a b c d e f s t x y) ∧
      (∀ s t x y : ℝ, (oneLineChart a b c d e f s t x y).det = 0 →
        t = 0 ∧ x = 0 ∧ y = 0) := by
  classical
  obtain ⟨B, hB, hReal, ⟨X₀, hX₀, h₀⟩, hLine⟩ := normalized_line W hW hZ hsing
  let F : W →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun X := ![((X.val * B) 0 1).re, ((X.val * B) 1 0).re,
        ((X.val * B) 1 1).re, ((X.val * B) 1 1).im]
      map_add' X Y := by ext i; fin_cases i <;> simp [Matrix.add_mul]
      map_smul' r X := by ext i; fin_cases i <;> simp }
  have hinj : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro X hX
    have hz : (X.val * B) 1 0 = 0 ∧ (X.val * B) 1 1 = 0 := by
      constructor
      · exact Complex.ext (congrFun hX 1) (hReal X.val X.property)
      · exact Complex.ext (congrFun hX 2) (congrFun hX 3)
    have hd : X.val.det = 0 := by
      have hh : (X.val * B).det = 0 := by rw [Matrix.det_fin_two, hz.1, hz.2]; simp
      rw [Matrix.det_mul] at hh
      exact (mul_eq_zero.mp hh).resolve_right hB.ne_zero
    obtain ⟨s, hs⟩ := hLine X.val X.property hd
    have hs0 : s = 0 := by simpa [F, hs] using congrFun hX 0
    apply Subtype.val_injective
    calc
      X.val = (X.val * B) * B⁻¹ := (Matrix.mul_nonsing_inv_cancel_right B X.val hB).symm
      _ = 0 := by
        rw [hs]
        ext i j; fin_cases i <;> fin_cases j <;> simp [hs0, Matrix.mul_apply, Fin.sum_univ_two]
  have hbij : Function.Bijective F := ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simpa using hW)).mp hinj⟩
  let S := (LinearEquiv.ofBijective F hbij).symm
  let G : W →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun X := X.val * B
      map_add' _ _ := Matrix.add_mul _ _ _
      map_smul' _ _ := Matrix.smul_mul _ _ _ }
  let M := G.comp S.toLinearMap
  have hcoord (u : Fin 4 → ℝ) : F (S u) = u := S.symm_apply_apply u
  have hbase : M (Pi.single 0 1) = !![0, 1; 0, 0] := by
    have hF₀ : F ⟨X₀, hX₀⟩ = Pi.single 0 1 := by
      ext i; fin_cases i <;> simp [F, h₀]
    have hh : S (Pi.single 0 1) = ⟨X₀, hX₀⟩ := by
      apply S.symm.injective
      simpa [S] using hF₀.symm
    exact congrArg G hh |>.trans h₀
  let a := M (Pi.single 1 1) 0 0
  let b := M (Pi.single 2 1) 0 0
  let c := M (Pi.single 3 1) 0 0
  let d := (M (Pi.single 1 1) 0 1).im
  let e := (M (Pi.single 2 1) 0 1).im
  let f := (M (Pi.single 3 1) 0 1).im
  have hformula (s t x y : ℝ) : M ![s, t, x, y] = oneLineChart a b c d e f s t x y := by
    have hsplit : M ![s, t, x, y] = s • M (Pi.single 0 1) + t • M (Pi.single 1 1) +
        x • M (Pi.single 2 1) + y • M (Pi.single 3 1) := by
      simpa [Fin.sum_univ_four] using
        (congrArg M ((Pi.basisFun ℝ (Fin 4)).sum_repr ![s, t, x, y])).symm
    have hc := hcoord ![s, t, x, y]
    have hr := hReal (S ![s, t, x, y]).val (S ![s, t, x, y]).property
    ext i j; fin_cases i <;> fin_cases j
    · rw [hsplit, hbase]
      simp [oneLineChart, a, b, c, Matrix.smul_apply]
      ring
    · apply Complex.ext
      · simpa [F, M, G, oneLineChart] using congrFun hc 0
      · rw [hsplit, hbase]
        simp [oneLineChart, d, e, f, Matrix.smul_apply]
        ring
    · exact Complex.ext (congrFun hc 1) hr
    · apply Complex.ext
      · simpa [F, M, G, oneLineChart] using congrFun hc 2
      · simpa [F, M, G, oneLineChart] using congrFun hc 3
  refine ⟨B, hB, a, b, c, d, e, f, ?_, ?_⟩
  · intro X hX
    refine ⟨F ⟨X, hX⟩ 0, F ⟨X, hX⟩ 1, F ⟨X, hX⟩ 2, F ⟨X, hX⟩ 3, ?_⟩
    have hh := hformula (F ⟨X, hX⟩ 0) (F ⟨X, hX⟩ 1) (F ⟨X, hX⟩ 2) (F ⟨X, hX⟩ 3)
    have hu : ![F ⟨X, hX⟩ 0, F ⟨X, hX⟩ 1, F ⟨X, hX⟩ 2, F ⟨X, hX⟩ 3] = F ⟨X, hX⟩ := by
      ext i; fin_cases i <;> rfl
    rw [hu] at hh
    simpa [M, G, S] using hh
  · intro s t x y hd
    let X := S ![s, t, x, y]
    have he : X.val * B = oneLineChart a b c d e f s t x y := hformula s t x y
    have hdX : X.val.det = 0 := by
      have hh : (X.val * B).det = 0 := he ▸ hd
      rw [Matrix.det_mul] at hh
      exact (mul_eq_zero.mp hh).resolve_right hB.ne_zero
    obtain ⟨q, hq⟩ := hLine X.val X.property hdX
    have hh := he.symm.trans hq
    refine ⟨?_, ?_, ?_⟩
    · simpa [oneLineChart] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 1 0).re) hh
    · simpa [oneLineChart] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 1 1).re) hh
    · simpa [oneLineChart] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 1 1).im) hh

private theorem normalized_quadratic (b c z : ℂ) (r h : ℝ) :
    (((r : ℂ) * b - Complex.I * (r : ℂ) * c) / ((2 * h : ℝ) : ℂ) * z ^ 2 +
      ((r : ℂ) * b + Complex.I * (r : ℂ) * c) / ((2 * h : ℝ) : ℂ) *
        (Complex.normSq z : ℂ)).im =
      (r * b.im * z.re ^ 2 + r * (b.re + c.im) * z.re * z.im +
        r * c.re * z.im ^ 2) / h := by
  simp only [pow_two, Complex.add_im, Complex.mul_im, Complex.mul_re,
    Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  simp [Complex.normSq_apply]
  field_simp; ring

private theorem chart_exists_normal_form (a b c : ℂ) (d e f : ℝ)
    (hsing : ∀ s t x y : ℝ,
      (oneLineChart a b c d e f s t x y).det = 0 → t = 0 ∧ x = 0 ∧ y = 0) :
    ∃ f₁ f₂ : ℂ, ∃ A B : Matrix (Fin 2) (Fin 2) ℂ,
      Complex.normSq f₁ < Complex.normSq f₂ ∧ ‖f₁‖ ≤ f₂.im ∧
      IsUnit A.det ∧ IsUnit B.det ∧
      ∀ s t x y : ℝ, A * oneLineChart a b c d e f s t x y * B ∈
        Submodule.span ℝ (Set.range (W_nf f₁ f₂)) := by
  obtain ⟨r, hr, hp⟩ := chart_orientation a b c d e f
    (fun s t x y hd => (hsing s t x y hd).1)
  have hpos : ∀ x y : ℝ, 0 < (r * b.im) * x ^ 2 + 2 * (r * (b.re + c.im) / 2) * x * y +
      (r * c.re) * y ^ 2 + 2 * (r * (a.im - e) / 2) * x +
      2 * (r * (a.re - f) / 2) * y + (-r * d) := by
    intro x y
    nlinarith [hp x y]
  obtain ⟨vx, vy, hx, hy, hh⟩ := complete_square _ _ _ _ _ _ hpos
  let h := -r * d - r * (a.im - e) / 2 * vx - r * (a.re - f) / 2 * vy
  have hhp : 0 < h := hh
  have hhn : h ≠ 0 := ne_of_gt hhp
  let f₁ := ((r : ℂ) * b - Complex.I * (r : ℂ) * c) / ((2 * h : ℝ) : ℂ)
  let f₂ := ((r : ℂ) * b + Complex.I * (r : ℂ) * c) / ((2 * h : ℝ) : ℂ)
  let κ := (vx : ℂ) + Complex.I * vy
  let P := (r : ℂ) * b * vx + (r : ℂ) * c * vy
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![(r : ℂ) / h, (P - r * a) / h; 0, 1]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, κ; 0, 1]
  have hn : ‖f₁‖ ≤ f₂.im := norm_le_im f₁ f₂ (by
    intro z
    rw [show (f₁ * z ^ 2 + f₂ * (Complex.normSq z : ℂ)).im =
        (r * b.im * z.re ^ 2 + r * (b.re + c.im) * z.re * z.im +
          r * c.re * z.im ^ 2) / h from normalized_quadratic b c z r h]
    apply div_nonneg _ hhp.le
    have hlead := quadratic_leading_nonneg _ _ _ _ _ _ hpos z.re z.im
    nlinarith)
  have hne : Complex.normSq f₁ ≠ Complex.normSq f₂ := by
    intro he
    have hd := row_pair_det_ne b c (chart_injective a b c d e f hsing)
    have hh := normalized_mod_diff b c r h
    change Complex.normSq f₂ - Complex.normSq f₁ = _ at hh
    rw [he, sub_self] at hh
    have hscale := pow_ne_zero 2 (div_ne_zero hr hhn)
    have hz := (mul_eq_zero.mp hh.symm).resolve_left hscale
    exact hd (by linarith)
  refine ⟨f₁, f₂, A, B, ?_, hn, ?_, ?_, ?_⟩
  · apply lt_of_le_of_ne _ hne
    have hsq := mul_self_le_mul_self (norm_nonneg f₁) hn
    rw [Complex.norm_mul_self_eq_normSq] at hsq
    simp only [Complex.normSq_apply] at hsq ⊢
    nlinarith [sq_nonneg f₂.re]
  · simp [A, Matrix.det_fin_two, hr, hhn]
  · simp [B, Matrix.det_fin_two]
  · intro s t x y
    let X := A * oneLineChart a b c d e f s t x y * B
    let z : ℂ := (x + vx * t : ℂ) + Complex.I * (y + vy * t)
    have he := shear_normalize a b c d e f r vx vy h s t x y hhn hx hy rfl
    change X 0 0 = f₁ * z + f₂ * star z ∧ (X 0 1).im = -t ∧ X 1 0 = t ∧ X 1 1 = z at he
    have hX : X = normalMatrix f₁ f₂ ((X 0 1).re + Complex.I * t) z := by
      ext i j; fin_cases i <;> fin_cases j
      · exact he.1
      · apply Complex.ext <;> simp [normalMatrix, he.2.1]
      · simpa [normalMatrix] using he.2.2.1
      · simpa [normalMatrix] using he.2.2.2
    change X ∈ _
    rw [hX]
    exact normalMatrix_mem_span _ _ _ _

/-- A real four-space with a one-dimensional singular locus has an exact
normal form under invertible complex row and column operations. The argument
includes degenerate semidefinite quadratic forms. -/
public theorem m2c_d_one_exists_normal_form
    (W : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ)) (hW : Module.finrank ℝ W = 4)
    (hZ : Module.finrank ℝ (W.comap m2cTopRow) = 1)
    (hsing : ∀ X ∈ W, X.det = 0 → m2cLowerRow X = 0) :
    ∃ f₁ f₂ : ℂ, ∃ A B : Matrix (Fin 2) (Fin 2) ℂ,
      Complex.normSq f₁ < Complex.normSq f₂ ∧ ‖f₁‖ ≤ f₂.im ∧
      IsUnit A.det ∧ IsUnit B.det ∧
      ∀ X, X ∈ W ↔ A * X * B ∈ Submodule.span ℝ (Set.range (W_nf f₁ f₂)) := by
  classical
  obtain ⟨B₀, hB₀, a, b, c, d, e, f, hforward, hs⟩ := normalized_chart W hW hZ hsing
  obtain ⟨f₁, f₂, A, B₁, hmod, him, ha, hb, hnf⟩ :=
    chart_exists_normal_form a b c d e f hs
  let B := B₀ * B₁
  have hB : IsUnit B.det := by simpa [B, Matrix.det_mul] using hB₀.mul hb
  have hmem : ∀ X ∈ W, A * X * B ∈ Submodule.span ℝ (Set.range (W_nf f₁ f₂)) := by
    intro X hX
    obtain ⟨s, t, x, y, he⟩ := hforward X hX
    have hh := hnf s t x y
    rw [← he] at hh
    simpa only [B, Matrix.mul_assoc] using hh
  let E := frame A B ha hB
  have hle : W.map E.toLinearMap ≤ Submodule.span ℝ (Set.range (W_nf f₁ f₂)) := by
    rintro _ ⟨X, hX, rfl⟩
    exact hmem X hX
  have hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range (W_nf f₁ f₂))) ≤ 4 := by
    refine (finrank_span_le_card _).trans ?_
    simpa only [Set.toFinset_card, Fintype.card_fin] using Fintype.card_range_le (W_nf f₁ f₂)
  have heq : W.map E.toLinearMap = Submodule.span ℝ (Set.range (W_nf f₁ f₂)) :=
    Submodule.eq_of_le_of_finrank_le hle (by rwa [E.finrank_map_eq W, hW])
  refine ⟨f₁, f₂, A, B, hmod, him, ha, hB, fun X ↦ ⟨hmem X, ?_⟩⟩
  intro hx
  have hx' : E X ∈ W.map E.toLinearMap := by rw [heq]; exact hx
  obtain ⟨Y, hY, heY⟩ := hx'
  exact E.injective heY ▸ hY

/-- The one-line singular stratum satisfies the real rank bound unconditionally. -/
public theorem m2c_d_one_rank_le_eight
    (W : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ)) (hW : Module.finrank ℝ W = 4)
    (hZ : Module.finrank ℝ (W.comap m2cTopRow) = 1)
    (hsing : ∀ X ∈ W, X.det = 0 → m2cLowerRow X = 0)
    (T : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (hT : ∀ k, T k ∈ W) :
    HasRankLe (fun k ↦ realify₂ (T k)) 8 := by
  obtain ⟨f₁, f₂, A, B, hmod, him, ha, hb, he⟩ :=
    m2c_d_one_exists_normal_form W hW hZ hsing
  exact m2c_rank_le_eight_of_normal_form T f₁ f₂ hmod him A B ha hb
    (fun k ↦ (he (T k)).mp (hT k))

private def rf : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℝ where
  toFun := realify₂
  map_add' A B := by ext i j; fin_cases i <;> fin_cases j <;> simp [realify₂, add_comm]
  map_smul' r A := by ext i j; fin_cases i <;> fin_cases j <;> simp [realify₂]

private theorem rf_apply (X : Matrix (Fin 2) (Fin 2) ℂ) : rf X = realify₂ X := rfl

private theorem rf_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    realify₂ (A * B) = realify₂ A * realify₂ B := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [realify₂, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four,
      Complex.mul_re, Complex.mul_im] <;> ring

private theorem rf_transpose {T : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ}
    (h : HasRankLe (fun k ↦ realify₂ (T k)) 8) :
    HasRankLe (fun k ↦ realify₂ ((T k)ᵀ)) 8 := by
  let J : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1, -1, 1, -1]
  have he (X : Matrix (Fin 2) (Fin 2) ℂ) : realify₂ (Xᵀ) = J * (realify₂ X)ᵀ * J := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [realify₂, J, Matrix.mul_apply, Fin.sum_univ_four]
  simpa only [he] using
    hasRankLe_mul_right J (hasRankLe_mul_left J (hasRankLe_transpose h))

private theorem rf_frame_back (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (ha : IsUnit A.det) (hb : IsUnit B.det) (T : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (h : HasRankLe (fun k ↦ realify₂ (A * T k * B)) 8) :
    HasRankLe (fun k ↦ realify₂ (T k)) 8 := by
  simpa only [← rf_mul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A ha,
    Matrix.one_mul, Matrix.mul_nonsing_inv_cancel_right B _ hb] using
    hasRankLe_mul_right (realify₂ B⁻¹) (hasRankLe_mul_left (realify₂ A⁻¹) h)

/-- The real span of all singular matrices in a real matrix subspace. -/
@[expose] public def m2cSingularSpan (W : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ)) :
    Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ) :=
  Submodule.span ℝ {X : Matrix (Fin 2) (Fin 2) ℂ | X ∈ W ∧ X.det = 0}

private theorem singularSpan_map
    (e : Matrix (Fin 2) (Fin 2) ℂ ≃ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (hd : ∀ X, (e X).det = 0 ↔ X.det = 0) (W : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ)) :
    m2cSingularSpan (W.map e.toLinearMap) = (m2cSingularSpan W).map e.toLinearMap := by
  unfold m2cSingularSpan
  rw [Submodule.map_span]
  congr 1
  ext Y
  constructor
  · rintro ⟨⟨X, hX, rfl⟩, hdet⟩; exact ⟨X, ⟨hX, (hd X).mp hdet⟩, rfl⟩
  · rintro ⟨X, ⟨hX, hdet⟩, rfl⟩; exact ⟨⟨X, hX, rfl⟩, (hd X).mpr hdet⟩

private theorem singularSpan_finrank (W : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ))
    (hsing : ∀ X ∈ W, X.det = 0 → m2cLowerRow X = 0) :
    Module.finrank ℝ (m2cSingularSpan W) = Module.finrank ℝ (W.comap m2cTopRow) := by
  let E := W.comap m2cTopRow
  let r : E →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ := m2cTopRow.comp E.subtype
  have hr : Function.Injective r := by
    intro X Y h
    apply Subtype.val_injective
    exact congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ X 0) h
  have he : LinearMap.range r = m2cSingularSpan W := by
    apply le_antisymm
    · rintro X ⟨β, rfl⟩
      apply Submodule.subset_span
      exact ⟨β.property, show Matrix.det !![β.val 0, β.val 1; 0, 0] = 0 by
        simp [Matrix.det_fin_two]⟩
    · apply Submodule.span_le.mpr
      rintro X ⟨hX, hdet⟩
      have hx := top_row_of_lower_zero X (hsing X hX hdet)
      exact ⟨⟨X 0, by change m2cTopRow (X 0) ∈ W; rwa [hx]⟩, hx⟩
  rw [← he]
  exact LinearMap.finrank_range_of_inj hr

private theorem common_image
    (W : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ)) (hW : Module.finrank ℝ W = 4)
    (hzero : ∃ X ∈ W, X ≠ 0 ∧ X.det = 0)
    (hsing : ∀ X ∈ W, X.det = 0 → m2cLowerRow X = 0)
    (T : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (hT : ∀ k, T k ∈ W)
    (plane : Module.finrank ℝ (W.comap m2cTopRow) = 2 →
      HasRankLe (fun k ↦ realify₂ (T k)) 8) : HasRankLe (fun k ↦ realify₂ (T k)) 8 := by
  have hd : 0 < Module.finrank ℝ (W.comap m2cTopRow) := by
    rw [← singularSpan_finrank W hsing]
    obtain ⟨X, hX, hn, hd⟩ := hzero
    exact Module.finrank_pos_iff.mpr ⟨⟨⟨X, Submodule.subset_span ⟨hX, hd⟩⟩, 0,
      fun h ↦ hn (congrArg Subtype.val h)⟩⟩
  by_cases h₁ : Module.finrank ℝ (W.comap m2cTopRow) = 1
  · exact m2c_d_one_rank_le_eight W hW h₁ hsing T hT
  by_cases h₂ : Module.finrank ℝ (W.comap m2cTopRow) = 2
  · exact plane h₂
  apply m2c_common_image_codim_le_one_rank_le_eight W hW _ T hT
  have he := top_kernel_finrank W
  omega

private theorem four_space_rank (n : ℕ)
    (commonImage : ∀ (W : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ)),
      Module.finrank ℝ W = 4 → (∃ X ∈ W, X ≠ 0 ∧ X.det = 0) →
      (∀ X ∈ W, X.det = 0 → m2cLowerRow X = 0) →
      Module.finrank ℝ (m2cSingularSpan W) = n →
      ∀ T : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ, (∀ k, T k ∈ W) →
        HasRankLe (fun k ↦ realify₂ (T k)) 8)
    (W : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ)) (hW : Module.finrank ℝ W = 4)
    (hn : Module.finrank ℝ (m2cSingularSpan W) = n)
    (T : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (hT : ∀ k, T k ∈ W) :
    HasRankLe (fun k ↦ realify₂ (T k)) 8 := by
  classical
  let b := Module.finBasisOfFinrankEq ℝ W hW
  let U : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦ (b k).val
  have hspan : Submodule.span ℝ (Set.range U) = W := by
    have h := congrArg (Submodule.map W.subtype) b.span_eq
    simpa only [Submodule.map_span, ← Set.range_comp, Submodule.map_top,
      Submodule.range_subtype, Function.comp_def, Submodule.subtype_apply] using h
  have hu : HasRankLe (fun k ↦ realify₂ (U k)) 8 := by
    by_cases hz : ∃ X ∈ W, X ≠ 0 ∧ X.det = 0
    · rcases m2c_singular_locus_dichotomy W hz with hp | ⟨A, B, ha, hb, hs⟩
      · obtain ⟨B₁, h₁, B₂, h₂, hd₁, hd₂, hunit⟩ := hp
        exact m2c_independent_singular_pair_rank_le_eight U B₁ B₂
          (hspan.symm ▸ h₁) (hspan.symm ▸ h₂) hd₁ hd₂ hunit
      · have hxform (e : Matrix (Fin 2) (Fin 2) ℂ ≃ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
            (hd : ∀ X, (e X).det = 0 ↔ X.det = 0)
            (hr : ∀ X ∈ W, X.det = 0 → m2cLowerRow (e X) = 0) :
            HasRankLe (fun k ↦ realify₂ (e (U k))) 8 := by
          let V := W.map e.toLinearMap
          have hv : Module.finrank ℝ V = 4 := (e.finrank_map_eq W).trans hW
          have hzero : ∃ X ∈ V, X ≠ 0 ∧ X.det = 0 := by
            obtain ⟨X, hX, hn, hdet⟩ := hz
            exact ⟨e X, ⟨X, hX, rfl⟩, by simpa using hn, (hd X).mpr hdet⟩
          have hvn : Module.finrank ℝ (m2cSingularSpan V) = n := by
            dsimp only [V]
            rw [singularSpan_map e hd W, e.finrank_map_eq]
            exact hn
          apply commonImage V hv hzero _ hvn (fun k ↦ e (U k)) _
          · rintro Y ⟨X, hX, rfl⟩ hdet; exact hr X hX ((hd X).mp hdet)
          · intro k; exact ⟨U k, (b k).property, rfl⟩
        rcases hs with hi | hk
        · apply rf_frame_back A B ha hb U
          apply hxform (frame A B ha hb) _ hi
          intro X
          change (A * X * B).det = 0 ↔ X.det = 0
          simp [Matrix.det_mul, ha.ne_zero, hb.ne_zero]
        · apply rf_frame_back A B ha hb U
          have hh := hxform ((frame A B ha hb).trans (Matrix.transposeLinearEquiv _ _ ℝ ℂ))
          have hd : ∀ X, ((A * X * B)ᵀ).det = 0 ↔ X.det = 0 := by
            intro X; simp [Matrix.det_mul, ha.ne_zero, hb.ne_zero]
          have hr : ∀ X ∈ W, X.det = 0 → m2cLowerRow ((A * X * B)ᵀ) = 0 := by
            intro X hX hx
            exact funext (Fin.forall_fin_two.mpr (hk X hX hx))
          exact rf_transpose (hh hd hr)
    · apply m2c_division_realify_rank_le_eight U
      intro c hc hd
      apply hz ⟨_, (show ∑ k, c k • U k ∈ W from
        Submodule.sum_mem W (fun k _ ↦ W.smul_mem _ (b k).property)), ?_, hd⟩
      intro he
      exact hc (funext (Fintype.linearIndependent_iff.mp
        (b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)) c he))
  have hr := hasRankLe_slice_map (fun k j ↦ b.repr ⟨T k, hT k⟩ j) hu
  convert hr using 1
  funext k
  have he := congrArg (rf.comp W.subtype) (b.sum_repr ⟨T k, hT k⟩)
  change realify₂ (T k) = ∑ j, b.repr ⟨T k, hT k⟩ j • realify₂ (U j)
  simpa only [map_sum, map_smul, LinearMap.comp_apply, Submodule.subtype_apply, rf_apply] using he.symm

/-- Every four-slice complex two by two tensor satisfies the real rank bound,
assuming only the real invariant-plane bound. Slice spans may have any dimension. -/
public theorem m2c_universal_rank_le_eight_of_invPlane (invPlane : RealInvariantPlaneBound)
    (T : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) : HasRankLe (fun k ↦ realify₂ (T k)) 8 := by
  obtain ⟨W, hW, hT⟩ := m2c_slices_in_four_space T
  refine four_space_rank (Module.finrank ℝ (m2cSingularSpan W)) ?_ W hW rfl T hT
  intro V hv hz hs _ U hU
  exact common_image V hv hz hs U hU
    (fun h₂ ↦ m2c_d_two_rank_le_eight_of_invPlane invPlane V hv h₂ hs U hU)

/-- The common-image or common-kernel singular two-plane stratum, intrinsically
specified by its singular span and absence of a transverse singular pair. -/
@[expose] public def M2CPlaneStratum (W : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ)) : Prop :=
  Module.finrank ℝ (m2cSingularSpan W) = 2 ∧
    ¬ ∃ B₁ ∈ W, ∃ B₂ ∈ W, B₁.det = 0 ∧ B₂.det = 0 ∧ IsUnit (B₁ + B₂).det

/-- Outside the singular two-plane stratum, no invariant-plane hypothesis is needed. -/
public theorem m2c_d_ne_two_rank_le_eight (T : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (hW : Module.finrank ℝ (Submodule.span ℝ (Set.range T)) = 4)
    (hnot : ¬ M2CPlaneStratum (Submodule.span ℝ (Set.range T))) :
    HasRankLe (fun k ↦ realify₂ (T k)) 8 := by
  classical
  let W := Submodule.span ℝ (Set.range T)
  by_cases hp : ∃ B₁ ∈ W, ∃ B₂ ∈ W,
      B₁.det = 0 ∧ B₂.det = 0 ∧ IsUnit (B₁ + B₂).det
  · obtain ⟨B₁, h₁, B₂, h₂, hd₁, hd₂, hu⟩ := hp
    exact m2c_independent_singular_pair_rank_le_eight T B₁ B₂ h₁ h₂ hd₁ hd₂ hu
  · have hne : Module.finrank ℝ (m2cSingularSpan W) ≠ 2 := fun hd ↦ hnot ⟨hd, hp⟩
    refine four_space_rank (Module.finrank ℝ (m2cSingularSpan W)) ?_
      W hW rfl T (fun k ↦ Submodule.subset_span ⟨k, rfl⟩)
    intro V hv hz hs hn U hU
    exact common_image V hv hz hs U hU (fun h₂ ↦
      False.elim (hne (hn.symm.trans ((singularSpan_finrank V hs).trans h₂))))

end Maxrank444.Real
