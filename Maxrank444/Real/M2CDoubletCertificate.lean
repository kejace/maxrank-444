module

public import Maxrank444.Real.M2CVerticalLineRank8
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic

/-!
# Algebraic doublets for the realification of `M₂(ℂ)`

The coordinates are `(Re z₁, Im z₁, Re z₂, Im z₂)`, as in `realify₂`.
A doublet consists of two real outer products; its even and odd parts have
respectively diagonal and off-diagonal complex blocks.
-/

@[expose] public section

namespace Maxrank444.Real

open Matrix

/-- Real coordinates of a pair of complex numbers. -/
def doubletVector (a b : ℂ) : Fin 4 → ℝ := ![a.re, a.im, b.re, b.im]

/-- The real functional represented by `b` is `z ↦ Re(conj b * z)`. -/
def doubletPairing (b z : ℂ) : ℝ := (star b * z).re

/-- The real matrix of the map `z ↦ a Re(conj b * z)`. -/
def complexOuter (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a.re * b.re, a.re * b.im; a.im * b.re, a.im * b.im]

/-- Assemble four real two-by-two blocks in interleaved coordinates. -/
def doubletBlocks (A B C D : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![A 0 0, A 0 1, B 0 0, B 0 1; A 1 0, A 1 1, B 1 0, B 1 1;
     C 0 0, C 0 1, D 0 0, D 0 1; C 1 0, C 1 1, D 1 0, D 1 1]

/-- Parameters of a pair of real outer products. Zero factors are allowed. -/
structure Doublet where
  a₁ : ℂ
  a₂ : ℂ
  b₁ : ℂ
  b₂ : ℂ

/-- The first outer product. -/
def Doublet.plus (D : Doublet) : Matrix (Fin 4) (Fin 4) ℝ :=
  vecMulVec (doubletVector D.a₁ D.a₂) (doubletVector D.b₁ D.b₂)

/-- The second outer product, with both second complex components negated. -/
def Doublet.minus (D : Doublet) : Matrix (Fin 4) (Fin 4) ℝ :=
  vecMulVec (doubletVector D.a₁ (-D.a₂)) (doubletVector D.b₁ (-D.b₂))

/-- The diagonal part. -/
noncomputable def Doublet.even (D : Doublet) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • (D.plus + D.minus)

/-- The off-diagonal part. -/
noncomputable def Doublet.odd (D : Doublet) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • (D.plus - D.minus)

/-- Corrected Lemma 2.5: the half-sum has precisely the two diagonal blocks. -/
theorem doublet_even_blocks (D : Doublet) :
    D.even = doubletBlocks (complexOuter D.a₁ D.b₁) 0 0 (complexOuter D.a₂ D.b₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Doublet.even, Doublet.plus, Doublet.minus, doubletVector, complexOuter,
      doubletBlocks, vecMulVec] <;> ring

/-- Corrected Lemma 2.5: the half-difference has precisely the two odd blocks. -/
theorem doublet_odd_blocks (D : Doublet) :
    D.odd = doubletBlocks 0 (complexOuter D.a₁ D.b₂) (complexOuter D.a₂ D.b₁) 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Doublet.odd, Doublet.plus, Doublet.minus, doubletVector, complexOuter,
      doubletBlocks, vecMulVec] <;> ring

/-- Any four-slice tensor in the even/odd span of four doublets has real rank at most eight. -/
theorem hasRankLe_eight_of_doublets (T : Tensor3 ℝ 4 4 4) (D : Fin 4 → Doublet)
    (h : ∀ k, ∃ e o : Fin 4 → ℝ, T k = ∑ m, (e m • (D m).even + o m • (D m).odd)) :
    HasRankLe T 8 := by
  choose e o he using h
  refine ⟨(fun l => Fin.addCases (fun m : Fin 4 => doubletVector (D m).a₁ (D m).a₂)
      (fun m : Fin 4 => doubletVector (D m).a₁ (-(D m).a₂)) l),
    (fun l => Fin.addCases (fun m : Fin 4 => doubletVector (D m).b₁ (D m).b₂)
      (fun m : Fin 4 => doubletVector (D m).b₁ (-(D m).b₂)) l),
    (fun l => Fin.addCases (fun (m : Fin 4) k => (e k m + o k m) / 2)
      (fun (m : Fin 4) k => (e k m - o k m) / 2) l), ?_⟩
  intro k i j
  rw [he k]
  change _ = ∑ l : Fin (4 + 4), _
  rw [Fin.sum_univ_add]
  simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Fin.addCases_left,
    Fin.addCases_right, Doublet.even, Doublet.odd, Doublet.plus, Doublet.minus,
    vecMulVec_apply, smul_eq_mul, Matrix.sub_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  ring

/-- The real ratio determining the second intersection of the circle and the line. -/
noncomputable def circleRatio (f₁ f₂ : ℂ) : ℝ :=
  (Complex.normSq f₁ - Complex.normSq f₂) / Complex.normSq (f₁ + f₂)

/-- Strict domination excludes the vanishing of the circle direction. -/
theorem circle_direction_ne_zero (f₁ f₂ : ℂ)
    (h : Complex.normSq f₁ < Complex.normSq f₂) : f₁ + f₂ ≠ 0 := by
  intro he
  have hf : f₂ = -f₁ := eq_neg_of_add_eq_zero_right he
  rw [hf, Complex.normSq_neg] at h
  exact (lt_irrefl _ h)

/-- The second circle intersection has a strictly negative line parameter. -/
theorem circleRatio_neg (f₁ f₂ : ℂ)
    (h : Complex.normSq f₁ < Complex.normSq f₂) : circleRatio f₁ f₂ < 0 := by
  exact div_neg_of_neg_of_pos (sub_neg.mpr h)
    (Complex.normSq_pos.mpr (circle_direction_ne_zero f₁ f₂ h))

/-- Exact, unsquared circle-intersection identity. -/
theorem circle_intersection_normSq (f₁ f₂ : ℂ)
    (h : Complex.normSq f₁ < Complex.normSq f₂) :
    Complex.normSq ((circleRatio f₁ f₂ : ℂ) * (f₁ + f₂) - f₁) = Complex.normSq f₂ := by
  have hr : circleRatio f₁ f₂ * Complex.normSq (f₁ + f₂) =
      Complex.normSq f₁ - Complex.normSq f₂ :=
    div_mul_cancel₀ _ (ne_of_gt (Complex.normSq_pos.mpr (circle_direction_ne_zero f₁ f₂ h)))
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hr ⊢
  linear_combination (circleRatio f₁ f₂ - 1) * hr

/-- A unit square root at the second circle intersection, with a nonreal branch. -/
theorem circle_unit_root (f₁ f₂ : ℂ) (h : Complex.normSq f₁ < Complex.normSq f₂) :
    ∃ w : ℂ, w ^ 2 = f₂ / ((circleRatio f₁ f₂ : ℂ) * (f₁ + f₂) - f₁) ∧
      Complex.normSq w = 1 ∧ (star w).im ≠ 0 ∧
      f₁ * w + f₂ * star w = (circleRatio f₁ f₂ : ℂ) * (f₁ + f₂) * w := by
  let ρ := circleRatio f₁ f₂
  let d := (ρ : ℂ) * (f₁ + f₂) - f₁
  have hρ : ρ < 0 := circleRatio_neg f₁ f₂ h
  have hn : Complex.normSq d = Complex.normSq f₂ := circle_intersection_normSq f₁ f₂ h
  have hf : 0 < Complex.normSq f₂ := lt_of_le_of_lt (Complex.normSq_nonneg f₁) h
  have hd : d ≠ 0 := Complex.normSq_pos.mp (hn ▸ hf)
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (f₂ / d) (by norm_num : 0 < (2 : ℕ))
  have he : w ^ 2 * d = f₂ := (eq_div_iff hd).mp hw
  have hu : Complex.normSq w = 1 := by
    have hh := congrArg Complex.normSq hw
    simp only [map_pow, Complex.normSq_div, hn, div_self (ne_of_gt hf)] at hh
    nlinarith [Complex.normSq_nonneg w]
  have hwc : w * star w = 1 := by
    simpa [hu] using Complex.mul_conj w
  have hi : (star w).im ≠ 0 := by
    intro hz
    have hz' : w.im = 0 := by simpa using hz
    have hs : w ^ 2 = 1 := by
      apply Complex.ext
      · simpa [pow_two, Complex.mul_re, hz', Complex.normSq_apply] using hu
      · simp [pow_two, Complex.mul_im, hz']
    have he' : ((ρ - 1 : ℝ) : ℂ) * (f₁ + f₂) = 0 := by
      rw [hs, one_mul] at he
      dsimp [d] at he
      push_cast
      linear_combination he
    exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith))
      (circle_direction_ne_zero f₁ f₂ h)) he'
  refine ⟨w, hw, hu, hi, ?_⟩
  calc
    f₁ * w + f₂ * star w = f₁ * w + (w ^ 2 * d) * star w := by rw [he]
    _ = f₁ * w + d * w := by rw [pow_two]; linear_combination d * w * hwc
    _ = (ρ : ℂ) * (f₁ + f₂) * w := by dsimp [d]; ring

/-- The unsquared sign identity; no choice of a square-root branch affects its sign. -/
theorem unsquared_sign_lemma (ρ : ℝ) (g f₂ w : ℂ) (hρ : ρ < 0)
    (hu : Complex.normSq w = 1) (hJ : (star w).im ≠ 0)
    (hc : ((ρ - 1 : ℝ) : ℂ) * g * w ^ 2 = f₂ * (1 - w ^ 2)) :
    let J := (star w).im
    let K : ℝ := 2 * ρ * J ^ 2 / (ρ - 1)
    0 < K ∧ ((ρ : ℂ) * w * g) * (J : ℂ) = Complex.I * (K : ℂ) * f₂ := by
  dsimp only
  let J := (star w).im
  let K : ℝ := 2 * ρ * J ^ 2 / (ρ - 1)
  have hr : ρ - 1 ≠ 0 := by linarith
  have hw : w ≠ 0 := by
    intro hz
    simp [hz] at hu
  have hi : 1 - w ^ 2 = 2 * Complex.I * (J : ℂ) * w := by
    apply Complex.ext <;>
      simp [J, pow_two, Complex.mul_re, Complex.mul_im, Complex.normSq_apply] at hu ⊢ <;>
      nlinarith
  have he : ((ρ - 1 : ℝ) : ℂ) * g * w = 2 * Complex.I * (J : ℂ) * f₂ := by
    apply mul_right_cancel₀ hw
    calc
      _ = f₂ * (1 - w ^ 2) := by linear_combination hc
      _ = _ := by rw [hi]; ring
  have hK : K * (ρ - 1) = 2 * ρ * J ^ 2 := div_mul_cancel₀ _ hr
  have hKc := congrArg (fun x : ℝ => (x : ℂ)) hK
  push_cast at hKc
  refine ⟨div_pos_of_neg_of_neg
    (mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero hJ)) (by linarith), ?_⟩
  change ((ρ : ℂ) * w * g) * (J : ℂ) = Complex.I * (K : ℂ) * f₂
  apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hr)
  push_cast at he ⊢
  linear_combination (ρ : ℂ) * (J : ℂ) * he - Complex.I * f₂ * hKc

/-- The circle data satisfy the sign lemma, with a nonreal `Λ` off the imaginary line. -/
theorem circle_sign_data (f₁ f₂ : ℂ) (h : Complex.normSq f₁ < Complex.normSq f₂)
    (hf : f₂.re ≠ 0) :
    ∃ w : ℂ, Complex.normSq w = 1 ∧ (star w).im ≠ 0 ∧
      f₁ * w + f₂ * star w = (circleRatio f₁ f₂ : ℂ) * (f₁ + f₂) * w ∧
      ((circleRatio f₁ f₂ : ℂ) * w * (f₁ + f₂)).im ≠ 0 ∧
      ∃ K : ℝ, 0 < K ∧
        ((circleRatio f₁ f₂ : ℂ) * w * (f₁ + f₂)) * ((star w).im : ℂ) =
          Complex.I * (K : ℂ) * f₂ := by
  obtain ⟨w, hw, hu, hJ, hp⟩ := circle_unit_root f₁ f₂ h
  have hd : (circleRatio f₁ f₂ : ℂ) * (f₁ + f₂) - f₁ ≠ 0 := by
    apply Complex.normSq_pos.mp
    rw [circle_intersection_normSq f₁ f₂ h]
    exact lt_of_le_of_lt (Complex.normSq_nonneg f₁) h
  have he := (eq_div_iff hd).mp hw
  have hc : ((circleRatio f₁ f₂ - 1 : ℝ) : ℂ) * (f₁ + f₂) * w ^ 2 =
      f₂ * (1 - w ^ 2) := by
    push_cast
    linear_combination he
  obtain ⟨hK, hs⟩ := unsquared_sign_lemma _ _ _ _ (circleRatio_neg f₁ f₂ h) hu hJ hc
  refine ⟨w, hu, hJ, hp, ?_, _, hK, hs⟩
  intro hz
  have hh := congrArg Complex.im hs
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, zero_add, sub_zero, one_mul,
    add_zero] at hz hh
  rw [hz, zero_mul] at hh
  exact (mul_ne_zero (ne_of_gt hK) hf) hh.symm

/-- Astra's fixed algebraic replacement for a sufficiently large real parameter. -/
noncomputable def etaLarge (v a₂ b₂ c₂ a₁ b₁ : ℝ) : ℝ :=
  2 + |v| + (|b₂| + |c₂|) / a₂ + if a₁ = 0 then 0 else |b₁ / a₁|

private theorem etaLarge_bounds (v a₂ b₂ c₂ a₁ b₁ : ℝ) (ha : 0 < a₂) :
    let u := etaLarge v a₂ b₂ c₂ a₁ b₁
    1 < u ∧ |v| < u ∧ |b₂| + |c₂| < a₂ * u ∧
      (a₁ ≠ 0 → |b₁ / a₁| < u) := by
  have hq : 0 ≤ (|b₂| + |c₂|) / a₂ := div_nonneg (by positivity) ha.le
  have he : 0 ≤ if a₁ = 0 then 0 else |b₁ / a₁| := by split <;> positivity
  have hv := abs_nonneg v
  dsimp only [etaLarge]
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · rw [mul_comm a₂]
    apply (div_lt_iff₀ ha).mp
    linarith
  · intro hn
    rw [ite_eq_right hn]
    linarith

private theorem etaLarge_polynomial (v a₂ b₂ c₂ a₁ b₁ : ℝ) (ha : 0 < a₂) :
    let u := etaLarge v a₂ b₂ c₂ a₁ b₁
    0 < a₂ * u ^ 2 + b₂ * u + c₂ := by
  obtain ⟨hu, _, hb, _⟩ := etaLarge_bounds v a₂ b₂ c₂ a₁ b₁ ha
  let u := etaLarge v a₂ b₂ c₂ a₁ b₁
  have hu0 : 0 < u := by dsimp only [u]; linarith
  have hbu := mul_le_mul_of_nonneg_right (neg_abs_le b₂) hu0.le
  have hcu := mul_nonneg (abs_nonneg c₂) (sub_nonneg.mpr hu.le)
  have hmul := mul_pos (sub_pos.mpr hb) hu0
  change 0 < a₂ * u ^ 2 + b₂ * u + c₂
  nlinarith [neg_abs_le c₂]

private theorem etaLarge_affine (v a₂ b₂ c₂ a₁ b₁ : ℝ) (ha : 0 < a₂)
    (hab : a₁ ≠ 0 ∨ b₁ ≠ 0) : a₁ * etaLarge v a₂ b₂ c₂ a₁ b₁ + b₁ ≠ 0 := by
  obtain ⟨hu, _, _, hb⟩ := etaLarge_bounds v a₂ b₂ c₂ a₁ b₁ ha
  intro hz
  by_cases hn : a₁ = 0
  · exact (hab.resolve_left (not_not.mpr hn)) (by simpa [hn] using hz)
  · have he : b₁ / a₁ = -etaLarge v a₂ b₂ c₂ a₁ b₁ :=
      (div_eq_iff hn).mpr (by linarith)
    have hh := hb hn
    rw [he, abs_neg, abs_of_pos (by linarith)] at hh
    exact (lt_irrefl _ hh)

/-- The completely explicit angle-free pair from §5.2 of the audit. -/
noncomputable def algebraicEtaPair (ρ : ℝ) (Λ w : ℂ) : ℂ × ℂ :=
  let J := (star w).im
  let C := (star w).re
  let v := (J - Λ.re) / Λ.im
  let a₂ := -ρ * J ^ 2 / (v ^ 2 + 1)
  let u := etaLarge v a₂ (J * Λ.im) (J * Λ.re + a₂) (v * J - C) (J + v * C)
  let k : ℝ := ρ * (u ^ 2 + 1) / (v ^ 2 + 1)
  ((u : ℂ) + Complex.I, (k : ℂ) * ((v : ℂ) + Complex.I))

/-- All three conditions on the explicit pair, including both excluded determinants. -/
theorem algebraic_eta_witness (ρ : ℝ) (Λ w : ℂ) (hρ : ρ < 0)
    (hB : Λ.im ≠ 0) (hJ : (star w).im ≠ 0) :
    let η := algebraicEtaPair ρ Λ w
    η.1.im = 1 ∧ η.2.im < 0 ∧
      (1 / η.1).im = ρ * (1 / η.2).im ∧
      0 < (star w).im * (Λ * (η.1 - η.2)).im ∧
      (η.1 * star η.2).im ≠ 0 ∧ (η.1 * star η.2 * star w).im ≠ 0 := by
  let J := (star w).im
  let C := (star w).re
  let v := (J - Λ.re) / Λ.im
  let a₂ := -ρ * J ^ 2 / (v ^ 2 + 1)
  let b₂ := J * Λ.im
  let c₂ := J * Λ.re + a₂
  let a₁ := v * J - C
  let b₁ := J + v * C
  let u := etaLarge v a₂ b₂ c₂ a₁ b₁
  let k : ℝ := ρ * (u ^ 2 + 1) / (v ^ 2 + 1)
  let η₃ : ℂ := (u : ℂ) + Complex.I
  let η₄ : ℂ := (k : ℂ) * ((v : ℂ) + Complex.I)
  change η₃.im = 1 ∧ η₄.im < 0 ∧ (1 / η₃).im = ρ * (1 / η₄).im ∧
    0 < J * (Λ * (η₃ - η₄)).im ∧
    (η₃ * star η₄).im ≠ 0 ∧ (η₃ * star η₄ * star w).im ≠ 0
  have hvp : 0 < v ^ 2 + 1 := by positivity
  have hup : 0 < u ^ 2 + 1 := by positivity
  have ha : 0 < a₂ := div_pos (mul_pos (neg_pos.mpr hρ) (sq_pos_of_ne_zero hJ)) hvp
  have hk : k < 0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hρ hup) hvp
  have hv : Λ.im * v + Λ.re = J := by
    have hh : v * Λ.im = J - Λ.re := div_mul_cancel₀ _ hB
    linarith
  obtain ⟨hu, huv, _, _⟩ := etaLarge_bounds v a₂ b₂ c₂ a₁ b₁ ha
  have hpoly := etaLarge_polynomial v a₂ b₂ c₂ a₁ b₁ ha
  have hab : a₁ ≠ 0 ∨ b₁ ≠ 0 := by
    by_contra hh
    push Not at hh
    have he : (v ^ 2 + 1) * J = 0 := by
      dsimp [a₁, b₁] at hh
      linear_combination v * hh.1 + hh.2
    exact (mul_ne_zero (ne_of_gt hvp) hJ) he
  have haf := etaLarge_affine v a₂ b₂ c₂ a₁ b₁ ha hab
  have hη₃ : η₃.im = 1 := by simp [η₃]
  have hη₄ : η₄.im = k := by simp [η₄]
  refine ⟨hη₃, hη₄ ▸ hk, ?_, ?_, ?_, ?_⟩
  · have hn₃ : Complex.normSq η₃ = u ^ 2 + 1 := by
      simp [η₃, Complex.normSq_apply, pow_two]
    have hn₄ : Complex.normSq η₄ = k ^ 2 * (v ^ 2 + 1) := by
      simp [η₄, Complex.normSq_apply, pow_two]
      ring
    rw [one_div, one_div, Complex.inv_im, Complex.inv_im, hη₃, hη₄, hn₃, hn₄]
    dsimp [k]
    field_simp [ne_of_lt hρ]
  · have he : (Λ * (η₃ - η₄)).im = Λ.im * u + Λ.re - k * (Λ.im * v + Λ.re) := by
      simp [η₃, η₄, Complex.mul_im, Complex.mul_re]
      ring
    rw [he, hv]
    have he' : J * (Λ.im * u + Λ.re - k * J) = a₂ * u ^ 2 + b₂ * u + c₂ := by
      dsimp [k, a₂, b₂, c₂]
      field_simp
      ring
    rw [he']
    exact hpoly
  · have he : (η₃ * star η₄).im = k * (v - u) := by
      simp [η₃, η₄, Complex.mul_im, Complex.mul_re]
      ring
    rw [he]
    apply mul_ne_zero (ne_of_lt hk)
    have hh := le_abs_self v
    linarith
  · have he : (η₃ * star η₄ * star w).im = k * (a₁ * u + b₁) := by
      simp only [Complex.mul_im, Complex.mul_re]
      dsimp [η₃, η₄, a₁, b₁, C, J]
      simp
      ring
    rw [he]
    exact mul_ne_zero (ne_of_lt hk) haf

/-- The circle and the explicit rational witness together, for every Certificate I input. -/
theorem certificateI_eta_exists (f₁ f₂ : ℂ)
    (h : Complex.normSq f₁ < Complex.normSq f₂) (hf : f₂.re ≠ 0) :
    ∃ w η₃ η₄ : ℂ, Complex.normSq w = 1 ∧ (star w).im ≠ 0 ∧
      f₁ * w + f₂ * star w = (circleRatio f₁ f₂ : ℂ) * (f₁ + f₂) * w ∧
      η₃.im = 1 ∧ η₄.im < 0 ∧
      (1 / η₃).im = circleRatio f₁ f₂ * (1 / η₄).im ∧
      0 < (star w).im *
        (((circleRatio f₁ f₂ : ℂ) * w * (f₁ + f₂)) * (η₃ - η₄)).im ∧
      (η₃ * star η₄).im ≠ 0 ∧ (η₃ * star η₄ * star w).im ≠ 0 := by
  obtain ⟨w, hu, hJ, hp, hΛ, _⟩ := circle_sign_data f₁ f₂ h hf
  obtain ⟨h₃, h₄, h₁, h₂, h₅, h₆⟩ := algebraic_eta_witness (circleRatio f₁ f₂)
    ((circleRatio f₁ f₂ : ℂ) * w * (f₁ + f₂)) w (circleRatio_neg f₁ f₂ h) hΛ hJ
  exact ⟨w, _, _, hu, hJ, hp, h₃, h₄, h₁, h₂, h₅, h₆⟩

/-- The common complex increment in Lemma 4.1. -/
def certificateOmega (Λ η₃ η₄ : ℂ) : ℂ := Λ * (η₃ - η₄)

/-- The multiplier whose product with `Ω` is real. -/
noncomputable def certificateNu (Λ η₃ η₄ : ℂ) : ℂ :=
  -((certificateOmega Λ η₃ η₄).im : ℂ) / certificateOmega Λ η₃ η₄

/-- The real normalization factor in Lemma 4.1. -/
noncomputable def certificateR₁ (Λ η₃ η₄ : ℂ) : ℝ :=
  1 / (Complex.I * certificateNu Λ η₃ η₄ * η₃ * Λ).re

/-- The common vector in the first two doublets. -/
noncomputable def certificateA (Λ η₃ η₄ : ℂ) : ℂ :=
  Complex.I * (certificateR₁ Λ η₃ η₄ : ℂ) * Λ * certificateNu Λ η₃ η₄

/-- The denominator of `r₁`, in a form with a visibly nonzero numerator. -/
theorem certificate_denominator (Λ η₃ η₄ : ℂ) (hΛ : Λ ≠ 0) (hd : η₃ - η₄ ≠ 0) :
    (Complex.I * certificateNu Λ η₃ η₄ * η₃ * Λ).re =
      -(certificateOmega Λ η₃ η₄).im * (η₃ * star η₄).im /
        Complex.normSq (η₃ - η₄) := by
  have he : certificateNu Λ η₃ η₄ * Λ =
      -((certificateOmega Λ η₃ η₄).im : ℂ) / (η₃ - η₄) := by
    unfold certificateNu certificateOmega
    field_simp
  have hr : (Complex.I * η₃ / (η₃ - η₄)).re =
      (η₃ * star η₄).im / Complex.normSq (η₃ - η₄) := by
    simp [Complex.div_re, Complex.mul_re, Complex.mul_im]
    ring
  calc
    _ = (Complex.I * η₃ * (certificateNu Λ η₃ η₄ * Λ)).re := by congr 1; ring
    _ = (-((certificateOmega Λ η₃ η₄).im : ℂ) *
        (Complex.I * η₃ / (η₃ - η₄))).re := by rw [he]; congr 1; ring
    _ = _ := by
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
        Complex.ofReal_im, hr]
      ring

/-- Lemma 4.1(1), with the exact definition of `a` from the audited construction. -/
theorem certificate_normalization (Λ η₃ η₄ : ℂ)
    (hY : (certificateOmega Λ η₃ η₄).im ≠ 0) (hH : (η₃ * star η₄).im ≠ 0) :
    (η₃ * certificateA Λ η₃ η₄).re = 1 ∧
      (η₄ * certificateA Λ η₃ η₄).re = 1 := by
  have hΩ : certificateOmega Λ η₃ η₄ ≠ 0 := by
    intro hz
    exact hY (by rw [hz]; rfl)
  have hΛ : Λ ≠ 0 := (mul_ne_zero_iff.mp hΩ).1
  have hd : η₃ - η₄ ≠ 0 := (mul_ne_zero_iff.mp hΩ).2
  have hden : (Complex.I * certificateNu Λ η₃ η₄ * η₃ * Λ).re ≠ 0 := by
    rw [certificate_denominator Λ η₃ η₄ hΛ hd]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hY) hH)
      (Complex.normSq_eq_zero.not.mpr hd)
  have hr : certificateR₁ Λ η₃ η₄ *
      (Complex.I * certificateNu Λ η₃ η₄ * η₃ * Λ).re = 1 :=
    one_div_mul_cancel hden
  have h₃ : (η₃ * certificateA Λ η₃ η₄).re = 1 := by
    calc
      _ = ((certificateR₁ Λ η₃ η₄ : ℂ) *
          (Complex.I * certificateNu Λ η₃ η₄ * η₃ * Λ)).re := by
        unfold certificateA
        congr 1
        ring
      _ = 1 := by simpa using hr
  have hν : certificateNu Λ η₃ η₄ * certificateOmega Λ η₃ η₄ =
      -((certificateOmega Λ η₃ η₄).im : ℂ) := div_mul_cancel₀ _ hΩ
  have hdiff : ((η₃ - η₄) * certificateA Λ η₃ η₄).re = 0 := by
    calc
      _ = ((Complex.I * (certificateR₁ Λ η₃ η₄ : ℂ)) *
          (certificateNu Λ η₃ η₄ * certificateOmega Λ η₃ η₄)).re := by
        unfold certificateA certificateOmega
        congr 1
        ring
      _ = 0 := by rw [hν]; simp
  rw [sub_mul, Complex.sub_re, h₃] at hdiff
  exact ⟨h₃, by linarith⟩

private theorem complex_rank_one_identity (η a z : ℂ) (ha : (η * a).re = 1) :
    z - a * (doubletPairing (star η) z : ℂ) =
      (Complex.I * star η) * (doubletPairing (Complex.I * a) z : ℂ) := by
  apply Complex.ext <;>
    simp [doubletPairing, Complex.mul_re, Complex.mul_im] at ha ⊢
  · linear_combination -z.re * ha
  · linear_combination -z.im * ha

/-- Lemma 4.1(2) as an equality of operators evaluated at arbitrary complex inputs. -/
theorem certificate_operator_identity (ζ η a z : ℂ) (hζ : Complex.normSq ζ = 1)
    (ha : (η * a).re = 1) :
    ζ * z - a * (doubletPairing (star (η * ζ)) z : ℂ) =
      (Complex.I * ζ * star (η * ζ)) *
        (doubletPairing (Complex.I * a * star ζ) z : ℂ) := by
  have hu : Complex.I * ζ * star (η * ζ) = Complex.I * star η := by
    rw [star_mul]
    calc
      _ = Complex.I * star η * (ζ * star ζ) := by ring
      _ = _ := by simp [Complex.mul_conj, hζ]
  have hp : doubletPairing (star (η * ζ)) z = doubletPairing (star η) (ζ * z) := by
    simp [doubletPairing, mul_assoc]
  have hc : doubletPairing (Complex.I * a * star ζ) z =
      doubletPairing (Complex.I * a) (ζ * z) := by
    simp [doubletPairing, mul_assoc]
  rw [hu, hp, hc]
  exact complex_rank_one_identity η a (ζ * z) ha

/-- A cancellation form of the exact vector `a`, useful for positivity computations. -/
theorem certificateA_eq (Λ η₃ η₄ : ℂ)
    (hY : (certificateOmega Λ η₃ η₄).im ≠ 0) (hH : (η₃ * star η₄).im ≠ 0) :
    certificateA Λ η₃ η₄ = Complex.I * star (η₃ - η₄) / ((η₃ * star η₄).im : ℂ) := by
  obtain ⟨h₃, h₄⟩ := certificate_normalization Λ η₃ η₄ hY hH
  apply Complex.ext
  · rw [Complex.div_ofReal_re]
    apply (eq_div_iff hH).mpr
    simp [Complex.mul_re, Complex.mul_im] at h₃ h₄ ⊢
    linear_combination η₃.im * h₄ - η₄.im * h₃
  · rw [Complex.div_ofReal_im]
    apply (eq_div_iff hH).mpr
    simp [Complex.mul_re, Complex.mul_im] at h₃ h₄ ⊢
    linear_combination η₃.re * h₄ - η₄.re * h₃

/-- The unit-ζ simplification of the third column in Lemma 4.1. -/
noncomputable def certificateX₃ (g η₄ : ℂ) : ℂ :=
  Complex.I * g * star η₄ / (η₄.im : ℂ)

/-- The fourth column, with `Λ = ρ w g`. -/
noncomputable def certificateX₄ (Λ η₃ : ℂ) : ℂ :=
  Complex.I * Λ * star η₃ / (η₃.im : ℂ)

/-- The simplified unit-ζ vectors `uₖ = i conj ηₖ`. -/
def certificateU (η : ℂ) : ℂ := Complex.I * star η

/-- The third coefficient, evaluated from the operator as in Lemma 4.1. -/
noncomputable def certificateT₃ (ρ : ℝ) (g w η₃ η₄ : ℂ) : ℝ :=
  let Λ := (ρ : ℂ) * w * g
  doubletPairing (Complex.I * certificateA Λ η₃ η₄)
    (certificateNu Λ η₃ η₄ *
      (g * certificateU η₃ - certificateX₃ g η₄ * ((certificateU η₃).re : ℂ)))

/-- The fourth coefficient, evaluated from the operator as in Lemma 4.1. -/
noncomputable def certificateT₄ (ρ : ℝ) (g w η₃ η₄ : ℂ) : ℝ :=
  let Λ := (ρ : ℂ) * w * g
  doubletPairing (Complex.I * certificateA Λ η₃ η₄ * star w)
    (certificateNu Λ η₃ η₄ *
      (Λ * certificateU η₄ - certificateX₄ Λ η₃ * ((certificateU η₄).re : ℂ)))

private theorem certificate_residual (g η ξ : ℂ) (hξ : ξ.im ≠ 0) :
    g * certificateU η - certificateX₃ g ξ * ((certificateU η).re : ℂ) =
      -Complex.I * g * ((η * star ξ).im : ℂ) / (ξ.im : ℂ) := by
  unfold certificateU certificateX₃
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;>
    field_simp [hξ] <;> ring

private theorem certificate_dual (Λ η₃ η₄ : ℂ)
    (hY : (certificateOmega Λ η₃ η₄).im ≠ 0) (hH : (η₃ * star η₄).im ≠ 0) :
    star (Complex.I * certificateA Λ η₃ η₄) =
      -(η₃ - η₄) / ((η₃ * star η₄).im : ℂ) := by
  rw [certificateA_eq Λ η₃ η₄ hY hH, ← mul_div_assoc,
    ← mul_assoc Complex.I Complex.I, Complex.I_mul_I]
  simp

/-- The exact third positivity formula from Astra §5.5, without angle arguments. -/
theorem certificateT₃_eq (ρ : ℝ) (g w η₃ η₄ : ℂ) (hρ : ρ ≠ 0) (hg : g ≠ 0)
    (hw : Complex.normSq w = 1) (hy₄ : η₄.im ≠ 0)
    (hY : (certificateOmega ((ρ : ℂ) * w * g) η₃ η₄).im ≠ 0)
    (hH : (η₃ * star η₄).im ≠ 0) :
    certificateT₃ ρ g w η₃ η₄ =
      (certificateOmega ((ρ : ℂ) * w * g) η₃ η₄).im * (star w).im / (ρ * η₄.im) := by
  let Λ := (ρ : ℂ) * w * g
  let Y := (certificateOmega Λ η₃ η₄).im
  have hwc : w * star w = 1 := by simpa [hw] using Complex.mul_conj w
  have hw0 : w ≠ 0 := by intro hz; simp [hz] at hw
  have hd : η₃ - η₄ ≠ 0 := by
    intro he
    apply hY
    simp [certificateOmega, he]
  have hn : w⁻¹ = star w := by
    apply (mul_left_cancel₀ hw0)
    simpa [hw0] using hwc.symm
  unfold certificateT₃ doubletPairing
  dsimp only
  rw [certificate_dual Λ η₃ η₄ hY hH, certificate_residual g η₃ η₄ hy₄]
  have he : (-(η₃ - η₄) / ((η₃ * star η₄).im : ℂ)) *
      (certificateNu Λ η₃ η₄ *
        (-Complex.I * g * ((η₃ * star η₄).im : ℂ) / (η₄.im : ℂ))) =
      -Complex.I * (Y : ℂ) * w⁻¹ / ((ρ * η₄.im : ℝ) : ℂ) := by
    generalize (η₃ * star η₄).im = H at hH ⊢
    dsimp [certificateNu, certificateOmega, Λ, Y]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hH, hρ, hg, hw0, hd]
  rw [he, hn, Complex.div_ofReal_re]
  simp [Y, Λ, Complex.mul_re, Complex.mul_im]

/-- The exact fourth positivity formula from Astra §5.5. -/
theorem certificateT₄_eq (ρ : ℝ) (g w η₃ η₄ : ℂ) (hρ : ρ ≠ 0) (hg : g ≠ 0)
    (hw : Complex.normSq w = 1) (hy₃ : η₃.im ≠ 0)
    (hY : (certificateOmega ((ρ : ℂ) * w * g) η₃ η₄).im ≠ 0)
    (hH : (η₃ * star η₄).im ≠ 0) :
    certificateT₄ ρ g w η₃ η₄ =
      (certificateOmega ((ρ : ℂ) * w * g) η₃ η₄).im * (star w).im / η₃.im := by
  let Λ := (ρ : ℂ) * w * g
  let Y := (certificateOmega Λ η₃ η₄).im
  have hw0 : w ≠ 0 := by intro hz; simp [hz] at hw
  have hd : η₃ - η₄ ≠ 0 := by
    intro he
    apply hY
    simp [certificateOmega, he]
  have hswap : (η₄ * star η₃).im = -(η₃ * star η₄).im := by
    simp [Complex.mul_im]
    ring
  unfold certificateT₄ doubletPairing
  dsimp only
  rw [star_mul, star_star, certificate_dual Λ η₃ η₄ hY hH]
  change ((w * (-(η₃ - η₄) / ((η₃ * star η₄).im : ℂ))) *
    (certificateNu Λ η₃ η₄ *
      (Λ * certificateU η₄ - certificateX₃ Λ η₃ * ((certificateU η₄).re : ℂ)))).re = _
  rw [certificate_residual Λ η₄ η₃ hy₃, hswap]
  have he : (w * (-(η₃ - η₄) / ((η₃ * star η₄).im : ℂ))) *
      (certificateNu Λ η₃ η₄ *
        (-Complex.I * Λ * (-(η₃ * star η₄).im : ℂ) / (η₃.im : ℂ))) =
      Complex.I * (Y : ℂ) * w / (η₃.im : ℂ) := by
    generalize (η₃ * star η₄).im = H at hH ⊢
    dsimp [certificateNu, certificateOmega, Λ, Y]
    field_simp [Complex.ofReal_ne_zero.mpr hH, hρ, hg, hw0, hd]
  push_cast
  rw [he, Complex.div_ofReal_re]
  simp [Y, Λ, Complex.mul_re, Complex.mul_im]

/-- Lemma 4.1(5): positivity follows immediately from the two exact formulas. -/
theorem certificateT_pos (ρ : ℝ) (g w η₃ η₄ : ℂ) (hρ : ρ < 0) (hg : g ≠ 0)
    (hw : Complex.normSq w = 1) (hy₃ : 0 < η₃.im) (hy₄ : η₄.im < 0)
    (hYJ : 0 < (certificateOmega ((ρ : ℂ) * w * g) η₃ η₄).im * (star w).im)
    (hH : (η₃ * star η₄).im ≠ 0) :
    0 < certificateT₃ ρ g w η₃ η₄ ∧ 0 < certificateT₄ ρ g w η₃ η₄ := by
  have hY := (mul_ne_zero_iff.mp (ne_of_gt hYJ)).1
  rw [certificateT₃_eq ρ g w η₃ η₄ (ne_of_lt hρ) hg hw (ne_of_lt hy₄) hY hH,
    certificateT₄_eq ρ g w η₃ η₄ (ne_of_lt hρ) hg hw (ne_of_gt hy₃) hY hH]
  exact ⟨div_pos hYJ (mul_pos_of_neg_of_neg hρ hy₄), div_pos hYJ hy₃⟩

private theorem completing_square_pos (A B C : ℝ) (ha : 0 < A) (hd : A * C - B ^ 2 < 0) :
    ∃ e f : Fin 2 → ℝ, e 0 * f 1 - e 1 * f 0 ≠ 0 ∧
      ∀ x y : ℝ, A * x ^ 2 + 2 * B * x * y + C * y ^ 2 =
        (e 0 * x + e 1 * y) ^ 2 - (f 0 * x + f 1 * y) ^ 2 := by
  let d := (B ^ 2 - A * C) / A
  have hdpos : 0 < d := div_pos (by linarith) ha
  have hs := Real.sq_sqrt ha.le
  have ht := Real.sq_sqrt hdpos.le
  have hs0 : Real.sqrt A ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ha)
  have ht0 : Real.sqrt d ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdpos)
  have hb : Real.sqrt A * (B / Real.sqrt A) = B := mul_div_cancel₀ _ hs0
  have hc : (B / Real.sqrt A) ^ 2 - (Real.sqrt d) ^ 2 = C := by
    rw [div_pow, hs, ht]
    dsimp [d]
    field_simp
    ring
  refine ⟨![Real.sqrt A, B / Real.sqrt A], ![0, Real.sqrt d], ?_, ?_⟩
  · simpa using mul_ne_zero hs0 ht0
  · intro x y
    dsimp
    linear_combination -x ^ 2 * hs - 2 * x * y * hb - y ^ 2 * hc

/-- Elementary completing-the-square decomposition of any indefinite real binary form. -/
theorem indefinite_completing_square (A B C : ℝ) (hd : A * C - B ^ 2 < 0) :
    ∃ e f : Fin 2 → ℝ, e 0 * f 1 - e 1 * f 0 ≠ 0 ∧
      ∀ x y : ℝ, A * x ^ 2 + 2 * B * x * y + C * y ^ 2 =
        (e 0 * x + e 1 * y) ^ 2 - (f 0 * x + f 1 * y) ^ 2 := by
  rcases lt_trichotomy A 0 with ha | ha | ha
  · obtain ⟨e, f, hef, hq⟩ := completing_square_pos (-A) (-B) (-C) (by linarith)
      (by nlinarith)
    refine ⟨f, e, ?_, ?_⟩
    · intro he
      apply hef
      nlinarith
    · intro x y
      linear_combination -hq x y
  · subst A
    have hb : B ≠ 0 := by intro he; simp [he] at hd
    refine ⟨![B, (C + 1) / 2], ![B, (C - 1) / 2], ?_, ?_⟩
    · dsimp
      have he : B * ((C - 1) / 2) - (C + 1) / 2 * B = -B := by ring
      rw [he]
      exact neg_ne_zero.mpr hb
    · intro x y
      dsimp
      ring
  · exact completing_square_pos A B C ha hd

end Maxrank444.Real
