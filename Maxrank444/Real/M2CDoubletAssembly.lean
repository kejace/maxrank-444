module

public import Maxrank444.Real.M2CDoubletCertificate
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Assembly of the four doublets and the complete normal-form family

All complex functionals below use the real pairing `doubletPairing`.
-/

@[expose] public section

namespace Maxrank444.Real

open Matrix

private def area (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

private noncomputable def dual (a b : ℂ) : ℂ :=
  -Complex.I * b / (area a b : ℂ)

private theorem dual_expansion (a b z : ℂ) (h : area a b ≠ 0) :
    a * (doubletPairing (dual a b) z : ℂ) +
      b * (doubletPairing (dual b a) z : ℂ) = z := by
  have hr : area b a = -area a b := by unfold area; ring
  apply Complex.ext <;>
    simp [dual, doubletPairing, Complex.mul_re, Complex.mul_im, Complex.div_ofReal_re,
      Complex.div_ofReal_im, hr] <;> field_simp [h] <;> unfold area <;> ring

private theorem pairing_dual (a b : ℂ) (h : area a b ≠ 0) :
    doubletPairing a (dual a b) = 1 ∧ doubletPairing b (dual a b) = 0 := by
  constructor <;>
    simp [dual, doubletPairing, Complex.mul_re, Complex.mul_im, Complex.div_ofReal_re,
      Complex.div_ofReal_im] <;> field_simp [h] <;> unfold area <;> ring

private theorem pairing_coordinates (a z : ℂ) :
    doubletPairing a z = a.re * z.re + a.im * z.im := by
  simp [doubletPairing, Complex.mul_re]

private def lin (p q z : ℂ) : ℂ := p * (z.re : ℂ) + q * (z.im : ℂ)

private theorem lin_basis (p q a b z : ℂ) (h : area a b ≠ 0) :
    lin p q z = lin p q a * (doubletPairing (dual a b) z : ℂ) +
      lin p q b * (doubletPairing (dual b a) z : ℂ) := by
  have he := dual_expansion a b z h
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  apply Complex.ext <;>
    simp [lin, Complex.mul_re, Complex.mul_im] at hr hi ⊢
  · linear_combination -p.re * hr - q.re * hi
  · linear_combination -p.im * hr - q.im * hi

private theorem lin_pairing_zero (p q c : ℂ)
    (hp : doubletPairing c p = 0) (hq : doubletPairing c q = 0) (z : ℂ) :
    doubletPairing c (lin p q z) = 0 := by
  simp only [pairing_coordinates, lin, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hp hq ⊢
  linear_combination z.re * hp + z.im * hq

private theorem dual_reconstruction (a b z : ℂ) (h : area a b ≠ 0) :
    dual a b * (doubletPairing a z : ℂ) +
      dual b a * (doubletPairing b z : ℂ) = z := by
  have hr : area b a = -area a b := by unfold area; ring
  apply Complex.ext <;>
    simp [dual, pairing_coordinates, Complex.mul_re, Complex.mul_im, Complex.div_ofReal_re,
      Complex.div_ofReal_im, hr] <;> field_simp [h] <;> unfold area <;> ring

private theorem lin_rank_one (p q u v c d z : ℂ) (hu : area u v ≠ 0)
    (hc : area c d ≠ 0) (hv : lin p q v = 0)
    (hp : doubletPairing d p = 0) (hq : doubletPairing d q = 0) :
    lin p q z = dual c d *
      ((doubletPairing c (lin p q u) * doubletPairing (dual u v) z : ℝ) : ℂ) := by
  have hm := dual_reconstruction c d (lin p q u) hc
  have hz := lin_pairing_zero p q d hp hq u
  rw [hz, Complex.ofReal_zero, mul_zero, add_zero] at hm
  rw [lin_basis p q u v z hu, hv, zero_mul, add_zero]
  conv_lhs => rw [← hm]
  push_cast
  ring

private theorem area_mul (k a b : ℂ) :
    area (k * a) (k * b) = Complex.normSq k * area a b := by
  simp [area, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]; ring

private theorem area_div (a b : ℂ) (r s : ℝ) :
    area (a / (r : ℂ)) (b / (s : ℂ)) = area a b / (r * s) := by
  simp [area, Complex.div_ofReal_re, Complex.div_ofReal_im]; ring

private theorem transport_exists (x y s t : ℂ) (hd : area x y ≠ 0)
    (hs : doubletPairing x t = doubletPairing y s) :
    ∃ A B : ℂ, A.im = B.re ∧ area A B = area s t / area x y ∧
      lin A B x = s ∧ lin A B y = t := by
  let A := (s * (y.im : ℂ) - t * (x.im : ℂ)) / (area x y : ℂ)
  let B := (t * (x.re : ℂ) - s * (y.re : ℂ)) / (area x y : ℂ)
  refine ⟨A, B, ?_, ?_, ?_, ?_⟩
  · simp only [pairing_coordinates] at hs
    dsimp [A, B]
    simp only [Complex.div_ofReal_im, Complex.div_ofReal_re, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    apply (div_eq_div_iff hd hd).mpr
    linear_combination -(area x y) * hs
  · change area ((_ : ℂ) / (area x y : ℂ)) ((_ : ℂ) / (area x y : ℂ)) = _
    rw [area_div]
    apply (div_eq_div_iff (mul_ne_zero hd hd) hd).mpr
    simp [area, Complex.mul_re, Complex.mul_im]
    ring
  · apply Complex.ext <;>
      simp [lin, A, B, Complex.mul_re, Complex.mul_im, Complex.div_ofReal_re,
        Complex.div_ofReal_im] <;> field_simp [hd] <;> unfold area <;> ring
  · apply Complex.ext <;>
      simp [lin, A, B, Complex.mul_re, Complex.mul_im, Complex.div_ofReal_re,
        Complex.div_ofReal_im] <;> field_simp [hd] <;> unfold area <;> ring

private theorem residual_lin (ν g x z : ℂ) :
    ν * (g * z - x * (z.re : ℂ)) = lin (ν * (g - x)) (Complex.I * ν * g) z := by
  apply Complex.ext <;> simp [lin, Complex.mul_re, Complex.mul_im] <;> ring

/-- Lemma 4.1(3): the residual factors through the two explicitly constructed dual bases. -/
private theorem residual_factorization (ν g η ξ c d z : ℂ)
    (hy : ξ.im ≠ 0) (hu : area (certificateU η) (certificateU ξ) ≠ 0)
    (hc : area c d ≠ 0) (ho : doubletPairing d (Complex.I * ν * g) = 0) :
    ν * (g * z - certificateX₃ g ξ * (z.re : ℂ)) =
      dual c d * ((doubletPairing c
        (ν * (g * certificateU η - certificateX₃ g ξ * ((certificateU η).re : ℂ))) *
          doubletPairing (dual (certificateU η) (certificateU ξ)) z : ℝ) : ℂ) := by
  simp_rw [residual_lin]
  apply lin_rank_one _ _ _ _ _ _ _ hu hc
  · apply Complex.ext <;>
      simp [lin, certificateX₃, certificateU, Complex.mul_re, Complex.mul_im,
        Complex.div_ofReal_re, Complex.div_ofReal_im] <;> field_simp [hy] <;> ring
  · have he : ν * (g - certificateX₃ g ξ) =
        (Complex.I * ν * g) * ((-ξ.re / ξ.im : ℝ) : ℂ) := by
      apply Complex.ext <;>
        simp [certificateX₃, Complex.mul_re, Complex.mul_im,
          Complex.div_ofReal_re, Complex.div_ofReal_im] <;> field_simp [hy] <;> ring
    rw [he]
    simp only [pairing_coordinates, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero] at ho ⊢
    linear_combination (-ξ.re / ξ.im) * ho
  · exact ho

private theorem pairing_rotated (Λ s : ℂ) (r : ℝ) :
    doubletPairing (Complex.I * Λ * s / (r : ℂ)) s =
      -Λ.im * Complex.normSq s / r := by
  simp [pairing_coordinates, Complex.mul_re, Complex.mul_im, Complex.div_ofReal_re,
    Complex.div_ofReal_im, Complex.normSq_apply]
  ring

/-- Lemma 4.1(4), expressed by the two real columns of the symmetric operator. -/
private theorem certificateS_exists (ρ y₃ y₄ : ℝ) (Λ s t : ℂ)
    (hρ : ρ < 0) (hy₃ : 0 < y₃) (hy₄ : y₄ < 0) (hΛ : Λ ≠ 0)
    (hst : area s t ≠ 0)
    (hn : Complex.normSq t * y₃ = ρ * y₄ * Complex.normSq s) :
    let x := Complex.I * Λ * t / ((ρ * y₄ : ℝ) : ℂ)
    let y := Complex.I * Λ * s / (y₃ : ℂ)
    ∃ A B : ℂ,
      (let S : Matrix (Fin 2) (Fin 2) ℝ := !![A.re, B.re; A.im, B.im]
       S.IsSymm ∧ S.det = -ρ * y₃ * y₄ / Complex.normSq Λ ∧ S.det < 0) ∧
      lin A B x = s ∧ lin A B y = t := by
  dsimp only
  let x := Complex.I * Λ * t / ((ρ * y₄ : ℝ) : ℂ)
  let y := Complex.I * Λ * s / (y₃ : ℂ)
  have hnΛ := Complex.normSq_pos.mpr hΛ
  have hxy : area x y = -Complex.normSq Λ * area s t / (ρ * y₃ * y₄) := by
    dsimp [x, y]
    rw [area_div, area_mul]
    simp only [map_mul, Complex.normSq_I, one_mul]
    have he : area t s = -area s t := by unfold area; ring
    rw [he]
    ring
  have hd : area x y ≠ 0 := by
    rw [hxy]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (ne_of_gt hnΛ)) hst)
      (mul_ne_zero (mul_ne_zero (ne_of_lt hρ) (ne_of_gt hy₃)) (ne_of_lt hy₄))
  have hs : doubletPairing x t = doubletPairing y s := by
    rw [pairing_rotated, pairing_rotated]
    apply (div_eq_div_iff (mul_ne_zero (ne_of_lt hρ) (ne_of_lt hy₄))
      (ne_of_gt hy₃)).mpr
    linear_combination -Λ.im * hn
  obtain ⟨A, B, hab, hdet, hx, hy⟩ := transport_exists x y s t hd hs
  have he : area A B = -ρ * y₃ * y₄ / Complex.normSq Λ := by
    rw [hdet, hxy]
    field_simp [ne_of_gt hnΛ, hst]
  have hneg : area A B < 0 := by
    rw [he]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos (neg_pos.mpr hρ) hy₃) hy₄) hnΛ
  refine ⟨A, B, ⟨?_, ?_, ?_⟩, hx, hy⟩
  · apply Matrix.IsSymm.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hab]
  · simpa [Matrix.det_fin_two, area, mul_comm] using he
  · simpa [Matrix.det_fin_two, area, mul_comm] using hneg

private theorem signed_square (A B : ℂ) (hs : A.im = B.re) (hd : area A B < 0) :
    ∃ ε ε' : ℂ, area ε ε' ≠ 0 ∧ ∀ z,
      lin A B z = ε * (doubletPairing ε z : ℂ) - ε' * (doubletPairing ε' z : ℂ) := by
  have hd' : A.re * B.im - A.im ^ 2 < 0 := by
    simpa [area, ← hs, pow_two] using hd
  obtain ⟨e, f, hef, heq⟩ := indefinite_completing_square A.re A.im B.im hd'
  have h₀ := heq 1 0
  have h₁ := heq 0 1
  have h₂ := heq 1 1
  norm_num at h₀ h₁ h₂
  have ha : A.re = e 0 ^ 2 - f 0 ^ 2 := by linarith
  have hb : A.im = e 0 * e 1 - f 0 * f 1 := by nlinarith
  have hc : B.im = e 1 ^ 2 - f 1 ^ 2 := by linarith
  refine ⟨⟨e 0, e 1⟩, ⟨f 0, f 1⟩, hef, ?_⟩
  intro z
  apply Complex.ext <;>
    simp [lin, pairing_coordinates, Complex.mul_re, Complex.mul_im, ha, hb, hc, ← hs] <;>
    ring

private theorem doublet_recovery (f₁ f₂ τ z : ℂ) (D : Fin 4 → Doublet)
    (e o : Fin 4 → ℝ)
    (ht : ∀ v w : ℂ, (f₁ * z + f₂ * star z) * v + star τ * w =
      ∑ j, ((e j : ℂ) * (D j).a₁ * (doubletPairing (D j).b₁ v : ℂ) +
        (o j : ℂ) * (D j).a₁ * (doubletPairing (D j).b₂ w : ℂ)))
    (hb : ∀ v w : ℂ, (τ.im : ℂ) * v + z * w =
      ∑ j, ((e j : ℂ) * (D j).a₂ * (doubletPairing (D j).b₂ w : ℂ) +
        (o j : ℂ) * (D j).a₂ * (doubletPairing (D j).b₁ v : ℂ))) :
    realify₂ (normalMatrix f₁ f₂ τ z) =
      ∑ j, (e j • (D j).even + o j • (D j).odd) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  have h := ht ⟨v 0, v 1⟩ ⟨v 2, v 3⟩
  have h' := hb ⟨v 0, v 1⟩ ⟨v 2, v 3⟩
  have h₀ := congrArg Complex.re h
  have h₁ := congrArg Complex.im h
  have h₂ := congrArg Complex.re h'
  have h₃ := congrArg Complex.im h'
  simp [Fin.sum_univ_four, Complex.mul_re, Complex.mul_im,
    pairing_coordinates] at h₀ h₁ h₂ h₃
  funext i
  fin_cases i <;>
    simp [realify₂, normalMatrix, doublet_even_blocks, doublet_odd_blocks,
      doubletBlocks, complexOuter, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Complex.mul_re, Complex.mul_im] <;>
    first | linear_combination h₀ | linear_combination h₁ |
      linear_combination h₂ | linear_combination h₃

private theorem pairing_div (c z : ℂ) (r : ℝ) :
    doubletPairing (c / (r : ℂ)) z = doubletPairing c z / r := by
  simp [pairing_coordinates, Complex.div_ofReal_re, Complex.div_ofReal_im]; ring

/-- The four doublets of §5.6, with all four block recovery identities. -/
private theorem four_doublet_span (f₁ f₂ a n ε ε' : ℂ)
    (ζ x s u c : Fin 2 → ℂ) (t : Fin 2 → ℝ)
    (he : area ε ε' ≠ 0) (hu : area (u 0) (u 1) ≠ 0)
    (hc : area (c 0) (c 1) ≠ 0) (hn : n.im = -1)
    (ht : ∀ j, 0 < t j)
    (hS : ∀ j, s j = ε * (doubletPairing ε (x j) : ℂ) -
      ε' * (doubletPairing ε' (x j) : ℂ))
    (hM : ∀ j v, (f₁ * ζ j + f₂ * star (ζ j)) * v - x j * (v.re : ℂ) =
      n * dual (c j) (c (1-j)) *
        ((t j * doubletPairing (dual (u j) (u (1-j))) v : ℝ) : ℂ))
    (hO : ∀ j v, ζ j * v - a * (doubletPairing (s j) v : ℂ) =
      u j * (doubletPairing (c j) v : ℂ)) :
    ∃ D : Fin 4 → Doublet, ∀ (τ : ℂ) (α β : ℝ), ∃ e o : Fin 4 → ℝ,
      realify₂ (normalMatrix f₁ f₂ τ ((α : ℂ) * ζ 0 + (β : ℂ) * ζ 1)) =
        ∑ j, (e j • (D j).even + o j • (D j).odd) := by
  let r := fun j => Real.sqrt (t j)
  have hr : ∀ j, r j ≠ 0 := fun j => ne_of_gt (Real.sqrt_pos.mpr (ht j))
  have hrq : ∀ j, (r j : ℂ) ^ 2 = (t j : ℂ) := fun j => by
    exact_mod_cast Real.sq_sqrt (ht j).le
  let D : Fin 4 → Doublet :=
    ![⟨dual ε ε', a, 1, ε⟩, ⟨dual ε' ε, -a, 1, ε'⟩,
      ⟨n * (r 0 : ℂ) * dual (c 0) (c 1), u 0, dual (u 0) (u 1), c 0 / (r 0 : ℂ)⟩,
      ⟨n * (r 1 : ℂ) * dual (c 1) (c 0), u 1, dual (u 1) (u 0), c 1 / (r 1 : ℂ)⟩]
  refine ⟨D, ?_⟩
  intro τ α β
  let E := fun q => α * doubletPairing q (x 0) + β * doubletPairing q (x 1)
  refine ⟨![E ε, E ε', α * r 0, β * r 1],
    ![τ.re - n.re * τ.im, τ.re - n.re * τ.im, τ.im, τ.im], ?_⟩
  apply doublet_recovery
  · intro v w
    have hm₀ := hM 0 v
    have hm₁ := hM 1 v
    have hx₀ := dual_reconstruction ε ε' (x 0) he
    have hx₁ := dual_reconstruction ε ε' (x 1) he
    have hw := dual_reconstruction ε ε' w he
    have hw' := dual_reconstruction (c 0) (c 1) w hc
    simp only [show (1-(0 : Fin 2)) = 1 from rfl,
      show (1-(1 : Fin 2)) = 0 from rfl] at hm₀ hm₁
    push_cast at hm₀ hm₁
    rw [← hrq 0] at hm₀
    rw [← hrq 1] at hm₁
    have hn' : n = (n.re : ℂ) - Complex.I := by apply Complex.ext <;> simp [hn]
    have hτ : (τ.re : ℂ) - (n.re : ℂ) * (τ.im : ℂ) + (τ.im : ℂ) * n = star τ := by
      rw [hn']
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]; ring
    simp [D, E, Fin.sum_univ_four, pairing_div, show ∀ z : ℂ, doubletPairing 1 z = z.re by intro z; simp [doubletPairing]]

    field_simp [Complex.ofReal_ne_zero.mpr (hr 0), Complex.ofReal_ne_zero.mpr (hr 1)]
    simp only [starRingEnd_apply]
    linear_combination ((α : ℂ) * hm₀ + (β : ℂ) * hm₁ - (v.re : ℂ) * ((α : ℂ) * hx₀ + (β : ℂ) * hx₁) -
        ((τ.re : ℂ) - (n.re : ℂ) * (τ.im : ℂ)) * hw - (τ.im : ℂ) * n * hw' - w * hτ)
  · intro v w
    have ho₀ := hO 0 w
    have ho₁ := hO 1 w
    have hv := dual_expansion (u 0) (u 1) v hu
    have hs : ∀ j, doubletPairing (s j) w =
        doubletPairing ε (x j) * doubletPairing ε w -
          doubletPairing ε' (x j) * doubletPairing ε' w := by
      intro j
      rw [hS j]
      simp [pairing_coordinates, Complex.mul_re, Complex.mul_im]
      ring
    rw [hs 0] at ho₀
    rw [hs 1] at ho₁
    push_cast at ho₀ ho₁
    simp [D, E, Fin.sum_univ_four, pairing_div,
      show ∀ z : ℂ, doubletPairing 1 z = z.re by intro z; simp [doubletPairing]]
    field_simp [Complex.ofReal_ne_zero.mpr (hr 0), Complex.ofReal_ne_zero.mpr (hr 1)]
    linear_combination ((α : ℂ) * ho₀ + (β : ℂ) * ho₁ - (τ.im : ℂ) * hv)

private theorem orthogonal_rotation (r : ℝ) (b : ℂ) :
    doubletPairing (Complex.I * (Complex.I * (r : ℂ) * b)) (Complex.I * b) = 0 := by
  simp [pairing_coordinates, Complex.mul_re, Complex.mul_im]; ring

/-- Certificate I covers every strictly dominated pair off the imaginary line. -/
theorem w_re_ne_zero_realify_rank_le_eight (f₁ f₂ : ℂ)
    (hmod : Complex.normSq f₁ < Complex.normSq f₂) (hre : f₂.re ≠ 0) :
    HasRankLe (fun k => realify₂ (W_nf f₁ f₂ k)) 8 := by
  obtain ⟨w, η₃, η₄, hw, hJ, hp, hy₃, hy₄, hC, hYJ, hH, hG⟩ :=
    certificateI_eta_exists f₁ f₂ hmod hre
  let ρ := circleRatio f₁ f₂
  let g := f₁ + f₂
  let Λ := (ρ : ℂ) * w * g
  let ν := certificateNu Λ η₃ η₄
  let a := certificateA Λ η₃ η₄
  let ζ : Fin 2 → ℂ := ![1, w]
  let x : Fin 2 → ℂ := ![certificateX₃ g η₄, certificateX₄ Λ η₃]
  let s : Fin 2 → ℂ := ![star η₃, star (η₄ * w)]
  let u : Fin 2 → ℂ := ![certificateU η₃, certificateU η₄]
  let c : Fin 2 → ℂ := ![Complex.I * a, Complex.I * a * star w]
  let t : Fin 2 → ℝ := ![certificateT₃ ρ g w η₃ η₄, certificateT₄ ρ g w η₃ η₄]
  have hρ : ρ < 0 := circleRatio_neg f₁ f₂ hmod
  have hg : g ≠ 0 := circle_direction_ne_zero f₁ f₂ hmod
  have hy₃' : 0 < η₃.im := by rw [hy₃]; norm_num
  have hYJ' : 0 < (certificateOmega Λ η₃ η₄).im * (star w).im := by
    simpa [certificateOmega, Λ, g, ρ, mul_comm] using hYJ
  have hY := (mul_ne_zero_iff.mp (ne_of_gt hYJ')).1
  have hΩ : certificateOmega Λ η₃ η₄ ≠ 0 := by
    intro hz; exact hY (by rw [hz]; rfl)
  have hΛ : Λ ≠ 0 := (mul_ne_zero_iff.mp hΩ).1
  have hν : ν ≠ 0 := div_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hY)) hΩ
  obtain ⟨ha₃, ha₄⟩ := certificate_normalization Λ η₃ η₄ hY hH
  have ha : a ≠ 0 := by intro hz; simp [show certificateA Λ η₃ η₄ = 0 from hz] at ha₃
  have hwc : w * star w = 1 := by simpa [hw] using Complex.mul_conj w
  have hu : area (u 0) (u 1) ≠ 0 := by
    have he : area (u 0) (u 1) = (η₃ * star η₄).im := by
      simp [u, area, certificateU, Complex.mul_re, Complex.mul_im]; ring
    rw [he]; exact hH
  have hc : area (c 0) (c 1) ≠ 0 := by
    have hh := area_mul (Complex.I * a) 1 (star w)
    simp only [mul_one, map_mul, Complex.normSq_I, one_mul] at hh
    change area (Complex.I * a) (Complex.I * a * star w) ≠ 0
    rw [hh]
    simpa only [area, Complex.one_re, Complex.one_im, one_mul, zero_mul, sub_zero] using
      mul_ne_zero (ne_of_gt (Complex.normSq_pos.mpr ha)) hJ
  have hn : (ν⁻¹).im = -1 := by
    have he : ν⁻¹ = -certificateOmega Λ η₃ η₄ /
        ((certificateOmega Λ η₃ η₄).im : ℂ) := by
      dsimp [ν, certificateNu]
      field_simp
    rw [he, Complex.div_ofReal_im, Complex.neg_im]
    field_simp
  have hnorm : Complex.normSq (s 1) * η₃.im =
      ρ * η₄.im * Complex.normSq (s 0) := by
    have hn₃ : Complex.normSq η₃ ≠ 0 := ne_of_gt (Complex.normSq_pos.mpr
      (by intro hz; simp [hz] at hy₃))
    have hn₄ : Complex.normSq η₄ ≠ 0 := ne_of_gt (Complex.normSq_pos.mpr
      (by intro hz; simp [hz] at hy₄))
    simp only [one_div, Complex.inv_im] at hC
    field_simp [hn₃, hn₄] at hC
    simpa [s, map_mul, hw, ρ, mul_comm, mul_left_comm, mul_assoc] using hC
  have hst : area (s 0) (s 1) ≠ 0 := by
    have he : area (s 0) (s 1) = (η₃ * star η₄ * star w).im := by
      simp [s, area, Complex.mul_re, Complex.mul_im]; ring
    rw [he]; exact hG
  have hx : x 0 = Complex.I * Λ * s 1 / ((ρ * η₄.im : ℝ) : ℂ) := by
    dsimp [x, s, certificateX₃, Λ]
    simp only [map_mul, starRingEnd_apply]
    have hh : Complex.I * ((ρ : ℂ) * w * g) * (star η₄ * star w) =
        (Complex.I * g * star η₄) * (ρ : ℂ) * (w * star w) := by ring
    rw [hh, hwc, mul_one]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (ne_of_lt hρ)]
  obtain ⟨A, B, ⟨hsymm, _hdet, hdetneg⟩, hs₃, hs₄⟩ :=
    certificateS_exists ρ η₃.im η₄.im Λ (s 0) (s 1) hρ hy₃' hy₄ hΛ hst hnorm
  have hab : A.im = B.re := hsymm.apply 0 1
  have hd : area A B < 0 := by
    simpa [Matrix.det_fin_two, area, mul_comm] using hdetneg
  rw [← hx] at hs₃
  change lin A B (x 1) = s 1 at hs₄
  obtain ⟨ε, ε', he, hsq⟩ := signed_square A B hab hd
  have hS : ∀ j, s j = ε * (doubletPairing ε (x j) : ℂ) -
      ε' * (doubletPairing ε' (x j) : ℂ) := by
    intro j; fin_cases j
    · exact hs₃.symm.trans (hsq _)
    · exact hs₄.symm.trans (hsq _)
  have ht : ∀ j, 0 < t j := by
    obtain ⟨h₃, h₄⟩ := certificateT_pos ρ g w η₃ η₄ hρ hg hw hy₃' hy₄ hYJ' hH
    intro j; fin_cases j
    · exact h₃
    · exact h₄
  have ho₃ : doubletPairing (c 1) (Complex.I * ν * g) = 0 := by
    have hh : c 1 = Complex.I *
        (Complex.I * ((certificateR₁ Λ η₃ η₄ * ρ : ℝ) : ℂ) * (ν * g)) := by
      calc
        _ = Complex.I *
            (Complex.I * ((certificateR₁ Λ η₃ η₄ * ρ : ℝ) : ℂ) * (ν * g)) *
              (w * star w) := by dsimp [c, a, certificateA, Λ, ν]; push_cast; ring
        _ = _ := by rw [hwc, mul_one]
    rw [hh]
    simpa only [mul_assoc] using orthogonal_rotation (certificateR₁ Λ η₃ η₄ * ρ) (ν * g)
  have ho₄ : doubletPairing (c 0) (Complex.I * ν * Λ) = 0 := by
    have hh : c 0 = Complex.I *
        (Complex.I * (certificateR₁ Λ η₃ η₄ : ℂ) * (ν * Λ)) := by
      dsimp [c, a, certificateA, ν]; ring
    rw [hh]
    simpa only [mul_assoc] using orthogonal_rotation (certificateR₁ Λ η₃ η₄) (ν * Λ)
  have swap_ne (p q : ℂ) (h : area p q ≠ 0) : area q p ≠ 0 := by
    intro hz; apply h; dsimp [area] at hz ⊢; linarith
  have hφ : f₁ * w + f₂ * star w = Λ := by
    simpa only [Λ, g, ρ, mul_assoc, mul_comm w] using hp
  have hMj : ∀ j v, ν * ((f₁ * ζ j + f₂ * star (ζ j)) * v - x j * (v.re : ℂ)) =
      dual (c j) (c (1-j)) *
        ((t j * doubletPairing (dual (u j) (u (1-j))) v : ℝ) : ℂ) := by
    intro j v; fin_cases j
    · simpa [ζ, x, c, u, t, certificateT₃, Λ, ν, a, g] using
        residual_factorization ν g η₃ η₄ (c 0) (c 1) v (ne_of_lt hy₄) hu hc ho₃
    · change ν * ((f₁ * w + f₂ * star w) * v - x 1 * (v.re : ℂ)) =
        dual (c 1) (c 0) * ((t 1 * doubletPairing (dual (u 1) (u 0)) v : ℝ) : ℂ)
      rw [hφ]
      exact residual_factorization ν Λ η₄ η₃ (c 1) (c 0) v (ne_of_gt hy₃')
        (swap_ne _ _ hu) (swap_ne _ _ hc) ho₄
  have hM : ∀ j v, (f₁ * ζ j + f₂ * star (ζ j)) * v - x j * (v.re : ℂ) =
      ν⁻¹ * dual (c j) (c (1-j)) *
        ((t j * doubletPairing (dual (u j) (u (1-j))) v : ℝ) : ℂ) := by
    intro j v
    calc
      _ = ν⁻¹ * (ν * ((f₁ * ζ j + f₂ * star (ζ j)) * v - x j * (v.re : ℂ))) := by
        rw [← mul_assoc, inv_mul_cancel₀ hν, one_mul]
      _ = _ := by rw [hMj]; ring
  have hO : ∀ j v, ζ j * v - a * (doubletPairing (s j) v : ℂ) =
      u j * (doubletPairing (c j) v : ℂ) := by
    intro j v; fin_cases j
    · simpa [ζ, s, u, c, certificateU] using
        certificate_operator_identity 1 η₃ a v (by simp) ha₃
    · have hh : Complex.I * w * star (η₄ * w) = certificateU η₄ := by
        simp only [star_mul]
        calc
          _ = Complex.I * star η₄ * (w * star w) := by ring
          _ = _ := by rw [hwc]; simp [certificateU]
      have h := certificate_operator_identity w η₄ a v hw ha₄
      rw [hh] at h
      exact h
  obtain ⟨D, hD⟩ := four_doublet_span f₁ f₂ a ν⁻¹ ε ε' ζ x s u c t he hu hc hn ht hS hM hO
  apply hasRankLe_eight_of_doublets _ D
  intro k
  let τ : ℂ := ![1, Complex.I, 0, 0] k
  let z : ℂ := ![0, 0, 1, Complex.I] k
  have hwi : w.im ≠ 0 := by simpa using hJ
  have hz : ((z.re - w.re * (z.im / w.im) : ℝ) : ℂ) * ζ 0 +
      ((z.im / w.im : ℝ) : ℂ) * ζ 1 = z := by
    apply Complex.ext <;> simp [ζ, Complex.mul_re, Complex.mul_im] <;>
      field_simp [hwi]; ring
  obtain ⟨e, o, heo⟩ := hD τ (z.re - w.re * (z.im / w.im)) (z.im / w.im)
  rw [hz] at heo
  refine ⟨e, o, ?_⟩
  have heval : W_nf f₁ f₂ k = normalMatrix f₁ f₂ τ z := by fin_cases k <;> rfl
  rwa [heval]

private theorem realify_mul (P Q : Matrix (Fin 2) (Fin 2) ℂ) :
    realify₂ (P * Q) = realify₂ P * realify₂ Q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [realify₂, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four,
      Complex.mul_re, Complex.mul_im] <;> ring

private theorem normal_expansion (f₁ f₂ τ z : ℂ) :
    realify₂ (normalMatrix f₁ f₂ τ z) =
      ∑ j, (![τ.re, τ.im, z.re, z.im] j : ℝ) • realify₂ (W_nf f₁ f₂ j) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [realify₂, normalMatrix, W_nf, Fin.sum_univ_four,
      Complex.mul_re, Complex.mul_im] <;> ring

/-- Inverse of the diagonal parameter normalization in Astra §4.4. -/
private theorem normal_rank_scale (f₁ f₂ k : ℂ) (hk : k ≠ 0)
    (ht : HasRankLe (fun j => realify₂ (W_nf f₁ f₂ j)) 8) :
    HasRankLe (fun j => realify₂ (W_nf (f₁ * k ^ 2)
      (f₂ * (Complex.normSq k : ℂ)) j)) 8 := by
  let τ : Fin 4 → ℂ := ![1, Complex.I, 0, 0]
  let z : Fin 4 → ℂ := ![0, 0, 1, Complex.I]
  let C : Matrix (Fin 4) (Fin 4) ℝ := fun j =>
    ![(τ j).re, (τ j).im, (k * z j).re, (k * z j).im]
  let L : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![k, 1]
  let R : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, k⁻¹]
  have he : (fun j => ∑ m, C j m • realify₂ (W_nf f₁ f₂ m)) =
      fun j => realify₂ (normalMatrix f₁ f₂ (τ j) (k * z j)) := by
    funext j; exact (normal_expansion f₁ f₂ (τ j) (k * z j)).symm
  have hs := hasRankLe_slice_map C ht
  rw [he] at hs
  have h := hasRankLe_mul_right (realify₂ R)
    (hasRankLe_mul_left (realify₂ L) hs)
  have hm (v w : ℂ) : L * normalMatrix f₁ f₂ v (k * w) * R =
      normalMatrix (f₁ * k ^ 2) (f₂ * (Complex.normSq k : ℂ)) v w := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, R, normalMatrix, Matrix.mul_apply, Fin.sum_univ_two, star_mul,
        ← Complex.mul_conj] <;> field_simp [hk]
  have hh : (fun j => realify₂ L * realify₂ (normalMatrix f₁ f₂ (τ j) (k * z j)) *
      realify₂ R) = fun j => realify₂ (W_nf (f₁ * k ^ 2)
        (f₂ * (Complex.normSq k : ℂ)) j) := by
    funext j
    rw [← realify_mul, ← realify_mul, hm]
    fin_cases j <;> rfl
  rwa [hh] at h

/-- Every admissible member of the complete `d = 1` normal-form family has real rank ≤ 8. -/
theorem w_nf_realify_rank_le_eight (f₁ f₂ : ℂ)
    (hmod : Complex.normSq f₁ < Complex.normSq f₂) (him : ‖f₁‖ ≤ f₂.im) :
    HasRankLe (fun k => realify₂ (W_nf f₁ f₂ k)) 8 := by
  by_cases hre : f₂.re = 0
  · have hf₂ : Complex.I * (f₂.im : ℂ) = f₂ := by
      apply Complex.ext <;> simp [hre]
    by_cases hf : f₁ = 0
    · subst f₁
      have hnonneg : 0 ≤ f₂.im := by simpa using him
      have hpos : 0 < f₂.im := by
        simp only [Complex.normSq_apply, hre, zero_mul, zero_add] at hmod
        nlinarith
      let k : ℂ := (Real.sqrt f₂.im : ℝ)
      have hk : k ≠ 0 := Complex.ofReal_ne_zero.mpr
        (ne_of_gt (Real.sqrt_pos.mpr hpos))
      have hn : Complex.normSq k = f₂.im := by
        simpa [k, Complex.normSq_apply, pow_two] using Real.sq_sqrt hpos.le
      have ht := normal_rank_scale 0 Complex.I k hk w0_realify_rank_le_eight
      simpa only [zero_mul, hn, hf₂] using ht
    · obtain ⟨k, hksq⟩ := IsAlgClosed.exists_pow_nat_eq (-Complex.I * f₁)
        (by norm_num : 0 < (2 : ℕ))
      have hk : k ≠ 0 := by
        intro hz
        exact (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hf)
          (by simpa [hz] using hksq.symm)
      have hn := Complex.normSq_pos.mpr hk
      have hnq : Complex.normSq k ^ 2 = Complex.normSq f₁ := by
        simpa only [map_pow, map_mul, Complex.normSq_neg, Complex.normSq_I, one_mul] using
          congrArg Complex.normSq hksq
      have hgap : |(1 : ℝ)| < |f₂.im / Complex.normSq k| := by
        rw [abs_div, abs_of_pos hn]
        norm_num only [abs_one]
        apply (lt_div_iff₀ hn).mpr
        have hbound : Complex.normSq k ^ 2 < f₂.im ^ 2 := by
          rw [hnq]
          simpa only [Complex.normSq_apply, hre, zero_mul, zero_add, pow_two] using hmod
        simpa only [abs_of_pos hn, one_mul] using sq_lt_sq.mp hbound
      have ht := normal_rank_scale (Complex.I * (1 : ℝ))
        (Complex.I * (f₂.im / Complex.normSq k : ℝ)) k hk
        (w_imag_line_scaled_realify_rank_le_eight 1 (f₂.im / Complex.normSq k)
          (by norm_num) hgap)
      have h₁ : (Complex.I * (1 : ℝ)) * k ^ 2 = f₁ := by
        rw [hksq]
        simp [← mul_assoc]
      have h₂ : (Complex.I * (f₂.im / Complex.normSq k : ℝ)) *
          (Complex.normSq k : ℂ) = f₂ := by
        calc
          _ = Complex.I * (f₂.im : ℂ) := by
            push_cast
            field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hn)]
          _ = f₂ := hf₂
      simpa only [h₁, h₂] using ht
  · exact w_re_ne_zero_realify_rank_le_eight f₁ f₂ hmod hre

end Maxrank444.Real
