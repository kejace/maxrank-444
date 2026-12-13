module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Uniqueness of quadratic relations on a three-coordinate cone

Scalar multiples of three coordinate points eliminate the constant, linear,
and pure-square terms. The remaining mixed terms have at most one relation
when polynomial functions on the family have no zero divisors.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Closure.LiftQuadraticUniqueness

open MvPolynomial

abbrev Poly := MvPolynomial (Fin 3) ℂ

private def exponent (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

private theorem exponent_apply (a b c : ℕ) :
    exponent a b c 0 = a ∧ exponent a b c 1 = b ∧ exponent a b c 2 = c := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [exponent]

private theorem exponent_eq_iff (a b c a' b' c' : ℕ) :
    exponent a b c = exponent a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  constructor
  · intro h
    have h0 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h
    have h1 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h
    have h2 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h
    simp only [(exponent_apply _ _ _).1, (exponent_apply _ _ _).2.1,
      (exponent_apply _ _ _).2.2] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

private theorem exponent_coordinates (d : Fin 3 →₀ ℕ) :
    d = exponent (d 0) (d 1) (d 2) := by
  ext i
  rcases i with ⟨_ | _ | _ | n, hn⟩
  · exact (exponent_apply _ _ _).1.symm
  · exact (exponent_apply _ _ _).2.1.symm
  · exact (exponent_apply _ _ _).2.2.symm
  · omega

private theorem weight_three (d : Fin 3 →₀ ℕ) :
    d.sum (fun _ n ↦ n) = d 0 + d 1 + d 2 := by
  rw [Finsupp.sum_fintype]
  · simp [Fin.sum_univ_three]
  · simp

private theorem small_nat3 {a b c : ℕ} (h : a + b + c ≤ 2) :
    (a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨
    (a = 0 ∧ b = 0 ∧ c = 1) ∨ (a = 2 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 2 ∧ c = 0) ∨
    (a = 0 ∧ b = 0 ∧ c = 2) ∨ (a = 1 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 1) ∨
    (a = 0 ∧ b = 1 ∧ c = 1) := by
  match a, b, c with
  | 0, 0, 0 => exact Or.inl ⟨rfl, rfl, rfl⟩
  | 1, 0, 0 => exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  | 0, 1, 0 => exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  | 0, 0, 1 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
  | 2, 0, 0 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
  | 0, 2, 0 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))
  | 0, 0, 2 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))
  | 1, 1, 0 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))
  | 1, 0, 1 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))
  | 0, 1, 1 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))))
  | _ + 3, _, _ | _, _ + 3, _ | _, _, _ + 3
  | 2, _ + 1, _ | 2, _, _ + 1 | _ + 1, 2, _ | _, 2, _ + 1 | _ + 1, _, 2 | _, _ + 1, 2
  | 1, 1, _ + 1 => omega

private theorem small_exponent (d : Fin 3 →₀ ℕ)
    (h : d.sum (fun _ n ↦ n) ≤ 2) :
    d = exponent 0 0 0 ∨ d = exponent 1 0 0 ∨ d = exponent 0 1 0 ∨
    d = exponent 0 0 1 ∨ d = exponent 2 0 0 ∨ d = exponent 0 2 0 ∨
    d = exponent 0 0 2 ∨ d = exponent 1 1 0 ∨ d = exponent 1 0 1 ∨
    d = exponent 0 1 1 := by
  rw [weight_three] at h
  rcases small_nat3 h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
      ⟨h0, h1, h2⟩ <;>
    (have he := exponent_coordinates d; rw [h0, h1, h2] at he; simp [he])

private def normalForm (p : Poly) : Poly :=
  monomial (exponent 0 0 0) (p.coeff (exponent 0 0 0)) +
  monomial (exponent 1 0 0) (p.coeff (exponent 1 0 0)) +
  monomial (exponent 0 1 0) (p.coeff (exponent 0 1 0)) +
  monomial (exponent 0 0 1) (p.coeff (exponent 0 0 1)) +
  monomial (exponent 2 0 0) (p.coeff (exponent 2 0 0)) +
  monomial (exponent 0 2 0) (p.coeff (exponent 0 2 0)) +
  monomial (exponent 0 0 2) (p.coeff (exponent 0 0 2)) +
  monomial (exponent 1 1 0) (p.coeff (exponent 1 1 0)) +
  monomial (exponent 1 0 1) (p.coeff (exponent 1 0 1)) +
  monomial (exponent 0 1 1) (p.coeff (exponent 0 1 1))

private theorem coeff_normalForm_exp (p : Poly) (a b c : ℕ) :
    (normalForm p).coeff (exponent a b c) =
      (if 0 = a ∧ 0 = b ∧ 0 = c then p.coeff (exponent 0 0 0) else 0) +
      (if 1 = a ∧ 0 = b ∧ 0 = c then p.coeff (exponent 1 0 0) else 0) +
      (if 0 = a ∧ 1 = b ∧ 0 = c then p.coeff (exponent 0 1 0) else 0) +
      (if 0 = a ∧ 0 = b ∧ 1 = c then p.coeff (exponent 0 0 1) else 0) +
      (if 2 = a ∧ 0 = b ∧ 0 = c then p.coeff (exponent 2 0 0) else 0) +
      (if 0 = a ∧ 2 = b ∧ 0 = c then p.coeff (exponent 0 2 0) else 0) +
      (if 0 = a ∧ 0 = b ∧ 2 = c then p.coeff (exponent 0 0 2) else 0) +
      (if 1 = a ∧ 1 = b ∧ 0 = c then p.coeff (exponent 1 1 0) else 0) +
      (if 1 = a ∧ 0 = b ∧ 1 = c then p.coeff (exponent 1 0 1) else 0) +
      (if 0 = a ∧ 1 = b ∧ 1 = c then p.coeff (exponent 0 1 1) else 0) := by
  simp only [normalForm, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial,
    exponent_eq_iff]

private theorem normalForm_eq (p : Poly) (hp : p.totalDegree ≤ 2) :
    p = normalForm p := by
  classical
  apply MvPolynomial.ext
  intro d
  by_cases hd : d.sum (fun _ n ↦ n) ≤ 2
  · rcases small_exponent d hd with rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;>
        simp [coeff_normalForm_exp]
  · have hlt : p.totalDegree < d.sum (fun _ n ↦ n) := by omega
    have hz : p.coeff d = 0 := coeff_eq_zero_of_totalDegree_lt hlt
    have hn (a b c : ℕ) (h : a + b + c ≤ 2) : exponent a b c ≠ d := by
      intro he
      apply hd
      rw [← he, weight_three]
      simpa [exponent] using h
    simp [normalForm, coeff_monomial, hz, hn 0 0 0 (by omega),
      hn 1 0 0 (by omega), hn 0 1 0 (by omega), hn 0 0 1 (by omega),
      hn 2 0 0 (by omega), hn 0 2 0 (by omega), hn 0 0 2 (by omega),
      hn 1 1 0 (by omega), hn 1 0 1 (by omega), hn 0 1 1 (by omega)]

private theorem monomial_exponent (a b c : ℕ) (z : ℂ) :
    (monomial (exponent a b c) z : Poly) = C z * X 0 ^ a * X 1 ^ b * X 2 ^ c := by
  simp only [exponent, monomial_add_single, ← C_mul_X_pow_eq_monomial]

/-- Every polynomial of total degree at most two has the usual ten-term expansion. -/
theorem quadratic_expansion (p : Poly) (hp : p.totalDegree ≤ 2) :
    ∃ k l₀ l₁ l₂ s₀ s₁ s₂ a b c : ℂ,
      p = C k + C l₀ * X 0 + C l₁ * X 1 + C l₂ * X 2 +
        C s₀ * X 0 ^ 2 + C s₁ * X 1 ^ 2 + C s₂ * X 2 ^ 2 +
        C a * X 0 * X 1 + C b * X 0 * X 2 + C c * X 1 * X 2 := by
  refine ⟨p.coeff (exponent 0 0 0), p.coeff (exponent 1 0 0),
    p.coeff (exponent 0 1 0), p.coeff (exponent 0 0 1),
    p.coeff (exponent 2 0 0), p.coeff (exponent 0 2 0),
    p.coeff (exponent 0 0 2), p.coeff (exponent 1 1 0),
    p.coeff (exponent 1 0 1), p.coeff (exponent 0 1 1), ?_⟩
  simpa only [normalForm, monomial_exponent, pow_zero, pow_one, mul_one]
    using normalForm_eq p hp

/-- The three possible mixed quadratic terms. -/
def mixed (a b c : ℂ) : Poly :=
  C a * X 0 * X 1 + C b * X 0 * X 2 + C c * X 1 * X 2

private theorem axis_coefficients (l s : ℂ) (hp : l + s = 0)
    (hm : -l + s = 0) : l = 0 ∧ s = 0 := by
  constructor
  · linear_combination (hp - hm) / 2
  · linear_combination (hp + hm) / 2

/-- Vanishing on all scalar multiples of the coordinate points leaves only mixed terms. -/
theorem mixed_of_axis_vanishing (p : Poly) (hp : p.totalDegree ≤ 2)
    (hv : ∀ (i : Fin 3) (t : ℂ), eval (Pi.single i t) p = 0) :
    ∃ a b c : ℂ, p = mixed a b c := by
  obtain ⟨k, l₀, l₁, l₂, s₀, s₁, s₂, a, b, c, he⟩ := quadratic_expansion p hp
  have hk := hv 0 0
  rw [he] at hk
  simp at hk
  have haxis (i : Fin 3) (t : ℂ) := hv i t
  simp only [he, map_add, map_mul, map_pow, eval_C, eval_X] at haxis
  have h₀ := axis_coefficients l₀ s₀
    (by simpa [hk] using haxis 0 1) (by simpa [hk] using haxis 0 (-1))
  have h₁ := axis_coefficients l₁ s₁
    (by simpa [hk] using haxis 1 1) (by simpa [hk] using haxis 1 (-1))
  have h₂ := axis_coefficients l₂ s₂
    (by simpa [hk] using haxis 2 1) (by simpa [hk] using haxis 2 (-1))
  exact ⟨a, b, c, by simpa [hk, h₀.1, h₀.2, h₁.1, h₁.2, h₂.1, h₂.2, mixed] using he⟩

variable (S : Set (Fin 3 → ℂ))
  (hcoord : ∀ i : Fin 3, Pi.single i 1 ∈ S)
  (hprod : ∀ p q : Poly, (∀ x ∈ S, eval x p * eval x q = 0) →
    (∀ x ∈ S, eval x p = 0) ∨ (∀ x ∈ S, eval x q = 0))

include hcoord hprod

/-- Cancellation shows that the mixed products sharing `X₀` are independent. -/
theorem mixed_pair_independent (a b : ℂ)
    (hz : ∀ x ∈ S, eval x (mixed a b 0) = 0) : a = 0 ∧ b = 0 := by
  have hm : ∀ x ∈ S, eval x (X 0 : Poly) *
      eval x (C a * X 1 + C b * X 2) = 0 := by
    intro x hx
    have h := hz x hx
    simp only [mixed, map_add, map_mul, eval_C, eval_X, zero_mul, add_zero] at h
    simp only [map_add, map_mul, eval_C, eval_X]
    linear_combination h
  rcases hprod (X 0) (C a * X 1 + C b * X 2) hm with h | h
  · have hn := h (Pi.single 0 1) (hcoord 0)
    simp at hn
  · constructor
    · simpa using h (Pi.single 1 1) (hcoord 1)
    · simpa using h (Pi.single 2 1) (hcoord 2)

/-- The coefficient of `X₁X₂` determines a vanishing mixed relation up to scale. -/
theorem mixed_relations_proportional (a b c d e f : ℂ)
    (hp : ∀ x ∈ S, eval x (mixed a b c) = 0)
    (hq : ∀ x ∈ S, eval x (mixed d e f) = 0)
    (hqne : mixed d e f ≠ 0) :
    ∃ z : ℂ, mixed a b c = C z * mixed d e f := by
  have hf : f ≠ 0 := by
    intro hf
    have hh := mixed_pair_independent S hcoord hprod d e (by simpa [hf] using hq)
    exact hqne (by simp [mixed, hf, hh.1, hh.2])
  have hc : c / f * f = c := div_mul_cancel₀ c hf
  have hz : ∀ x ∈ S, eval x (mixed (a - c / f * d) (b - c / f * e) 0) = 0 := by
    intro x hx
    have hp' := hp x hx
    have hq' := hq x hx
    simp only [mixed, map_add, map_mul, eval_C, eval_X] at hp' hq' ⊢
    linear_combination hp' - c / f * hq' + (x 1 * x 2) * hc
  obtain ⟨ha, hb⟩ := mixed_pair_independent S hcoord hprod _ _ hz
  refine ⟨c / f, ?_⟩
  rw [sub_eq_zero.mp ha, sub_eq_zero.mp hb]
  have hC : (C c : Poly) = C (c / f) * C f := by rw [← map_mul, hc]
  simp only [mixed, map_mul]
  rw [hC]
  ring

/-- Quadratic relations on the scalar cone are proportional. The coordinate
points give independence of the three coordinate functions; `hprod` is the
integral-algebra hypothesis on polynomial functions on the family. The scalar
`t` retains the extra homogenizing parameter explicitly. -/
theorem quadratic_relations_proportional (p q : Poly)
    (hp : p.totalDegree ≤ 2) (hq : q.totalDegree ≤ 2) (hqne : q ≠ 0)
    (hpv : ∀ x ∈ S, ∀ t : ℂ, eval (t • x) p = 0)
    (hqv : ∀ x ∈ S, ∀ t : ℂ, eval (t • x) q = 0) :
    ∃ z : ℂ, p = C z * q := by
  have axes (r : Poly) (hr : ∀ x ∈ S, ∀ t : ℂ, eval (t • x) r = 0) :
      ∀ (i : Fin 3) (t : ℂ), eval (Pi.single i t) r = 0 := by
    intro i t
    have hs : t • (Pi.single i 1 : Fin 3 → ℂ) = Pi.single i t := by
      ext j
      change t * (Pi.single i 1 : Fin 3 → ℂ) j = (Pi.single i t : Fin 3 → ℂ) j
      simp [Pi.single_apply, mul_ite]
    simpa only [hs] using hr (Pi.single i 1) (hcoord i) t
  obtain ⟨a, b, c, he⟩ := mixed_of_axis_vanishing p hp (axes p hpv)
  obtain ⟨d, e, f, hqe⟩ := mixed_of_axis_vanishing q hq (axes q hqv)
  rw [he, hqe]
  apply mixed_relations_proportional S hcoord hprod a b c d e f
  · intro x hx
    rw [← he]
    simpa using hpv x hx 1
  · intro x hx
    rw [← hqe]
    simpa using hqv x hx 1
  · simpa only [← hqe] using hqne

/-- The entire space of relations of degree at most two has one generator
(possibly zero). This states the dimension bound without choosing a basis. -/
theorem quadratic_relations_span :
    ∃ q : Poly, q.totalDegree ≤ 2 ∧
      (∀ x ∈ S, ∀ t : ℂ, eval (t • x) q = 0) ∧
      ∀ p : Poly, p.totalDegree ≤ 2 →
        (∀ x ∈ S, ∀ t : ℂ, eval (t • x) p = 0) →
        ∃ z : ℂ, p = C z * q := by
  classical
  by_cases hex : ∃ q : Poly, q.totalDegree ≤ 2 ∧
      (∀ x ∈ S, ∀ t : ℂ, eval (t • x) q = 0) ∧ q ≠ 0
  · obtain ⟨q, hq, hqv, hqne⟩ := hex
    exact ⟨q, hq, hqv, fun p hp hpv ↦
      quadratic_relations_proportional S hcoord hprod p q hp hq hqne hpv hqv⟩
  · refine ⟨0, by simp, by simp, ?_⟩
    intro p hp hpv
    have hp0 : p = 0 := by
      by_contra hp0
      exact hex ⟨p, hp, hpv, hp0⟩
    exact ⟨0, by simp [hp0]⟩

end Maxrank444.Closure.LiftQuadraticUniqueness
