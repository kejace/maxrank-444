module

public import Maxrank444.Closure.C3RigidityCompression

/-!
# A common double root in the rank-one cubic pencil

This supplies the common-square hypotheses of `trace_of_common_square` from
persistent nonseparability in §7 of `docs/research/step2_c2c3_proof.md`.
The parameter coefficient is the cofactor polynomial, including audit P5.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3CommonSquare

open Polynomial

/-- Over the complex numbers, nonseparability supplies a root of both the
polynomial and its derivative. -/
theorem exists_repeated_root (f : ℂ[X]) (hf : ¬ f.Separable) :
    ∃ ρ : ℂ, f.eval ρ = 0 ∧ f.derivative.eval ρ = 0 := by
  simpa only [Separable, isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ,
    not_forall, not_or, not_not, coe_aeval_eq_eval] using hf

/-- Different degrees force a nonzero Wronskian in characteristic zero. -/
theorem pencil_wronskian_ne_zero (p q : ℂ[X]) (hp : p ≠ 0) (hq : q ≠ 0)
    (hdegree : q.natDegree < p.natDegree) :
    p.derivative * q - p * q.derivative ≠ 0 := by
  intro hz
  have he := congrArg leadingCoeff (sub_eq_zero.mp hz)
  simp only [leadingCoeff_mul, leadingCoeff_derivative] at he
  have hn : (p.natDegree : ℂ) = (q.natDegree : ℂ) := by
    apply mul_left_cancel₀ (mul_ne_zero (leadingCoeff_ne_zero.mpr hp)
      (leadingCoeff_ne_zero.mpr hq))
    linear_combination he
  exact (Nat.ne_of_lt hdegree) (Nat.cast_injective hn.symm)

/-- A simultaneous zero of a polynomial and its derivative gives a squared
linear divisor, including when the polynomial itself is zero. -/
theorem square_dvd_of_eval_eq_zero (f : ℂ[X]) (ρ : ℂ)
    (hf : f.eval ρ = 0) (hf' : f.derivative.eval ρ = 0) :
    (X - C ρ) ^ 2 ∣ f := by
  obtain ⟨g, hg⟩ := dvd_iff_isRoot.mpr hf
  have hg0 : g.eval ρ = 0 := by
    simpa [hg, derivative_mul] using hf'
  obtain ⟨h, hh⟩ := dvd_iff_isRoot.mpr hg0
  exact ⟨h, by rw [hg, hh, pow_two, mul_assoc]⟩

/-- Every repeated root of a member of the pencil lies among the roots of
one fixed Wronskian. No coprimality of `p` and `q` is required. -/
theorem wronskian_eval_of_repeated (p q : ℂ[X]) (c ρ : ℂ)
    (hf : (p - C c * q).eval ρ = 0)
    (hf' : (p - C c * q).derivative.eval ρ = 0) :
    (p.derivative * q - p * q.derivative).eval ρ = 0 := by
  have h₀ : p.eval ρ - c * q.eval ρ = 0 := by simpa using hf
  have h₁ : p.derivative.eval ρ - c * q.derivative.eval ρ = 0 := by
    simpa using hf'
  simp only [eval_sub, eval_mul]
  linear_combination q.eval ρ * h₁ - q.derivative.eval ρ * h₀

/-- Two distinct parameters sharing a repeated root force that same double
root for every member of the pencil. -/
theorem common_square_of_two_repeated (p q : ℂ[X]) (a b ρ : ℂ) (hab : a ≠ b)
    (ha : (p - C a * q).eval ρ = 0 ∧ (p - C a * q).derivative.eval ρ = 0)
    (hb : (p - C b * q).eval ρ = 0 ∧ (p - C b * q).derivative.eval ρ = 0) :
    ∀ c : ℂ, (X - C ρ) ^ 2 ∣ p - C c * q := by
  have ha₀ : p.eval ρ - a * q.eval ρ = 0 := by simpa using ha.1
  have hb₀ : p.eval ρ - b * q.eval ρ = 0 := by simpa using hb.1
  have ha₁ : p.derivative.eval ρ - a * q.derivative.eval ρ = 0 := by
    simpa using ha.2
  have hb₁ : p.derivative.eval ρ - b * q.derivative.eval ρ = 0 := by
    simpa using hb.2
  have hq₀ : q.eval ρ = 0 := by
    apply (mul_eq_zero.mp (show (a - b) * q.eval ρ = 0 by
      linear_combination hb₀ - ha₀)).resolve_left (sub_ne_zero.mpr hab)
  have hq₁ : q.derivative.eval ρ = 0 := by
    apply (mul_eq_zero.mp (show (a - b) * q.derivative.eval ρ = 0 by
      linear_combination hb₁ - ha₁)).resolve_left (sub_ne_zero.mpr hab)
  have hp₀ : p.eval ρ = 0 := by simpa [hq₀] using ha₀
  have hp₁ : p.derivative.eval ρ = 0 := by simpa [hq₁] using ha₁
  intro c
  exact square_dvd_of_eval_eq_zero _ ρ (by simp [hp₀, hq₀]) (by simp [hp₁, hq₁])

/-- Persistent nonseparability in a pencil of unequal degrees forces a fixed
squared linear divisor. If the slope is nonzero, the repeated roots belong
to a fixed finite set, so two distinct parameters share one. -/
theorem common_square_of_nonseparable_pencil (p q : ℂ[X]) (hp : p ≠ 0)
    (hdegree : q.natDegree < p.natDegree)
    (hcollision : ∀ c : ℂ, ¬ (p - C c * q).Separable) :
    ∃ ρ : ℂ, ∀ c : ℂ, (X - C ρ) ^ 2 ∣ p - C c * q := by
  classical
  by_cases hq : q = 0
  · obtain ⟨ρ, hρ, hρ'⟩ := exists_repeated_root p (by simpa using hcollision 0)
    exact ⟨ρ, fun c ↦ by simpa [hq] using square_dvd_of_eval_eq_zero p ρ hρ hρ'⟩
  · let W := p.derivative * q - p * q.derivative
    have hW : W ≠ 0 := pencil_wronskian_ne_zero p q hp hq hdegree
    choose root hroot hroot' using
      fun c ↦ exists_repeated_root (p - C c * q) (hcollision c)
    have hmaps : Set.MapsTo root Set.univ {ρ : ℂ | W.IsRoot ρ} := by
      intro c _
      exact wronskian_eval_of_repeated p q c (root c) (hroot c) (hroot' c)
    obtain ⟨a, _, b, _, hab, heq⟩ :=
      Set.infinite_univ.exists_ne_map_eq_of_mapsTo hmaps (finite_setOfPred_isRoot hW)
    exact ⟨root a, common_square_of_two_repeated p q a b (root a) hab
      ⟨hroot a, hroot' a⟩ (by simpa only [heq] using And.intro (hroot b) (hroot' b))⟩

/-- For the three-dimensional rank-one pencil in §7, persistent collision
forces one squared linear factor dividing every characteristic polynomial. -/
theorem common_square (D : Matrix (Fin 3) (Fin 3) ℂ) (i j d : Fin 3 → ℂ)
    (hcollision : ∀ c : ℂ,
      ¬ (D + Matrix.vecMulVec (j + c • i) d).charpoly.Separable) :
    ∃ ρ : ℂ, ∀ c : ℂ,
      (X - C ρ) ^ 2 ∣ (D + Matrix.vecMulVec (j + c • i) d).charpoly := by
  have hdegree : (C3RankOneRigidity.adjugatePolynomial D i d).natDegree <
      (D + Matrix.vecMulVec j d).charpoly.natDegree := by
    simpa only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] using
      (lt_of_le_of_lt (C3RigidityCompression.adjugatePolynomial_degree D i d)
        (show 2 < 3 by decide))
  obtain ⟨ρ, hρ⟩ := common_square_of_nonseparable_pencil
    (D + Matrix.vecMulVec j d).charpoly (C3RankOneRigidity.adjugatePolynomial D i d)
    (Matrix.charpoly_monic _).ne_zero hdegree
    (fun c ↦ by simpa only [← C3RankOneRigidity.charpoly_outer_parameter] using hcollision c)
  exact ⟨ρ, fun c ↦ by
    rw [C3RankOneRigidity.charpoly_outer_parameter]
    exact hρ c⟩

/-- The common double root supplies both hypotheses requested by
`C3RigidityCompression.trace_of_common_square`, with the same root. -/
theorem common_square_zero_one (D : Matrix (Fin 3) (Fin 3) ℂ) (i j d : Fin 3 → ℂ)
    (hcollision : ∀ c : ℂ,
      ¬ (D + Matrix.vecMulVec (j + c • i) d).charpoly.Separable) :
    ∃ ρ : ℂ,
      (X - C ρ) ^ 2 ∣ (D + Matrix.vecMulVec j d).charpoly ∧
      (X - C ρ) ^ 2 ∣ (D + Matrix.vecMulVec (j + (1 : ℂ) • i) d).charpoly := by
  obtain ⟨ρ, hρ⟩ := common_square D i j d hcollision
  exact ⟨ρ, by simpa only [zero_smul, add_zero] using hρ 0, hρ 1⟩

/-- Equation (12) has the same square factor, with the exact leading
coefficient, including when the cofactor polynomial is zero. -/
theorem common_square_adjugate (D : Matrix (Fin 3) (Fin 3) ℂ) (i j d : Fin 3 → ℂ)
    (hcollision : ∀ c : ℂ,
      ¬ (D + Matrix.vecMulVec (j + c • i) d).charpoly.Separable) :
    ∃ ρ : ℂ, C3RankOneRigidity.adjugatePolynomial D i d =
      C (d ⬝ᵥ i) * (X - C ρ) ^ 2 := by
  obtain ⟨ρ, h₀, h₁⟩ := common_square_zero_one D i j d hcollision
  exact ⟨ρ, C3RigidityCompression.adjugatePolynomial_square D i d ρ
    (C3RankOneRigidity.common_factor_dvd_adjugatePolynomial D i j d _ h₀ h₁)⟩

/-- Persistent collision implies the compression trace formula (13) for
the same root that is double throughout the pencil. -/
theorem common_square_trace (D : Matrix (Fin 3) (Fin 3) ℂ) (i j d : Fin 3 → ℂ)
    (hτ : d ⬝ᵥ i ≠ 0)
    (hcollision : ∀ c : ℂ,
      ¬ (D + Matrix.vecMulVec (j + c • i) d).charpoly.Separable) :
    ∃ ρ : ℂ,
      (∀ c : ℂ, (X - C ρ) ^ 2 ∣ (D + Matrix.vecMulVec (j + c • i) d).charpoly) ∧
      2 * ρ = D.trace - (d ⬝ᵥ D.mulVec i) / (d ⬝ᵥ i) := by
  obtain ⟨ρ, hρ⟩ := common_square D i j d hcollision
  refine ⟨ρ, hρ, C3RigidityCompression.trace_of_common_square D i j d ρ hτ ?_ (hρ 1)⟩
  simpa only [zero_smul, add_zero] using hρ 0

end Maxrank444.C3CommonSquare
