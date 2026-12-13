module

public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Divisibility and linear quotients for the moment ratio

The pole condition at primes dividing `N` controls only those primes.
For primes away from `N`, `T ∣ N ^ k * B ^ r` gives the multiplicity
bound for `B ^ r`, which need not give the bound for `B`.
Consequently the stated assumptions alone do not imply `T ∣ B`.
The lemmas here keep that distinction explicit and extract a linear
quotient once divisibility itself has been established.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3MomentDivisibility

/-- Divisibility in a UFD follows from control of every prime power.
Only positive powers need to be supplied. -/
theorem dvd_of_prime_power_control {A : Type*} [CommMonoidWithZero A]
    [UniqueFactorizationMonoid A] (T B : A) (hT : T ≠ 0)
    (h : ∀ p : A, Prime p → ∀ j : ℕ, 1 ≤ j → p ^ j ∣ T → p ^ j ∣ B) :
    T ∣ B := by
  exact (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hT).mpr
    (fun p hp ↦ emultiplicity_le_emultiplicity_iff.mpr
      (fun j hj ↦ if hzero : j = 0 then by simp [hzero]
        else h p hp j (Nat.one_le_iff_ne_zero.mpr hzero) hj))

/-- A denominator power can be removed when the numerator occurs to the
first power and all multiplicities at denominator primes are controlled.
Nonvanishing of `N` is not needed for this implication. -/
theorem dvd_of_pole_control {A : Type*} [CommMonoidWithZero A]
    [UniqueFactorizationMonoid A] (T N B : A) (k : ℕ) (hT : T ≠ 0)
    (hd : T ∣ N ^ k * B)
    (h : ∀ p : A, Prime p → p ∣ N →
      ∀ j : ℕ, 1 ≤ j → p ^ j ∣ T → p ^ j ∣ B) :
    T ∣ B := by
  classical
  exact dvd_of_prime_power_control T B hT
    (fun p hp j hj hjT ↦ if hpN : p ∣ N then h p hp hpN j hj hjT
      else hp.pow_dvd_of_dvd_mul_left j
        (fun hpNk ↦ hpN (hp.dvd_of_dvd_pow hpNk)) (hjT.trans hd))

/-- Under the proposed power-divisibility hypotheses one can clear `N`,
but the conclusion still retains the power of `B`. -/
theorem dvd_pow_of_pole_control {A : Type*} [CommMonoidWithZero A]
    [UniqueFactorizationMonoid A] (T N B : A) (k r : ℕ) (hT : T ≠ 0)
    (hr : 0 < r) (hd : T ∣ N ^ k * B ^ r)
    (h : ∀ p : A, Prime p → p ∣ N →
      ∀ j : ℕ, 1 ≤ j → p ^ j ∣ T → p ^ j ∣ B) :
    T ∣ B ^ r := by
  exact dvd_of_pole_control T N (B ^ r) k hT hd
    (fun p hp hpN j hj hjT ↦
      (h p hp hpN j hj hjT).trans (dvd_pow_self B (Nat.ne_of_gt hr)))

/-- Homogeneous divisibility admits a quotient in the difference degree.
This includes a zero numerator. -/
theorem exists_homogeneous_quotient {σ K : Type*} [CommSemiring K]
    (T B : MvPolynomial σ K) (n d : ℕ)
    (hT : T.IsHomogeneous n) (hB : B.IsHomogeneous (n + d)) (hd : T ∣ B) :
    ∃ L : MvPolynomial σ K, L.IsHomogeneous d ∧ B = T * L := by
  obtain ⟨Q, hQ⟩ := hd
  refine ⟨MvPolynomial.homogeneousComponent d Q,
    MvPolynomial.homogeneousComponent_isHomogeneous d Q, ?_⟩
  rw [← MvPolynomial.homogeneousComponent_eq_self hB, hQ, mul_comm T Q]
  simpa only [MvPolynomial.homogeneousComponent, Nat.add_sub_cancel_left, mul_comm] using
    (MvPolynomial.weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right
      (f := Q) hT (Nat.le_add_right n d))

/-- Evaluation of a homogeneous polynomial of degree one is a linear form
on the four coefficient parameters. -/
theorem exists_linearForm_of_homogeneous (L : MvPolynomial (Fin 4) ℂ)
    (hL : L.IsHomogeneous 1) :
    ∃ l : (Fin 4 → ℂ) →ₗ[ℂ] ℂ, ∀ s : Fin 4 → ℂ, MvPolynomial.eval s L = l s := by
  have hspan : L ∈ Submodule.span ℂ
      (Set.range (MvPolynomial.X : Fin 4 → MvPolynomial (Fin 4) ℂ)) :=
    (MvPolynomial.homogeneousSubmodule_one_eq_span_X (σ := Fin 4) (R := ℂ)) ▸ hL
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hspan
  refine ⟨∑ i : Fin 4, c i • LinearMap.proj i, fun s ↦ ?_⟩
  simp [← hc, MvPolynomial.smul_eq_C_mul, LinearMap.sum_apply]

/-- The quotient of a quartic homogeneous numerator by a cubic homogeneous
denominator is a polynomial linear form. The product identity holds at
every parameter; the ratio identity holds wherever the denominator is nonzero.
Divisibility is an explicit input, since the power condition does not imply it. -/
theorem exists_linear_quotient (T B : MvPolynomial (Fin 4) ℂ)
    (hT : T.IsHomogeneous 3) (hB : B.IsHomogeneous 4) (hd : T ∣ B) :
    ∃ (L : MvPolynomial (Fin 4) ℂ) (l : (Fin 4 → ℂ) →ₗ[ℂ] ℂ),
      L.IsHomogeneous 1 ∧ B = T * L ∧
      (∀ s : Fin 4 → ℂ, MvPolynomial.eval s L = l s) ∧
      (∀ s : Fin 4 → ℂ, MvPolynomial.eval s B = MvPolynomial.eval s T * l s) ∧
      (∀ s : Fin 4 → ℂ, MvPolynomial.eval s T ≠ 0 →
        MvPolynomial.eval s B / MvPolynomial.eval s T = l s) := by
  obtain ⟨L, hL, hBL⟩ := exists_homogeneous_quotient T B 3 1 hT hB hd
  obtain ⟨l, hl⟩ := exists_linearForm_of_homogeneous L hL
  have heval (s : Fin 4 → ℂ) :
      MvPolynomial.eval s B = MvPolynomial.eval s T * l s := by
    simpa only [map_mul, hl s] using congrArg (MvPolynomial.eval s) hBL
  exact ⟨L, l, hL, hBL, hl, heval,
    fun s hs ↦ (div_eq_iff hs).mpr ((heval s).trans (mul_comm _ _))⟩

/-- The cubic denominator of the counterexample does not divide its quartic
numerator. Cancel two powers, then evaluate at `X₀ = 0`, `X₁ = 1`. -/
theorem counterexample_not_dvd :
    ¬ (MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) ℂ) ^ 3 ∣
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 := by
  exact fun hd ↦ Exists.elim
    ((mul_dvd_mul_iff_left
      (pow_ne_zero 2 (MvPolynomial.X_ne_zero (0 : Fin 4) (R := ℂ)))).mp
        ((pow_succ (MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) ℂ) 2) ▸ hd))
    (fun Q hQ ↦ by
      simpa using congrArg
        (MvPolynomial.eval (fun i : Fin 4 ↦ if i = 0 then (0 : ℂ) else 1)) hQ)

/-- A counterexample to the proposed implication, even with the requested
degrees and a nonzero numerator. Here `N = 1`, `k = 1`, `r = 2`,
`T = X₀³`, and `B = X₀² X₁²`. Thus no pole-control hypothesis at
primes dividing `N` can resolve the missing multiplicities away from `N`. -/
theorem homogeneous_counterexample :
    ∃ T N B : MvPolynomial (Fin 4) ℂ,
      T ≠ 0 ∧ N ≠ 0 ∧ B ≠ 0 ∧ T.IsHomogeneous 3 ∧ B.IsHomogeneous 4 ∧
      T ∣ N ^ 1 * B ^ 2 ∧
      (∀ p : MvPolynomial (Fin 4) ℂ, Prime p → p ∣ N →
        ∀ j : ℕ, 1 ≤ j → p ^ j ∣ T → p ^ j ∣ B) ∧
      ¬ T ∣ B := by
  exact ⟨MvPolynomial.X 0 ^ 3, 1, MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2,
    pow_ne_zero 3 (MvPolynomial.X_ne_zero (0 : Fin 4)), one_ne_zero,
    mul_ne_zero (pow_ne_zero 2 (MvPolynomial.X_ne_zero (0 : Fin 4)))
      (pow_ne_zero 2 (MvPolynomial.X_ne_zero (1 : Fin 4))),
    MvPolynomial.isHomogeneous_X_pow 0 3,
    (MvPolynomial.isHomogeneous_X_pow 0 2).mul (MvPolynomial.isHomogeneous_X_pow 1 2),
    ⟨MvPolynomial.X 0 * MvPolynomial.X 1 ^ 4, by
      simp only [one_pow, one_mul, mul_pow, ← pow_mul, ← mul_assoc, ← pow_succ]⟩,
    (fun p hp hpN _ _ _ ↦ False.elim (hp.not_isUnit (isUnit_of_dvd_one hpN))),
    counterexample_not_dvd⟩

end Maxrank444.C3MomentDivisibility
