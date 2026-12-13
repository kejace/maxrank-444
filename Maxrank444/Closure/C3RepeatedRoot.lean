module

public import Maxrank444.Closure.C3RankReduction
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.Algebra.Squarefree.Basic

/-!
# Polynomial repeated roots for the leading Step 2 family

The algebraic extraction in §5 of `docs/research/step2_c2c3_proof.md` is over
the unrestricted polynomial ring of the leading family `L_s G`. It does not
use the constrained `(f,u)` locus of §§3–4. Centering a monic cubic gives
`X³ - 3 P X - 2 B`; its discriminant vanishes precisely when `B² = P³`.
The lemmas below include `P = B = 0`, hence include triple roots.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3RepeatedRoot

/-- Normality removes the denominator of the rational expression `B / P`.
This version uses the divisibility consequence of integral closedness. -/
theorem extract_square_cube {R : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] (P B : R) (h : B ^ 2 = P ^ 3) :
    ∃ L : R, L ^ 2 = P ∧ L ^ 3 = B := by
  by_cases hP : P = 0
  · exact ⟨0, by simp [hP], by simpa using
      (sq_eq_zero_iff.mp (show B ^ 2 = 0 by simpa [hP] using h)).symm⟩
  · have hd : P ∣ B := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
      ⟨P, by rw [h]; ring⟩
    obtain ⟨L, rfl⟩ := hd
    have hL : L ^ 2 = P := mul_left_cancel₀ (pow_ne_zero 2 hP)
      (show P ^ 2 * L ^ 2 = P ^ 2 * P by linear_combination h)
    exact ⟨L, hL, by rw [pow_succ, hL, mul_comm]⟩

/-- A polynomial square homogeneous of degree two has a homogeneous linear
square root. No nonzero assumption is imposed on either polynomial. -/
theorem homogeneous_of_square {σ R : Type*} [CommRing R] [IsDomain R]
    (L : MvPolynomial σ R) (h : (L ^ 2).IsHomogeneous 2) : L.IsHomogeneous 1 := by
  by_cases hL : L = 0
  · simpa [hL] using MvPolynomial.isHomogeneous_zero σ R 1
  · have hd : L.totalDegree ≤ 1 := by
      have ht := h.totalDegree_le
      rw [pow_two, MvPolynomial.totalDegree_mul_of_isDomain hL hL] at ht
      omega
    have hc : L.coeff 0 = 0 := sq_eq_zero_iff.mp (by
      simpa only [← MvPolynomial.constantCoeff_eq, map_pow] using
        h.coeff_eq_zero (d := 0) (by simp))
    intro d hdL
    have hdd : d.degree ≤ 1 :=
      (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hdL)).trans hd
    have hdz : d.degree ≠ 0 := fun hz ↦
      (show d ≠ 0 from by rintro rfl; exact hdL hc)
        ((Finsupp.degree_eq_zero_iff d).mp hz)
    simpa [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum] using
      (show d.degree = 1 by omega)

/-- The polynomial-ring extraction needed for the unrestricted leading family.
Only the quadratic invariant needs a homogeneity hypothesis. -/
theorem extract_linear {σ k : Type*} [Field k]
    (P B : MvPolynomial σ k) (hP : P.IsHomogeneous 2) (h : B ^ 2 = P ^ 3) :
    ∃ L : MvPolynomial σ k, L.IsHomogeneous 1 ∧ L ^ 2 = P ∧ L ^ 3 = B := by
  obtain ⟨L, hL, hB⟩ := extract_square_cube P B h
  exact ⟨L, homogeneous_of_square L (hL.symm ▸ hP), hL, hB⟩

/-- Discriminant calculation with the center `t` retained. This identity uses
no division and holds in every commutative ring. -/
theorem shifted_discr {R : Type*} [CommRing R] (t P B : R) :
    (Cubic.mk 1 (-3 * t) (3 * t ^ 2 - 3 * P)
      (-t ^ 3 + 3 * P * t - 2 * B)).discr = 108 * (P ^ 3 - B ^ 2) := by
  simp only [Cubic.discr]
  ring

/-- Exact squared factor, including the case `L = 0` where it is cubed. -/
theorem shifted_factor {R : Type*} [CommRing R] (t P B L : R)
    (hP : L ^ 2 = P) (hB : L ^ 3 = B) :
    (Cubic.mk 1 (-3 * t) (3 * t ^ 2 - 3 * P)
      (-t ^ 3 + 3 * P * t - 2 * B)).toPoly =
        (Polynomial.X - Polynomial.C (t - L)) ^ 2 *
          (Polynomial.X - Polynomial.C (t + 2 * L)) := by
  simp only [Cubic.toPoly, ← hP, ← hB, map_one, map_mul, map_add,
    map_sub, map_neg, map_pow, map_ofNat]
  ring

/-- Linear repeated-root extraction for a homogeneous cubic in centered
coordinates, directly over the full polynomial ring of the leading family.
Both roots are polynomial linear forms, with a squared factor at `r`. -/
theorem homogeneous_shifted_factor {σ k : Type*} [Field k] [CharZero k]
    (t P B : MvPolynomial σ k) (ht : t.IsHomogeneous 1) (hP : P.IsHomogeneous 2)
    (hdisc : (Cubic.mk 1 (-3 * t) (3 * t ^ 2 - 3 * P)
      (-t ^ 3 + 3 * P * t - 2 * B)).discr = 0) :
    ∃ r s : MvPolynomial σ k, r.IsHomogeneous 1 ∧ s.IsHomogeneous 1 ∧
      (Cubic.mk 1 (-3 * t) (3 * t ^ 2 - 3 * P)
        (-t ^ 3 + 3 * P * t - 2 * B)).toPoly =
          (Polynomial.X - Polynomial.C r) ^ 2 * (Polynomial.X - Polynomial.C s) := by
  rw [shifted_discr] at hdisc
  have h : B ^ 2 = P ^ 3 :=
    (sub_eq_zero.mp ((mul_eq_zero.mp hdisc).resolve_left (by norm_num))).symm
  obtain ⟨L, hL, hLP, hLB⟩ := extract_linear P B hP h
  exact ⟨t - L, t + 2 * L, ht.sub hL,
    ht.add (by simpa only [map_ofNat] using hL.C_mul (2 : k)),
    shifted_factor t P B L hLP hLB⟩

/-- Centering identities for an ordinary monic cubic. The only divisions
needed are the constant units two and three; no parameter is inverted. -/
theorem monic_centering {R : Type*} [CommRing R] (a b c v w : R)
    (hv : 3 * v = 1) (hw : 2 * w = 1) :
    let t := -(v * a)
    let P := t ^ 2 - v * b
    let B := w * (-t ^ 3 + 3 * P * t - c)
    Cubic.mk 1 (-3 * t) (3 * t ^ 2 - 3 * P)
      (-t ^ 3 + 3 * P * t - 2 * B) = Cubic.mk 1 a b c := by
  dsimp
  refine Cubic.ext rfl ?_ ?_ ?_
  · linear_combination a * hv
  · linear_combination b * hv
  · linear_combination -(-(-(v * a)) ^ 3 +
      3 * ((-(v * a)) ^ 2 - v * b) * (-(v * a)) - c) * hw

/-- An identically zero discriminant gives a squared polynomial linear factor.
The coefficients of `X²` and `X` have degrees one and two, as they do for
the quotient characteristic polynomial of `L_s G`. The conclusion also holds
when all three roots coincide; no parameter denominator is introduced. -/
theorem homogeneous_monic_factor {σ k : Type*} [Field k] [CharZero k]
    (a b c : MvPolynomial σ k) (ha : a.IsHomogeneous 1) (hb : b.IsHomogeneous 2)
    (hdisc : (Cubic.mk 1 a b c).discr = 0) :
    ∃ r s : MvPolynomial σ k, r.IsHomogeneous 1 ∧ s.IsHomogeneous 1 ∧
      (Cubic.mk 1 a b c).toPoly =
        (Polynomial.X - Polynomial.C r) ^ 2 * (Polynomial.X - Polynomial.C s) := by
  let v : MvPolynomial σ k := MvPolynomial.C (1 / 3 : k)
  let w : MvPolynomial σ k := MvPolynomial.C (1 / 2 : k)
  have hv : 3 * v = 1 := by
    dsimp [v]
    rw [← map_ofNat MvPolynomial.C 3, ← map_mul]
    norm_num
  have hw : 2 * w = 1 := by
    dsimp [w]
    rw [← map_ofNat MvPolynomial.C 2, ← map_mul]
    norm_num
  let t := -(v * a)
  let P := t ^ 2 - v * b
  let B := w * (-t ^ 3 + 3 * P * t - c)
  have ht : t.IsHomogeneous 1 := (ha.C_mul (1 / 3 : k)).neg
  have ht2 : (t ^ 2).IsHomogeneous 2 := by simpa using ht.pow 2
  have hP : P.IsHomogeneous 2 := ht2.sub (hb.C_mul (1 / 3 : k))
  have hc : Cubic.mk 1 (-3 * t) (3 * t ^ 2 - 3 * P)
      (-t ^ 3 + 3 * P * t - 2 * B) = Cubic.mk 1 a b c :=
    monic_centering a b c v w hv hw
  obtain ⟨r, s, hr, hs, hf⟩ := homogeneous_shifted_factor t P B ht hP
    (by rw [hc]; exact hdisc)
  exact ⟨r, s, hr, hs, by rwa [hc] at hf⟩

/-- Polynomial factorization specializes at every parameter, including points
where the repeated root becomes triple. There is no exceptional denominator. -/
theorem specialize_factor {σ k : Type*} [CommRing k]
    (f : Cubic (MvPolynomial σ k)) (r s : MvPolynomial σ k)
    (hf : f.toPoly =
      (Polynomial.X - Polynomial.C r) ^ 2 * (Polynomial.X - Polynomial.C s))
    (u : σ → k) :
    f.toPoly.map (MvPolynomial.eval u) =
      (Polynomial.X - Polynomial.C (MvPolynomial.eval u r)) ^ 2 *
        (Polynomial.X - Polynomial.C (MvPolynomial.eval u s)) := by
  rw [hf]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C]

/-- The squared linear factor obstructs a squarefree constant coefficient.
This is the algebraic contradiction used after proving squarefreeness of the
product of quotient eigenvalues in the rank-three case of §6. -/
theorem discr_ne_zero_of_squarefree_constant {σ k : Type*} [Field k] [CharZero k]
    (a b c : MvPolynomial σ k) (ha : a.IsHomogeneous 1) (hb : b.IsHomogeneous 2)
    (hconst : Squarefree c) : (Cubic.mk 1 a b c).discr ≠ 0 := by
  intro hd
  obtain ⟨r, s, hr, _, hf⟩ := homogeneous_monic_factor a b c ha hb hd
  have hc := congrArg (Polynomial.eval 0) hf
  simp [Cubic.toPoly] at hc
  have hu : IsUnit r := hconst r ⟨-s, by linear_combination hc⟩
  have hz : MvPolynomial.constantCoeff r = 0 := hr.coeff_eq_zero (d := 0) (by simp)
  exact not_isUnit_zero (hz ▸ hu.map MvPolynomial.constantCoeff)

end Maxrank444.C3RepeatedRoot
