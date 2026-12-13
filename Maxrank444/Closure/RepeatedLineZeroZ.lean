module

public import Maxrank444.Closure.Step3Repeated
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# The zero-z case of a repeated row line

Helpers for the multiaffine Gauss argument in §3.2 of
`docs/research/step3_final_closure.md` (paper §7.2).

The algebraic argument and the multiaffinity of the actual residual determinant
are proved here. The geometric input to `exists_residual_separable` is the
no-common-zero test on the affine chart.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.RepeatedLineZeroZ

open scoped BigOperators Polynomial

@[elab_as_elim]
private lemma fin2_rec {motive : Fin 2 → Prop} (h0 : motive 0) (h1 : motive 1) : ∀ i, motive i := by
  rintro ⟨_ | _ | n, hn⟩; exacts [h0, h1, by omega]

@[elab_as_elim]
private lemma fin4_rec {motive : Fin 4 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2)
    (h3 : motive 3) : ∀ i, motive i := by
  rintro ⟨_ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, by omega]

/-- A squared divisor of a nonzero multiaffine polynomial is independent of
every parameter. This is the degree argument in the multiaffine Gauss proof. -/
theorem squared_divisor_constant {σ R : Type*} [CommRing R] [IsDomain R]
    {F q : MvPolynomial σ R} (hF : F ≠ 0)
    (hdeg : ∀ i, F.degreeOf i ≤ 1) (hq : q * q ∣ F) :
    q = MvPolynomial.C (q.coeff 0) := by
  obtain ⟨b, hb⟩ := hq
  have hq0 : q ≠ 0 := by
    intro h
    simp [h] at hb
    exact hF hb
  have hb0 : b ≠ 0 := by
    intro h
    simp [h] at hb
    exact hF hb
  have hz (i : σ) : q.degreeOf i = 0 := by
    have hd := hdeg i
    rw [hb, MvPolynomial.degreeOf_mul_eq (mul_ne_zero hq0 hq0) hb0,
      MvPolynomial.degreeOf_mul_eq hq0 hq0] at hd
    omega
  apply MvPolynomial.vars_eq_empty_iff_eq_C.mp
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  exact (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi) (hz i)

/-- No common affine zero excludes the parameter-independent squared divisors.
Together with multiaffinity this proves square-freeness in the joint ring. -/
theorem squarefree_of_multiaffine_no_common_zero {σ : Type*}
    (F : MvPolynomial σ ℂ[X]) (hdeg : ∀ i, F.degreeOf i ≤ 1)
    (hcommon : ∀ z : ℂ, ∃ u : σ → ℂ,
      MvPolynomial.eval₂ (Polynomial.evalRingHom z) u F ≠ 0) :
    Squarefree F := by
  have hF : F ≠ 0 := by
    obtain ⟨u, hu⟩ := hcommon 0
    intro h
    simp [h] at hu
  intro q hq
  have hc := squared_divisor_constant hF hdeg hq
  have hq0 : q ≠ 0 := ne_zero_of_dvd_ne_zero hF (dvd_of_mul_right_dvd hq)
  have hc0 : q.coeff 0 ≠ 0 := by
    intro h
    apply hq0
    simpa [h] using hc
  have hunit : IsUnit (q.coeff 0) := by
    by_cases hd : (q.coeff 0).degree = 0
    · rw [Polynomial.eq_C_of_degree_eq_zero hd]
      apply Polynomial.isUnit_C.mpr
      apply isUnit_iff_ne_zero.mpr
      intro h
      apply hc0
      simpa [h] using Polynomial.eq_C_of_degree_eq_zero hd
    · obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (q.coeff 0) hd
      obtain ⟨u, hu⟩ := hcommon z
      obtain ⟨b, hb⟩ := hq
      exfalso
      apply hu
      rw [hb, hc]
      simp [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
        Polynomial.IsRoot.def.mp hz]
  rw [hc]
  exact hunit.map MvPolynomial.C

/-- Gauss's lemma preserves square-freeness when the coefficient domain is
replaced by its fraction field. No primitivity assumption on `F` is needed. -/
theorem squarefree_fraction_map {R K : Type*} [CommRing R] [IsDomain R]
    [NormalizedGCDMonoid R] [Field K] [Algebra R K] [IsFractionRing R K]
    {F : R[X]} (hF : Squarefree F) :
    Squarefree (F.map (algebraMap R K)) := by
  open scoped nonZeroDivisors in
  intro q hq
  have hq0 : q ≠ 0 := ne_zero_of_dvd_ne_zero
    (fun h ↦ hF.ne_zero ((Polynomial.map_injective (algebraMap R K)
      (IsFractionRing.injective R K)) (by simpa using h))) (dvd_of_mul_right_dvd hq)
  let N := IsLocalization.integerNormalization (nonZeroDivisors R) q
  obtain ⟨b, hb, he⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors R) q
  have hb0 : algebraMap R K b ≠ 0 :=
    by simpa using (IsFractionRing.injective R K).ne (nonZeroDivisors.ne_zero hb)
  have hassoc : Associated (N.map (algebraMap R K)) q := by
    rw [show N.map (algebraMap R K) = b • q from he,
      Algebra.smul_def, Polynomial.algebraMap_apply]
    exact associated_unit_mul_left _ _
      (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hb0))
  have hpdiv : N.primPart.map (algebraMap R K) ∣ q := by
    apply dvd_trans _ hassoc.dvd
    exact Polynomial.map_dvd (algebraMap R K)
      ⟨Polynomial.C N.content, by rw [mul_comm, ← N.eq_C_content_mul_primPart]⟩
  have hsdiv : N.primPart * N.primPart ∣ F := by
    apply (N.isPrimitive_primPart.mul N.isPrimitive_primPart).dvd_of_fraction_map_dvd_fraction_map
      (K := K)
    rw [Polynomial.map_mul]
    exact (mul_dvd_mul hpdiv hpdiv).trans hq
  exact Polynomial.isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart
    hq0 (hF _ hsdiv)

/-- Move the distinguished variable out of the coefficient ring, leaving the
free parameters as coefficients of a univariate polynomial. -/
def jointEquiv (σ : Type*) :
    MvPolynomial σ ℂ[X] ≃ₐ[ℂ] (MvPolynomial σ ℂ)[X] :=
  (MvPolynomial.optionEquivRight ℂ σ).symm.trans
    (MvPolynomial.optionEquivLeft ℂ σ)

/-- The multiaffine Gauss argument gives separability over the rational
function field of the free coefficients, in characteristic zero. -/
theorem generically_separable_of_multiaffine_no_common_zero {σ : Type*}
    (F : MvPolynomial σ ℂ[X]) (hdeg : ∀ i, F.degreeOf i ≤ 1)
    (hcommon : ∀ z : ℂ, ∃ u : σ → ℂ,
      MvPolynomial.eval₂ (Polynomial.evalRingHom z) u F ≠ 0) :
    ((jointEquiv σ F).map (algebraMap (MvPolynomial σ ℂ)
      (FractionRing (MvPolynomial σ ℂ)))).Separable := by
  apply PerfectField.separable_iff_squarefree.mpr
  let : NormalizedGCDMonoid (MvPolynomial σ ℂ) := Nonempty.some inferInstance
  apply squarefree_fraction_map
  have hsq := squarefree_of_multiaffine_no_common_zero F hdeg hcommon
  intro q hq
  have hd : (jointEquiv σ).symm q * (jointEquiv σ).symm q ∣ F := by
    have hd' := map_dvd (jointEquiv σ).symm.toRingHom hq
    change (jointEquiv σ).symm (q * q) ∣ (jointEquiv σ).symm (jointEquiv σ F) at hd'
    simpa only [map_mul, AlgEquiv.symm_apply_apply] using hd'
  have hu := (hsq _ hd).map (jointEquiv σ).toRingHom
  change IsUnit (jointEquiv σ ((jointEquiv σ).symm q)) at hu
  simpa only [AlgEquiv.apply_symm_apply] using hu

/-- Clear the denominators in a generic separability certificate. The resulting
Bézout identity is over the original domain with a nonzero scalar on the right. -/
theorem exists_bezout_denominator {R K : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (F : R[X])
    (hsep : (F.map (algebraMap R K)).Separable) :
    ∃ d : R, d ≠ 0 ∧ ∃ A B : R[X], A * F + B * F.derivative = Polynomial.C d := by
  obtain ⟨a, b, hab⟩ := (Polynomial.separable_def' _).mp hsep
  obtain ⟨c, hc, hec⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors R) a
  obtain ⟨d, hd, hed⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors R) b
  refine ⟨c * d, mul_ne_zero (nonZeroDivisors.ne_zero hc)
    (nonZeroDivisors.ne_zero hd),
    IsLocalization.integerNormalization (nonZeroDivisors R) a * Polynomial.C d,
    IsLocalization.integerNormalization (nonZeroDivisors R) b * Polynomial.C c, ?_⟩
  apply Polynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    ← Polynomial.derivative_map, hec, hed, Algebra.smul_def,
    Polynomial.algebraMap_apply]
  calc
    Polynomial.C (algebraMap R K c) * a * Polynomial.C (algebraMap R K d) *
          F.map (algebraMap R K) +
        Polynomial.C (algebraMap R K d) * b * Polynomial.C (algebraMap R K c) *
          (F.map (algebraMap R K)).derivative =
      Polynomial.C (algebraMap R K (c * d)) *
        (a * F.map (algebraMap R K) + b * (F.map (algebraMap R K)).derivative) := by
          rw [map_mul, Polynomial.C_mul]
          ring
    _ = Polynomial.C (algebraMap R K (c * d)) := by rw [hab, mul_one]

/-- A scalar Bézout certificate survives every specialization on which its
denominator is nonzero. -/
theorem separable_of_bezout_denominator {R : Type*} [CommRing R]
    (F A B : R[X]) (d : R)
    (he : A * F + B * F.derivative = Polynomial.C d)
    (φ : R →+* ℂ) (hd : φ d ≠ 0) : (F.map φ).Separable := by
  have he' := congrArg (Polynomial.map φ) he
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    ← Polynomial.derivative_map] at he'
  apply (Polynomial.separable_def' _).mpr
  refine ⟨Polynomial.C (φ d)⁻¹ * A.map φ,
    Polynomial.C (φ d)⁻¹ * B.map φ, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, he', ← Polynomial.C_mul,
    inv_mul_cancel₀ hd, Polynomial.C_1]

/-- Generic separability specializes over the infinite ground field, while
avoiding any prescribed nonzero polynomial condition on the parameters. -/
theorem exists_separable_specialization {σ : Type*}
    (F : (MvPolynomial σ ℂ)[X])
    (hsep : (F.map (algebraMap (MvPolynomial σ ℂ)
      (FractionRing (MvPolynomial σ ℂ)))).Separable)
    (q : MvPolynomial σ ℂ) (hq : q ≠ 0) :
    ∃ u : σ → ℂ, MvPolynomial.eval u q ≠ 0 ∧
      (F.map (MvPolynomial.eval u)).Separable := by
  classical
  obtain ⟨d, hd, A, B, he⟩ := exists_bezout_denominator F hsep
  obtain ⟨u, hu⟩ : ∃ u : σ → ℂ, MvPolynomial.eval u (d * q) ≠ 0 := by
    by_contra! h
    apply mul_ne_zero hd hq
    apply MvPolynomial.funext
    intro u
    simpa using h u
  have hdu : MvPolynomial.eval u d ≠ 0 := by
    intro h
    simp [map_mul, h] at hu
  have hqu : MvPolynomial.eval u q ≠ 0 := by
    intro h
    simp [map_mul, h] at hu
  exact ⟨u, hqu, separable_of_bezout_denominator F A B d he
    (MvPolynomial.eval u) hdu⟩

/-- Multiaffinity and absence of a common zero imply an exact separable
specialization, simultaneously avoiding any additional proper hypersurface. -/
theorem exists_separable_of_multiaffine_no_common_zero {σ : Type*}
    (F : MvPolynomial σ ℂ[X]) (hdeg : ∀ i, F.degreeOf i ≤ 1)
    (hcommon : ∀ z : ℂ, ∃ u : σ → ℂ,
      MvPolynomial.eval₂ (Polynomial.evalRingHom z) u F ≠ 0)
    (q : MvPolynomial σ ℂ) (hq : q ≠ 0) :
    ∃ u : σ → ℂ, MvPolynomial.eval u q ≠ 0 ∧
      ((jointEquiv σ F).map (MvPolynomial.eval u)).Separable :=
  exists_separable_specialization (jointEquiv σ F)
    (generically_separable_of_multiaffine_no_common_zero F hdeg hcommon) q hq

/-- Row degree bounds add under the determinant. In particular a parameter
that occurs affinely in just one row occurs affinely in the determinant. -/
theorem degreeOf_det_le_row_sum {σ R n : Type*} [CommRing R]
    [Fintype n] [DecidableEq n] (M : Matrix n n (MvPolynomial σ R))
    (i : σ) (d : n → ℕ) (h : ∀ r c, (M r c).degreeOf i ≤ d r) :
    M.det.degreeOf i ≤ ∑ r, d r := by
  classical
  rw [Matrix.det_apply]
  apply (MvPolynomial.degreeOf_sum_le i Finset.univ _).trans
  apply Finset.sup_le
  intro π _
  have hp : (∏ j, M (π j) j).degreeOf i ≤ ∑ r, d r := by
    apply (MvPolynomial.degreeOf_prod_le i Finset.univ _).trans
    calc
      ∑ j, (M (π j) j).degreeOf i ≤ ∑ j, d (π j) :=
        Finset.sum_le_sum fun j _ ↦ h (π j) j
      _ = ∑ r, d r := Equiv.sum_comp π d
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
  · simpa [hs] using hp
  · simpa [hs, MvPolynomial.degreeOf_neg] using hp

/-- The eight independent free coefficients, grouped into four linear forms. -/
def freeLinear (i : Fin 4) : MvPolynomial (Fin 4 × Fin 2) ℂ[X] :=
  MvPolynomial.X (i, 0) * MvPolynomial.C Polynomial.X + MvPolynomial.X (i, 1)

/-- Each free coefficient appears affinely, in its own linear form only. -/
theorem freeLinear_degree_le (i : Fin 4) (k : Fin 4 × Fin 2) :
    (freeLinear i).degreeOf k ≤ if k.1 = i then 1 else 0 := by
  classical
  unfold freeLinear
  apply (MvPolynomial.degreeOf_add_le k _ _).trans
  apply max_le
  · apply (MvPolynomial.degreeOf_mul_le k _ _).trans
    simp only [MvPolynomial.degreeOf_X, MvPolynomial.degreeOf_C, add_zero]
    by_cases hk : k.1 = i
    · simp only [hk, ite_true]
      split_ifs <;> omega
    · have hn : k ≠ (i, 0) := fun he ↦ hk (congrArg Prod.fst he)
      simp [hk, hn]
  · simp only [MvPolynomial.degreeOf_X]
    by_cases hk : k.1 = i
    · simp only [hk, ite_true]
      split_ifs <;> omega
    · have hn : k ≠ (i, 1) := fun he ↦ hk (congrArg Prod.fst he)
      simp [hk, hn]

/-- A fixed row of the pencil on the affine chart `w = (z,1)`. -/
def fixedLinear (v : Step3Vector2) : ℂ[X] :=
  Polynomial.C (v 0) * Polynomial.X + Polynomial.C (v 1)

/-- The residual matrix with its eight free coefficients as indeterminates.
The distinguished pencil variable remains in the coefficient ring. -/
def residualMatrix (P : Fin 3 → Step3Matrix2) (h r : Fin 3 → Step3Vector2) :
    Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4 × Fin 2) ℂ[X]) :=
  !![freeLinear 0, MvPolynomial.C (fixedLinear (P 0 0)),
      MvPolynomial.C (fixedLinear (P 1 0)), MvPolynomial.C (fixedLinear (P 2 0));
     freeLinear 1, MvPolynomial.C (fixedLinear (P 0 1)),
      MvPolynomial.C (fixedLinear (P 1 1)), MvPolynomial.C (fixedLinear (P 2 1));
     MvPolynomial.C Polynomial.X, freeLinear 2, freeLinear 3,
      MvPolynomial.C (fixedLinear (h 2));
     1, MvPolynomial.C (fixedLinear (r 0)), MvPolynomial.C (fixedLinear (r 1)),
      MvPolynomial.C (fixedLinear (r 2))]

/-- The row in which a given free linear form occurs. -/
def freeRow (i : Fin 4) : Fin 4 := ![0, 1, 2, 2] i

/-- A parameter in any other row has degree zero in the given free form. -/
theorem freeLinear_degree_le_row (i : Fin 4) (k : Fin 4 × Fin 2) :
    (freeLinear i).degreeOf k ≤ if freeRow i = freeRow k.1 then 1 else 0 := by
  have hd := freeLinear_degree_le i k
  by_cases hi : k.1 = i
  · simpa [hi] using hd
  · simp only [hi, ite_false] at hd
    exact hd.trans (Nat.zero_le _)

/-- A free coefficient occurs in only its designated row of the residual. -/
theorem residualMatrix_entry_degree_le (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2) (k : Fin 4 × Fin 2) (s t : Fin 4) :
    (residualMatrix P h r s t).degreeOf k ≤ if s = freeRow k.1 then 1 else 0 := by
  have hc (p : ℂ[X]) (s : Fin 4) :
      (MvPolynomial.C p : MvPolynomial (Fin 4 × Fin 2) ℂ[X]).degreeOf k ≤
        if s = freeRow k.1 then 1 else 0 := by
    rw [MvPolynomial.degreeOf_C]
    exact Nat.zero_le _
  cases s using fin4_rec
  · cases t using fin4_rec
    · exact freeLinear_degree_le_row 0 k
    · exact hc _ 0
    · exact hc _ 0
    · exact hc _ 0
  · cases t using fin4_rec
    · exact freeLinear_degree_le_row 1 k
    · exact hc _ 1
    · exact hc _ 1
    · exact hc _ 1
  · cases t using fin4_rec
    · exact hc _ 2
    · exact freeLinear_degree_le_row 2 k
    · exact freeLinear_degree_le_row 3 k
    · exact hc _ 2
  · cases t using fin4_rec
    · change (1 : MvPolynomial (Fin 4 × Fin 2) ℂ[X]).degreeOf k ≤ _
      rw [MvPolynomial.degreeOf_one]
      exact Nat.zero_le _
    · exact hc _ 3
    · exact hc _ 3
    · exact hc _ 3

/-- The actual residual determinant is multiaffine in all eight free scalar
coefficients. This holds without any normal-form constraints on `P,h,r`. -/
theorem residualDet_multiaffine (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2) (k : Fin 4 × Fin 2) :
    (residualMatrix P h r).det.degreeOf k ≤ 1 := by
  have hd := degreeOf_det_le_row_sum (residualMatrix P h r) k
    (fun s ↦ if s = freeRow k.1 then 1 else 0)
    (residualMatrix_entry_degree_le P h r k)
  simpa using hd

/-- Recover the two arbitrary matrix-valued linear forms from their scalar
coefficients. -/
def freeA (u : Fin 4 × Fin 2 → ℂ) : Step3Matrix2 :=
  ![fun j ↦ u (0, j), fun j ↦ u (1, j)]

def freeG (u : Fin 4 × Fin 2 → ℂ) : Step3Matrix2 :=
  ![fun j ↦ u (2, j), fun j ↦ u (3, j)]

/-- Evaluating the symbolic residual recovers the original residual exactly,
on the chart `w = (z,1)`. -/
theorem residualMatrix_eval (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2) (u : Fin 4 × Fin 2 → ℂ) (z : ℂ) :
    (MvPolynomial.eval₂Hom (Polynomial.evalRingHom z) u).mapMatrix
      (residualMatrix P h r) =
    step3RepeatedResidual P h r (freeA u) (freeG u) ![z, 1] := by
  ext i j
  cases i using fin4_rec <;> cases j using fin4_rec <;>
    simp [residualMatrix, step3RepeatedResidual, freeA, freeG, freeLinear,
      fixedLinear, dotProduct, Fin.sum_univ_succ]

/-- Evaluation also commutes with the determinant. -/
theorem residualDet_eval (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2) (u : Fin 4 × Fin 2 → ℂ) (z : ℂ) :
    MvPolynomial.eval₂ (Polynomial.evalRingHom z) u (residualMatrix P h r).det =
      (step3RepeatedResidual P h r (freeA u) (freeG u) ![z, 1]).det := by
  change (MvPolynomial.eval₂Hom (Polynomial.evalRingHom z) u)
    (residualMatrix P h r).det = _
  rw [RingHom.map_det, residualMatrix_eval]

/-- The multiaffine Gauss and exact specialization steps for the residual
pencil. Its remaining geometric input is the no-common-zero test of §3.2. -/
theorem exists_residual_separable (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2)
    (hcommon : ∀ z : ℂ, ∃ a g : Step3Matrix2,
      (step3RepeatedResidual P h r a g ![z, 1]).det ≠ 0)
    (q : MvPolynomial (Fin 4 × Fin 2) ℂ) (hq : q ≠ 0) :
    ∃ u : Fin 4 × Fin 2 → ℂ, MvPolynomial.eval u q ≠ 0 ∧
      ((jointEquiv (Fin 4 × Fin 2) (residualMatrix P h r).det).map
        (MvPolynomial.eval u)).Separable := by
  apply exists_separable_of_multiaffine_no_common_zero (residualMatrix P h r).det
    (residualDet_multiaffine P h r) ?_ q hq
  intro z
  obtain ⟨a, g, hag⟩ := hcommon z
  let u : Fin 4 × Fin 2 → ℂ := fun ij ↦ ![a 0, a 1, g 0, g 1] ij.1 ij.2
  have ha : freeA u = a := by
    ext i j
    cases i using fin2_rec <;> rfl
  have hg : freeG u = g := by
    ext i j
    cases i using fin2_rec <;> rfl
  refine ⟨u, ?_⟩
  rw [residualDet_eval, ha, hg]
  exact hag

/-- Changing the order of the polynomial rings does not change joint
evaluation of the pencil variable and the free parameters. -/
theorem jointEquiv_eval {σ : Type*} (F : MvPolynomial σ ℂ[X])
    (u : σ → ℂ) (z : ℂ) :
    ((jointEquiv σ F).map (MvPolynomial.eval u)).eval z =
      MvPolynomial.eval₂ (Polynomial.evalRingHom z) u F := by
  suffices he : ∀ G : MvPolynomial (Option σ) ℂ,
      ((MvPolynomial.optionEquivLeft ℂ σ G).map (MvPolynomial.eval u)).eval z =
        MvPolynomial.eval₂ (Polynomial.evalRingHom z) u
          (MvPolynomial.optionEquivRight ℂ σ G) by
    simpa only [jointEquiv, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply] using
      he ((MvPolynomial.optionEquivRight ℂ σ).symm F)
  intro G
  induction G using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq, MvPolynomial.eval₂_add]
  | mul_X p i hp =>
    cases i <;> simp [hp, MvPolynomial.eval₂_mul]

/-- The specialized univariate polynomial in the separability conclusion
evaluates to the concrete determinant of the residual pencil. -/
theorem residual_specialization_eval (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2) (u : Fin 4 × Fin 2 → ℂ) (z : ℂ) :
    ((jointEquiv (Fin 4 × Fin 2) (residualMatrix P h r).det).map
      (MvPolynomial.eval u)).eval z =
        (step3RepeatedResidual P h r (freeA u) (freeG u) ![z, 1]).det := by
  rw [jointEquiv_eval, residualDet_eval]

end Maxrank444.RepeatedLineZeroZ
