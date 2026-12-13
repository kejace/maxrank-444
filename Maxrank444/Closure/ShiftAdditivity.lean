module

public import Maxrank444.Closure.Step0Reduction

/-!
# Additivity of the distinguished Step 0 shift

This file proves `Gap_Step0ShiftAdditivity` unconditionally, following Lemma 1 of
`docs/research/step0_audit.md`. Independent generic powers give a rational shift
via the cubic annihilator. Integral closure, specialization, and homogeneity
then give additivity. The complementary branch is the trace formula.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.ShiftAdditivity

open scoped BigOperators
open Matrix

abbrev CoordinateRing := MvPolynomial (Fin 4) ℂ

/-- The universal slice combination, before evaluation at any coefficient vector. -/
def generic (T : Tensor3 ℂ 4 4 4) : Matrix (Fin 4) (Fin 4) CoordinateRing :=
  fun i j ↦ ∑ k, MvPolynomial.C (T k i j) * MvPolynomial.X k

theorem eval_generic (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector) :
    (generic T).map (MvPolynomial.eval c) = assemblyCombination T c := by
  ext i j
  simp [generic, assemblyCombination, mul_comm]

theorem minor_zero_of_rank_le_two (A : AssemblyMatrix) (hA : A.rank ≤ 2)
    (r s : Fin 3 → Fin 4) : (A.submatrix r s).det = 0 := by
  by_contra h
  have hr := Matrix.rank_submatrix_le A r s
  have hd := Matrix.rank_of_det_ne_zero h
  simp only [Fintype.card_fin] at hd
  omega

theorem adjugate_zero_of_rank_le_two (A : AssemblyMatrix) (hA : A.rank ≤ 2) :
    A.adjugate = 0 := by
  ext i j
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix,
    minor_zero_of_rank_le_two A hA, mul_zero]
  rfl

private theorem block_adjugate_ne_zero (r : ℕ) (hr : 3 ≤ r) (hr4 : r ≤ 4) :
    (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℂ)
      (0 : Matrix (Fin r) (Fin (4 - r)) ℂ) 0 0).adjugate ≠ 0 := by
  have hcases : r = 3 ∨ r = 4 := by omega
  rcases hcases with rfl | rfl
  · intro h
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_zero, Matrix.fromBlocks_diagonal,
      Matrix.adjugate_diagonal] at h
    have he := congrFun (congrFun h (Sum.inr 0)) (Sum.inr 0)
    simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply] at he
    have ho : (∏ j ∈ Finset.univ.erase (Sum.inr (0 : Fin (4 - 3))),
        (Sum.elim (fun _ : Fin 3 ↦ (1 : ℂ)) (fun _ : Fin (4 - 3) ↦ 0)) j) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      cases j with
      | inl j => rfl
      | inr j => fin_cases j; simp at hj
    rw [ho] at he
    exact one_ne_zero he
  · intro h
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_zero, Matrix.fromBlocks_diagonal,
      Matrix.adjugate_diagonal] at h
    have he := congrFun (congrFun h (Sum.inl 0)) (Sum.inl 0)
    simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply] at he
    have ho : (∏ j ∈ Finset.univ.erase (Sum.inl (0 : Fin 4)),
        (Sum.elim (fun _ : Fin 4 ↦ (1 : ℂ)) (fun _ : Fin (4 - 4) ↦ 0)) j) = 1 := by
      apply Finset.prod_eq_one
      intro j _
      cases j with
      | inl j => rfl
      | inr j => exact Fin.elim0 j
    rw [ho] at he
    exact one_ne_zero he

/-- Adjugate vanishing is an exact closed condition for rank at most two. -/
theorem rank_le_two_of_adjugate_zero (A : AssemblyMatrix) (hA : A.adjugate = 0) :
    A.rank ≤ 2 := by
  by_contra hr
  obtain ⟨V, U, e, _, _, hnormal⟩ := Matrix.exists_rank_normal_form A
  have hadj : (V * A * U).adjugate = 0 := by
    rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, hA,
      Matrix.zero_mul, Matrix.mul_zero]
  rw [hnormal, Matrix.adjugate_submatrix_equiv_self] at hadj
  apply block_adjugate_ne_zero A.rank (by omega)
    (by simpa using Matrix.rank_le_width A)
  apply Matrix.submatrix_injective e.surjective e.surjective
  exact hadj

theorem map_scaled {R S : Type*} [CommRing R] [CommRing S]
    (A : Matrix (Fin 4) (Fin 4) R) (p q : R) (φ : R →+* S) :
    (q • A - p • (1 : Matrix (Fin 4) (Fin 4) R)).map φ =
      φ q • A.map φ - φ p • (1 : Matrix (Fin 4) (Fin 4) S) := by
  ext i j
  by_cases hij : i = j <;>
    simp [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      hij]

theorem scalar_eq_smul {R : Type*} [CommRing R] (a : R) :
    Matrix.scalar (Fin 4) a = a • (1 : Matrix (Fin 4) (Fin 4) R) := by
  ext i j
  by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]

theorem eval_centered (T : Tensor3 ℂ 4 4 4) (p : CoordinateRing) (c : AssemblyVector) :
    (generic T - p • (1 : Matrix (Fin 4) (Fin 4) CoordinateRing)).map
      (MvPolynomial.eval c) =
      assemblyCombination T c - MvPolynomial.eval c p • (1 : AssemblyMatrix) := by
  simpa only [one_smul, map_one, eval_generic] using
    map_scaled (generic T) p 1 (MvPolynomial.eval c)

/-- A polynomial identity valid off one polynomial hypersurface is global. -/
theorem eq_zero_of_open (p q : CoordinateRing) (hq : q ≠ 0)
    (h : ∀ c, MvPolynomial.eval c q ≠ 0 → MvPolynomial.eval c p = 0) : p = 0 := by
  have hprod : q * p = 0 := by
    apply MvPolynomial.funext
    intro c
    simp only [map_mul, map_zero]
    by_cases hc : MvPolynomial.eval c q = 0
    · rw [hc, zero_mul]
    · rw [h c hc, mul_zero]
  exact (mul_eq_zero.mp hprod).resolve_left hq

/-- Lemma 1(e): low-rank specialization extends across every zero of the
denominator. The adjugate criterion includes all sixteen 3×3 cofactors. -/
theorem rank_le_two_everywhere_of_open (T : Tensor3 ℂ 4 4 4) (p q : CoordinateRing)
    (hq : q ≠ 0)
    (h : ∀ c, MvPolynomial.eval c q ≠ 0 →
      (assemblyCombination T c - MvPolynomial.eval c p • (1 : AssemblyMatrix)).rank ≤ 2) :
    ∀ c, (assemblyCombination T c - MvPolynomial.eval c p • (1 : AssemblyMatrix)).rank ≤ 2 := by
  let B := generic T - p • (1 : Matrix (Fin 4) (Fin 4) CoordinateRing)
  have hB : B.adjugate = 0 := by
    apply Matrix.ext
    intro i j
    apply eq_zero_of_open (B.adjugate i j) q hq
    intro c hc
    have hm : (B.map (MvPolynomial.eval c)).adjugate = 0 := by
      rw [show B.map (MvPolynomial.eval c) = _ from eval_centered T p c]
      exact adjugate_zero_of_rank_le_two _ (h c hc)
    have he := (MvPolynomial.eval c).map_adjugate B
    simp only [RingHom.mapMatrix_apply] at he
    rw [hm] at he
    exact congrFun (congrFun he i) j
  intro c
  apply rank_le_two_of_adjugate_zero
  rw [← eval_centered T p c]
  have he := (MvPolynomial.eval c).map_adjugate B
  simp only [RingHom.mapMatrix_apply] at he
  rw [hB] at he
  exact he.symm

theorem det_zero_of_rank_le_two (A : AssemblyMatrix) (hA : A.rank ≤ 2) : A.det = 0 := by
  by_contra h
  have hd := Matrix.rank_of_det_ne_zero h
  simp only [Fintype.card_fin] at hd
  omega

theorem eval_charmatrix (A : AssemblyMatrix) (a : ℂ) :
    A.charmatrix.map (Polynomial.evalRingHom a) = a • (1 : AssemblyMatrix) - A := by
  ext i j
  by_cases hij : i = j <;>
    simp [Matrix.map_apply, hij]

/-- A rank-two scalar shift removes one linear factor from Cayley–Hamilton.
Dividing the adjugate entrywise proves the annihilating identity directly, so
neither Jordan forms nor an extension field is needed for this step. -/
theorem charpoly_div_annihilates (A : AssemblyMatrix) (a : ℂ)
    (ha : (A - a • (1 : AssemblyMatrix)).rank ≤ 2) :
    Polynomial.aeval A (A.charpoly /ₘ (Polynomial.X - Polynomial.C a)) = 0 := by
  let l : Polynomial ℂ := Polynomial.X - Polynomial.C a
  let H := A.charmatrix.adjugate
  let D := H.map (fun p ↦ p /ₘ l)
  have hminus : a • (1 : AssemblyMatrix) - A = (-1 : ℂ) • (A - a • 1) := by
    simp only [smul_sub, neg_smul, one_smul]
    abel
  have hadj : (a • (1 : AssemblyMatrix) - A).adjugate = 0 := by
    rw [hminus, Matrix.adjugate_smul, adjugate_zero_of_rank_le_two _ ha, smul_zero]
  have hH : H.map (Polynomial.evalRingHom a) = 0 := by
    have he := (Polynomial.evalRingHom a).map_adjugate A.charmatrix
    simp only [RingHom.mapMatrix_apply, eval_charmatrix] at he
    exact he.trans hadj
  have hfac : l • D = H := by
    apply Matrix.ext
    intro i j
    change l * (H i j /ₘ l) = H i j
    apply Polynomial.mul_divByMonic_eq_iff_isRoot.mpr
    exact congrFun (congrFun hH i) j
  have hroot : A.charpoly.IsRoot a := by
    rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, scalar_eq_smul, ← neg_sub,
      Matrix.det_neg, det_zero_of_rank_le_two _ ha, mul_zero]
  have hc : l * (A.charpoly /ₘ l) = A.charpoly :=
    Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hroot
  have hm : l • (D * A.charmatrix) = l • ((A.charpoly /ₘ l) • 1) := by
    rw [← Matrix.smul_mul, hfac, Matrix.adjugate_mul, smul_smul, hc]
    rfl
  have hD : D * A.charmatrix = (A.charpoly /ₘ l) • 1 := by
    apply Matrix.ext
    intro i j
    apply mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero a)
    exact congrFun (congrFun hm i) j
  have hp := congrArg matPolyEquiv hD
  rw [map_mul, Matrix.matPolyEquiv_charmatrix, matPolyEquiv_smul_one] at hp
  have he := congrArg (fun p : Polynomial AssemblyMatrix ↦ p.eval A) hp
  rw [Polynomial.eval_mul_X_sub_C] at he
  simpa only [Polynomial.eval_map, Polynomial.aeval_def] using he.symm

/-- The cubic's quadratic coefficient records the distinguished shift itself. -/
theorem exists_cubic (A : AssemblyMatrix) (a : ℂ)
    (ha : (A - a • (1 : AssemblyMatrix)).rank ≤ 2) :
    ∃ b c : ℂ, A ^ 3 + (a - A.trace) • A ^ 2 + b • A + c • 1 = 0 := by
  let p := A.charpoly /ₘ (Polynomial.X - Polynomial.C a)
  have hroot : A.charpoly.IsRoot a := by
    rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, scalar_eq_smul, ← neg_sub,
      Matrix.det_neg, det_zero_of_rank_le_two _ ha, mul_zero]
  have hfac : (Polynomial.X - Polynomial.C a) * p = A.charpoly :=
    Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hroot
  have hmonic : p.Monic := (Polynomial.monic_X_sub_C a).of_mul_monic_left
    (hfac ▸ Matrix.charpoly_monic A)
  have hdeg : p.natDegree = 3 := by
    simp only [p, Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C a),
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, Polynomial.natDegree_X_sub_C]
  have h3 : p.coeff 3 = 1 := by
    change p.coeff p.natDegree = 1 at hmonic
    simpa only [hdeg] using hmonic
  have h2 : p.coeff 2 = a - A.trace := by
    have h := Polynomial.coeff_divByMonic_X_sub_C_rec A.charpoly a 2
    change p.coeff 2 = A.charpoly.coeff 3 + a * p.coeff 3 at h
    have ht : A.trace = -A.charpoly.coeff 3 := by
      simpa only [Fintype.card_fin] using Matrix.trace_eq_neg_charpoly_coeff A
    rw [h, h3, ht]
    ring
  have hp : p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X +
      Polynomial.C (a - A.trace) * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    simp [hdeg, Finset.sum_range_succ, h3, h2]
  have hann := charpoly_div_annihilates A a ha
  change Polynomial.aeval A p = 0 at hann
  rw [hp] at hann
  simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul] at hann
  refine ⟨p.coeff 1, p.coeff 0, ?_⟩
  simpa only [add_comm, add_left_comm, add_assoc] using hann

/-- The monic generic characteristic polynomial makes a rational distinguished
shift integral over the coordinate ring. No denominator is specialized here. -/
theorem integral_of_rational_identity (T : Tensor3 ℂ 4 4 4) (f : AssemblyVector → ℂ)
    (hf : ∀ c, (assemblyCombination T c - f c • (1 : AssemblyMatrix)).rank ≤ 2)
    (p q : CoordinateRing) (hq : q ≠ 0)
    (hpq : ∀ c, MvPolynomial.eval c q * f c = MvPolynomial.eval c p) :
    IsIntegral CoordinateRing
      (algebraMap CoordinateRing (FractionRing CoordinateRing) p /
        algebraMap CoordinateRing (FractionRing CoordinateRing) q) := by
  let B := q • generic T - p • (1 : Matrix (Fin 4) (Fin 4) CoordinateRing)
  have hB : B.det = 0 := by
    apply MvPolynomial.funext
    intro c
    rw [map_zero, (MvPolynomial.eval c).map_det]
    change (B.map (MvPolynomial.eval c)).det = 0
    have he : B.map (MvPolynomial.eval c) =
        MvPolynomial.eval c q • (assemblyCombination T c - f c • (1 : AssemblyMatrix)) := by
      dsimp only [B]
      rw [map_scaled, eval_generic, smul_sub, smul_smul, hpq]
    rw [he, Matrix.det_smul, det_zero_of_rank_le_two _ (hf c), mul_zero]
  let φ := algebraMap CoordinateRing (FractionRing CoordinateRing)
  let a := φ p / φ q
  have hqφ : φ q ≠ 0 := by
    intro hz
    apply hq
    apply IsFractionRing.injective CoordinateRing (FractionRing CoordinateRing)
    exact hz.trans φ.map_zero.symm
  have hqa : φ q * a = φ p := by
    dsimp only [a]
    field_simp
  have he : B.map φ = φ q • ((generic T).map φ - a • 1) := by
    dsimp only [B]
    rw [map_scaled, smul_sub, smul_smul, hqa]
  have hd : ((generic T).map φ - a • 1).det = 0 := by
    have hd : (B.map φ).det = 0 := by
      simpa only [φ.map_det, RingHom.mapMatrix_apply, map_zero] using congrArg φ hB
    rw [he, Matrix.det_smul] at hd
    exact (mul_eq_zero.mp hd).resolve_left (pow_ne_zero _ hqφ)
  refine ⟨(generic T).charpoly, Matrix.charpoly_monic _, ?_⟩
  change Polynomial.eval₂ φ a (generic T).charpoly = 0
  rw [Polynomial.eval₂_eq_eval_map, ← Matrix.charpoly_map, Matrix.eval_charpoly]
  rw [scalar_eq_smul]
  rw [← neg_sub, Matrix.det_neg, hd, mul_zero]

/-- Lemma 1(d–e): a global rational identity is enough for polynomiality at all
points, including the entire denominator hypersurface. -/
theorem polynomial_of_rational_identity (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (hdiag : ¬ AssemblyDiagonalizablePencil T) (f : AssemblyVector → ℂ)
    (hf : ∀ c, (assemblyCombination T c - f c • (1 : AssemblyMatrix)).rank ≤ 2)
    (p q : CoordinateRing) (hq : q ≠ 0)
    (hpq : ∀ c, MvPolynomial.eval c q * f c = MvPolynomial.eval c p) :
    ∃ θ : CoordinateRing, ∀ c, MvPolynomial.eval c θ = f c := by
  let φ := algebraMap CoordinateRing (FractionRing CoordinateRing)
  obtain ⟨θ, hθ⟩ :=
    (isIntegrallyClosed_iff (FractionRing CoordinateRing)).mp
      (inferInstance : IsIntegrallyClosed CoordinateRing)
      (integral_of_rational_identity T f hf p q hq hpq)
  have hqφ : φ q ≠ 0 := by
    intro hz
    apply hq
    apply IsFractionRing.injective CoordinateRing (FractionRing CoordinateRing)
    exact hz.trans φ.map_zero.symm
  have hpoly : q * θ = p := by
    apply IsFractionRing.injective CoordinateRing (FractionRing CoordinateRing)
    rw [map_mul, hθ]
    change φ q * (φ p / φ q) = φ p
    field_simp
  have hopen (c : AssemblyVector) (hc : MvPolynomial.eval c q ≠ 0) :
      MvPolynomial.eval c θ = f c := by
    apply mul_left_cancel₀ hc
    rw [← map_mul, hpoly, ← hpq c]
  have hr := rank_le_two_everywhere_of_open T θ q hq (fun c hc ↦ by
    rw [hopen c hc]
    exact hf c)
  refine ⟨θ, fun c ↦ ?_⟩
  exact gap_step0ShiftUniqueness T hT hdiag c _ _ (hr c) (hf c)

/-- The radial restriction of a polynomial to a line through the origin. -/
def radial (p : CoordinateRing) (x : AssemblyVector) : Polynomial ℂ :=
  MvPolynomial.eval₂ Polynomial.C (fun i ↦ Polynomial.C (x i) * Polynomial.X) p

theorem radial_eval (p : CoordinateRing) (x : AssemblyVector) (a : ℂ) :
    (radial p x).eval a = MvPolynomial.eval (a • x) p := by
  induction p using MvPolynomial.induction_on with
  | C b => simp [radial]
  | add p q hp hq => simpa [radial] using congrArg₂ (· + ·) hp hq
  | mul_X p i hp =>
    simp only [radial, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      map_mul, MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul] at *
    rw [hp, mul_comm (x i) a]

theorem radial_coeff_zero (p : CoordinateRing) (x : AssemblyVector) :
    (radial p x).coeff 0 = MvPolynomial.eval (0 : AssemblyVector) p := by
  simpa only [Polynomial.coeff_zero_eq_eval_zero, zero_smul] using radial_eval p x 0

/-- The coefficient of degree one is additive, even when the original polynomial
has higher-degree terms. -/
theorem radial_coeff_one_add (p : CoordinateRing) (x y : AssemblyVector) :
    (radial p (x + y)).coeff 1 = (radial p x).coeff 1 + (radial p y).coeff 1 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [radial]
  | add p q hp hq =>
    simp only [radial, MvPolynomial.eval₂_add, Polynomial.coeff_add] at *
    rw [hp, hq]
    ring
  | mul_X p i hp =>
    simp only [radial, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    change (radial p (x + y) * (Polynomial.C ((x + y) i) * Polynomial.X)).coeff 1 =
      (radial p x * (Polynomial.C (x i) * Polynomial.X)).coeff 1 +
      (radial p y * (Polynomial.C (y i) * Polynomial.X)).coeff 1
    simp only [← mul_assoc, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
      radial_coeff_zero, Pi.add_apply, mul_add]

/-- A homogeneous polynomial function has no nonlinear radial coefficients. -/
theorem radial_of_homogeneous (p : CoordinateRing)
    (hp : ∀ (a : ℂ) (x : AssemblyVector),
      MvPolynomial.eval (a • x) p = a * MvPolynomial.eval x p) (x : AssemblyVector) :
    radial p x = Polynomial.C (MvPolynomial.eval x p) * Polynomial.X := by
  apply Polynomial.funext
  intro a
  simpa only [radial_eval, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    mul_comm] using hp a x

/-- Polynomiality plus scalar homogeneity gives additivity, without a separate
degree bound or any assumption on the polynomial's presentation. -/
theorem eval_add_of_homogeneous (p : CoordinateRing)
    (hp : ∀ (a : ℂ) (x : AssemblyVector),
      MvPolynomial.eval (a • x) p = a * MvPolynomial.eval x p)
    (x y : AssemblyVector) :
    MvPolynomial.eval (x + y) p = MvPolynomial.eval x p + MvPolynomial.eval y p := by
  simpa only [radial_of_homogeneous p hp, Polynomial.coeff_C_mul_X, ite_true] using
    radial_coeff_one_add p x y

/-- Uniqueness already supplies scalar homogeneity of every pointwise choice. -/
theorem homogeneous (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (hdiag : ¬ AssemblyDiagonalizablePencil T) (f : AssemblyVector → ℂ)
    (hf : ∀ c, (assemblyCombination T c - f c • (1 : AssemblyMatrix)).rank ≤ 2)
    (a : ℂ) (c : AssemblyVector) : f (a • c) = a * f c := by
  apply gap_step0ShiftUniqueness T hT hdiag (a • c) _ _ (hf _)
  have heq : assemblyCombination T (a • c) - (a * f c) • (1 : AssemblyMatrix) =
      a • (assemblyCombination T c - f c • (1 : AssemblyMatrix)) := by
    change step0Combination T (a • c) - _ = a • (step0Combination T c - _)
    rw [map_smul, smul_sub, smul_smul]
  rw [heq]
  by_cases ha : a = 0
  · simp [ha, Matrix.rank_zero]
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero ha)]
    exact hf c

/-- Once a polynomial representative is constructed in Lemma 1(d), uniqueness
and the radial identity finish additivity. -/
theorem additive_of_polynomial (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (hdiag : ¬ AssemblyDiagonalizablePencil T) (f : AssemblyVector → ℂ)
    (hf : ∀ c, (assemblyCombination T c - f c • (1 : AssemblyMatrix)).rank ≤ 2)
    (p : CoordinateRing) (hp : ∀ c, MvPolynomial.eval c p = f c)
    (c d : AssemblyVector) : f (c + d) = f c + f d := by
  have hh (a : ℂ) (x : AssemblyVector) :
      MvPolynomial.eval (a • x) p = a * MvPolynomial.eval x p := by
    simpa only [hp] using homogeneous T hT hdiag f hf a x
  simpa only [hp] using eval_add_of_homogeneous p hh c d

/-- A rational identity for the generic shift closes additivity with no further
generic-point or specialization hypotheses. -/
theorem additive_of_rational_identity (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (hdiag : ¬ AssemblyDiagonalizablePencil T) (f : AssemblyVector → ℂ)
    (hf : ∀ c, (assemblyCombination T c - f c • (1 : AssemblyMatrix)).rank ≤ 2)
    (p q : CoordinateRing) (hq : q ≠ 0)
    (hpq : ∀ c, MvPolynomial.eval c q * f c = MvPolynomial.eval c p)
    (c d : AssemblyVector) : f (c + d) = f c + f d := by
  obtain ⟨θ, hθ⟩ := polynomial_of_rational_identity T hT hdiag f hf p q hq hpq
  exact additive_of_polynomial T hT hdiag f hf θ hθ c d

/-- Extend a scalar matrix functional coefficientwise to the coordinate ring. -/
def polynomialFunctional (L : AssemblyMatrix →ₗ[ℂ] ℂ)
    (A : Matrix (Fin 4) (Fin 4) CoordinateRing) : CoordinateRing :=
  ∑ i, ∑ j, MvPolynomial.C (L (Matrix.single i j 1)) * A i j

theorem eval_polynomialFunctional (L : AssemblyMatrix →ₗ[ℂ] ℂ)
    (A : Matrix (Fin 4) (Fin 4) CoordinateRing) (c : AssemblyVector) :
    MvPolynomial.eval c (polynomialFunctional L A) = L (A.map (MvPolynomial.eval c)) := by
  have hexp (B : AssemblyMatrix) :
      B = ∑ i, ∑ j, B i j • Matrix.single i j 1 := by
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
    exact Matrix.matrix_eq_sum_single B
  rw [hexp (A.map (MvPolynomial.eval c))]
  simp only [polynomialFunctional, map_sum, map_mul, MvPolynomial.eval_C,
    map_smul, Matrix.map_apply, smul_eq_mul, mul_comm]

theorem eval_generic_pow (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector) (n : ℕ) :
    (generic T ^ n).map (MvPolynomial.eval c) = assemblyCombination T c ^ n := by
  have h := (MvPolynomial.eval c).mapMatrix.map_pow (generic T) n
  simpa only [RingHom.mapMatrix_apply, eval_generic] using h

/-- Independent powers admit two scalar tests eliminating the constant and
linear coefficients from the cubic annihilator. -/
theorem separating_pair (v : Fin 3 → AssemblyMatrix) (hv : LinearIndependent ℂ v) :
    ∃ L M : AssemblyMatrix →ₗ[ℂ] ℂ,
      L (v 0) = 0 ∧ L (v 1) = 1 ∧ L (v 2) = 0 ∧
      M (v 0) = 0 ∧ M (v 1) = 0 ∧ M (v 2) = 1 := by
  obtain ⟨P, hP⟩ := (Finsupp.linearCombination ℂ v).exists_leftInverse_of_injective
    (linearIndependent_iff_ker.mp hv)
  have hPv (i : Fin 3) : P (v i) = Finsupp.single i 1 := by
    have h := LinearMap.congr_fun hP (Finsupp.single i 1)
    simpa only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul,
      LinearMap.id_apply] using h
  refine ⟨(Finsupp.lapply (1 : Fin 3)).comp P,
    (Finsupp.lapply (2 : Fin 3)).comp P, ?_⟩
  simp [hPv]

/-- Generic independence of the first three powers gives the rational identity
by eliminating the two unspecified cubic coefficients with two scalar tests. -/
theorem rational_identity_of_independent (T : Tensor3 ℂ 4 4 4) (f : AssemblyVector → ℂ)
    (hf : ∀ c, (assemblyCombination T c - f c • (1 : AssemblyMatrix)).rank ≤ 2)
    (x : AssemblyVector)
    (hx : LinearIndependent ℂ (fun i : Fin 3 ↦ assemblyCombination T x ^ (i : ℕ))) :
    ∃ p q : CoordinateRing, q ≠ 0 ∧
      ∀ c, MvPolynomial.eval c q * f c = MvPolynomial.eval c p := by
  let A := assemblyCombination T
  obtain ⟨L, M, hL0, hL1, hL2, hM0, hM1, hM2⟩ := separating_pair _ hx
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one] at hL0 hL1 hM0 hM1
  norm_num at hL2 hM2
  let u (n : ℕ) := polynomialFunctional L (generic T ^ n)
  let v (n : ℕ) := polynomialFunctional M (generic T ^ n)
  let t := (generic T).trace
  let q := u 2 * v 1 - v 2 * u 1
  let p := t * q - (u 3 * v 1 - v 3 * u 1)
  have hu (c : AssemblyVector) (n : ℕ) : MvPolynomial.eval c (u n) = L (A c ^ n) := by
    simp only [u, eval_polynomialFunctional, eval_generic_pow]
    rfl
  have hv (c : AssemblyVector) (n : ℕ) : MvPolynomial.eval c (v n) = M (A c ^ n) := by
    simp only [v, eval_polynomialFunctional, eval_generic_pow]
    rfl
  have ht (c : AssemblyVector) : MvPolynomial.eval c t = (A c).trace := by
    simp only [t, AddMonoidHom.map_trace, eval_generic]
    rfl
  refine ⟨p, q, ?_, ?_⟩
  · intro hq
    have he : MvPolynomial.eval x q = -1 := by
      simp only [q, map_sub, map_mul, hu, hv, pow_one]
      change L (assemblyCombination T x ^ 2) * M (assemblyCombination T x) -
        M (assemblyCombination T x ^ 2) * L (assemblyCombination T x) = -1
      rw [hL1, hL2, hM1, hM2]
      ring
    simp only [hq, map_zero, zero_eq_neg, one_ne_zero] at he
  · intro c
    obtain ⟨b, d, hc⟩ := exists_cubic (A c) (f c) (hf c)
    have hL := congrArg L hc
    have hM := congrArg M hc
    simp only [map_add, map_smul, map_zero, hL0, smul_eq_mul] at hL
    simp only [map_add, map_smul, map_zero, hM0, smul_eq_mul] at hM
    simp only [p, q, map_sub, map_mul, hu, hv, ht, pow_one]
    linear_combination M (A c) * hL - L (A c) * hM

theorem additive_of_independent (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (hdiag : ¬ AssemblyDiagonalizablePencil T) (f : AssemblyVector → ℂ)
    (hf : ∀ c, (assemblyCombination T c - f c • (1 : AssemblyMatrix)).rank ≤ 2)
    (x : AssemblyVector)
    (hx : LinearIndependent ℂ (fun i : Fin 3 ↦ assemblyCombination T x ^ (i : ℕ)))
    (c d : AssemblyVector) : f (c + d) = f c + f d := by
  obtain ⟨p, q, hq, hpq⟩ := rational_identity_of_independent T f hf x hx
  exact additive_of_rational_identity T hT hdiag f hf p q hq hpq c d

theorem minpoly_degree_le_two (A : AssemblyMatrix)
    (h : ¬ LinearIndependent ℂ (fun i : Fin 3 ↦ A ^ (i : ℕ))) :
    (minpoly ℂ A).natDegree ≤ 2 := by
  by_contra hd
  have hge : 3 ≤ (minpoly ℂ A).natDegree := by omega
  let e : Fin 3 → Fin (minpoly ℂ A).natDegree :=
    fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hge⟩
  have he : Function.Injective e := by
    intro i j hij
    have hval := congrArg (fun k : Fin (minpoly ℂ A).natDegree ↦ k.val) hij
    exact Fin.ext hval
  have hi : LinearIndependent ℂ (fun i : Fin (minpoly ℂ A).natDegree ↦ A ^ (i : ℕ)) :=
    linearIndependent_pow A
  exact h (hi.comp e he)

private theorem quadratic_factors (p : Polynomial ℂ) (hp : p.Monic) (hd : p.natDegree = 2) :
    ∃ a b : ℂ, p = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p (by
    rw [Polynomial.degree_eq_natDegree hp.ne_zero, hd]
    decide)
  let q := p /ₘ (Polynomial.X - Polynomial.C a)
  have hfac : (Polynomial.X - Polynomial.C a) * q = p :=
    Polynomial.mul_divByMonic_eq_iff_isRoot.mpr ha
  have hq : q.Monic := (Polynomial.monic_X_sub_C a).of_mul_monic_left (hfac ▸ hp)
  have hqd : q.natDegree = 1 := by
    rw [Polynomial.natDegree_divByMonic p (Polynomial.monic_X_sub_C a), hd]
    simp
  refine ⟨a, -q.coeff 0, ?_⟩
  rw [← hfac, hq.eq_X_add_C hqd]
  simp

/-- In degree at most two the only alternative to semisimplicity is a
square-zero scalar shift, including scalar matrices themselves. -/
theorem small_degree_alternatives (A : AssemblyMatrix)
    (hdeg : (minpoly ℂ A).natDegree ≤ 2) :
    (∃ a : ℂ, (A - a • (1 : AssemblyMatrix)) ^ 2 = 0) ∨
      Module.End.IsSemisimple A.toLin' := by
  have hpos := minpoly.natDegree_pos (Matrix.isIntegral A)
  have hcases : (minpoly ℂ A).natDegree = 1 ∨ (minpoly ℂ A).natDegree = 2 := by omega
  rcases hcases with h1 | h2
  · obtain ⟨a, ha⟩ := minpoly.natDegree_eq_one_iff.mp h1
    left
    refine ⟨a, ?_⟩
    rw [← ha, Algebra.algebraMap_eq_smul_one, sub_self]
    simp
  · obtain ⟨a, b, hp⟩ := quadratic_factors (minpoly ℂ A)
      (minpoly.monic (Matrix.isIntegral A)) h2
    by_cases hab : a = b
    · subst b
      left
      refine ⟨a, ?_⟩
      simpa only [hp, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, pow_two] using minpoly.aeval ℂ A
    · right
      have hi : Function.Injective (![a, b] : Fin 2 → ℂ) := by
        intro i j
        fin_cases i <;> fin_cases j <;> simp [hab, Ne.symm hab]
      have hsep : (minpoly ℂ A).Separable := by
        rw [hp]
        simpa only [Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
          Fin.prod_univ_zero, mul_one] using Polynomial.separable_prod_X_sub_C_iff.mpr hi
      have hsf : Squarefree (minpoly ℂ A.toLin') := by
        rw [Matrix.minpoly_toLin']
        exact hsep.squarefree
      exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsf (minpoly.aeval ℂ A.toLin')

/-- A semisimple combination with a nonzero tail gives the excluded pencil;
subtracting its scalar coordinate preserves the diagonal similarity. -/
theorem pencil_of_semisimple (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (c : AssemblyVector) (hx : (fun j : Fin 3 ↦ c j.succ) ≠ 0)
    (hc : Module.End.IsSemisimple (assemblyCombination T c).toLin') :
    AssemblyDiagonalizablePencil T := by
  let x : Fin 3 → ℂ := fun j ↦ c j.succ
  obtain ⟨S, d, hS, hd⟩ := step0_diagonal_factors_of_semisimple _ hc
  have hsplit : assemblyCombination T c =
      c 0 • (1 : AssemblyMatrix) + assemblyCombination T (Fin.cons 0 x) := by
    simp only [assemblyCombination, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      zero_smul, zero_add, hT, x]
  have hscalar : Matrix.diagonal (fun _ : Fin 4 ↦ c 0) = c 0 • (1 : AssemblyMatrix) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have htail : assemblyCombination T (Fin.cons 0 x) =
      S * Matrix.diagonal (fun i ↦ d i - c 0) * S⁻¹ := by
    have he : Matrix.diagonal (fun i ↦ d i - c 0) =
        Matrix.diagonal d - Matrix.diagonal (fun _ : Fin 4 ↦ c 0) :=
      (Matrix.diagonal_sub _ _).symm
    rw [he, Matrix.mul_sub, Matrix.sub_mul, hscalar, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_nonsing_inv _ hS, ← hd, hsplit]
    abel
  exact step0_pencil_of_reduced_tail T T
    ⟨1, 1, 1, 0, by simp [assemblyPermute, Matrix.one_apply]⟩ hT x hx S
    (fun i ↦ d i - c 0) hS htail

/-- In the everywhere-dependent branch, the distinguished shift is trace/4.
This also treats combinations supported only on the identity coordinate. -/
theorem trace_formula_of_dependent (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (hdiag : ¬ AssemblyDiagonalizablePencil T) (f : AssemblyVector → ℂ)
    (hf : ∀ c, (assemblyCombination T c - f c • (1 : AssemblyMatrix)).rank ≤ 2)
    (c : AssemblyVector)
    (hdep : ¬ LinearIndependent ℂ (fun i : Fin 3 ↦ assemblyCombination T c ^ (i : ℕ))) :
    f c = (assemblyCombination T c).trace / 4 := by
  by_cases hx : (fun j : Fin 3 ↦ c j.succ) = 0
  · have hc (j : Fin 3) : c j.succ = 0 := congrFun hx j
    have hA : assemblyCombination T c = c 0 • (1 : AssemblyMatrix) := by
      simp only [assemblyCombination, Fin.sum_univ_succ, hc, zero_smul,
        Finset.sum_const_zero, add_zero, hT]
    have hr : (assemblyCombination T c - c 0 • (1 : AssemblyMatrix)).rank ≤ 2 := by
      simp [hA, Matrix.rank_zero]
    have hf0 := gap_step0ShiftUniqueness T hT hdiag c _ _ (hf c) hr
    rw [hf0, hA, Matrix.trace_smul, Matrix.trace_one]
    norm_num
  · rcases small_degree_alternatives (assemblyCombination T c)
      (minpoly_degree_le_two _ hdep) with ⟨a, ha⟩ | hsemi
    · have hr : (assemblyCombination T c - a • (1 : AssemblyMatrix)).rank ≤ 2 := by
        have h := Matrix.rank_add_rank_le_card_of_mul_eq_zero (by
          simpa only [pow_two] using ha)
        simp only [Fintype.card_fin] at h
        omega
      have hfa := gap_step0ShiftUniqueness T hT hdiag c _ _ (hf c) hr
      have ht := (Matrix.isNilpotent_trace_of_isNilpotent ⟨2, ha⟩).eq_zero
      simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
        Fintype.card_fin, smul_eq_mul] at ht
      rw [hfa]
      linear_combination -(1 / 4 : ℂ) * ht
    · exact (hdiag (pencil_of_semisimple T hT c hx hsemi)).elim

end Maxrank444.ShiftAdditivity

namespace Maxrank444

/-- Audit Lemma 1: the unique pointwise low-rank shift is additive. Generic
independent powers give a rational shift, integral closure makes it polynomial,
and polynomial identities specialize it everywhere. The complementary branch
is the trace formula. -/
theorem gap_step0ShiftAdditivity : Gap_Step0ShiftAdditivity := by
  intro T hT hdiag _ f hf c d
  by_cases hi : ∃ x : AssemblyVector,
      LinearIndependent ℂ (fun i : Fin 3 ↦ assemblyCombination T x ^ (i : ℕ))
  · obtain ⟨x, hx⟩ := hi
    exact ShiftAdditivity.additive_of_independent T hT hdiag f hf x hx c d
  · have ht (x : AssemblyVector) := ShiftAdditivity.trace_formula_of_dependent T hT hdiag f hf x
      (fun hx ↦ hi ⟨x, hx⟩)
    rw [ht (c + d), ht c, ht d]
    change (step0Combination T (c + d)).trace / 4 =
      (step0Combination T c).trace / 4 + (step0Combination T d).trace / 4
    rw [map_add, Matrix.trace_add]
    ring

end Maxrank444
