module

public import Maxrank444.Closure.C3ScalarExclusion

/-!
# The terminal rank-two contradiction

The final argument of §6 of `docs/research/step2_c2c3_proof.md`, checked
against `docs/research/step2_audit.md`. Adjugates clear the inverse denominator
before polynomial continuation. The Frobenius functional is the coefficient
of degree three in the cyclic quartic algebra, including nonreduced quartics.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3RankTwoTerminal

open Polynomial UpperBound.Step2Cyclic
open scoped BigOperators

/-- A polynomial identity on a nonempty principal open extends everywhere. -/
theorem polynomial_continuation (p q : ℂ[X]) (hq : q ≠ 0)
    (h : ∀ t, q.eval t ≠ 0 → p.eval t = 0) : p = 0 := by
  have hpq : p * q = 0 := Polynomial.funext fun t ↦ by
    by_cases ht : q.eval t = 0
    · simp [ht]
    · simp [h t ht]
  exact (mul_eq_zero.mp hpq).resolve_right hq

section RegularRepresentation

variable {D ι : Type*} [CommRing D] [Algebra ℂ D]
  [Fintype ι] [DecidableEq ι]
variable (basis : Module.Basis ι ℂ D)

theorem unit_of_det_ne_zero (s : D)
    (hs : (Algebra.leftMulMatrix basis s).det ≠ 0) : IsUnit s := by
  exact Algebra.lmul_isUnit_iff.mp ((LinearMap.isUnit_toMatrix_iff basis).mp
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hs)))

theorem det_ne_zero_of_unit (u : Dˣ) :
    (Algebra.leftMulMatrix basis u.val).det ≠ 0 := by
  exact ((u.isUnit.map (Algebra.leftMulMatrix basis)).map Matrix.detMonoidHom).ne_zero

/-- The numerator of a functional of the inverse, before specialization. -/
def inverseFunctionalNumerator (l : D →ₗ[ℂ] ℂ)
    (A : Matrix ι ι ℂ[X]) : ℂ[X] :=
  ∑ i, C (l (basis i)) * ∑ j, A.adjugate i j * C (basis.repr 1 j)

theorem eval_inverseFunctionalNumerator (l : D →ₗ[ℂ] ℂ)
    (A : Matrix ι ι ℂ[X]) (t : ℂ) :
    (inverseFunctionalNumerator basis l A).eval t =
      ∑ i, l (basis i) *
        (((Polynomial.evalRingHom t).mapMatrix A).adjugate.mulVec (basis.repr 1)) i := by
  have he := (Polynomial.evalRingHom t).map_adjugate A
  rw [← he]
  simp only [inverseFunctionalNumerator, eval_finsetSum, eval_mul, eval_C,
    Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, coe_evalRingHom, Matrix.map_apply]

omit [DecidableEq ι] in
theorem functional_coordinates (l : D →ₗ[ℂ] ℂ) (s : D) :
    (∑ i, l (basis i) * basis.repr s i) = l s := by
  simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using
    congrArg l (basis.sum_repr s)

theorem adjugate_unit (u : Dˣ) :
    (Algebra.leftMulMatrix basis u.val).adjugate =
      (Algebra.leftMulMatrix basis u.val).det •
        Algebra.leftMulMatrix basis u.inv := by
  have he := congrArg (fun A ↦ Algebra.leftMulMatrix basis u.inv * A)
    (Matrix.mul_adjugate (Algebra.leftMulMatrix basis u.val))
  simpa only [← Matrix.mul_assoc, ← map_mul, u.inv_val, map_one,
    Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] using he

theorem eval_inverseFunctionalNumerator_unit (l : D →ₗ[ℂ] ℂ)
    (A : Matrix ι ι ℂ[X]) (t : ℂ) (u : Dˣ)
    (hA : (evalRingHom t).mapMatrix A = Algebra.leftMulMatrix basis u.val) :
    (inverseFunctionalNumerator basis l A).eval t =
      (Algebra.leftMulMatrix basis u.val).det * l u.inv := by
  rw [eval_inverseFunctionalNumerator, hA, adjugate_unit,
    Matrix.smul_mulVec, Algebra.leftMulMatrix_mulVec_repr, mul_one]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [show (∑ i, l (basis i) *
      ((Algebra.leftMulMatrix basis u.val).det * basis.repr u.inv i)) =
      (Algebra.leftMulMatrix basis u.val).det *
        ∑ i, l (basis i) * basis.repr u.inv i by
    simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi; ring]
  rw [functional_coordinates]

/-- The polynomial matrix of multiplication along an affine line. -/
def lineMatrix (a b : D) : Matrix ι ι ℂ[X] :=
  (X : ℂ[X]) • (Algebra.leftMulMatrix basis b).map (C : ℂ →+* ℂ[X]) +
    (Algebra.leftMulMatrix basis a).map (C : ℂ →+* ℂ[X])

theorem lineMatrix_eval (a b : D) (t : ℂ) :
    (evalRingHom t).mapMatrix (lineMatrix basis a b) =
      Algebra.leftMulMatrix basis (t • b + a) := by
  ext i j
  simp [lineMatrix, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.add_apply, Matrix.smul_apply]
  exact mul_comm _ _

theorem lineMatrix_det_eval (a b : D) (t : ℂ) :
    (lineMatrix basis a b).det.eval t =
      (Algebra.leftMulMatrix basis (t • b + a)).det := by
  exact ((evalRingHom t).map_det _).trans (congrArg Matrix.det
    (lineMatrix_eval basis a b t))

/-- A linear functional restricted to an affine line. -/
def lineForm (f : D →ₗ[ℂ] ℂ) (a b : D) : ℂ[X] :=
  X * C (f b) + C (f a)

omit [Fintype ι] [DecidableEq ι] in
theorem lineForm_eval (f : D →ₗ[ℂ] ℂ) (a b : D) (t : ℂ) :
    (lineForm f a b).eval t = f (t • b + a) := by
  simp [lineForm]
  exact mul_comm _ _

include basis in
/-- Restrict the rational identity to a line and clear the determinant.
The two auxiliary forms are only needed on the original open chart. -/
theorem extend_unit_identity (f h l : D →ₗ[ℂ] ℂ)
    (hf : ∃ s, f s ≠ 0) (hh : ∃ s, h s ≠ 0) (c k : ℂ)
    (hchart : ∀ s : Dˣ, f s.val ≠ 0 → h s.val ≠ 0 →
      c + k * f s.val * l s.inv = 0) :
    ∀ s : Dˣ, c + k * f s.val * l s.inv = 0 := by
  obtain ⟨v, hv, hfv, hhv⟩ := C3ScalarExclusion.forms_nonzero_at_unit basis f h hf hh
  obtain ⟨v, rfl⟩ := hv
  intro s
  let A := lineMatrix basis s.val (v.val - s.val)
  let p := A.det
  let q := lineForm f s.val (v.val - s.val)
  let r := lineForm h s.val (v.val - s.val)
  let n := inverseFunctionalNumerator basis l A
  let H := C c * p + C k * q * n
  have hp (t : ℂ) : p.eval t =
      (Algebra.leftMulMatrix basis (t • (v.val - s.val) + s.val)).det :=
    lineMatrix_det_eval basis _ _ t
  have hq (t : ℂ) : q.eval t = f (t • (v.val - s.val) + s.val) :=
    lineForm_eval f _ _ t
  have hr (t : ℂ) : r.eval t = h (t • (v.val - s.val) + s.val) :=
    lineForm_eval h _ _ t
  have h1 : (1 : ℂ) • (v.val - s.val) + s.val = v.val := by simp
  have hopen : p * q * r ≠ 0 := by
    intro hz
    have he := congrArg (Polynomial.eval 1) hz
    have hn := mul_ne_zero (mul_ne_zero (det_ne_zero_of_unit basis v) hfv) hhv
    apply hn
    simpa only [eval_mul, eval_zero, hp, hq, hr, h1] using he
  have hH : H = 0 := by
    apply polynomial_continuation H (p * q * r) hopen
    intro t ht
    have ht' : p.eval t ≠ 0 ∧ q.eval t ≠ 0 ∧ r.eval t ≠ 0 := by
      simpa only [eval_mul, mul_ne_zero_iff, and_assoc] using ht
    obtain ⟨w, hw⟩ := unit_of_det_ne_zero basis _ ((hp t) ▸ ht'.1)
    have hfw : f w.val ≠ 0 := by simpa only [hq, ← hw] using ht'.2.1
    have hhw : h w.val ≠ 0 := by simpa only [hr, ← hw] using ht'.2.2
    have he := hchart w hfw hhw
    have hn : n.eval t = p.eval t * l w.inv := by
      have hA : (evalRingHom t).mapMatrix A = Algebra.leftMulMatrix basis w.val := by
        dsimp only [A]
        rw [lineMatrix_eval, ← hw]
      simpa only [hp, ← hw] using
        eval_inverseFunctionalNumerator_unit basis l A t w hA
    change (C c * p + C k * q * n).eval t = 0
    simp only [eval_add, eval_mul, eval_C, hn, hq, ← hw]
    linear_combination p.eval t * he
  have hn0 : n.eval 0 = (Algebra.leftMulMatrix basis s.val).det * l s.inv := by
    apply eval_inverseFunctionalNumerator_unit basis l A 0 s
    dsimp only [A]
    simpa using lineMatrix_eval basis s.val (v.val - s.val) 0
  have he0 := congrArg (Polynomial.eval 0) hH
  change (C c * p + C k * q * n).eval 0 = (0 : ℂ[X]).eval 0 at he0
  simp only [eval_add, eval_mul, eval_C, eval_zero, hn0, hp, hq,
    zero_smul, zero_add] at he0
  apply (mul_eq_zero.mp (show (Algebra.leftMulMatrix basis s.val).det *
      (c + k * f s.val * l s.inv) = 0 by linear_combination he0)).resolve_left
    (det_ne_zero_of_unit basis s)

include basis in
/-- Two nonzero forms have a simultaneous witness when the second is
evaluated on the inverse. The line joins a unit to its inverse; the two
numerator polynomials are nonzero at opposite endpoints. -/
theorem unit_inverse_product_nonzero (f l : D →ₗ[ℂ] ℂ)
    (hf : ∃ s, f s ≠ 0) (hl : ∃ s, l s ≠ 0) :
    ∃ s : Dˣ, f s.val * l s.inv ≠ 0 := by
  obtain ⟨v, hv, hfv, hlv⟩ := C3ScalarExclusion.forms_nonzero_at_unit basis f l hf hl
  obtain ⟨v, rfl⟩ := hv
  let A := lineMatrix basis v.val (v.inv - v.val)
  let p := A.det
  let q := lineForm f v.val (v.inv - v.val)
  let n := inverseFunctionalNumerator basis l A
  have hp (t : ℂ) : p.eval t =
      (Algebra.leftMulMatrix basis (t • (v.inv - v.val) + v.val)).det :=
    lineMatrix_det_eval basis _ _ t
  have hq (t : ℂ) : q.eval t = f (t • (v.inv - v.val) + v.val) :=
    lineForm_eval f _ _ t
  have hpne : p ≠ 0 := by
    intro hz
    apply det_ne_zero_of_unit basis v
    have he := congrArg (Polynomial.eval 0) hz
    simpa only [hp, zero_smul, zero_add, eval_zero] using he
  have hqne : q ≠ 0 := by
    intro hz
    apply hfv
    have he := congrArg (Polynomial.eval 0) hz
    simpa only [hq, zero_smul, zero_add, eval_zero] using he
  have hn1 : n.eval 1 = (Algebra.leftMulMatrix basis v.inv).det * l v.val := by
    simpa using eval_inverseFunctionalNumerator_unit basis l A 1 v⁻¹
      (by dsimp only [A]; simpa using
        lineMatrix_eval basis v.val (v.inv - v.val) 1)
  have hnne : n ≠ 0 := by
    intro hz
    apply mul_ne_zero (det_ne_zero_of_unit basis v⁻¹) hlv
    simpa using (show (Algebra.leftMulMatrix basis v.inv).det * l v.val = 0 by
      simpa only [hz, eval_zero] using hn1.symm)
  have hprod : p * q * n ≠ 0 := mul_ne_zero (mul_ne_zero hpne hqne) hnne
  have hex : ∃ t : ℂ, (p * q * n).eval t ≠ 0 := by
    by_contra hn
    apply hprod
    apply Polynomial.funext
    intro t
    simpa only [eval_zero] using not_ne_iff.mp (not_exists.mp hn t)
  obtain ⟨t, ht⟩ := hex
  have ht' : p.eval t ≠ 0 ∧ q.eval t ≠ 0 ∧ n.eval t ≠ 0 := by
    simpa only [eval_mul, mul_ne_zero_iff, and_assoc] using ht
  obtain ⟨s, hs⟩ := unit_of_det_ne_zero basis _ ((hp t) ▸ ht'.1)
  have hfs : f s.val ≠ 0 := by simpa only [hq, ← hs] using ht'.2.1
  have hns : n.eval t = (Algebra.leftMulMatrix basis s.val).det * l s.inv :=
    eval_inverseFunctionalNumerator_unit basis l A t s
      (by dsimp only [A]; rw [lineMatrix_eval, ← hs])
  have hls : l s.inv ≠ 0 := by
    intro hz
    exact ht'.2.2 (by rw [hns, hz, mul_zero])
  exact ⟨s, mul_ne_zero hfs hls⟩

end RegularRepresentation

section CyclicQuartic

variable (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)

/-- The actual cyclic quartic Frobenius pairing, as a bilinear map. -/
def frobeniusPair : D m →ₗ[ℂ] D m →ₗ[ℂ] ℂ :=
  (LinearMap.mul ℂ (D m)).compr₂ (φ m hm)

theorem frobeniusPair_apply (a b : D m) :
    frobeniusPair m hm a b = φ m hm (a * b) := rfl

include hd in
theorem frobeniusPair_injective : Function.Injective (frobeniusPair m hm) := by
  intro a b he
  apply sub_eq_zero.mp
  apply pairing_nondegenerate m hm hd
  intro w
  have hw := congrArg (fun f : D m →ₗ[ℂ] ℂ ↦ f w) he
  change φ m hm ((a - b) * w) = 0
  simpa only [sub_mul, map_sub, sub_eq_zero, frobeniusPair_apply] using hw

include hd in
theorem frobenius_form_nonzero (g : D m) (hg : g ≠ 0) :
    ∃ s, frobeniusPair m hm g s ≠ 0 := by
  exact DFunLike.ne_iff.mp (C3ScalarExclusion.pairing_functional_ne_zero
    (frobeniusPair m hm) (frobeniusPair_injective m hm hd) g hg)

include hd in
theorem frobenius_nonzero : ∃ s : D m, φ m hm s ≠ 0 := by
  refine ⟨encode m ![0, 0, 0, 1], ?_⟩
  rw [φ_encode m hm hd]
  exact one_ne_zero

include hd in
/-- The unit `1` lies on the inverse Frobenius hyperplane. -/
theorem frobenius_one_zero : φ m hm (1 : D m) = 0 := by
  simpa using φ_encode m hm hd ![1, 0, 0, 0]

include hd in
/-- The product in the terminal rank-two equation is nonzero at
some unit. Perfectness is sufficient; the modulus need not be squarefree. -/
theorem frobenius_inverse_product_nonzero (g : D m) (hg : g ≠ 0) :
    ∃ s : (D m)ˣ, φ m hm (s.val * g) * φ m hm s.inv ≠ 0 := by
  obtain ⟨s, hs⟩ := unit_inverse_product_nonzero (AdjoinRoot.powerBasisAux hm.ne_zero)
    (frobeniusPair m hm g) (φ m hm)
    (frobenius_form_nonzero m hm hd g hg) (frobenius_nonzero m hm hd)
  refine ⟨s, ?_⟩
  change φ m hm (g * s.val) * φ m hm s.inv ≠ 0 at hs
  simpa only [mul_comm g s.val] using hs

include hd in
/-- Extend the equation from the two nonvanishing conditions of (10) to
every unit. This includes `s = 1`, even when it misses the original chart. -/
theorem extend_rank_two_identity (g hb : D m) (hg : g ≠ 0) (hhb : hb ≠ 0)
    (c k : ℂ)
    (hchart : ∀ s : (D m)ˣ,
      φ m hm (s.val * g) ≠ 0 → φ m hm (s.val * hb) ≠ 0 →
      c + k * φ m hm (s.val * g) * φ m hm s.inv = 0) :
    ∀ s : (D m)ˣ, c + k * φ m hm (s.val * g) * φ m hm s.inv = 0 := by
  have hall := extend_unit_identity (AdjoinRoot.powerBasisAux hm.ne_zero)
    (frobeniusPair m hm g) (frobeniusPair m hm hb) (φ m hm)
    (frobenius_form_nonzero m hm hd g hg) (frobenius_form_nonzero m hm hd hb hhb)
    c k (fun s hs hh ↦ by
      change φ m hm (g * s.val) ≠ 0 at hs
      change φ m hm (hb * s.val) ≠ 0 at hh
      rw [mul_comm g s.val] at hs
      rw [mul_comm hb s.val] at hh
      change c + k * φ m hm (g * s.val) * φ m hm s.inv = 0
      rw [mul_comm g s.val]
      exact hchart s hs hh)
  intro s
  have he := hall s
  change c + k * φ m hm (g * s.val) * φ m hm s.inv = 0 at he
  simpa only [mul_comm g s.val] using he

include hd in
/-- Specialization at the unit `1` kills the constant term of the equation. -/
theorem rank_two_constant_zero (g hb : D m) (hg : g ≠ 0) (hhb : hb ≠ 0)
    (c k : ℂ)
    (hchart : ∀ s : (D m)ˣ,
      φ m hm (s.val * g) ≠ 0 → φ m hm (s.val * hb) ≠ 0 →
      c + k * φ m hm (s.val * g) * φ m hm s.inv = 0) : c = 0 := by
  simpa [frobenius_one_zero m hm hd] using
    extend_rank_two_identity m hm hd g hb hg hhb c k hchart 1

include hd in
/-- The terminal contradiction of §6 from the differentiated collision
identity. No condition on `γ`, `α`, or `δ` is needed separately. -/
theorem rank_two_terminal_contradiction (g hb : D m) (hg : g ≠ 0) (hhb : hb ≠ 0)
    (γ α δ k : ℂ) (hk : k ≠ 0)
    (hchart : ∀ s : (D m)ˣ,
      φ m hm (s.val * g) ≠ 0 → φ m hm (s.val * hb) ≠ 0 →
      γ * α * δ + k * φ m hm (s.val * g) * φ m hm s.inv = 0) : False := by
  have hc := rank_two_constant_zero m hm hd g hb hg hhb (γ * α * δ) k hchart
  obtain ⟨s, hs⟩ := frobenius_inverse_product_nonzero m hm hd g hg
  have he := extend_rank_two_identity m hm hd g hb hg hhb (γ * α * δ) k hchart s
  rw [hc, zero_add] at he
  exact mul_ne_zero hk hs (by simpa only [mul_assoc] using he)

include hd in
/-- In the triangular normal form (10), scalar exclusion supplies the
off-diagonal nonvanishing needed for the terminal argument. -/
theorem triangular_rank_two_terminal_contradiction (a h b d : D m)
    (had : a * d = 0) (hab : a * b = h * d) (hg : a * b ≠ 0)
    (γ α δ k : ℂ) (hk : k ≠ 0)
    (hchart : ∀ s : (D m)ˣ,
      φ m hm (s.val * (a * b)) ≠ 0 → φ m hm (s.val * (h * b)) ≠ 0 →
      γ * α * δ + k * φ m hm (s.val * (a * b)) * φ m hm s.inv = 0) : False := by
  exact rank_two_terminal_contradiction m hm hd (a * b) (h * b) hg
    (C3ScalarExclusion.off_diagonal_product_ne_zero m a h b d had hab hg)
    γ α δ k hk hchart

end CyclicQuartic

end Maxrank444.C3RankTwoTerminal
