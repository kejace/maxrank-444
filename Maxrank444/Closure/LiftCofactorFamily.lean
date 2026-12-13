module

public import Maxrank444.Closure.LiftSpanCofactor
public import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# The conical coordinate family of rational rank-two lifts

The coordinates retain actual domain representatives. The extra scalar is an
independent polynomial variable, so the product-vanishing statement applies to
arbitrary polynomials, without a homogeneity assumption.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step1Closure.LiftCofactorFamily

open scoped BigOperators Matrix
open LiftSpanHighDimension LiftSpanCofactor

/-- A three-dimensional lift span has a basis of actual representatives. -/
theorem exists_representative_basis (T : Tensor3 ℂ 4 4 4) (r : Coeff)
    (a : Fin 4 → Coeff) (hd : Module.finrank ℂ (liftFamilySpan T r a) = 3) :
    ∃ b : Module.Basis (Fin 3) ℂ (liftFamilySpan T r a),
      ∀ i, (b i).val ∈ representatives T r a := by
  classical
  obtain ⟨s, hs, hspan, hi⟩ := exists_linearIndependent ℂ (representatives T r a)
  let : Fintype s := FiniteDimensional.fintypeBasisIndex (Module.Basis.span hi)
  have heq : Submodule.span ℂ (Set.range (Subtype.val : s → AssemblyMatrix)) =
      liftFamilySpan T r a := by
    rw [Subtype.range_coe, hspan]
    rfl
  have hcard : Fintype.card s = 3 := by
    have hc := finrank_span_eq_card hi
    rw [heq, hd] at hc
    exact hc.symm
  let e : s ≃ Fin 3 := Fintype.equivOfCardEq (by simpa using hcard)
  refine ⟨((Module.Basis.span hi).map (LinearEquiv.ofEq _ _ heq)).reindex e, ?_⟩
  intro i
  simpa using hs (e.symm i).property

/-- All scalar multiples of the coordinates of actual domain representatives. -/
def coordinateFamily (T : Tensor3 ℂ 4 4 4) (r : Coeff) (a : Fin 4 → Coeff)
    (b : Module.Basis (Fin 3) ℂ (liftFamilySpan T r a)) : Set (Fin 3 → ℂ) :=
  {x | ∃ D : liftFamilySpan T r a, D.val ∈ representatives T r a ∧
    ∃ s : ℂ, x = s • (fun i ↦ b.repr D i)}

theorem coordinate_point_mem (T : Tensor3 ℂ 4 4 4) (r : Coeff) (a : Fin 4 → Coeff)
    (b : Module.Basis (Fin 3) ℂ (liftFamilySpan T r a))
    (hb : ∀ i, (b i).val ∈ representatives T r a) (i : Fin 3) :
    Pi.single i 1 ∈ coordinateFamily T r a b := by
  refine ⟨b i, hb i, 1, ?_⟩
  ext j
  simp [Pi.single_apply, Finsupp.single_apply, eq_comm]

/-- Rank at most two kills all three-by-three cofactors exactly. -/
theorem adjugate_zero_of_rank_le_two (A : AssemblyMatrix) (hr : A.rank ≤ 2) :
    A.adjugate = 0 := by
  ext i j
  have hm : (A.submatrix j.succAbove i.succAbove).det = 0 := by
    by_contra hn
    have hminor := Matrix.rank_of_det_ne_zero hn
    have hle := Matrix.rank_submatrix_le A j.succAbove i.succAbove
    simp only [hminor, Fintype.card_fin] at hle
    omega
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, hm, mul_zero]
  rfl

/-- Every point in the conical coordinate family kills the universal adjugate. -/
theorem adjugate_zero_on_family (T : Tensor3 ℂ 4 4 4) (r : Coeff)
    (a : Fin 4 → Coeff) (h : LiftFamilyData T r a)
    (b : Module.Basis (Fin 3) ℂ (liftFamilySpan T r a)) :
    ∀ x ∈ coordinateFamily T r a b,
      (planePolynomial (fun i ↦ (b i).val)).adjugate.map (MvPolynomial.eval x) = 0 := by
  rintro x ⟨D, hD, s, rfl⟩
  have he : (planePolynomial (fun i ↦ (b i).val)).map
      (MvPolynomial.eval (s • (fun i ↦ b.repr D i))) = s • D.val := by
    simpa only [map_smul, Finsupp.coe_smul,
      Submodule.coe_smul] using
      eval_planePolynomial_basis (liftFamilySpan T r a) b (s • D)
  have ha := (MvPolynomial.eval (s • (fun i ↦ b.repr D i))).map_adjugate
    (planePolynomial (fun i ↦ (b i).val))
  change (planePolynomial (fun i ↦ (b i).val)).adjugate.map _ =
    ((planePolynomial (fun i ↦ (b i).val)).map _).adjugate at ha
  rw [ha, he]
  by_cases hs : s = 0
  · simp [hs, Matrix.adjugate_zero]
  · apply adjugate_zero_of_rank_le_two
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hs)]
    exact (representative_rank T r a h D.val hD).le

/-- Polynomial continuation remains valid after adjoining an unrestricted scalar. -/
theorem polynomial_zero_on_extended_domain (T : Tensor3 ℂ 4 4 4) (r : Coeff)
    (a : Fin 4 → Coeff) (h : LiftFamilyData T r a) (p : Polynomial Coeff)
    (hz : ∀ c, AssemblyCyclic (assemblyCombination T c) → MvPolynomial.eval c r ≠ 0 →
      ∀ s : ℂ, p.eval₂ (MvPolynomial.eval c) s = 0) : p = 0 := by
  have hm (c : AssemblyVector) (hc : AssemblyCyclic (assemblyCombination T c))
      (hr : MvPolynomial.eval c r ≠ 0) : p.map (MvPolynomial.eval c) = 0 := by
    apply Polynomial.funext
    intro s
    simpa only [Polynomial.eval_zero, Polynomial.eval_map] using hz c hc hr s
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro n
  rw [Polynomial.coeff_zero]
  apply (product_zero_on_domain T r a h (p.coeff n) 1 ?_).resolve_right one_ne_zero
  intro c hc hr
  have hh := congrArg (fun q : Polynomial ℂ ↦ q.coeff n) (hm c hc hr)
  simpa only [Polynomial.coeff_map, Polynomial.coeff_zero, map_one, mul_one] using hh

/-- Pull back plane coordinates to polynomial numerators and an extra scalar. -/
def scalarPullback (n : Fin 3 → Coeff) : PlaneRing →+* Polynomial Coeff :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun i ↦ Polynomial.X * Polynomial.C (n i))

theorem eval_scalarPullback (n : Fin 3 → Coeff) (f : PlaneRing)
    (c : AssemblyVector) (s : ℂ) :
    (scalarPullback n f).eval₂ (MvPolynomial.eval c) s =
      MvPolynomial.eval (fun i ↦ s * MvPolynomial.eval c (n i)) f := by
  have he : (Polynomial.eval₂RingHom (MvPolynomial.eval c) s).comp (scalarPullback n) =
      MvPolynomial.eval (fun i ↦ s * MvPolynomial.eval c (n i)) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [scalarPullback]
    · intro i
      simp [scalarPullback]
      exact mul_comm _ _
  exact RingHom.congr_fun he f

/-- Clearing the common denominator loses no points after adjoining the scalar.
Thus vanishing on the family is precisely a polynomial pullback identity. -/
theorem scalarPullback_zero_iff (T : Tensor3 ℂ 4 4 4) (r : Coeff)
    (a : Fin 4 → Coeff) (h : LiftFamilyData T r a)
    (b : Module.Basis (Fin 3) ℂ (liftFamilySpan T r a))
    (l : Fin 3 → AssemblyMatrix →ₗ[ℂ] ℂ)
    (hl : ∀ (i : Fin 3) (D : liftFamilySpan T r a), l i D.val = b.repr D i)
    (f : PlaneRing) :
    scalarPullback (fun i ↦ linearNumerator T a (l i)) f = 0 ↔
      ∀ x ∈ coordinateFamily T r a b, MvPolynomial.eval x f = 0 := by
  constructor
  · intro hf
    rintro x ⟨D, hD, s, rfl⟩
    obtain ⟨c, _hc, hr, hD⟩ := hD
    have hn (i : Fin 3) : MvPolynomial.eval c (linearNumerator T a (l i)) =
        MvPolynomial.eval c r * b.repr D i := by
      rw [eval_linearNumerator_ratio T r a (l i) c hr, ← hD, hl]
    have hx : (fun i ↦ (s / MvPolynomial.eval c r) *
        MvPolynomial.eval c (linearNumerator T a (l i))) =
        s • (fun i ↦ b.repr D i) := by
      funext i
      rw [hn]
      change (s / MvPolynomial.eval c r) * (MvPolynomial.eval c r * b.repr D i) =
        s * b.repr D i
      rw [← mul_assoc, div_mul_cancel₀ _ hr]
    have he := eval_scalarPullback (fun i ↦ linearNumerator T a (l i)) f c
      (s / MvPolynomial.eval c r)
    rw [hf, Polynomial.eval₂_zero, hx] at he
    exact he.symm
  · intro hz
    apply polynomial_zero_on_extended_domain T r a h
    intro c hc hr s
    rw [eval_scalarPullback]
    let D : liftFamilySpan T r a :=
      ⟨assemblyCombination T (fun i ↦ MvPolynomial.eval c (a i) / MvPolynomial.eval c r),
        Submodule.subset_span ⟨c, hc, hr, rfl⟩⟩
    have hD : D.val ∈ representatives T r a := ⟨c, hc, hr, rfl⟩
    apply hz
    refine ⟨D, hD, s * MvPolynomial.eval c r, ?_⟩
    funext i
    change s * MvPolynomial.eval c (linearNumerator T a (l i)) =
      (s * MvPolynomial.eval c r) * b.repr D i
    rw [eval_linearNumerator_ratio T r a (l i) c hr, hl i D, mul_assoc]

/-- The conical coordinate family cannot be covered by two proper polynomial
zero loci. The factors may have arbitrary degree and need not be homogeneous. -/
theorem product_zero_on_family (T : Tensor3 ℂ 4 4 4) (r : Coeff)
    (a : Fin 4 → Coeff) (h : LiftFamilyData T r a)
    (b : Module.Basis (Fin 3) ℂ (liftFamilySpan T r a)) (f g : PlaneRing)
    (hz : ∀ x ∈ coordinateFamily T r a b, MvPolynomial.eval x (f * g) = 0) :
    (∀ x ∈ coordinateFamily T r a b, MvPolynomial.eval x f = 0) ∨
      (∀ x ∈ coordinateFamily T r a b, MvPolynomial.eval x g = 0) := by
  obtain ⟨l, hl⟩ := extend_basis_coordinates (liftFamilySpan T r a) b
  have hpq := (scalarPullback_zero_iff T r a h b l hl (f * g)).mpr hz
  rw [map_mul] at hpq
  rcases mul_eq_zero.mp hpq with hf | hg
  · exact Or.inl ((scalarPullback_zero_iff T r a h b l hl f).mp hf)
  · exact Or.inr ((scalarPullback_zero_iff T r a h b l hl g).mp hg)

/-- Interface for the high-span cofactor argument: an actual rank-two basis,
its conical coordinate family, all coordinate points, zero cofactors on the
family, and the product-vanishing property. No common cofactor divisor is assumed. -/
theorem high_span_interface (T : Tensor3 ℂ 4 4 4) (r : Coeff)
    (a : Fin 4 → Coeff) (h : LiftFamilyData T r a) (hn : ¬ RankTwoSpanning T)
    (hd : 3 ≤ Module.finrank ℂ (liftFamilySpan T r a)) :
    ∃ (b : Module.Basis (Fin 3) ℂ (liftFamilySpan T r a)) (X : Set (Fin 3 → ℂ)),
      X = coordinateFamily T r a b ∧
      (∀ i, (b i).val ∈ representatives T r a ∧ (b i).val.rank = 2) ∧
      (∀ i : Fin 3, Pi.single i 1 ∈ X) ∧
      (∀ x ∈ X,
        (planePolynomial (fun i ↦ (b i).val)).adjugate.map (MvPolynomial.eval x) = 0) ∧
      ∀ f g : PlaneRing, (∀ x ∈ X, MvPolynomial.eval x (f * g) = 0) →
        (∀ x ∈ X, MvPolynomial.eval x f = 0) ∨
          (∀ x ∈ X, MvPolynomial.eval x g = 0) := by
  obtain ⟨b, hb⟩ := exists_representative_basis T r a
    (span_finrank_eq_three T r a h hn hd)
  refine ⟨b, coordinateFamily T r a b, rfl, ?_,
    coordinate_point_mem T r a b hb, adjugate_zero_on_family T r a h b,
    fun f g hz ↦ product_zero_on_family T r a h b f g hz⟩
  intro i
  exact ⟨hb i, representative_rank T r a h (b i).val (hb i)⟩

end Maxrank444.Step1Closure.LiftCofactorFamily
