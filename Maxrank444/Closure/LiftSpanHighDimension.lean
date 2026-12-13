module

public import Maxrank444.Closure.Step1Pfaffian
public import Maxrank444.Closure.CommutingCentralReduction
public import Maxrank444.Closure.FixedLiftRationalSelection
public import Maxrank444.Closure.Step3Quadratic
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The high-dimensional span of rational rank-two lifts

Exact linear-algebra and secant reductions for §6.2 Three and Four of
`docs/research/step1_omega_pfaffian.md`, with audit patches P6 and P7.
All helpers are in a namespace specific to this reduction.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step1Closure.LiftSpanHighDimension

open scoped BigOperators Matrix
open CommutingCentralReduction

abbrev Coeff := MvPolynomial (Fin 4) ℂ

/-- The actual representatives, retaining the specified denominator domain. -/
def representatives (T : Tensor3 ℂ 4 4 4) (r : Coeff) (a : Fin 4 → Coeff) :
    Set AssemblyMatrix :=
  {B | ∃ c : AssemblyVector,
    AssemblyCyclic (assemblyCombination T c) ∧ MvPolynomial.eval c r ≠ 0 ∧
      B = assemblyCombination T (fun i ↦ MvPolynomial.eval c (a i) /
        MvPolynomial.eval c r)}

/-- Every representative is a genuine rank-two matrix. -/
theorem representative_rank (T : Tensor3 ℂ 4 4 4) (r : Coeff) (a : Fin 4 → Coeff)
    (h : LiftFamilyData T r a) (B : AssemblyMatrix) (hB : B ∈ representatives T r a) :
    B.rank = 2 := by
  obtain ⟨c, hc, hr, rfl⟩ := hB
  exact (h.2 c hc hr).1

/-- The lift span lies inside the original four-dimensional slice space. -/
theorem span_le_sliceSpace (T : Tensor3 ℂ 4 4 4) (r : Coeff) (a : Fin 4 → Coeff) :
    liftFamilySpan T r a ≤ LinearMap.range (combination T) := by
  apply Submodule.span_le.mpr
  rintro B ⟨c, _hc, _hr, hB⟩
  exact ⟨(fun i ↦ MvPolynomial.eval c (a i) / MvPolynomial.eval c r), hB.symm⟩

theorem span_finrank_le_four (T : Tensor3 ℂ 4 4 4) (r : Coeff)
    (a : Fin 4 → Coeff) : Module.finrank ℂ (liftFamilySpan T r a) ≤ 4 := by
  exact (Submodule.finrank_mono (span_le_sliceSpace T r a)).trans
    ((combination T).finrank_range_le.trans_eq (by simp))

/-- Four dimensions supply four actual representatives, rather than limits of
rank-two matrices. Their span is the whole original slice space. -/
theorem rankTwoSpanning_of_four_le (T : Tensor3 ℂ 4 4 4) (r : Coeff)
    (a : Fin 4 → Coeff) (h : LiftFamilyData T r a)
    (hd : 4 ≤ Module.finrank ℂ (liftFamilySpan T r a)) : RankTwoSpanning T := by
  classical
  have hdim : Module.finrank ℂ (liftFamilySpan T r a) = 4 :=
    le_antisymm (span_finrank_le_four T r a) hd
  have hspace : liftFamilySpan T r a = LinearMap.range (combination T) :=
    Submodule.eq_of_le_of_finrank_le (span_le_sliceSpace T r a)
      (((combination T).finrank_range_le.trans_eq (by simp)).trans hd)
  obtain ⟨s, hs, hspan, hi⟩ := exists_linearIndependent ℂ (representatives T r a)
  let : Fintype s := FiniteDimensional.fintypeBasisIndex (Module.Basis.span hi)
  have hcard : Fintype.card s = 4 := by
    have hc := finrank_span_eq_card hi
    rw [Subtype.range_coe] at hc
    change Submodule.span ℂ s = liftFamilySpan T r a at hspan
    rw [hspan, hdim] at hc
    exact hc.symm
  let e : Fin 4 ≃ s := Fintype.equivOfCardEq (by simpa using hcard.symm)
  let B : Tensor3 ℂ 4 4 4 := fun k ↦ (e k).val
  have hrange : Set.range B = s := by
    ext X
    constructor
    · rintro ⟨k, rfl⟩
      exact (e k).property
    · intro hX
      obtain ⟨k, hk⟩ := e.surjective ⟨X, hX⟩
      exact ⟨k, congrArg Subtype.val hk⟩
  refine ⟨B, fun k ↦ (representative_rank T r a h (B k) (hs (e k).property)).le, ?_⟩
  intro k
  rw [hrange, hspan]
  change T k ∈ liftFamilySpan T r a
  rw [hspace, ← combination_single T k]
  exact LinearMap.mem_range_self (combination T) _

/-- Once the four-generator case is excluded, the high-dimensional case is
exactly a three-dimensional vector space. -/
theorem span_finrank_eq_three (T : Tensor3 ℂ 4 4 4) (r : Coeff)
    (a : Fin 4 → Coeff) (h : LiftFamilyData T r a) (hn : ¬ RankTwoSpanning T)
    (hd : 3 ≤ Module.finrank ℂ (liftFamilySpan T r a)) :
    Module.finrank ℂ (liftFamilySpan T r a) = 3 := by
  have hlt : Module.finrank ℂ (liftFamilySpan T r a) < 4 := by
    by_contra! hge
    exact hn (rankTwoSpanning_of_four_le T r a h hge)
  omega

/-- Standingness makes the four slice coordinates faithful, including at the
zero matrix. This uses the rank-zero part of the small-slice exclusion. -/
theorem combination_injective (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T) :
    Function.Injective (combination T) := by
  intro b c hbc
  by_contra hne
  apply hT.2.1
  refine ⟨0, b - c, sub_ne_zero.mpr hne, ?_⟩
  change (combination T (b - c)).rank ≤ 1
  rw [map_sub, hbc, sub_self]
  simp

theorem sliceSpace_finrank (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T) :
    Module.finrank ℂ (LinearMap.range (combination T)) = 4 := by
  simpa using LinearMap.finrank_range_of_inj (combination_injective T hT)

/-- A nonzero determinant would be precisely the regular rank-two pencil
excluded by audit patch P6. This statement holds for arbitrary rank-two slices. -/
theorem rank_two_secant_singular (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (b c : AssemblyVector) (hb : (assemblyCombination T b).rank = 2)
    (hc : (assemblyCombination T c).rank = 2) (s t : ℂ) :
    (s • assemblyCombination T b + t • assemblyCombination T c).det = 0 := by
  have hdet (d : AssemblyVector) (hd : (assemblyCombination T d).rank = 2) :
      (assemblyCombination T d).det = 0 := by
    by_contra hn
    have hr := Matrix.rank_of_det_ne_zero hn
    rw [hd] at hr
    norm_num at hr
  by_cases hs : s = 0
  · simp [hs, hdet c hc]
  by_cases ht : t = 0
  · simp [ht, hdet b hb]
  have hsb : assemblyCombination T (s • b) = s • assemblyCombination T b :=
    (combination T).map_smul s b
  have htc : assemblyCombination T (t • c) = t • assemblyCombination T c :=
    (combination T).map_smul t c
  by_contra hn
  apply hT.2.2
  apply gap_step3RankTwoPairDiagonalizable
  refine ⟨s • b, t • c, ?_, ?_, ?_⟩
  · rw [hsb, Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero hs), hb]
  · rw [htc, Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero ht), hc]
  · simpa only [hsb, htc] using hn

/-- Every projective secant of the actual family is singular, with no generic
rank assumption on the plane it spans (audit patch P7). -/
theorem representative_secants_singular (T : Tensor3 ℂ 4 4 4) (r : Coeff)
    (a : Fin 4 → Coeff) (hT : AssemblyStanding T) (h : LiftFamilyData T r a)
    (B C : AssemblyMatrix) (hB : B ∈ representatives T r a)
    (hC : C ∈ representatives T r a) (s t : ℂ) : (s • B + t • C).det = 0 := by
  have hb := representative_rank T r a h B hB
  have hc := representative_rank T r a h C hC
  obtain ⟨b, _, _, rfl⟩ := hB
  obtain ⟨c, _, _, rfl⟩ := hC
  exact rank_two_secant_singular T hT _ _ hb hc s t

/-- A three-plane avoiding the identity is a complement to the identity line
inside the slice space. -/
theorem span_sup_identity (T : Tensor3 ℂ 4 4 4) (r : Coeff) (a : Fin 4 → Coeff)
    (hT : AssemblyStanding T) (hd : Module.finrank ℂ (liftFamilySpan T r a) = 3)
    (hI : (1 : AssemblyMatrix) ∉ liftFamilySpan T r a) :
    liftFamilySpan T r a ⊔ Submodule.span ℂ {1} =
      LinearMap.range (combination T) := by
  have hunit : (1 : AssemblyMatrix) ∈ LinearMap.range (combination T) := by
    rw [← hT.1, ← combination_single T 0]
    exact LinearMap.mem_range_self _ _
  have hle : liftFamilySpan T r a ⊔ Submodule.span ℂ {1} ≤
      LinearMap.range (combination T) :=
    sup_le (span_le_sliceSpace T r a) (Submodule.span_le.mpr (by simpa using hunit))
  apply Submodule.eq_of_le_of_finrank_le hle
  rw [sliceSpace_finrank T hT, Submodule.finrank_sup_span_singleton hI, hd]

/-- The decomposition used in §6.2 is available for every slice combination. -/
theorem combination_eq_scalar_add_span (T : Tensor3 ℂ 4 4 4) (r : Coeff)
    (a : Fin 4 → Coeff) (hT : AssemblyStanding T)
    (hd : Module.finrank ℂ (liftFamilySpan T r a) = 3)
    (hI : (1 : AssemblyMatrix) ∉ liftFamilySpan T r a) (c : AssemblyVector) :
    ∃ (d : ℂ) (D : AssemblyMatrix), D ∈ liftFamilySpan T r a ∧
      assemblyCombination T c = d • 1 + D := by
  have hc : combination T c ∈ liftFamilySpan T r a ⊔ Submodule.span ℂ {1} := by
    rw [span_sup_identity T r a hT hd hI]
    exact LinearMap.mem_range_self _ _
  obtain ⟨D, hD, E, hE, hDE⟩ := Submodule.mem_sup.mp hc
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hE
  exact ⟨d, D, hD, hDE.symm.trans (add_comm _ _)⟩

/-- Audit P7's generic-rank-at-most-two branch is impossible: subtracting the
identity coefficient from a cyclic member would leave rank at most two. -/
theorem exists_rank_ge_three (T : Tensor3 ℂ 4 4 4) (r : Coeff)
    (a : Fin 4 → Coeff) (hT : AssemblyStanding T) (h : LiftFamilyData T r a)
    (hd : Module.finrank ℂ (liftFamilySpan T r a) = 3) :
    ∃ D ∈ liftFamilySpan T r a, 3 ≤ D.rank := by
  by_contra! hn
  have hlow : ∀ D ∈ liftFamilySpan T r a, D.rank ≤ 2 := fun D hD ↦ by
    have hh := hn D hD
    omega
  have hI : (1 : AssemblyMatrix) ∉ liftFamilySpan T r a := by
    intro hmem
    have hh := hlow 1 hmem
    norm_num at hh
  obtain ⟨c, hc, _hr⟩ := h.1
  obtain ⟨d, D, hD, hM⟩ := combination_eq_scalar_add_span T r a hT hd hI c
  have hshift := FixedLiftRationalSelection.cyclic_shift_rank_ge_three _ hc d
  rw [hM, add_sub_cancel_left] at hshift
  have hh := hlow D hD
  omega

/-- Once the determinant extension is established, the surviving generic rank
is exactly three, with an actual member witnessing it. -/
theorem exists_rank_three_of_singular_span (T : Tensor3 ℂ 4 4 4) (r : Coeff)
    (a : Fin 4 → Coeff) (hT : AssemblyStanding T) (h : LiftFamilyData T r a)
    (hd : Module.finrank ℂ (liftFamilySpan T r a) = 3)
    (hsing : ∀ D ∈ liftFamilySpan T r a, D.det = 0) :
    ∃ D ∈ liftFamilySpan T r a, D.rank = 3 := by
  obtain ⟨D, hD, hr⟩ := exists_rank_ge_three T r a hT h hd
  have hne : D.rank ≠ 4 := by
    intro he
    have hu : IsUnit D := Matrix.mulVec_surjective_iff_isUnit.mp
      (Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using he))
    exact ((Matrix.isUnit_iff_isUnit_det D).mp hu).ne_zero (hsing D hD)
  have hle : D.rank ≤ 4 := D.rank_le_card_width
  exact ⟨D, hD, by omega⟩

/-- The common-right-null-vector conclusion of the adjugate argument gives
exactly a forbidden small slice in the original coordinates. -/
theorem smallSlice_of_common_right_null (T : Tensor3 ℂ 4 4 4) (r : Coeff)
    (a : Fin 4 → Coeff) (hT : AssemblyStanding T)
    (hd : Module.finrank ℂ (liftFamilySpan T r a) = 3)
    (hI : (1 : AssemblyMatrix) ∉ liftFamilySpan T r a)
    (v : AssemblyVector) (hv : v ≠ 0)
    (hnull : ∀ D ∈ liftFamilySpan T r a, D.mulVec v = 0) : AssemblySmallSlice T := by
  have hslice (k : Fin 4) : ∃ d : ℂ, (T k).mulVec v = d • v := by
    obtain ⟨d, D, hD, he⟩ :=
      combination_eq_scalar_add_span T r a hT hd hI (Pi.single k 1)
    change combination T (Pi.single k 1) = d • 1 + D at he
    rw [combination_single] at he
    exact ⟨d, by rw [he, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, hnull D hD, add_zero]⟩
  choose d hd using hslice
  exact smallSlice_of_right_eigenvector T v hv d hd

/-- The common-left-null-vector alternative gives the other small slice. -/
theorem smallSlice_of_common_left_null (T : Tensor3 ℂ 4 4 4) (r : Coeff)
    (a : Fin 4 → Coeff) (hT : AssemblyStanding T)
    (hd : Module.finrank ℂ (liftFamilySpan T r a) = 3)
    (hI : (1 : AssemblyMatrix) ∉ liftFamilySpan T r a)
    (v : AssemblyVector) (hv : v ≠ 0)
    (hnull : ∀ D ∈ liftFamilySpan T r a, Matrix.vecMul v D = 0) : AssemblySmallSlice T := by
  have hslice (k : Fin 4) : ∃ d : ℂ, Matrix.vecMul v (T k) = d • v := by
    obtain ⟨d, D, hD, he⟩ :=
      combination_eq_scalar_add_span T r a hT hd hI (Pi.single k 1)
    change combination T (Pi.single k 1) = d • 1 + D at he
    rw [combination_single] at he
    exact ⟨d, by rw [he, Matrix.vecMul_add, Matrix.vecMul_smul,
      Matrix.vecMul_one, hnull D hD, add_zero]⟩
  choose d hd using hslice
  exact smallSlice_of_left_eigenvector T v hv d hd

/-- Polynomial continuation from a nonempty ordinary open set of coefficients.
Restriction to an affine line reduces it to the exact univariate root bound. -/
theorem polynomial_continuation (U : Set AssemblyVector) (ho : IsOpen U)
    (hne : U.Nonempty) (p : Coeff)
    (hz : ∀ c ∈ U, MvPolynomial.eval c p = 0) : p = 0 := by
  obtain ⟨c₀, hc₀⟩ := hne
  apply MvPolynomial.funext
  intro c
  let e : Coeff →+* Polynomial ℂ :=
    MvPolynomial.eval₂Hom Polynomial.C
      (fun i ↦ Polynomial.C (c₀ i) + Polynomial.X * Polynomial.C (c i - c₀ i))
  let f : ℂ → AssemblyVector := fun t ↦ c₀ + t • (c - c₀)
  have he (q : Coeff) (t : ℂ) : Polynomial.eval t (e q) = MvPolynomial.eval (f t) q := by
    induction q using MvPolynomial.induction_on with
    | C z => simp only [e, MvPolynomial.eval₂Hom_C, Polynomial.eval_C, MvPolynomial.eval_C]
    | add q q' hq hq' => simp only [map_add, Polynomial.eval_add, hq, hq']
    | mul_X q i hq =>
      rw [map_mul, Polynomial.eval_mul, hq, MvPolynomial.eval_mul, MvPolynomial.eval_X]
      exact congrArg (fun z : ℂ ↦ MvPolynomial.eval (f t) q * z)
        (show Polynomial.eval t (e (MvPolynomial.X i)) = f t i from by
          simp only [e, MvPolynomial.eval₂Hom_X', Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X]
          rfl)
  have hf : Continuous f := by fun_prop
  have hS : {t : ℂ | f t ∈ U} ∈ nhds 0 :=
    hf.continuousAt.preimage_mem_nhds (ho.mem_nhds (by simpa [f] using hc₀))
  have hp : e p = 0 := Polynomial.eq_zero_of_infinite_isRoot (e p)
    ((infinite_of_mem_nhds (0 : ℂ) hS).mono (fun t ht ↦ (he p t).trans (hz _ ht)))
  have hh := he p 1
  simpa [hp, f] using hh.symm

/-- The given family domain contains a nonempty ordinary open set. A fixed
cyclic vector at its witness gives one frame determinant throughout that open. -/
theorem domain_contains_open (T : Tensor3 ℂ 4 4 4) (r : Coeff) (a : Fin 4 → Coeff)
    (h : LiftFamilyData T r a) :
    ∃ U : Set AssemblyVector, IsOpen U ∧ U.Nonempty ∧
      ∀ c ∈ U, AssemblyCyclic (assemblyCombination T c) ∧ MvPolynomial.eval c r ≠ 0 := by
  obtain ⟨c₀, ⟨x, hx⟩, hr⟩ := h.1
  let U : Set AssemblyVector := {c | (frame (assemblyCombination T c) x).det ≠ 0 ∧
    MvPolynomial.eval c r ≠ 0}
  have hcont : Continuous (fun c ↦ (frame (assemblyCombination T c) x).det) :=
    ((continuous_frame x).comp (continuous_combination T)).matrix_det
  have ho : IsOpen U :=
    (isOpen_ne.preimage hcont).inter (isOpen_ne.preimage (continuous_polynomial r))
  have hframe : (frame (assemblyCombination T c₀) x).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (frame_isUnit _ _ hx)).ne_zero
  refine ⟨U, ho, ⟨c₀, hframe, hr⟩, ?_⟩
  rintro c ⟨hdet, hrc⟩
  exact ⟨⟨x, Matrix.linearIndependent_col_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))⟩, hrc⟩

/-- The numerator polynomials have no polynomial zero divisors on the family
domain. This is the finite-cover form of irreducibility used in §6.2. -/
theorem product_zero_on_domain (T : Tensor3 ℂ 4 4 4) (r : Coeff)
    (a : Fin 4 → Coeff) (h : LiftFamilyData T r a) (p q : Coeff)
    (hz : ∀ c, AssemblyCyclic (assemblyCombination T c) → MvPolynomial.eval c r ≠ 0 →
      MvPolynomial.eval c p * MvPolynomial.eval c q = 0) : p = 0 ∨ q = 0 := by
  obtain ⟨U, ho, hne, hU⟩ := domain_contains_open T r a h
  exact mul_eq_zero.mp (polynomial_continuation U ho hne (p * q)
    (fun c hc ↦ by simpa only [map_mul] using hz c (hU c hc).1 (hU c hc).2))

/-- Pull back a linear test after clearing the common denominator. -/
def linearNumerator (T : Tensor3 ℂ 4 4 4) (a : Fin 4 → Coeff)
    (l : AssemblyMatrix →ₗ[ℂ] ℂ) : Coeff :=
  ∑ k, a k * MvPolynomial.C (l (T k))

theorem eval_linearNumerator (T : Tensor3 ℂ 4 4 4) (a : Fin 4 → Coeff)
    (l : AssemblyMatrix →ₗ[ℂ] ℂ) (c : AssemblyVector) :
    MvPolynomial.eval c (linearNumerator T a l) =
      l (combination T (fun i ↦ MvPolynomial.eval c (a i))) := by
  change MvPolynomial.eval c (linearNumerator T a l) =
    l (assemblyCombination T (fun i ↦ MvPolynomial.eval c (a i)))
  simp [linearNumerator, assemblyCombination]

theorem eval_linearNumerator_ratio (T : Tensor3 ℂ 4 4 4) (r : Coeff)
    (a : Fin 4 → Coeff) (l : AssemblyMatrix →ₗ[ℂ] ℂ) (c : AssemblyVector)
    (hr : MvPolynomial.eval c r ≠ 0) :
    MvPolynomial.eval c (linearNumerator T a l) = MvPolynomial.eval c r *
      l (assemblyCombination T (fun i ↦ MvPolynomial.eval c (a i) /
        MvPolynomial.eval c r)) := by
  have he : (fun i ↦ MvPolynomial.eval c (a i)) = MvPolynomial.eval c r •
      (fun i ↦ MvPolynomial.eval c (a i) / MvPolynomial.eval c r) := by
    ext i
    change MvPolynomial.eval c (a i) =
      MvPolynomial.eval c r * (MvPolynomial.eval c (a i) / MvPolynomial.eval c r)
    exact (mul_div_cancel₀ _ hr).symm
  rw [eval_linearNumerator, he, map_smul, map_smul]
  rfl

/-- A finite union of linear zero loci covering the rational family has a
member containing its entire span. No assertion about a plane curve is needed. -/
theorem finite_linear_cover {ι : Type*} [Fintype ι]
    (T : Tensor3 ℂ 4 4 4) (r : Coeff) (a : Fin 4 → Coeff) (h : LiftFamilyData T r a)
    (l : ι → AssemblyMatrix →ₗ[ℂ] ℂ)
    (hcover : ∀ B ∈ representatives T r a, ∃ i, l i B = 0) :
    ∃ i, ∀ D ∈ liftFamilySpan T r a, l i D = 0 := by
  classical
  obtain ⟨U, ho, hne, hU⟩ := domain_contains_open T r a h
  have hp : (∏ i, linearNumerator T a (l i)) = 0 := by
    apply polynomial_continuation U ho hne
    intro c hc
    obtain ⟨hcyc, hr⟩ := hU c hc
    let B := assemblyCombination T (fun i ↦ MvPolynomial.eval c (a i) /
      MvPolynomial.eval c r)
    obtain ⟨i, hi⟩ := hcover B ⟨c, hcyc, hr, rfl⟩
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [eval_linearNumerator_ratio T r a (l i) c hr, hi, mul_zero]
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hp
  refine ⟨i, ?_⟩
  have hle : liftFamilySpan T r a ≤ (l i).ker := by
    apply Submodule.span_le.mpr
    intro B hB
    obtain ⟨c, _hc, hr, rfl⟩ := hB
    apply LinearMap.mem_ker.mpr
    have he := eval_linearNumerator_ratio T r a (l i) c hr
    rw [hi, map_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hr
  exact fun D hD ↦ LinearMap.mem_ker.mp (hle hD)

/-- Adapt a basis of a three-plane to any two independent specified members. -/
theorem basis_with_pair (H : Submodule ℂ AssemblyMatrix)
    (hd : Module.finrank ℂ H = 3) (B A : H)
    (hi : LinearIndependent ℂ ![B, A]) :
    ∃ b : Module.Basis (Fin 3) ℂ H, b 1 = B ∧ b 2 = A := by
  obtain ⟨X, hX⟩ := exists_linearIndependent_cons_of_lt_finrank hi (by omega)
  have hs : Submodule.span ℂ (Set.range (Fin.cons X ![B, A])) = ⊤ :=
    hX.span_eq_top_of_card_eq_finrank' (by simpa using hd.symm)
  refine ⟨Module.Basis.mk hX hs.ge, ?_, ?_⟩
  · rw [Module.Basis.mk_apply]
    rfl
  · rw [Module.Basis.mk_apply]
    rfl

/-- Coordinates on a subspace can be tested by ambient linear forms. -/
theorem extend_basis_coordinates (H : Submodule ℂ AssemblyMatrix)
    (b : Module.Basis (Fin 3) ℂ H) :
    ∃ l : Fin 3 → AssemblyMatrix →ₗ[ℂ] ℂ,
      ∀ (i : Fin 3) (D : H), l i D.val = b.repr D i := by
  have hext (i : Fin 3) := (b.coord i).exists_extend
  choose l hl using hext
  exact ⟨l, fun i D ↦ LinearMap.congr_fun (hl i) D⟩

theorem eval_pencil_determinant (A X : AssemblyMatrix) (t : ℂ) :
    (((Polynomial.X : Polynomial ℂ) • A.map Polynomial.C +
      X.map Polynomial.C).det).eval t = (t • A + X).det := by
  change (Polynomial.evalRingHom t) _ = _
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]

/-- The singular secants force determinant vanishing on the entire three-plane.
An invertible point would leave only finitely many directions modulo one fixed
representative; the finite linear cover theorem excludes that possibility. -/
theorem span_singular (T : Tensor3 ℂ 4 4 4) (r : Coeff) (a : Fin 4 → Coeff)
    (hT : AssemblyStanding T) (h : LiftFamilyData T r a)
    (hd : Module.finrank ℂ (liftFamilySpan T r a) = 3) :
    ∀ D ∈ liftFamilySpan T r a, D.det = 0 := by
  classical
  intro A hA
  by_contra hAdet
  let H := liftFamilySpan T r a
  obtain ⟨c₀, hc₀, hr₀⟩ := h.1
  let B := assemblyCombination T (fun i ↦ MvPolynomial.eval c₀ (a i) /
    MvPolynomial.eval c₀ r)
  have hB : B ∈ representatives T r a := ⟨c₀, hc₀, hr₀, rfl⟩
  have hBH : B ∈ H := Submodule.subset_span hB
  have hBrank := representative_rank T r a h B hB
  have hBzero : B ≠ 0 := by
    intro hz
    simp [hz] at hBrank
  have hBdet : B.det = 0 := by
    by_contra hn
    have hh := Matrix.rank_of_det_ne_zero hn
    rw [hBrank] at hh
    norm_num at hh
  let BB : H := ⟨B, hBH⟩
  let AA : H := ⟨A, hA⟩
  have hi : LinearIndependent ℂ ![BB, AA] := by
    apply (LinearIndependent.pair_iff'
      (show BB ≠ 0 from fun hz ↦ hBzero (congrArg Subtype.val hz))).mpr
    intro t ht
    apply hAdet
    have hh := congrArg (fun D : H ↦ D.val.det) ht
    have hh' : (t • B).det = A.det := hh
    rw [Matrix.det_smul, hBdet, mul_zero] at hh'
    exact hh'.symm
  obtain ⟨b, hb₁, hb₂⟩ := basis_with_pair H hd BB AA hi
  obtain ⟨l, hl⟩ := extend_basis_coordinates H b
  let X := (b 0).val
  have hcoord (i j : Fin 3) : l i (b j).val = if j = i then 1 else 0 := by
    rw [hl]
    exact b.repr_self_apply j i
  have hrepr (D : H) : D.val = l 0 D.val • X + l 1 D.val • B + l 2 D.val • A := by
    have hh := congrArg Subtype.val (b.sum_repr D)
    rw [Fin.sum_univ_three] at hh
    simp only [Submodule.coe_add, Submodule.coe_smul, ← hl, hb₁, hb₂] at hh
    exact hh.symm
  have hzero (D : H) (hD : D.val ∈ representatives T r a) :
      (l 0 D.val • X + l 2 D.val • A).det = 0 := by
    have hh := representative_secants_singular T r a hT h B D.val hB hD (-(l 1 D.val)) 1
    have he : -(l 1 D.val) • B + D.val = l 0 D.val • X + l 2 D.val • A := by
      calc
        _ = -(l 1 D.val) • B +
            (l 0 D.val • X + l 1 D.val • B + l 2 D.val • A) :=
          congrArg (fun Z : AssemblyMatrix ↦ -(l 1 D.val) • B + Z) (hrepr D)
        _ = _ := by rw [neg_smul]; abel
    simpa only [one_smul, he] using hh
  let p : Polynomial ℂ :=
    ((Polynomial.X : Polynomial ℂ) • A.map Polynomial.C + X.map Polynomial.C).det
  have hp : p ≠ 0 := by
    intro hz
    have hh := Polynomial.coeff_det_X_add_C_card A X
    change p.coeff 4 = A.det at hh
    rw [hz, Polynomial.coeff_zero] at hh
    exact hAdet hh.symm
  have heval (t : ℂ) : p.eval t = (t • A + X).det := eval_pencil_determinant A X t
  let I := {z : ℂ // z ∈ p.roots.toFinset}
  let L : Option I → AssemblyMatrix →ₗ[ℂ] ℂ :=
    fun i ↦ match i with
      | none => l 0
      | some z => l 2 - z.val • l 0
  have hcover : ∀ D ∈ representatives T r a, ∃ i, L i D = 0 := by
    intro D hD
    let DD : H := ⟨D, Submodule.subset_span hD⟩
    by_cases hβ : l 0 D = 0
    · exact ⟨none, hβ⟩
    let t := l 2 D / l 0 D
    have he : t • A + X = (l 0 D)⁻¹ • (l 0 D • X + l 2 D • A) := by
      simp [t, smul_add, smul_smul, hβ, div_eq_mul_inv, mul_comm, add_comm]
    have ht : p.IsRoot t := by
      change p.eval t = 0
      rw [heval, he, Matrix.det_smul, hzero DD hD, mul_zero]
    have hroot : t ∈ p.roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr ht)
    refine ⟨some ⟨t, hroot⟩, ?_⟩
    change l 2 D - t * l 0 D = 0
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hβ).symm
  obtain ⟨i, hi⟩ := finite_linear_cover T r a h L hcover
  cases i with
  | none =>
    have hh := hi (b 0).val (b 0).property
    change l 0 (b 0).val = 0 at hh
    rw [hcoord] at hh
    norm_num at hh
  | some z =>
    have hh := hi (b 2).val (b 2).property
    change l 2 (b 2).val - z.val * l 0 (b 2).val = 0 at hh
    rw [hcoord, hcoord] at hh
    norm_num at hh

/-- The high-dimensional hypotheses reduce unconditionally to a singular
three-plane complementary to the identity, with an actual rank-three member.
This packages the secant argument and both generic-rank branches of audit P7. -/
theorem high_span_structure (T : Tensor3 ℂ 4 4 4) (r : Coeff) (a : Fin 4 → Coeff)
    (hT : AssemblyStanding T) (h : LiftFamilyData T r a) (hn : ¬ RankTwoSpanning T)
    (hd : 3 ≤ Module.finrank ℂ (liftFamilySpan T r a)) :
    Module.finrank ℂ (liftFamilySpan T r a) = 3 ∧
      (1 : AssemblyMatrix) ∉ liftFamilySpan T r a ∧
      liftFamilySpan T r a ⊔ Submodule.span ℂ {1} = LinearMap.range (combination T) ∧
      (∀ D ∈ liftFamilySpan T r a, D.det = 0) ∧
      ∃ D ∈ liftFamilySpan T r a, D.rank = 3 := by
  have hd₃ := span_finrank_eq_three T r a h hn hd
  have hsing := span_singular T r a hT h hd₃
  have hI : (1 : AssemblyMatrix) ∉ liftFamilySpan T r a := by
    intro hmem
    have hh := hsing 1 hmem
    exact one_ne_zero (by simpa only [Matrix.det_one] using hh)
  exact ⟨hd₃, hI, span_sup_identity T r a hT hd₃ hI, hsing,
    exists_rank_three_of_singular_span T r a hT h hd₃ hsing⟩

end Maxrank444.Step1Closure.LiftSpanHighDimension
