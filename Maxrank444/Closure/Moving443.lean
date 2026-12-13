module

public import Maxrank444.UpperBound.MaxRank443
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.Polynomial

/-!
# Moving kernels of singular four-by-four pencils

Exact algebra for the primitive-adjugate argument in §1.1 of
`docs/research/step1_omega_pfaffian.md`, audited in Part A §1.
-/

@[expose] public section

namespace Maxrank444

open scoped BigOperators Polynomial

/-- Removing the content of a nonzero vector over a PID gives a primitive vector,
with a polynomial Bezout certificate for primitivity. -/
theorem moving443_primitive_vector {R ι : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Fintype ι] (x : ι → R) (hx : x ≠ 0) :
    ∃ (g : R) (v a : ι → R), g ≠ 0 ∧
      (∀ i, x i = g * v i) ∧ ∑ i, a i * v i = 1 := by
  classical
  let I : Ideal R := Ideal.span (Set.range x)
  let g := Submodule.IsPrincipal.generator I
  have hg : g ≠ 0 := by
    intro hz
    have hI : I = ⊥ := (Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero I).mpr hz
    apply hx
    funext i
    change x i = 0
    have hi : x i ∈ I := Ideal.subset_span (Set.mem_range_self i)
    simpa only [hI, Submodule.mem_bot] using hi
  have hd (i : ι) : g ∣ x i :=
    (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp
      (Ideal.subset_span (Set.mem_range_self i))
  choose v hv using hd
  have hmem : g ∈ Submodule.span R (Set.range x) :=
    Submodule.IsPrincipal.generator_mem I
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hmem
  refine ⟨g, v, a, hg, hv, ?_⟩
  apply mul_left_cancel₀ hg
  calc
    g * (∑ i, a i * v i) = ∑ i, a i * x i := by
      simp only [Finset.mul_sum, hv]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = g := ha
    _ = g * 1 := (mul_one g).symm

/-- A Bezout certificate makes a primitive polynomial line saturated: proportional
polynomial vectors have polynomial, rather than rational-function, multipliers. -/
theorem moving443_primitive_line {R ι : Type*} [CommRing R] [Fintype ι]
    (v a y : ι → R) (ha : ∑ i, a i * v i = 1)
    (h : ∀ i j, v i * y j = v j * y i) (i : ι) :
    y i = v i * (∑ j, a j * y j) := by
  calc
    y i = (∑ j, a j * v j) * y i := by rw [ha, one_mul]
    _ = ∑ j, a j * (v j * y i) := by
      simp only [Finset.sum_mul, mul_assoc]
    _ = ∑ j, a j * (v i * y j) := by
      simp only [h]
    _ = v i * (∑ j, a j * y j) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- Vanishing two-by-two minors over a PID admit a primitive outer-product
factorization. Both primitive factors come with explicit Bezout certificates. -/
theorem moving443_primitive_factorization {R ι κ : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Fintype ι] [Fintype κ]
    (A : Matrix ι κ R) (hA : A ≠ 0)
    (hminor : ∀ i k j l, A i j * A k l = A k j * A i l) :
    ∃ (h : R) (v a : ι → R) (w b : κ → R), h ≠ 0 ∧
      (∀ i j, A i j = h * v i * w j) ∧
      (∑ i, a i * v i = 1) ∧ ∑ j, b j * w j = 1 := by
  classical
  obtain ⟨i₀, j₀, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! hz
    exact hA (by ext i j; exact hz i j)
  have hx : (fun i ↦ A i j₀) ≠ 0 := by
    intro hz
    exact hij (congrFun hz i₀)
  obtain ⟨g, v, a, hg, hv, ha⟩ := moving443_primitive_vector (fun i ↦ A i j₀) hx
  have hrel (i k : ι) (j : κ) : v i * A k j = v k * A i j := by
    apply mul_left_cancel₀ hg
    simpa only [← mul_assoc, ← hv] using hminor i k j₀ j
  let q : κ → R := fun j ↦ ∑ i, a i * A i j
  have hq (i : ι) (j : κ) : A i j = v i * q j :=
    moving443_primitive_line v a (fun i ↦ A i j) ha (fun i k ↦ hrel i k j) i
  have hqne : q ≠ 0 := by
    intro hz
    apply hij
    simp only [hq, hz, Pi.zero_apply, mul_zero]
  obtain ⟨h, w, b, hh, hw, hb⟩ := moving443_primitive_vector q hqne
  refine ⟨h, v, a, w, b, hh, ?_, ha, hb⟩
  intro i j
  rw [hq, hw]
  ring

/-- A singular four-by-four matrix has adjugate of rank at most one.
A nonzero adjugate entry supplies the rank-three minor needed in the proof. -/
theorem moving443_rank_adjugate {K : Type*} [Field K]
    (A : Matrix (Fin 4) (Fin 4) K) (hdet : A.det = 0) : A.adjugate.rank ≤ 1 := by
  by_cases hz : A.adjugate = 0
  · simp only [hz, Matrix.rank_zero, zero_le]
  obtain ⟨i, j, hij⟩ : ∃ i j, A.adjugate i j ≠ 0 := by
    by_contra! h
    exact hz (by ext i j; exact h i j)
  have hm : (A.submatrix j.succAbove i.succAbove).det ≠ 0 := by
    intro hm
    exact hij (by rw [Matrix.adjugate_fin_succ_eq_det_submatrix, hm, mul_zero])
  have hr : 3 ≤ A.rank := by
    have hminor := Matrix.rank_of_det_ne_zero hm
    have hle := Matrix.rank_submatrix_le A j.succAbove i.succAbove
    simpa only [hminor, Fintype.card_fin] using hle
  have hsum := Matrix.rank_add_rank_le_card_of_mul_eq_zero
    (show A * A.adjugate = 0 by rw [Matrix.mul_adjugate, hdet, zero_smul])
  simp only [Fintype.card_fin] at hsum
  omega

/-- The two-by-two adjugate minors vanish as exact polynomial identities,
including at parameter values where the pencil rank drops below three. -/
theorem moving443_polynomial_adjugate_minors
    (P : Matrix (Fin 4) (Fin 4) ℂ[X]) (hdet : P.det = 0)
    (i k j l : Fin 4) :
    P.adjugate i j * P.adjugate k l = P.adjugate k j * P.adjugate i l := by
  apply Polynomial.funext
  intro t
  let e := Polynomial.evalRingHom t
  let A := e.mapMatrix P
  have hd : A.det = 0 := by
    rw [show A = e.mapMatrix P from rfl, ← e.map_det, hdet, map_zero]
  obtain ⟨u, v, huv⟩ := exists_outerProduct_of_matrix_rank_le_one A.adjugate
    (moving443_rank_adjugate A hd)
  have he (i j : Fin 4) : (P.adjugate i j).eval t = A.adjugate i j :=
    congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦ M i j) (e.map_adjugate P)
  simp only [Polynomial.eval_mul, he, huv, Matrix.of_apply]
  ring

/-- Primitive adjugate factorization on an affine chart of the parameter line.
The certificates ensure that neither vector has a common finite zero. -/
theorem moving443_primitive_adjugate_factorization
    (P : Matrix (Fin 4) (Fin 4) ℂ[X]) (hdet : P.det = 0) (hne : P.adjugate ≠ 0) :
    ∃ (h : ℂ[X]) (v a w b : Fin 4 → ℂ[X]), h ≠ 0 ∧
      (∀ i j, P.adjugate i j = h * v i * w j) ∧
      (∑ i, a i * v i = 1) ∧ ∑ j, b j * w j = 1 :=
  moving443_primitive_factorization P.adjugate hne
    (moving443_polynomial_adjugate_minors P hdet)

/-- Replacing a row by the update row removes every other rank-one update
from that cofactor, by elementary determinant-preserving row operations. -/
theorem moving443_det_updateRow_rankOne {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) (u v : ι → R) (k : ι) :
    ((A + Matrix.vecMulVec u v).updateRow k v).det = (A.updateRow k v).det := by
  apply Matrix.det_eq_of_forall_row_eq_smul_add_const
    (fun i ↦ if i = k then 0 else u i) k (by simp)
  intro i j
  by_cases hi : i = k
  · subst i
    simp
  · simp [Matrix.updateRow_apply, hi, Matrix.vecMulVec_apply]

/-- The matrix determinant lemma without an invertibility hypothesis, in row-cofactor form. -/
theorem moving443_det_add_rankOne_sum {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) (u v : ι → R) :
    (A + Matrix.vecMulVec u v).det = A.det + ∑ i, u i * (A.updateRow i v).det := by
  suffices ∀ s : Finset ι, ∀ u : ι → R, (∀ i, i ∉ s → u i = 0) →
      (A + Matrix.vecMulVec u v).det =
        A.det + ∑ i ∈ s, u i * (A.updateRow i v).det by
    exact this Finset.univ u (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro u hu
    have hz : u = 0 := funext (fun i ↦ hu i (by simp))
    simp [hz]
  | @insert i s hi ih =>
    intro u hu
    let u' := Function.update u i 0
    have hs : ∀ k, k ∉ s → u' k = 0 := by
      intro k hk
      by_cases hki : k = i
      · simp [u', hki]
      · simpa [u', hki] using hu k (by simp [hki, hk])
    have hstep : A + Matrix.vecMulVec u v =
        (A + Matrix.vecMulVec u' v).updateRow i (A i + u i • v) := by
      ext k j
      by_cases hki : k = i <;>
        simp [Matrix.updateRow_apply, u', hki, Matrix.vecMulVec_apply]
    have hbase : (A + Matrix.vecMulVec u' v).updateRow i (A i) =
        A + Matrix.vecMulVec u' v := by
      ext k j
      by_cases hki : k = i <;>
        simp [Matrix.updateRow_apply, u', hki, Matrix.vecMulVec_apply]
    have hsum : (∑ k ∈ s, u' k * (A.updateRow k v).det) =
        ∑ k ∈ s, u k * (A.updateRow k v).det := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [show u' k = u k from Function.update_of_ne (ne_of_mem_of_not_mem hk hi) _ _]
    rw [hstep, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
      moving443_det_updateRow_rankOne, hbase, ih u' hs, hsum, Finset.sum_insert hi]
    ring

/-- The row cofactor is the contraction with the corresponding adjugate column. -/
theorem moving443_det_updateRow {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) (v : ι → R) (i : ι) :
    (A.updateRow i v).det = ∑ j, v j * A.adjugate j i := by
  rw [← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec,
    ← Matrix.adjugate_transpose]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

/-- The exact determinant formula for a rank-one update, valid also at singular matrices. -/
theorem moving443_det_add_rankOne {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) (u r : ι → R) (ell : R) :
    (A + ell • Matrix.vecMulVec u r).det =
      A.det + ell * (r ⬝ᵥ A.adjugate.mulVec u) := by
  rw [← Matrix.smul_vecMulVec, moving443_det_add_rankOne_sum]
  simp only [moving443_det_updateRow, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The paper's factored determinant identity, with every factor in the original ring. -/
theorem moving443_det_factored_update {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (P : Matrix ι ι R) (h ell : R)
    (v w u r : ι → R) (hdet : P.det = 0)
    (hfac : ∀ i j, P.adjugate i j = h * v i * w j) :
    (P + ell • Matrix.vecMulVec u r).det =
      ell * h * (r ⬝ᵥ v) * (w ⬝ᵥ u) := by
  rw [moving443_det_add_rankOne, hdet, zero_add]
  simp only [dotProduct, Matrix.mulVec, hfac, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Finitely many nonzero linear conditions on a contraction can be met simultaneously.
The witnesses lie on the explicit curve `(1,t,t²,t³)`. -/
theorem moving443_avoid_hyperplanes {α : Type*} (s : Finset α)
    (f : α → Fin 4 → ℂ) (hf : ∀ x ∈ s, f x ≠ 0) :
    ∃ c : Fin 4 → ℂ, ∀ x ∈ s, ∑ i, c i * f x i ≠ 0 := by
  classical
  let Q (x : α) : ℂ[X] := ∑ i : Fin 4, Polynomial.monomial i.val (f x i)
  have hc (x : α) (i : Fin 4) : (Q x).coeff i.val = f x i := by
    simp [Q, Polynomial.coeff_monomial,
      Finsupp.single_apply, Fin.val_inj]
  have hQ (x : α) (hx : x ∈ s) : Q x ≠ 0 := by
    intro hz
    apply hf x hx
    funext i
    have hi := congrArg (fun p : ℂ[X] ↦ p.coeff i.val) hz
    simpa only [hc, Polynomial.coeff_zero, Pi.zero_apply] using hi
  have hn : (∏ x ∈ s, Q x) ≠ 0 := Finset.prod_ne_zero_iff.mpr hQ
  obtain ⟨t, ht⟩ : ∃ t : ℂ, (∏ x ∈ s, Q x).eval t ≠ 0 := by
    by_contra! hz
    exact hn (Polynomial.funext (fun t ↦ by simpa using hz t))
  refine ⟨fun i ↦ t ^ i.val, ?_⟩
  intro x hx
  rw [Polynomial.eval_prod] at ht
  have hxt := Finset.prod_ne_zero_iff.mp ht x hx
  simpa only [Q, Polynomial.eval_finsetSum, Polynomial.eval_monomial, mul_comm] using hxt

/-- The Bezout certificate rules out every common finite zero of the primitive vector. -/
theorem moving443_primitive_no_common_zero (v a : Fin 4 → ℂ[X])
    (ha : ∑ i, a i * v i = 1) (z : ℂ) :
    (fun i ↦ (v i).eval z) ≠ 0 := by
  intro hz
  have he := congrArg (Polynomial.eval z) ha
  have hv (i : Fin 4) : (v i).eval z = 0 := congrFun hz i
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, hv, mul_zero,
    Finset.sum_const_zero, Polynomial.eval_one] at he
  exact zero_ne_one he

/-- Coprime polynomials with a nonconstant first member have nonzero Wronskian
in characteristic zero. This supplies the finite exceptional set for separability. -/
theorem moving443_wronskian_ne_zero (p q : ℂ[X]) (hp : 0 < p.natDegree)
    (hcop : IsCoprime p q) : p.derivative * q - p * q.derivative ≠ 0 := by
  intro hz
  have heq := sub_eq_zero.mp hz
  have hd : p ∣ p.derivative * q := by
    rw [heq]
    exact dvd_mul_right p q.derivative
  have hder := Polynomial.eq_zero_of_dvd_of_natDegree_lt
    (hcop.dvd_of_dvd_mul_right hd)
    (Polynomial.natDegree_derivative_lt (Nat.ne_of_gt hp))
  exact (Polynomial.derivative_ne_zero.mpr (Nat.ne_of_gt hp)) hder

/-- A coprime pencil of univariate polynomials has separable members avoiding
any prescribed finite zero set and any prescribed finite set of parameters. -/
theorem moving443_separable_combination (p q : ℂ[X]) (hp : 0 < p.natDegree)
    (hcop : IsCoprime p q) (s forbidden : Finset ℂ) :
    ∃ t : ℂ, t ∉ forbidden ∧ (p + Polynomial.C t * q).Separable ∧
      ∀ x ∈ s, (p + Polynomial.C t * q).eval x ≠ 0 := by
  classical
  let W := p.derivative * q - p * q.derivative
  have hW : W ≠ 0 := moving443_wronskian_ne_zero p q hp hcop
  let roots := W.roots.toFinset ∪ s
  let bad := roots.image (fun x ↦ -p.eval x / q.eval x)
  obtain ⟨t, ht⟩ := (bad ∪ forbidden).exists_notMem
  have htb : t ∉ bad := fun h ↦ ht (Finset.mem_union_left _ h)
  have htf : t ∉ forbidden := fun h ↦ ht (Finset.mem_union_right _ h)
  have hav (x : ℂ) (hx : x ∈ roots) : (p + Polynomial.C t * q).eval x ≠ 0 := by
    intro hz
    have heq : p.eval x + t * q.eval x = 0 := by simpa using hz
    have hq : q.eval x ≠ 0 := by
      intro hq
      have hpz : p.eval x = 0 := by simpa [hq] using heq
      have hc := (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ p q).mp hcop x
      simp [Polynomial.aeval_def, hpz, hq] at hc
    apply htb
    refine Finset.mem_image.mpr ⟨x, hx, ?_⟩
    apply (div_eq_iff hq).mpr
    linear_combination -heq
  refine ⟨t, htf, ?_, fun x hx ↦ hav x (Finset.mem_union_right _ hx)⟩
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
  intro x
  by_cases hx : (p + Polynomial.C t * q).eval x ≠ 0
  · exact Or.inl (by simpa [Polynomial.aeval_def] using hx)
  · right
    intro hd
    have heq : p.eval x + t * q.eval x = 0 := by
      simpa using (not_ne_iff.mp hx)
    have hder : p.derivative.eval x + t * q.derivative.eval x = 0 := by
      simpa [Polynomial.aeval_def] using hd
    have hw : W.eval x = 0 := by
      simp only [W, Polynomial.eval_sub, Polynomial.eval_mul]
      linear_combination q.eval x * hder - q.derivative.eval x * heq
    have hxr : x ∈ W.roots.toFinset := by
      simpa only [Multiset.mem_toFinset, Polynomial.mem_roots hW, Polynomial.IsRoot] using hw
    exact hav x (Finset.mem_union_left _ hxr) (not_ne_iff.mp hx)

/-- A primitive system has a constant contraction coprime to any given
nonzero polynomial. Only finitely many hyperplanes must be avoided. -/
theorem moving443_coprime_contraction (v a : Fin 4 → ℂ[X])
    (ha : ∑ i, a i * v i = 1) (p : ℂ[X]) (hp : p ≠ 0) :
    ∃ c : Fin 4 → ℂ, IsCoprime p (∑ i, Polynomial.C (c i) * v i) := by
  classical
  obtain ⟨c, hc⟩ := moving443_avoid_hyperplanes p.roots.toFinset
    (fun x i ↦ (v i).eval x)
    (fun x _ ↦ moving443_primitive_no_common_zero v a ha x)
  refine ⟨c, ?_⟩
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
  intro x
  by_cases hx : p.eval x ≠ 0
  · exact Or.inl (by simpa [Polynomial.aeval_def] using hx)
  · right
    have hxr : x ∈ p.roots.toFinset := by
      simpa only [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot]
        using (not_ne_iff.mp hx)
    simpa [Polynomial.aeval_def] using hc x hxr

/-- A primitive polynomial system has a separable constant contraction of its full degree,
avoiding any prescribed finite set of points. In particular no root is lost at infinity. -/
theorem moving443_separable_contraction (v a : Fin 4 → ℂ[X])
    (ha : ∑ i, a i * v i = 1) (D : ℕ)
    (hbound : ∀ i, (v i).natDegree ≤ D) (hlead : ∃ i, (v i).coeff D ≠ 0)
    (s : Finset ℂ) :
    ∃ c : Fin 4 → ℂ, (∑ i, Polynomial.C (c i) * v i).Separable ∧
      (∑ i, Polynomial.C (c i) * v i).natDegree = D ∧
      ∀ x ∈ s, (∑ i, Polynomial.C (c i) * v i).eval x ≠ 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ := hlead
  let p := v i₀
  have hp : p ≠ 0 := by
    intro hz
    exact hi₀ (by rw [show v i₀ = p from rfl, hz, Polynomial.coeff_zero])
  have hpd : p.natDegree = D :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (hbound i₀) hi₀
  by_cases hD : D = 0
  · have hconst : p = Polynomial.C (p.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (hpd.trans hD)
    have hc0 : p.coeff 0 ≠ 0 := by
      intro hz
      exact hp (by rw [hconst, hz, Polynomial.C_0])
    refine ⟨Pi.single i₀ 1, ?_⟩
    have hid : (∑ i, Polynomial.C ((Pi.single i₀ 1 : Fin 4 → ℂ) i) * v i) = p := by
      simp [Pi.single_apply, apply_ite, p]
    rw [hid]
    refine ⟨?_, hpd, ?_⟩
    · rw [hconst, Polynomial.separable_C]
      exact isUnit_iff_ne_zero.mpr hc0
    · intro x _
      rw [hconst, Polynomial.eval_C]
      exact hc0
  · obtain ⟨c, hcop⟩ := moving443_coprime_contraction v a ha p hp
    let q := ∑ i, Polynomial.C (c i) * v i
    have hqd : q.natDegree ≤ D :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i _ ↦
        (Polynomial.natDegree_C_mul_le (c i) (v i)).trans (hbound i))
    obtain ⟨t, ht, hsep, hav⟩ := moving443_separable_combination p q
      (by rw [hpd]; exact Nat.pos_of_ne_zero hD) hcop s
      {-p.coeff D / q.coeff D}
    have hcoef : (p + Polynomial.C t * q).coeff D ≠ 0 := by
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul]
      intro hz
      by_cases hq : q.coeff D = 0
      · exact hi₀ (by simpa [hq, p] using hz)
      · apply ht
        apply Finset.mem_singleton.mpr
        apply Eq.symm
        apply (div_eq_iff hq).mpr
        linear_combination -hz
    have hdeg : (p + Polynomial.C t * q).natDegree = D :=
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
        ((Polynomial.natDegree_add_le _ _).trans (max_le (hbound i₀)
          ((Polynomial.natDegree_C_mul_le t q).trans hqd))) hcoef
    let c' (i : Fin 4) := (if i = i₀ then 1 else 0) + t * c i
    have hid : (∑ i, Polynomial.C (c' i) * v i) = p + Polynomial.C t * q := by
      simp [c', p, q, Polynomial.C_add, Polynomial.C_mul, add_mul,
        Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, apply_ite]
    exact ⟨c', hid ▸ hsep, hid ▸ hdeg, hid ▸ hav⟩

/-- The primitive adjugate factors are actual polynomial right and left kernel vectors. -/
theorem moving443_kernels_of_adjugate_factorization {R ι : Type*} [CommRing R]
    [IsDomain R] [Fintype ι] [DecidableEq ι] (P : Matrix ι ι R) (h : R)
    (v a w b : ι → R) (hh : h ≠ 0) (hdet : P.det = 0)
    (hfac : ∀ i j, P.adjugate i j = h * v i * w j)
    (ha : ∑ i, a i * v i = 1) (hb : ∑ i, b i * w i = 1) :
    P.mulVec v = 0 ∧ Matrix.vecMul w P = 0 := by
  have hv : v ≠ 0 := by
    intro hz
    simp [hz] at ha
  have hw : w ≠ 0 := by
    intro hz
    simp [hz] at hb
  have hf : P.adjugate = h • Matrix.vecMulVec v w := by
    ext i j
    simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, mul_assoc]
      using hfac i j
  have hr := Matrix.mul_adjugate P
  rw [hf, Matrix.mul_smul, Matrix.mul_vecMulVec, hdet, zero_smul] at hr
  have hl := Matrix.adjugate_mul P
  rw [hf, Matrix.smul_mul, Matrix.vecMulVec_mul, hdet, zero_smul] at hl
  exact ⟨(Matrix.vecMulVec_eq_zero.mp ((smul_eq_zero.mp hr).resolve_left hh)).resolve_right hw,
    (Matrix.vecMulVec_eq_zero.mp ((smul_eq_zero.mp hl).resolve_left hh)).resolve_left hv⟩

/-- Avoiding the roots of a nonzero complex polynomial is an exact coprimality test. -/
theorem moving443_coprime_of_avoids_roots (p q : ℂ[X]) (hp : p ≠ 0)
    (hav : ∀ x ∈ p.roots.toFinset, q.eval x ≠ 0) : IsCoprime p q := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ p q).mpr
  intro x
  by_cases hx : p.eval x ≠ 0
  · exact Or.inl (by simpa [Polynomial.aeval_def] using hx)
  · right
    have hxr : x ∈ p.roots.toFinset := by
      simpa only [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot]
        using (not_ne_iff.mp hx)
    simpa [Polynomial.aeval_def] using hav x hxr

/-- Two primitive systems have full-degree separable contractions with pairwise
disjoint zeros, also disjoint from a given separable scalar factor. A further
linear form makes the entire determinant product separable. -/
theorem moving443_separable_factor_choices (h : ℂ[X]) (hsep : h.Separable)
    (v a w b : Fin 4 → ℂ[X]) (ha : ∑ i, a i * v i = 1)
    (hb : ∑ i, b i * w i = 1) (Dv Dw : ℕ)
    (hvbound : ∀ i, (v i).natDegree ≤ Dv) (hvlead : ∃ i, (v i).coeff Dv ≠ 0)
    (hwbound : ∀ i, (w i).natDegree ≤ Dw) (hwlead : ∃ i, (w i).coeff Dw ≠ 0) :
    ∃ (r u : Fin 4 → ℂ) (z : ℂ),
      let F := (Polynomial.X - Polynomial.C z) * h *
        (∑ i, Polynomial.C (r i) * v i) * (∑ i, Polynomial.C (u i) * w i)
      F.Separable ∧ F.natDegree = 1 + h.natDegree + Dv + Dw := by
  classical
  obtain ⟨r, hpsep, hpd, hpav⟩ := moving443_separable_contraction v a ha Dv
    hvbound hvlead h.roots.toFinset
  let p := ∑ i, Polynomial.C (r i) * v i
  obtain ⟨u, hqsep, hqd, hqav⟩ := moving443_separable_contraction w b hb Dw
    hwbound hwlead (h.roots.toFinset ∪ p.roots.toFinset)
  let q := ∑ i, Polynomial.C (u i) * w i
  have hhp : IsCoprime h p := moving443_coprime_of_avoids_roots h p hsep.ne_zero hpav
  have hhq : IsCoprime h q := moving443_coprime_of_avoids_roots h q hsep.ne_zero
    (fun x hx ↦ hqav x (Finset.mem_union_left _ hx))
  have hpq : IsCoprime p q := moving443_coprime_of_avoids_roots p q hpsep.ne_zero
    (fun x hx ↦ hqav x (Finset.mem_union_right _ hx))
  let L := h * p * q
  have hL : L.Separable := (hsep.mul hpsep hhp).mul hqsep (hhq.mul_left hpq)
  obtain ⟨z, hz⟩ := L.roots.toFinset.exists_notMem
  have hLz : L.eval z ≠ 0 := by
    intro he
    apply hz
    simpa only [Multiset.mem_toFinset, Polynomial.mem_roots hL.ne_zero, Polynomial.IsRoot]
      using he
  have hcop : IsCoprime (Polynomial.X - Polynomial.C z) L := by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
    intro x
    by_cases hx : x = z
    · subst x
      exact Or.inr (by simpa [Polynomial.aeval_def] using hLz)
    · exact Or.inl (by simpa [Polynomial.aeval_def] using sub_ne_zero.mpr hx)
  have hLd : L.natDegree = h.natDegree + Dv + Dw := by
    rw [show L = h * p * q from rfl,
      Polynomial.natDegree_mul (mul_ne_zero hsep.ne_zero hpsep.ne_zero) hqsep.ne_zero,
      Polynomial.natDegree_mul hsep.ne_zero hpsep.ne_zero, hpd, hqd]
  refine ⟨r, u, z, ?_, ?_⟩
  · simpa only [L, p, q, mul_assoc] using
      (Polynomial.separable_X_sub_C.mul hL hcop)
  · change ((Polynomial.X - Polynomial.C z) * h * p * q).natDegree = _
    rw [show (Polynomial.X - Polynomial.C z) * h * p * q =
        (Polynomial.X - Polynomial.C z) * L by simp only [L, mul_assoc],
      Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z) hL.ne_zero,
      Polynomial.natDegree_X_sub_C, hLd]
    omega

/-- Assemble the primitive factors into a genuine constant rank-one perturbation.
The determinant is separable and its degree is computed exactly. -/
theorem moving443_separable_perturbation
    (P : Matrix (Fin 4) (Fin 4) ℂ[X]) (h : ℂ[X]) (hdet : P.det = 0)
    (v a w b : Fin 4 → ℂ[X]) (hsep : h.Separable)
    (hfac : ∀ i j, P.adjugate i j = h * v i * w j)
    (ha : ∑ i, a i * v i = 1) (hb : ∑ i, b i * w i = 1) (Dv Dw : ℕ)
    (hvbound : ∀ i, (v i).natDegree ≤ Dv) (hvlead : ∃ i, (v i).coeff Dv ≠ 0)
    (hwbound : ∀ i, (w i).natDegree ≤ Dw) (hwlead : ∃ i, (w i).coeff Dw ≠ 0) :
    ∃ (u r : Fin 4 → ℂ) (z : ℂ),
      let Q := P + (Polynomial.X - Polynomial.C z) •
        Matrix.vecMulVec (fun i ↦ Polynomial.C (u i)) (fun i ↦ Polynomial.C (r i))
      Q.det.Separable ∧ Q.det.natDegree = 1 + h.natDegree + Dv + Dw := by
  obtain ⟨r, u, z, hchoices⟩ := moving443_separable_factor_choices h hsep v a w b
    ha hb Dv Dw hvbound hvlead hwbound hwlead
  have hu : w ⬝ᵥ (fun i ↦ Polynomial.C (u i)) = ∑ i, Polynomial.C (u i) * w i := by
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  have heq := moving443_det_factored_update P h (Polynomial.X - Polynomial.C z)
    v w (fun i ↦ Polynomial.C (u i)) (fun i ↦ Polynomial.C (r i)) hdet hfac
  rw [hu] at heq
  refine ⟨u, r, z, ?_⟩
  dsimp only
  rw [heq]
  exact hchoices

/-- Every primitive vector has a maximal component degree with a nonzero leading coefficient. -/
theorem moving443_degree_frame (v a : Fin 4 → ℂ[X]) (ha : ∑ i, a i * v i = 1) :
    ∃ D : ℕ, (∀ i, (v i).natDegree ≤ D) ∧ ∃ i, (v i).coeff D ≠ 0 := by
  classical
  let s := Finset.univ.filter (fun i ↦ v i ≠ 0)
  have hs : s.Nonempty := by
    by_contra! hz
    have hv (i : Fin 4) : v i = 0 := by
      by_contra hi
      have his : i ∈ s := by simp [s, hi]
      simp [hz] at his
    simp [hv] at ha
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s (fun j ↦ (v j).natDegree) hs
  have hiv : v i ≠ 0 := (Finset.mem_filter.mp hi).2
  refine ⟨(v i).natDegree, ?_, i, ?_⟩
  · intro j
    by_cases hj : v j = 0
    · simp [hj]
    · exact hmax j (by simp [s, hj])
  · simpa only [Polynomial.coeff_natDegree, ne_eq, Polynomial.leadingCoeff_eq_zero] using hiv

/-- The cubic adjugate degree bounds the sum of the scalar and primitive-vector degrees. -/
theorem moving443_factor_degree_budget (P : Matrix (Fin 4) (Fin 4) ℂ[X])
    (h : ℂ[X]) (v w : Fin 4 → ℂ[X]) (hh : h ≠ 0)
    (hfac : ∀ i j, P.adjugate i j = h * v i * w j)
    (hcubic : ∀ i j, (P.adjugate i j).natDegree ≤ 3) (Dv Dw : ℕ)
    (hvbound : ∀ i, (v i).natDegree ≤ Dv) (hvlead : ∃ i, (v i).coeff Dv ≠ 0)
    (hwbound : ∀ i, (w i).natDegree ≤ Dw) (hwlead : ∃ i, (w i).coeff Dw ≠ 0) :
    h.natDegree + Dv + Dw ≤ 3 := by
  obtain ⟨i, hi⟩ := hvlead
  obtain ⟨j, hj⟩ := hwlead
  have hv : v i ≠ 0 := by
    intro hz
    exact hi (by rw [hz, Polynomial.coeff_zero])
  have hw : w j ≠ 0 := by
    intro hz
    exact hj (by rw [hz, Polynomial.coeff_zero])
  have hvi := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (hvbound i) hi
  have hwj := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (hwbound j) hj
  have hd := hcubic i j
  rwa [hfac, Polynomial.natDegree_mul (mul_ne_zero hh hv) hw,
    Polynomial.natDegree_mul hh hv, hvi, hwj] at hd

/-- Every nonzero scalar polynomial of degree at most one is separable. -/
theorem moving443_separable_scalar (h : ℂ[X]) (hh : h ≠ 0) (hd : h.natDegree ≤ 1) :
    h.Separable := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with hzero | hone
  · have hc : h = Polynomial.C (h.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hzero
    have hn : h.coeff 0 ≠ 0 := by
      intro hz
      exact hh (by rw [hc, hz, Polynomial.C_0])
    rw [hc, Polynomial.separable_C]
    exact isUnit_iff_ne_zero.mpr hn
  · obtain ⟨a, ha, b, heq⟩ := Polynomial.natDegree_eq_one.mp hone
    rw [← heq]
    change IsCoprime _ _
    refine ⟨0, Polynomial.C a⁻¹, ?_⟩
    simp [← Polynomial.C_mul, ha]

/-- The moving degree budget forces a separable scalar factor and produces a
square-free determinant of degree three or four. Its homogeneous quartic therefore
also has no repeated root at infinity. -/
theorem moving443_separable_perturbation_of_positive_degrees
    (P : Matrix (Fin 4) (Fin 4) ℂ[X]) (h : ℂ[X]) (hdet : P.det = 0) (hh : h ≠ 0)
    (v a w b : Fin 4 → ℂ[X])
    (hfac : ∀ i j, P.adjugate i j = h * v i * w j)
    (ha : ∑ i, a i * v i = 1) (hb : ∑ i, b i * w i = 1) (Dv Dw : ℕ)
    (hvbound : ∀ i, (v i).natDegree ≤ Dv) (hvlead : ∃ i, (v i).coeff Dv ≠ 0)
    (hwbound : ∀ i, (w i).natDegree ≤ Dw) (hwlead : ∃ i, (w i).coeff Dw ≠ 0)
    (hvpos : 0 < Dv) (hwpos : 0 < Dw)
    (hcubic : ∀ i j, (P.adjugate i j).natDegree ≤ 3) :
    ∃ (u r : Fin 4 → ℂ) (z : ℂ),
      let Q := P + (Polynomial.X - Polynomial.C z) •
        Matrix.vecMulVec (fun i ↦ Polynomial.C (u i)) (fun i ↦ Polynomial.C (r i))
      Q.det.Separable ∧ 3 ≤ Q.det.natDegree ∧ Q.det.natDegree ≤ 4 := by
  have hbudget := moving443_factor_degree_budget P h v w hh hfac hcubic Dv Dw
    hvbound hvlead hwbound hwlead
  have hsmall : h.natDegree ≤ 1 := by omega
  obtain ⟨u, r, z, hsep, hdeg⟩ := moving443_separable_perturbation P h hdet v a w b
    (moving443_separable_scalar h hh hsmall) hfac ha hb Dv Dw
    hvbound hvlead hwbound hwlead
  refine ⟨u, r, z, hsep, ?_, ?_⟩ <;> omega

/-- A constant polynomial kernel vector is a common kernel vector of the two slices. -/
theorem moving443_constant_polynomial_kernel (B C : Matrix (Fin 4) (Fin 4) ℂ)
    (z : Fin 4 → ℂ)
    (hk : (Polynomial.C.mapMatrix B + (Polynomial.X : ℂ[X]) • Polynomial.C.mapMatrix C).mulVec
      (fun i ↦ Polynomial.C (z i)) = 0) : B.mulVec z = 0 ∧ C.mulVec z = 0 := by
  have hev (t : ℂ) : (B + t • C).mulVec z = 0 := by
    ext i
    have hi := congrArg (fun f : Fin 4 → ℂ[X] ↦ (f i).eval t) hk
    simpa only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      Pi.zero_apply, Polynomial.eval_zero] using hi
  have hB : B.mulVec z = 0 := by simpa only [zero_smul, add_zero] using hev 0
  have hBC : (B + C).mulVec z = 0 := by simpa only [one_smul] using hev 1
  rw [Matrix.add_mulVec, hB, zero_add] at hBC
  exact ⟨hB, hBC⟩

/-- In the absence of a common kernel, a primitive polynomial right kernel has positive degree. -/
theorem moving443_right_kernel_degree_pos (B C : Matrix (Fin 4) (Fin 4) ℂ)
    (hn : ¬ HasCommonKernel443 B C) (v a : Fin 4 → ℂ[X])
    (ha : ∑ i, a i * v i = 1)
    (hk : (Polynomial.C.mapMatrix B + (Polynomial.X : ℂ[X]) • Polynomial.C.mapMatrix C).mulVec v = 0)
    (D : ℕ) (hd : ∀ i, (v i).natDegree ≤ D) : 0 < D := by
  by_contra hpos
  have hD : D = 0 := by omega
  let z : Fin 4 → ℂ := fun i ↦ (v i).coeff 0
  have hv : v = fun i ↦ Polynomial.C (z i) := by
    funext i
    exact Polynomial.eq_C_of_natDegree_le_zero (hD ▸ hd i)
  have hz : z ≠ 0 := by
    intro hz
    have hvzero : v = 0 := by
      rw [hv]
      ext i
      simp only [hz, Pi.zero_apply, Polynomial.C_0]
    simp [hvzero] at ha
  obtain ⟨hB, hC⟩ := moving443_constant_polynomial_kernel B C z (by simpa only [hv] using hk)
  exact hn (Or.inl ⟨z, hz, hB, hC⟩)

/-- The left primitive kernel degree is positive for the same reason, after transposition. -/
theorem moving443_left_kernel_degree_pos (B C : Matrix (Fin 4) (Fin 4) ℂ)
    (hn : ¬ HasCommonKernel443 B C) (w b : Fin 4 → ℂ[X])
    (hb : ∑ i, b i * w i = 1)
    (hk : Matrix.vecMul w
      (Polynomial.C.mapMatrix B + (Polynomial.X : ℂ[X]) • Polynomial.C.mapMatrix C) = 0)
    (D : ℕ) (hd : ∀ i, (w i).natDegree ≤ D) : 0 < D := by
  have hn' : ¬ HasCommonKernel443 B.transpose C.transpose := by
    intro h
    apply hn
    rcases h with ⟨z, hz, hB, hC⟩ | ⟨z, hz, hB, hC⟩
    · exact Or.inr ⟨z, hz, by simpa only [Matrix.mulVec_transpose] using hB,
        by simpa only [Matrix.mulVec_transpose] using hC⟩
    · exact Or.inl ⟨z, hz, by simpa only [Matrix.vecMul_transpose] using hB,
        by simpa only [Matrix.vecMul_transpose] using hC⟩
  have hk' : (Polynomial.C.mapMatrix B.transpose +
      (Polynomial.X : ℂ[X]) • Polynomial.C.mapMatrix C.transpose).mulVec w = 0 := by
    change (Polynomial.C.mapMatrix B +
      (Polynomial.X : ℂ[X]) • Polynomial.C.mapMatrix C).transpose.mulVec w = 0
    rw [Matrix.mulVec_transpose]
    exact hk
  exact moving443_right_kernel_degree_pos B.transpose C.transpose hn' w b hb hk' D hd

/-- Each cofactor of a four-by-four linear pencil has degree at most three. -/
theorem moving443_adjugate_degree_bound (B C : Matrix (Fin 4) (Fin 4) ℂ)
    (i j : Fin 4) :
    ((Polynomial.C.mapMatrix B + (Polynomial.X : ℂ[X]) •
      Polynomial.C.mapMatrix C).adjugate i j).natDegree ≤ 3 := by
  let P := Polynomial.C.mapMatrix B + (Polynomial.X : ℂ[X]) • Polynomial.C.mapMatrix C
  change (P.adjugate i j).natDegree ≤ 3
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  have hsign : (-1 : ℂ[X]) ^ (j.val + i.val) = Polynomial.C ((-1 : ℂ) ^ (j.val + i.val)) := by
    simp
  rw [hsign]
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  have heq : P.submatrix j.succAbove i.succAbove =
      (Polynomial.X : ℂ[X]) • (C.submatrix j.succAbove i.succAbove).map Polynomial.C +
        (B.submatrix j.succAbove i.succAbove).map Polynomial.C := by
    ext k l
    simp only [P, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, add_comm]
  rw [heq]
  exact Polynomial.natDegree_det_X_add_C_le _ _

/-- A rank-three matrix has nonzero adjugate, as seen in its exact rank normal form. -/
theorem moving443_adjugate_ne_zero_of_rank_three (B : Matrix (Fin 4) (Fin 4) ℂ)
    (hB : B.rank = 3) : B.adjugate ≠ 0 := by
  intro hz
  obtain ⟨L, W, _, _, hn⟩ := exists_rankThree_normal_form443 B hB
  have he : (L * B * W).adjugate = 0 := by
    rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, hz,
      Matrix.zero_mul, Matrix.mul_zero]
  rw [hn] at he
  let D := Matrix.diagonal (Fin.lastCases 0 (fun _ : Fin 3 ↦ (1 : ℂ)))
  have hm : D.submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hentry := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ ↦ A 3 3) he
  change D.adjugate 3 3 = 0 at hentry
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, hm, Matrix.det_one] at hentry
  norm_num at hentry

/-- The primitive-adjugate and square-free-perturbation construction for a
singular pencil whose constant member already has rank three. This concludes
the algebraic construction before simultaneous diagonal factor extraction. -/
theorem moving443_squarefree_perturbation_of_rank_three
    (B C : Matrix (Fin 4) (Fin 4) ℂ)
    (hsing : ∀ s t : ℂ, (s • B + t • C).det = 0)
    (hB : B.rank = 3) (hn : ¬ HasCommonKernel443 B C) :
    let P := Polynomial.C.mapMatrix B + (Polynomial.X : ℂ[X]) • Polynomial.C.mapMatrix C
    ∃ (u r : Fin 4 → ℂ) (z : ℂ),
      let Q := P + (Polynomial.X - Polynomial.C z) •
        Matrix.vecMulVec (fun i ↦ Polynomial.C (u i)) (fun i ↦ Polynomial.C (r i))
      Q.det.Separable ∧ 3 ≤ Q.det.natDegree ∧ Q.det.natDegree ≤ 4 := by
  let P := Polynomial.C.mapMatrix B + (Polynomial.X : ℂ[X]) • Polynomial.C.mapMatrix C
  have hev (t : ℂ) : (Polynomial.evalRingHom t).mapMatrix P = B + t • C := by
    ext i j
    simp only [P, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hdet : P.det = 0 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_zero, ← Polynomial.coe_evalRingHom, (Polynomial.evalRingHom t).map_det, hev]
    simpa only [one_smul] using hsing 1 t
  have hne : P.adjugate ≠ 0 := by
    intro hz
    have he := (Polynomial.evalRingHom (0 : ℂ)).map_adjugate P
    rw [hz, map_zero, hev, zero_smul, add_zero] at he
    exact moving443_adjugate_ne_zero_of_rank_three B hB he.symm
  obtain ⟨h, v, a, w, b, hh, hfac, ha, hb⟩ :=
    moving443_primitive_adjugate_factorization P hdet hne
  obtain ⟨Dv, hvbound, hvlead⟩ := moving443_degree_frame v a ha
  obtain ⟨Dw, hwbound, hwlead⟩ := moving443_degree_frame w b hb
  obtain ⟨hvr, hwl⟩ := moving443_kernels_of_adjugate_factorization P h v a w b
    hh hdet hfac ha hb
  have hvpos := moving443_right_kernel_degree_pos B C hn v a ha hvr Dv hvbound
  have hwpos := moving443_left_kernel_degree_pos B C hn w b hb hwl Dw hwbound
  exact moving443_separable_perturbation_of_positive_degrees P h hdet hh v a w b
    hfac ha hb Dv Dw hvbound hvlead hwbound hwlead hvpos hwpos
    (moving443_adjugate_degree_bound B C)

/-- A finite projective root of a regular pencil gives an exact characteristic root
of the adjugate quotient. This is the algebraic transport toward diagonal factors. -/
theorem moving443_charpoly_root_of_pencil_root
    (B C : Matrix (Fin 4) (Fin 4) ℂ) (t x : ℂ)
    (ht : (B + t • C).det ≠ 0) (hx : (B + x • C).det = 0) (htx : t ≠ x) :
    Polynomial.IsRoot ((B + t • C).adjugate * C).charpoly
      ((B + t • C).det / (t - x)) := by
  let M := B + t • C
  let lam := M.det / (t - x)
  have hlam : lam * (t - x) = M.det := div_mul_cancel₀ _ (sub_ne_zero.mpr htx)
  have hm : M * (lam • 1 - M.adjugate * C) = lam • (B + x • C) := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
    ext i j
    simp only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    linear_combination C i j * hlam
  have hd := congrArg Matrix.det hm
  rw [Matrix.det_mul, Matrix.det_smul, hx, mul_zero] at hd
  have hz : (lam • 1 - M.adjugate * C).det = 0 :=
    (mul_eq_zero.mp hd).resolve_left ht
  change ((M.adjugate * C).charpoly).eval lam = 0
  rw [Matrix.eval_charpoly]
  simpa only [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal] using hz

end Maxrank444
