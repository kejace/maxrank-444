module

public import Maxrank444.Closure.LiftSpanHighDimension
public import Maxrank444.Closure.Moving443
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Cofactors of a singular three-plane

The adjugate argument of §6.2 of `docs/research/step1_omega_pfaffian.md`,
with the generic-rank distinction in audit Part B, patch P7.
The common divisor of degree at least two is an explicit hypothesis below;
vanishing on a nonlinear curve does not by itself supply its formal certificate.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step1Closure.LiftSpanCofactor

open scoped BigOperators Matrix

/-- Gcd primitivity suffices for saturation of a polynomial line. In several
variables a Bezout identity would be an unnecessarily strong hypothesis. -/
theorem primitive_line_saturated {R ι : Type*} [CommRing R] [IsDomain R]
    [NormalizedGCDMonoid R] [Fintype ι]
    (v y : ι → R) (hv : v ≠ 0) (hg : Finset.univ.gcd v = 1)
    (hminor : ∀ i j, v i * y j = v j * y i) :
    ∃ q : R, ∀ i, y i = v i * q := by
  classical
  obtain ⟨p, hp⟩ : ∃ p, v p ≠ 0 := by
    by_contra! hz
    exact hv (funext hz)
  have hd : v p ∣ Finset.univ.gcd (fun i ↦ v i * y p) := by
    apply Finset.dvd_gcd
    intro i _
    rw [hminor i p]
    exact dvd_mul_right _ _
  have ha := Finset.gcd_mul_right' Finset.univ v (y p)
  have hd' : v p ∣ y p := by
    have hh := hd.trans ha.dvd
    simpa only [hg, one_mul] using hh
  obtain ⟨q, hq⟩ := hd'
  refine ⟨q, fun i ↦ ?_⟩
  apply mul_left_cancel₀ hp
  calc
    v p * y i = v i * y p := (hminor i p).symm
    _ = v p * (v i * q) := by rw [hq]; ring

/-- A rank-one matrix over a gcd domain has polynomial outer-product factors.
Unlike the univariate version, this uses gcd primitivity, not Bezout primitivity. -/
theorem outer_product_of_minors {R ι κ : Type*} [CommRing R] [IsDomain R]
    [NormalizedGCDMonoid R] [Fintype ι]
    (A : Matrix ι κ R) (hne : A ≠ 0)
    (hminor : ∀ i k j l, A i j * A k l = A k j * A i l) :
    ∃ (v : ι → R) (w : κ → R), A = Matrix.vecMulVec v w := by
  classical
  obtain ⟨i₀, j₀, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! hz
    exact hne (by ext i j; exact hz i j)
  let g := Finset.univ.gcd (fun i ↦ A i j₀)
  have hg : g ≠ 0 := Finset.gcd_ne_zero_iff.mpr ⟨i₀, Finset.mem_univ _, hij⟩
  obtain ⟨v, hv, hprim⟩ := Finset.extract_gcd (fun i ↦ A i j₀)
    (show (Finset.univ : Finset ι).Nonempty from ⟨i₀, Finset.mem_univ _⟩)
  have hcol (i : ι) : A i j₀ = g * v i := hv i (Finset.mem_univ _)
  have hvne : v ≠ 0 := by
    intro hz
    exact hij (by rw [hcol, hz, Pi.zero_apply, mul_zero])
  have hrel (j : κ) (i k : ι) : v i * A k j = v k * A i j := by
    apply mul_left_cancel₀ hg
    simpa only [← mul_assoc, ← hcol] using hminor i k j₀ j
  have hsat (j : κ) : ∃ q : R, ∀ i, A i j = v i * q :=
    primitive_line_saturated v (fun i ↦ A i j) hvne hprim (hrel j)
  choose w hw using hsat
  exact ⟨v, w, by ext i j; exact hw j i⟩

/-- An outer product of polynomials of total degree at most one has a constant
side. This degree argument does not assume that quadratic zeros are linear. -/
theorem constant_side_of_linear_product {σ ι κ : Type*}
    (v : ι → MvPolynomial σ ℂ) (w : κ → MvPolynomial σ ℂ)
    (hdegree : ∀ i j, (v i * w j).totalDegree ≤ 1) :
    (∀ i, v i = MvPolynomial.C ((v i).coeff 0)) ∨
      (∀ j, w j = MvPolynomial.C ((w j).coeff 0)) := by
  classical
  by_cases hv : ∀ i, (v i).totalDegree = 0
  · exact Or.inl (fun i ↦ MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (hv i))
  right
  obtain ⟨i, hi⟩ := not_forall.mp hv
  have hvne : v i ≠ 0 := by
    intro hz
    exact hi (by rw [hz, MvPolynomial.totalDegree_zero])
  intro j
  apply MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
  by_cases hw : w j = 0
  · rw [hw, MvPolynomial.totalDegree_zero]
  · have hd := hdegree i j
    rw [MvPolynomial.totalDegree_mul_of_isDomain hvne hw] at hd
    omega

/-- Every nonzero polynomial rank-one matrix with affine-linear entries has
a constant nonzero column factor or a constant nonzero row factor. -/
theorem linear_matrix_constant_side {σ : Type*}
    (Q : Matrix (Fin 4) (Fin 4) (MvPolynomial σ ℂ)) (hne : Q ≠ 0)
    (hminor : ∀ i k j l, Q i j * Q k l = Q k j * Q i l)
    (hdegree : ∀ i j, (Q i j).totalDegree ≤ 1) :
    (∃ (v : AssemblyVector) (w : Fin 4 → MvPolynomial σ ℂ), v ≠ 0 ∧ w ≠ 0 ∧
      Q = Matrix.vecMulVec (fun i ↦ MvPolynomial.C (v i)) w) ∨
    (∃ (v : Fin 4 → MvPolynomial σ ℂ) (w : AssemblyVector), v ≠ 0 ∧ w ≠ 0 ∧
      Q = Matrix.vecMulVec v (fun j ↦ MvPolynomial.C (w j))) := by
  classical
  let : NormalizedGCDMonoid (MvPolynomial σ ℂ) := Classical.arbitrary _
  obtain ⟨v, w, hQ⟩ := outer_product_of_minors Q hne hminor
  have hnonzero : v ≠ 0 ∧ w ≠ 0 := by
    constructor
    · intro hz
      exact hne (by simp [hQ, hz])
    · intro hz
      exact hne (by simp [hQ, hz])
  have hdeg (i j : Fin 4) : (v i * w j).totalDegree ≤ 1 := by
    simpa only [hQ, Matrix.vecMulVec_apply] using hdegree i j
  rcases constant_side_of_linear_product v w hdeg with hv | hw
  · left
    refine ⟨fun i ↦ (v i).coeff 0, w, ?_, hnonzero.2, ?_⟩
    · intro hz
      apply hnonzero.1
      funext i
      rw [hv i, congrFun hz i, Pi.zero_apply, MvPolynomial.C_0]
      rfl
    · exact hQ.trans (congrArg (fun z ↦ Matrix.vecMulVec z w) (funext hv))
  · right
    refine ⟨v, fun j ↦ (w j).coeff 0, hnonzero.1, ?_, ?_⟩
    · intro hz
      apply hnonzero.2
      funext j
      rw [hw j, congrFun hz j, Pi.zero_apply, MvPolynomial.C_0]
      rfl
    · exact hQ.trans (congrArg (Matrix.vecMulVec v) (funext hw))

/-- The adjugate minors vanish over the multivariate coordinate ring, including
at all specializations of rank at most two. -/
theorem adjugate_minors {σ : Type*}
    (P : Matrix (Fin 4) (Fin 4) (MvPolynomial σ ℂ)) (hdet : P.det = 0)
    (i k j l : Fin 4) :
    P.adjugate i j * P.adjugate k l = P.adjugate k j * P.adjugate i l := by
  apply MvPolynomial.funext
  intro x
  let e := MvPolynomial.eval x
  let A := e.mapMatrix P
  have hd : A.det = 0 := by
    rw [show A = e.mapMatrix P from rfl, ← e.map_det, hdet, map_zero]
  obtain ⟨u, v, huv⟩ := exists_outerProduct_of_matrix_rank_le_one A.adjugate
    (moving443_rank_adjugate A hd)
  have he (i j : Fin 4) : e (P.adjugate i j) = A.adjugate i j :=
    congrArg (fun M : AssemblyMatrix ↦ M i j) (e.map_adjugate P)
  change e _ = e _
  simp only [map_mul, he, huv, Matrix.of_apply]
  ring

/-- A common factor of degree at least two leaves an affine-linear quotient
of the cubic cofactor matrix. No homogeneity assumption is needed here. -/
theorem cofactor_quotient_linear {σ : Type*}
    (P Q : Matrix (Fin 4) (Fin 4) (MvPolynomial σ ℂ)) (g : MvPolynomial σ ℂ)
    (hg : 2 ≤ g.totalDegree) (hfac : ∀ i j, P.adjugate i j = g * Q i j)
    (hcubic : ∀ i j, (P.adjugate i j).totalDegree ≤ 3) :
    ∀ i j, (Q i j).totalDegree ≤ 1 := by
  have hgne : g ≠ 0 := by
    intro hz
    simp [hz] at hg
  intro i j
  by_cases hQ : Q i j = 0
  · simp [hQ]
  · have hd := hcubic i j
    rw [hfac, MvPolynomial.totalDegree_mul_of_isDomain hgne hQ] at hd
    omega

/-- Outer-product factors of a nonzero adjugate are actual polynomial kernel
vectors. Gcd primitivity is needed only to construct them, not to cancel them. -/
theorem kernels_of_factorization {R : Type*} [CommRing R] [IsDomain R]
    (P : Matrix (Fin 4) (Fin 4) R) (g : R) (v w : Fin 4 → R)
    (hg : g ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (hdet : P.det = 0)
    (hfac : P.adjugate = g • Matrix.vecMulVec v w) :
    P.mulVec v = 0 ∧ Matrix.vecMul w P = 0 := by
  have hr := Matrix.mul_adjugate P
  rw [hfac, Matrix.mul_smul, Matrix.mul_vecMulVec, hdet, zero_smul] at hr
  have hl := Matrix.adjugate_mul P
  rw [hfac, Matrix.smul_mul, Matrix.vecMulVec_mul, hdet, zero_smul] at hl
  exact ⟨(Matrix.vecMulVec_eq_zero.mp ((smul_eq_zero.mp hr).resolve_left hg)).resolve_right hw,
    (Matrix.vecMulVec_eq_zero.mp ((smul_eq_zero.mp hl).resolve_left hg)).resolve_left hv⟩

/-- The algebraic conclusion of §6.2 Three, conditional only on its stated
common divisor. The divisor need not be irreducible or homogeneous. -/
theorem constant_kernel_of_common_factor {σ : Type*}
    (P : Matrix (Fin 4) (Fin 4) (MvPolynomial σ ℂ))
    (hdet : P.det = 0) (hne : P.adjugate ≠ 0)
    (hcubic : ∀ i j, (P.adjugate i j).totalDegree ≤ 3)
    (g : MvPolynomial σ ℂ) (hg : 2 ≤ g.totalDegree)
    (hdiv : ∀ i j, g ∣ P.adjugate i j) :
    (∃ v : AssemblyVector, v ≠ 0 ∧
      P.mulVec (fun i ↦ MvPolynomial.C (v i)) = 0) ∨
    (∃ w : AssemblyVector, w ≠ 0 ∧
      Matrix.vecMul (fun j ↦ MvPolynomial.C (w j)) P = 0) := by
  classical
  have hgne : g ≠ 0 := by
    intro hz
    simp [hz] at hg
  choose Q hQ using hdiv
  have hQne : Q ≠ 0 := by
    intro hz
    apply hne
    apply Matrix.ext
    intro i j
    rw [hQ, hz]
    exact mul_zero _
  have hminor (i k j l : Fin 4) : Q i j * Q k l = Q k j * Q i l := by
    apply mul_left_cancel₀ (mul_ne_zero hgne hgne)
    have hh := adjugate_minors P hdet i k j l
    simp only [hQ] at hh
    convert hh using 1 <;> ring
  have hdegree := cofactor_quotient_linear P Q g hg hQ hcubic
  have hcast (v : AssemblyVector) (hv : v ≠ 0) :
      (fun i ↦ (MvPolynomial.C (v i) : MvPolynomial σ ℂ)) ≠ 0 := by
    intro hz
    apply hv
    funext i
    have hi := congrArg (MvPolynomial.eval (fun _ : σ ↦ (0 : ℂ))) (congrFun hz i)
    simpa only [MvPolynomial.eval_C, Pi.zero_apply, map_zero] using hi
  have hfac : P.adjugate = g • Q := by
    apply Matrix.ext
    intro i j
    exact hQ i j
  rcases linear_matrix_constant_side Q hQne hminor hdegree with
      ⟨v, w, hv, hw, he⟩ | ⟨v, w, hv, hw, he⟩
  · exact Or.inl ⟨v, hv, (kernels_of_factorization P g _ w hgne
      (hcast v hv) hw hdet (hfac.trans (congrArg (fun M ↦ g • M) he))).1⟩
  · exact Or.inr ⟨w, hw, (kernels_of_factorization P g v _ hgne
      hv (hcast w hw) hdet (hfac.trans (congrArg (fun M ↦ g • M) he))).2⟩

abbrev PlaneRing := MvPolynomial (Fin 3) ℂ

/-- The universal matrix on three specified generators. -/
def planePolynomial (B : Fin 3 → AssemblyMatrix) : Matrix (Fin 4) (Fin 4) PlaneRing :=
  fun i j ↦ ∑ k, MvPolynomial.C (B k i j) * MvPolynomial.X k

theorem eval_planePolynomial (B : Fin 3 → AssemblyMatrix) (x : Fin 3 → ℂ) :
    (planePolynomial B).map (MvPolynomial.eval x) = ∑ k, x k • B k := by
  apply Matrix.ext
  intro i j
  simp [planePolynomial, Matrix.map_apply, mul_comm]

/-- Evaluating in basis coordinates recovers the specified member of the plane. -/
theorem eval_planePolynomial_basis (H : Submodule ℂ AssemblyMatrix)
    (b : Module.Basis (Fin 3) ℂ H) (D : H) :
    (planePolynomial (fun k ↦ (b k).val)).map (MvPolynomial.eval (b.repr D)) = D.val := by
  rw [eval_planePolynomial]
  exact congrArg Subtype.val (b.sum_repr D)

theorem planePolynomial_entry_degree (B : Fin 3 → AssemblyMatrix) (i j : Fin 4) :
    ((planePolynomial B) i j).totalDegree ≤ 1 := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro k _
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

/-- Determinants of matrices of linear forms have the expected total-degree bound. -/
theorem determinant_degree_bound {σ : Type*} {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℂ))
    (hA : ∀ i j, (A i j).totalDegree ≤ 1) : A.det.totalDegree ≤ n := by
  classical
  rw [Matrix.det_apply]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro p _
  have hp : (∏ i, A (p i) i).totalDegree ≤ n := by
    apply (MvPolynomial.totalDegree_finsetProd _ _).trans
    calc
      ∑ i, (A (p i) i).totalDegree ≤ ∑ _ : Fin n, 1 :=
        Finset.sum_le_sum (fun i _ ↦ hA (p i) i)
      _ = n := by simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with hs | hs
  · simpa only [hs, one_smul] using hp
  · simpa only [hs, Units.neg_smul, one_smul, MvPolynomial.totalDegree_neg] using hp

/-- Every cofactor of the universal matrix is cubic or zero. -/
theorem planePolynomial_cofactor_degree (B : Fin 3 → AssemblyMatrix) (i j : Fin 4) :
    ((planePolynomial B).adjugate i j).totalDegree ≤ 3 := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  have hsign : (-1 : PlaneRing) ^ (j.val + i.val) =
      MvPolynomial.C ((-1 : ℂ) ^ (j.val + i.val)) := by simp
  rw [hsign]
  apply (MvPolynomial.totalDegree_mul _ _).trans
  simpa only [MvPolynomial.totalDegree_C, zero_add] using
    determinant_degree_bound ((planePolynomial B).submatrix j.succAbove i.succAbove)
      (fun k l ↦ planePolynomial_entry_degree B _ _)

theorem planePolynomial_det_zero (H : Submodule ℂ AssemblyMatrix)
    (b : Module.Basis (Fin 3) ℂ H) (hsing : ∀ D ∈ H, D.det = 0) :
    (planePolynomial (fun k ↦ (b k).val)).det = 0 := by
  apply MvPolynomial.funext
  intro x
  rw [map_zero, RingHom.map_det]
  change ((planePolynomial (fun k ↦ (b k).val)).map (MvPolynomial.eval x)).det = 0
  rw [eval_planePolynomial]
  exact hsing _ (H.sum_mem (fun k _ ↦ H.smul_mem _ (b k).property))

theorem planePolynomial_adjugate_ne_zero (H : Submodule ℂ AssemblyMatrix)
    (b : Module.Basis (Fin 3) ℂ H) (hrank : ∃ D ∈ H, D.rank = 3) :
    (planePolynomial (fun k ↦ (b k).val)).adjugate ≠ 0 := by
  obtain ⟨D, hD, hr⟩ := hrank
  intro hz
  apply moving443_adjugate_ne_zero_of_rank_three D hr
  let e := MvPolynomial.eval (b.repr ⟨D, hD⟩)
  have he := e.map_adjugate (planePolynomial (fun k ↦ (b k).val))
  change (planePolynomial (fun k ↦ (b k).val)).adjugate.map e =
    ((planePolynomial (fun k ↦ (b k).val)).map e).adjugate at he
  rw [hz, Matrix.map_zero _ (map_zero e)] at he
  rw [show (planePolynomial (fun k ↦ (b k).val)).map e = D from
    eval_planePolynomial_basis H b ⟨D, hD⟩] at he
  exact he.symm

/-- A singular three-plane with a rank-three point and a quadratic-or-higher
common cofactor factor has a common nonzero right or left null vector. -/
theorem common_null_of_common_factor (H : Submodule ℂ AssemblyMatrix)
    (b : Module.Basis (Fin 3) ℂ H) (hsing : ∀ D ∈ H, D.det = 0)
    (hrank : ∃ D ∈ H, D.rank = 3)
    (g : PlaneRing) (hg : 2 ≤ g.totalDegree)
    (hdiv : ∀ i j, g ∣ (planePolynomial (fun k ↦ (b k).val)).adjugate i j) :
    (∃ v : AssemblyVector, v ≠ 0 ∧ ∀ D ∈ H, D.mulVec v = 0) ∨
      (∃ w : AssemblyVector, w ≠ 0 ∧ ∀ D ∈ H, Matrix.vecMul w D = 0) := by
  have hker := constant_kernel_of_common_factor
    (planePolynomial (fun k ↦ (b k).val)) (planePolynomial_det_zero H b hsing)
    (planePolynomial_adjugate_ne_zero H b hrank)
    (planePolynomial_cofactor_degree (fun k ↦ (b k).val)) g hg hdiv
  rcases hker with ⟨v, hv, hk⟩ | ⟨w, hw, hk⟩
  · refine Or.inl ⟨v, hv, ?_⟩
    intro D hD
    let e := MvPolynomial.eval (b.repr ⟨D, hD⟩)
    have hmat : (planePolynomial (fun k ↦ (b k).val)).map e = D :=
      eval_planePolynomial_basis H b ⟨D, hD⟩
    funext i
    have hh := e.map_mulVec (planePolynomial (fun k ↦ (b k).val))
      (fun j ↦ MvPolynomial.C (v j)) i
    simpa only [hk, Pi.zero_apply, map_zero, hmat, Function.comp_def,
      e, MvPolynomial.eval_C] using hh.symm
  · refine Or.inr ⟨w, hw, ?_⟩
    intro D hD
    let e := MvPolynomial.eval (b.repr ⟨D, hD⟩)
    have hmat : (planePolynomial (fun k ↦ (b k).val)).map e = D :=
      eval_planePolynomial_basis H b ⟨D, hD⟩
    funext j
    have hh := e.map_vecMul (planePolynomial (fun k ↦ (b k).val))
      (fun i ↦ MvPolynomial.C (w i)) j
    simpa only [hk, Pi.zero_apply, map_zero, hmat, Function.comp_def,
      e, MvPolynomial.eval_C] using hh.symm

/-- A linear form nonzero on the lift span has a nonzero polynomial pullback.
Thus a linear side of an adjugate factorization cannot vanish on the family. -/
theorem linearNumerator_ne_zero (T : Tensor3 ℂ 4 4 4)
    (r : LiftSpanHighDimension.Coeff) (a : Fin 4 → LiftSpanHighDimension.Coeff)
    (l : AssemblyMatrix →ₗ[ℂ] ℂ)
    (hne : ∃ D ∈ liftFamilySpan T r a, l D ≠ 0) :
    LiftSpanHighDimension.linearNumerator T a l ≠ 0 := by
  intro hz
  have hle : liftFamilySpan T r a ≤ l.ker := by
    apply Submodule.span_le.mpr
    rintro B ⟨c, _hc, hr, rfl⟩
    apply LinearMap.mem_ker.mpr
    have he := LiftSpanHighDimension.eval_linearNumerator_ratio T r a l c hr
    rw [hz, map_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hr
  obtain ⟨D, hD, hDl⟩ := hne
  exact hDl (LinearMap.mem_ker.mp (hle hD))

/-- Irreducibility of the parameter domain eliminates a nonzero linear side
from a vanishing product. The other factor is allowed to be nonlinear. -/
theorem zero_of_product_with_linear (T : Tensor3 ℂ 4 4 4)
    (r : LiftSpanHighDimension.Coeff) (a : Fin 4 → LiftSpanHighDimension.Coeff)
    (h : LiftFamilyData T r a) (l : AssemblyMatrix →ₗ[ℂ] ℂ)
    (hne : ∃ D ∈ liftFamilySpan T r a, l D ≠ 0) (p : LiftSpanHighDimension.Coeff)
    (hz : ∀ c, AssemblyCyclic (assemblyCombination T c) → MvPolynomial.eval c r ≠ 0 →
      MvPolynomial.eval c p *
        l (assemblyCombination T (fun i ↦ MvPolynomial.eval c (a i) /
          MvPolynomial.eval c r)) = 0) : p = 0 := by
  apply (LiftSpanHighDimension.product_zero_on_domain T r a h
    (LiftSpanHighDimension.linearNumerator T a l) p ?_).resolve_left
      (linearNumerator_ne_zero T r a l hne)
  intro c hc hr
  rw [LiftSpanHighDimension.eval_linearNumerator_ratio T r a l c hr]
  calc
    _ = MvPolynomial.eval c r * (MvPolynomial.eval c p *
        l (assemblyCombination T (fun i ↦ MvPolynomial.eval c (a i) /
          MvPolynomial.eval c r))) := by ring
    _ = 0 := by rw [hz c hc hr, mul_zero]

/-- The requested high-span conclusion follows from a common factor of degree
at least two in the cofactors of the universal matrix on any basis of the span.
The remaining unconditional step is the existence of that common factor. -/
theorem smallSlice_of_common_factor (T : Tensor3 ℂ 4 4 4)
    (r : LiftSpanHighDimension.Coeff) (a : Fin 4 → LiftSpanHighDimension.Coeff)
    (hT : AssemblyStanding T) (h : LiftFamilyData T r a) (hn : ¬ RankTwoSpanning T)
    (hd : 3 ≤ Module.finrank ℂ (liftFamilySpan T r a))
    (b : Module.Basis (Fin 3) ℂ (liftFamilySpan T r a))
    (g : PlaneRing) (hg : 2 ≤ g.totalDegree)
    (hdiv : ∀ i j, g ∣ (planePolynomial (fun k ↦ (b k).val)).adjugate i j) :
    AssemblySmallSlice T := by
  obtain ⟨hd₃, hI, _hspace, hsing, hrank⟩ :=
    LiftSpanHighDimension.high_span_structure T r a hT h hn hd
  rcases common_null_of_common_factor (liftFamilySpan T r a) b hsing hrank g hg hdiv with
      ⟨v, hv, hk⟩ | ⟨w, hw, hk⟩
  · exact LiftSpanHighDimension.smallSlice_of_common_right_null T r a hT hd₃ hI v hv hk
  · exact LiftSpanHighDimension.smallSlice_of_common_left_null T r a hT hd₃ hI w hw hk

end Maxrank444.Step1Closure.LiftSpanCofactor
