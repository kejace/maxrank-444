module

public import Maxrank444.Closure.NonunitPlane

/-!
# Kernel fibres on a repeated plane component

The geometry is that of §2.1 of `docs/research/step3_final_closure.md`,
as checked in §2 of `docs/research/step3_audit.md`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444
namespace KernelBasePoint

open scoped BigOperators

/-- The selected coefficient hyperplane has vector dimension three. -/
theorem hyperplane_finrank (ell : AssemblyVector →ₗ[ℂ] ℂ)
    (hell : ell (Pi.single 0 1) = 1) : Module.finrank ℂ ell.ker = 3 := by
  have hn : ell ≠ 0 := by
    intro hz
    simp [hz] at hell
  have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  simpa using hd

/-- Two vector planes in the coefficient hyperplane meet in a nonzero vector. -/
theorem fibre_intersection (ell : AssemblyVector →ₗ[ℂ] ℂ)
    (hell : ell (Pi.single 0 1) = 1)
    (U V : Submodule ℂ AssemblyVector) (hU : U ≤ ell.ker) (hV : V ≤ ell.ker)
    (hdU : 2 ≤ Module.finrank ℂ U) (hdV : 2 ≤ Module.finrank ℂ V) :
    ∃ b : AssemblyVector, b ≠ 0 ∧ b ∈ U ∧ b ∈ V := by
  have hsup : Module.finrank ℂ (U ⊔ V : Submodule ℂ AssemblyVector) ≤ 3 := by
    simpa only [hyperplane_finrank ell hell] using
      Submodule.finrank_mono (sup_le hU hV)
  have hd := Submodule.finrank_sup_add_finrank_inf_eq U V
  have hn : U ⊓ V ≠ ⊥ := by
    intro hz
    rw [hz, finrank_bot] at hd
    omega
  obtain ⟨b, hb, hbn⟩ := (U ⊓ V).ne_bot_iff.mp hn
  exact ⟨b, hbn, hb.1, hb.2⟩

/-- A polynomial vanishing on a nonempty open of the plane vanishes on the plane. -/
theorem polynomial_zero_of_general (ell : AssemblyVector →ₗ[ℂ] ℂ)
    (hell : ell (Pi.single 0 1) = 1) (p : MvPolynomial (Fin 4) ℂ)
    (h : Step3GeneralOn (ell.ker : Set AssemblyVector)
      (fun c ↦ MvPolynomial.eval c p = 0)) :
    ∀ c, ell c = 0 → MvPolynomial.eval c p = 0 := by
  obtain ⟨q, hq, h⟩ := h
  intro c hc
  by_contra hp
  obtain ⟨d, hd, hne⟩ := step3_hyperplane_open_inter ell hell q p hq ⟨c, hc, hp⟩
  have hprod : MvPolynomial.eval d q ≠ 0 ∧ MvPolynomial.eval d p ≠ 0 := by
    simpa only [map_mul, mul_ne_zero_iff] using hne
  exact hprod.2 (h d hd hprod.1)

/-- A finite closed cover on a nonempty plane open has a member containing the plane. -/
theorem finite_polynomial_cover {ι : Type*} [Finite ι]
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hell : ell (Pi.single 0 1) = 1)
    (p : ι → MvPolynomial (Fin 4) ℂ)
    (h : Step3GeneralOn (ell.ker : Set AssemblyVector)
      (fun c ↦ ∃ i, MvPolynomial.eval c (p i) = 0)) :
    ∃ i, ∀ c, ell c = 0 → MvPolynomial.eval c (p i) = 0 := by
  classical
  let := Fintype.ofFinite ι
  by_contra! hn
  have hopen (s : Finset ι) :
      ∃ c, ell c = 0 ∧ MvPolynomial.eval c (∏ i ∈ s, p i) ≠ 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp, by simp⟩
    | @insert a s ha ih =>
      simpa only [Finset.prod_insert ha] using
        step3_hyperplane_open_inter ell hell (p a) (∏ i ∈ s, p i) (hn a) ih
  obtain ⟨q, hq, h⟩ := h
  obtain ⟨c, hc, hne⟩ := step3_hyperplane_open_inter ell hell q (∏ i, p i)
    hq (hopen Finset.univ)
  have hprod : MvPolynomial.eval c q ≠ 0 ∧ MvPolynomial.eval c (∏ i, p i) ≠ 0 := by
    simpa only [map_mul, mul_ne_zero_iff] using hne
  obtain ⟨i, hi⟩ := h c hc hprod.1
  have hall : ∀ j : ι, MvPolynomial.eval c (p j) ≠ 0 := by
    simpa only [map_prod, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const] using hprod.2
  exact hall i hi

/-- A common kernel on the coefficient hyperplane gives a rank-one slice in column mode. -/
theorem smallSlice_of_common_kernel (T : Tensor3 ℂ 4 4 4)
    (hT : T 0 = 1) (ell : AssemblyVector →ₗ[ℂ] ℂ)
    (hell : ell (Pi.single 0 1) = 1) (e : AssemblyVector) (he : e ≠ 0)
    (h : ∀ c, ell c = 0 → (assemblyCombination T c).mulVec e = 0) :
    AssemblySmallSlice T := by
  have hunit : step3Evaluation T e (Pi.single 0 1) = e := by
    simp [step3Evaluation, assemblyCombination, hT]
  have hev (c : AssemblyVector) : step3Evaluation T e c = ell c • e := by
    have hz := h (c - ell c • Pi.single 0 1) (by simp [hell])
    change step3Evaluation T e (c - ell c • Pi.single 0 1) = 0 at hz
    rw [map_sub, map_smul, hunit] at hz
    exact sub_eq_zero.mp hz
  refine ⟨2, e, he, ?_⟩
  have hm : assemblyCombination (assemblyView 2 T) e =
      Matrix.vecMulVec e (fun k ↦ ell (Pi.single k 1)) := by
    ext i k
    have hsingle : assemblyCombination T (Pi.single k 1) = T k := by
      simp only [assemblyCombination, Pi.single_apply, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hk := congrFun (hev (Pi.single k 1)) i
    change (assemblyCombination T (Pi.single k 1)).mulVec e i = _ at hk
    rw [hsingle] at hk
    simpa [assemblyCombination, assemblyView, modeB,
      Matrix.vecMulVec, Matrix.mulVec, dotProduct, mul_comm] using hk
  rw [hm]
  exact Matrix.rank_vecMulVec_le _ _

/-- The kernel map cannot be constant on the entire plane. -/
theorem nonconstant_kernel (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hell : ell (Pi.single 0 1) = 1)
    (e : AssemblyVector) (he : e ≠ 0) :
    ∃ c, ell c = 0 ∧ (assemblyCombination T c).mulVec e ≠ 0 := by
  by_contra! h
  exact hT.2.1 (smallSlice_of_common_kernel T hT.1 ell hell e he h)

/-- The vector fibre is exactly a plane, since a three-dimensional fibre would be constant. -/
theorem fibre_finrank (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hell : ell (Pi.single 0 1) = 1)
    (e : AssemblyVector) (he : e ≠ 0)
    (hd : 2 ≤ Module.finrank ℂ (LinearMap.ker (step3Evaluation T e)))
    (hker : LinearMap.ker (step3Evaluation T e) ≤ ell.ker) :
    Module.finrank ℂ (LinearMap.ker (step3Evaluation T e)) = 2 := by
  have hle : Module.finrank ℂ (LinearMap.ker (step3Evaluation T e)) ≤ 3 := by
    simpa only [hyperplane_finrank ell hell] using Submodule.finrank_mono hker
  by_contra hn
  have heq : LinearMap.ker (step3Evaluation T e) = ell.ker :=
    Submodule.eq_of_le_of_finrank_le hker (by rw [hyperplane_finrank ell hell]; omega)
  obtain ⟨c, hc, hcn⟩ := nonconstant_kernel T hT ell hell e he
  exact hcn (show c ∈ LinearMap.ker (step3Evaluation T e) from heq ▸ hc)

/-- The kernel of a rank-three matrix is generated by any nonzero null vector. -/
theorem rank_three_kernel_span (A : AssemblyMatrix) (hA : A.rank = 3)
    (e : AssemblyVector) (he : e ≠ 0) (hAe : A.mulVec e = 0) :
    LinearMap.ker A.mulVecLin = Submodule.span ℂ {e} := by
  have hd := A.mulVecLin.finrank_range_add_finrank_ker
  change A.rank + Module.finrank ℂ (LinearMap.ker A.mulVecLin) =
    Module.finrank ℂ AssemblyVector at hd
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hA] at hd
  exact eq_span_singleton_of_mem_of_finrank_eq_one (by omega) hAe he

/-- Intersections of distinct kernel fibres are rank-two points.
Distinctness is tested by `C e₀ ≠ 0`, so no projective coordinates are required. -/
theorem rank_two_of_distinct_fibres (T : Tensor3 ℂ 4 4 4)
    (hT : AssemblyStanding T) (b : AssemblyVector) (hb : b ≠ 0)
    (C : AssemblyMatrix) (e₀ e : AssemblyVector) (he : e ≠ 0)
    (hCe : C.mulVec e = 0) (hCe₀ : C.mulVec e₀ ≠ 0)
    (hb₀ : (assemblyCombination T b).mulVec e₀ = 0)
    (hbe : (assemblyCombination T b).mulVec e = 0) :
    (assemblyCombination T b).rank = 2 := by
  have hlo : 2 ≤ (assemblyCombination T b).rank := by
    by_contra hn
    exact hT.2.1 ⟨0, b, hb, by simpa [assemblyView] using (show
      (assemblyCombination T b).rank ≤ 1 by omega)⟩
  have hhi : (assemblyCombination T b).rank ≤ 2 := by
    by_contra hn
    have hd := (assemblyCombination T b).mulVecLin.finrank_range_add_finrank_ker
    change (assemblyCombination T b).rank +
      Module.finrank ℂ (LinearMap.ker (assemblyCombination T b).mulVecLin) =
        Module.finrank ℂ AssemblyVector at hd
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
    have hs : Submodule.span ℂ {e} ≤
        LinearMap.ker (assemblyCombination T b).mulVecLin :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hbe)
    have hp : 1 ≤ Module.finrank ℂ (LinearMap.ker (assemblyCombination T b).mulVecLin) := by
      simpa only [finrank_span_singleton he] using Submodule.finrank_mono hs
    have hr : (assemblyCombination T b).rank = 3 := by omega
    have hmem : e₀ ∈ Submodule.span ℂ {e} := by
      rw [← rank_three_kernel_span _ hr e he hbe]
      exact hb₀
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    apply hCe₀
    rw [← ha, Matrix.mulVec_smul, hCe, smul_zero]
  omega

/-- Every distinct fibre meets the fixed fibre in a rank-two point of the component. -/
theorem distinct_fibres_meet (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hell : ell (Pi.single 0 1) = 1)
    (c e₀ e : AssemblyVector) (he : e ≠ 0)
    (hce : (assemblyCombination T c).mulVec e = 0)
    (hce₀ : (assemblyCombination T c).mulVec e₀ ≠ 0)
    (hd₀ : 2 ≤ Module.finrank ℂ (LinearMap.ker (step3Evaluation T e₀)))
    (hd : 2 ≤ Module.finrank ℂ (LinearMap.ker (step3Evaluation T e)))
    (hk₀ : LinearMap.ker (step3Evaluation T e₀) ≤ ell.ker)
    (hk : LinearMap.ker (step3Evaluation T e) ≤ ell.ker) :
    ∃ b : AssemblyVector, b ≠ 0 ∧ ell b = 0 ∧
      (assemblyCombination T b).rank = 2 ∧
        (assemblyCombination T b).mulVec e₀ = 0 ∧
          (assemblyCombination T b).mulVec e = 0 := by
  obtain ⟨b, hbn, hb₀, hbe⟩ := fibre_intersection ell hell _ _ hk₀ hk hd₀ hd
  exact ⟨b, hbn, hk₀ hb₀,
    rank_two_of_distinct_fibres T hT b hbn _ e₀ e he hce hce₀ hb₀ hbe, hb₀, hbe⟩

/-- Every three-by-three minor vanishes at a rank-two point. -/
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

/-- Rank three supplies a nonzero adjugate column. -/
theorem adjugate_ne_zero_of_rank_three (A : AssemblyMatrix) (hA : A.rank = 3) :
    A.adjugate ≠ 0 := by
  intro hz
  have := rank_le_two_of_adjugate_zero A hz
  omega

/-- On a fibre line containing a rank-three point, the adjugate base locus is finite
in the affine chart `u + t v`. The remaining projective point is `v`. -/
theorem finite_low_rank_parameters (T : Tensor3 ℂ 4 4 4)
    (u v : AssemblyVector) (hu : (assemblyCombination T u).rank = 3) :
    Set.Finite {t : ℂ | (assemblyCombination T (u + t • v)).rank ≤ 2} := by
  classical
  obtain ⟨i, j, hij⟩ : ∃ i j, (assemblyCombination T u).adjugate i j ≠ 0 := by
    by_contra! hz
    exact adjugate_ne_zero_of_rank_three _ hu (by ext i j; exact hz i j)
  let P : Matrix (Fin 4) (Fin 4) (Polynomial ℂ) := fun i j ↦
    Polynomial.C (assemblyCombination T u i j) +
      Polynomial.X * Polynomial.C (assemblyCombination T v i j)
  have heval (t : ℂ) : P.map (Polynomial.evalRingHom t) =
      assemblyCombination T (u + t • v) := by
    ext i j
    change Polynomial.eval t (Polynomial.C (assemblyCombination T u i j) +
      Polynomial.X * Polynomial.C (assemblyCombination T v i j)) = _
    rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C]
    simp [assemblyCombination, add_smul, Finset.sum_add_distrib, Finset.mul_sum,
      mul_assoc]
  have hadj (t : ℂ) : Polynomial.eval t (P.adjugate i j) =
      (assemblyCombination T (u + t • v)).adjugate i j := by
    have hm := (Polynomial.evalRingHom t).map_adjugate P
    change P.adjugate.map (Polynomial.evalRingHom t) =
      (P.map (Polynomial.evalRingHom t)).adjugate at hm
    rw [heval] at hm
    exact congrFun (congrFun hm i) j
  have hp : P.adjugate i j ≠ 0 := by
    intro hz
    apply hij
    simpa only [zero_smul, add_zero, hz, Polynomial.eval_zero] using (hadj 0).symm
  apply (Polynomial.finite_setOfPred_isRoot hp).subset
  intro t ht
  change Polynomial.eval t (P.adjugate i j) = 0
  rw [hadj, adjugate_zero_of_rank_le_two _ ht]
  rfl

/-- Adjugate columns lie in the kernel on the determinant hypersurface. -/
theorem adjugate_column_kernel (A : AssemblyMatrix) (hA : A.det = 0) (j : Fin 4) :
    A.mulVec (fun i ↦ A.adjugate i j) = 0 := by
  ext i
  change (A * A.adjugate) i j = 0
  rw [Matrix.mul_adjugate, hA, zero_smul]
  rfl

/-- On the rank-three locus, inclusion of kernels is given by polynomial equations. -/
theorem kernel_le_iff_mul_adjugate (A B : AssemblyMatrix) (hA : A.rank = 3) :
    LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin ↔ B * A.adjugate = 0 := by
  have hdet : A.det = 0 := by
    by_contra hn
    have := Matrix.rank_of_det_ne_zero hn
    simp only [Fintype.card_fin, hA] at this
    contradiction
  constructor
  · intro h
    change ∀ ⦃x : AssemblyVector⦄, A.mulVec x = 0 → B.mulVec x = 0 at h
    ext i j
    have hz : B.mulVec (fun k ↦ A.adjugate k j) = 0 :=
      @h (fun k ↦ A.adjugate k j) (adjugate_column_kernel A hdet j)
    change B.mulVec (fun k ↦ A.adjugate k j) i = 0
    exact congrFun hz i
  · intro h
    obtain ⟨i, j, hij⟩ : ∃ i j, A.adjugate i j ≠ 0 := by
      by_contra! hz
      exact adjugate_ne_zero_of_rank_three A hA (by ext i j; exact hz i j)
    let e : AssemblyVector := fun k ↦ A.adjugate k j
    have he : e ≠ 0 := fun hz ↦ hij (congrFun hz i)
    have hAe : A.mulVec e = 0 := adjugate_column_kernel A hdet j
    have hBe : B.mulVec e = 0 := by
      ext k
      change (B * A.adjugate) k j = 0
      rw [h]
      rfl
    intro x hx
    have hmem : x ∈ Submodule.span ℂ {e} := by
      rw [← rank_three_kernel_span A hA e he hAe]
      exact hx
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    change B.mulVec x = 0
    rw [← ha, Matrix.mulVec_smul, hBe, smul_zero]

abbrev CoordinateRing := MvPolynomial (Fin 4) ℂ

/-- The slice combination before evaluation of its four coefficient variables. -/
def matrixPolynomial (T : Tensor3 ℂ 4 4 4) : Matrix (Fin 4) (Fin 4) CoordinateRing :=
  fun i j ↦ ∑ k, MvPolynomial.C (T k i j) * MvPolynomial.X k

theorem eval_matrixPolynomial (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector) :
    (matrixPolynomial T).map (MvPolynomial.eval c) = assemblyCombination T c := by
  ext i j
  change MvPolynomial.eval c (∑ k, MvPolynomial.C (T k i j) * MvPolynomial.X k) = _
  simp [assemblyCombination, mul_comm]

theorem eval_adjugate (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector) :
    (matrixPolynomial T).adjugate.map (MvPolynomial.eval c) =
      (assemblyCombination T c).adjugate := by
  have h := (MvPolynomial.eval c).map_adjugate (matrixPolynomial T)
  change (matrixPolynomial T).adjugate.map (MvPolynomial.eval c) =
    ((matrixPolynomial T).map (MvPolynomial.eval c)).adjugate at h
  rwa [eval_matrixPolynomial] at h

/-- The closed equations saying that a fixed base point kills the adjugate. -/
def annihilatorPolynomial (T : Tensor3 ℂ 4 4 4) (b : AssemblyVector)
    (i j : Fin 4) : CoordinateRing :=
  ∑ k, MvPolynomial.C (assemblyCombination T b i k) * (matrixPolynomial T).adjugate k j

theorem eval_annihilatorPolynomial (T : Tensor3 ℂ 4 4 4) (b c : AssemblyVector)
    (i j : Fin 4) :
    MvPolynomial.eval c (annihilatorPolynomial T b i j) =
      (assemblyCombination T b * (assemblyCombination T c).adjugate) i j := by
  have hadj (k : Fin 4) : MvPolynomial.eval c ((matrixPolynomial T).adjugate k j) =
      (assemblyCombination T c).adjugate k j := congrFun (congrFun (eval_adjugate T c) k) j
  simp only [annihilatorPolynomial, map_sum, map_mul, MvPolynomial.eval_C, hadj,
    Matrix.mul_apply]

/-- Choose projective coordinates on a fibre, keeping the rank-three point first. -/
theorem fibre_coordinates (U : Submodule ℂ AssemblyVector)
    (hU : Module.finrank ℂ U = 2) (u : AssemblyVector) (hu : u ∈ U) (hun : u ≠ 0) :
    ∃ v : AssemblyVector, v ∈ U ∧ v ∉ Submodule.span ℂ {u} ∧
      U = Submodule.span ℂ {u, v} := by
  have hn : ¬ U ≤ Submodule.span ℂ {u} := by
    intro h
    have hd := Submodule.finrank_mono h
    rw [hU, finrank_span_singleton hun] at hd
    omega
  obtain ⟨v, hv, hvn⟩ : ∃ v, v ∈ U ∧ v ∉ Submodule.span ℂ {u} := by
    by_contra! h
    exact hn h
  have hs : Submodule.span ℂ {u, v} ≤ U := by
    apply Submodule.span_le.mpr
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
    exact ⟨hu, hv⟩
  have hd : Module.finrank ℂ (Submodule.span ℂ {u, v} : Submodule ℂ AssemblyVector) = 2 := by
    rw [Submodule.span_insert, Submodule.finrank_sup_span_singleton hvn,
      finrank_span_singleton hun]
  exact ⟨v, hv, hvn, (Submodule.eq_of_le_of_finrank_le hs (by rw [hU, hd])).symm⟩

theorem rank_smul_combination (T : Tensor3 ℂ 4 4 4) (a : ℂ)
    (c : AssemblyVector) (ha : a ≠ 0) :
    (assemblyCombination T (a • c)).rank = (assemblyCombination T c).rank := by
  have he : assemblyCombination T (a • c) = a • assemblyCombination T c := by
    simp [assemblyCombination, Finset.smul_sum, smul_smul]
  rw [he]
  exact Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero ha)

/-- The projective rank-two locus on a fixed fibre has finitely many representatives. -/
theorem finite_rank_two_representatives (T : Tensor3 ℂ 4 4 4)
    (U : Submodule ℂ AssemblyVector) (hU : Module.finrank ℂ U = 2)
    (u : AssemblyVector) (hu : u ∈ U) (hur : (assemblyCombination T u).rank = 3) :
    ∃ s : Set AssemblyVector, s.Finite ∧
      (∀ d ∈ s, d ≠ 0 ∧ d ∈ U ∧ (assemblyCombination T d).rank = 2) ∧
      ∀ b ∈ U, b ≠ 0 → (assemblyCombination T b).rank = 2 →
        ∃ d ∈ s, ∃ a : ℂ, a ≠ 0 ∧ b = a • d := by
  classical
  have hun : u ≠ 0 := by
    intro hz
    simp [hz, assemblyCombination] at hur
  obtain ⟨v, hv, hvn, hspan⟩ := fibre_coordinates U hU u hu hun
  let Z : Set ℂ := {t | (assemblyCombination T (u + t • v)).rank ≤ 2}
  let S : Set AssemblyVector := insert v ((fun t : ℂ ↦ u + t • v) '' Z)
  have hS : S.Finite := (finite_low_rank_parameters T u v hur).image _ |>.insert v
  let s : Set AssemblyVector := {d ∈ S | d ≠ 0 ∧ d ∈ U ∧ (assemblyCombination T d).rank = 2}
  refine ⟨s, hS.subset (fun _ h ↦ h.1), fun _ h ↦ h.2, ?_⟩
  intro b hb hbn hbr
  have hbspan : b ∈ Submodule.span ℂ {u, v} := hspan ▸ hb
  obtain ⟨a, β, hab⟩ := Submodule.mem_span_pair.mp hbspan
  by_cases ha : a = 0
  · have hbexpr : b = β • v := by simpa only [ha, zero_smul, zero_add] using hab.symm
    have hβ : β ≠ 0 := by
      intro hz
      exact hbn (by simp [hbexpr, hz])
    have hvzero : v ≠ 0 := by
      intro hz
      exact hbn (by simp [hbexpr, hz])
    have hvr : (assemblyCombination T v).rank = 2 := by
      rw [← rank_smul_combination T β v hβ, ← hbexpr]
      exact hbr
    exact ⟨v, ⟨Set.mem_insert v _, hvzero, hv, hvr⟩, β, hβ, hbexpr⟩
  · let d : AssemblyVector := u + (β / a) • v
    have hbexpr : b = a • d := by
      rw [← hab]
      change a • u + β • v = a • (u + (β / a) • v)
      rw [smul_add, smul_smul]
      congr 1
      congr 1
      field_simp
    have hdn : d ≠ 0 := by
      intro hz
      exact hbn (by simp [hbexpr, hz])
    have hdr : (assemblyCombination T d).rank = 2 := by
      rw [← rank_smul_combination T a d ha, ← hbexpr]
      exact hbr
    have hdS : d ∈ S := Or.inr ⟨β / a, hdr.le, rfl⟩
    have hdU : d ∈ U := U.add_mem hu (U.smul_mem _ hv)
    exact ⟨d, ⟨hdS, hdn, hdU, hdr⟩, a, ha, hbexpr⟩

/-- Finite closed-cover descent also applies to systems of polynomial equations. -/
theorem finite_polynomial_system_cover {ι κ : Type*} [Finite ι]
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hell : ell (Pi.single 0 1) = 1)
    (p : ι → κ → CoordinateRing)
    (h : Step3GeneralOn (ell.ker : Set AssemblyVector)
      (fun c ↦ ∃ i, ∀ j, MvPolynomial.eval c (p i j) = 0)) :
    ∃ i, ∀ c, ell c = 0 → ∀ j, MvPolynomial.eval c (p i j) = 0 := by
  classical
  by_contra! hn
  choose c hc j hj using hn
  have hscalar : Step3GeneralOn (ell.ker : Set AssemblyVector)
      (fun x ↦ ∃ i, MvPolynomial.eval x (p i (j i)) = 0) := by
    obtain ⟨q, hq, h⟩ := h
    refine ⟨q, hq, ?_⟩
    intro x hx hne
    obtain ⟨i, hi⟩ := h x hx hne
    exact ⟨i, hi (j i)⟩
  obtain ⟨i, hi⟩ := finite_polynomial_cover ell hell (fun i ↦ p i (j i)) hscalar
  exact hj i (hi (c i) (hc i))

/-- A finite cover by actual rank-two points yields one fixed generic base point. -/
theorem basePoint_of_finite_cover (T : Tensor3 ℂ 4 4 4)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hell : ell (Pi.single 0 1) = 1)
    (s : Set AssemblyVector) (hs : s.Finite)
    (hgood : ∀ b ∈ s, ell b = 0 ∧ (assemblyCombination T b).rank = 2)
    (h : Step3GeneralOn (ell.ker : Set AssemblyVector) (fun c ↦
      (assemblyCombination T c).rank = 3 ∧ ∃ b ∈ s,
        LinearMap.ker (assemblyCombination T c).mulVecLin ≤
          LinearMap.ker (assemblyCombination T b).mulVecLin)) :
    ∃ b : AssemblyVector, ell b = 0 ∧ (assemblyCombination T b).rank = 2 ∧
      Step3GeneralOn (ell.ker : Set AssemblyVector) (fun c ↦
        (assemblyCombination T c).rank = 3 ∧
          LinearMap.ker (assemblyCombination T c).mulVecLin ≤
            LinearMap.ker (assemblyCombination T b).mulVecLin) := by
  classical
  let := hs.fintype
  have hp : Step3GeneralOn (ell.ker : Set AssemblyVector) (fun c ↦
      ∃ b : s, ∀ ij : Fin 4 × Fin 4,
        MvPolynomial.eval c (annihilatorPolynomial T b.val ij.1 ij.2) = 0) := by
    obtain ⟨q, hq, h⟩ := h
    refine ⟨q, hq, ?_⟩
    intro c hc hne
    obtain ⟨hr, b, hb, hk⟩ := h c hc hne
    refine ⟨⟨b, hb⟩, ?_⟩
    intro ij
    rw [eval_annihilatorPolynomial,
      (kernel_le_iff_mul_adjugate _ _ hr).mp hk]
    rfl
  obtain ⟨b, hb⟩ := finite_polynomial_system_cover ell hell
    (fun (b : s) (ij : Fin 4 × Fin 4) ↦ annihilatorPolynomial T b.val ij.1 ij.2) hp
  refine ⟨b.val, (hgood b.val b.property).1, (hgood b.val b.property).2, ?_⟩
  obtain ⟨q, hq, h⟩ := h
  refine ⟨q, hq, ?_⟩
  intro c hc hne
  have hr := (h c hc hne).1
  refine ⟨hr, (kernel_le_iff_mul_adjugate _ _ hr).mpr ?_⟩
  ext i j
  have hz := hb c hc (i, j)
  simpa only [eval_annihilatorPolynomial, Matrix.zero_apply] using hz

end KernelBasePoint

/-- A fixed fibre line reduces the adjugate base locus to finitely many projective
points. Distinct general fibres meet it at rank-two points, and finite closed-cover
descent selects one point annihilating the general kernel. -/
theorem gap_step3KernelBasePoint : Gap_Step3KernelBasePoint := by
  intro T ell hT hell hinput
  obtain ⟨q, hqopen, hq⟩ := hinput
  obtain ⟨c₀, hc₀, hq₀⟩ := hqopen
  obtain ⟨hr₀, e₀, he₀, hce₀, hd₀, hk₀⟩ := hq c₀ hc₀ hq₀
  let U := LinearMap.ker (step3Evaluation T e₀)
  have hU : Module.finrank ℂ U = 2 :=
    KernelBasePoint.fibre_finrank T hT ell hell.1 e₀ he₀ hd₀ hk₀
  have hc₀U : c₀ ∈ U := hce₀
  obtain ⟨s, hs, hsgood, hscover⟩ :=
    KernelBasePoint.finite_rank_two_representatives T U hU c₀ hc₀U hr₀
  apply KernelBasePoint.basePoint_of_finite_cover T ell hell.1 s hs
  · intro b hb
    exact ⟨hk₀ (hsgood b hb).2.1, (hsgood b hb).2.2⟩
  obtain ⟨c₁, hc₁, hc₁e₀⟩ := KernelBasePoint.nonconstant_kernel T hT ell hell.1 e₀ he₀
  obtain ⟨j, hj⟩ : ∃ j, ((assemblyCombination T c₁).mulVec e₀) j ≠ 0 := by
    by_contra! hz
    exact hc₁e₀ (funext hz)
  let p := step3LinearPolynomial ((LinearMap.proj j).comp (step3Evaluation T e₀))
  have hp (c : AssemblyVector) : MvPolynomial.eval c p =
      ((assemblyCombination T c).mulVec e₀) j :=
    step3_linear_polynomial_eval _ c
  have hpopen : ∃ c, ell c = 0 ∧ MvPolynomial.eval c p ≠ 0 :=
    ⟨c₁, hc₁, by rwa [hp]⟩
  refine ⟨q * p, step3_hyperplane_open_inter ell hell.1 q p
    ⟨c₀, hc₀, hq₀⟩ hpopen, ?_⟩
  intro c hc hne
  have hprod : MvPolynomial.eval c q ≠ 0 ∧ MvPolynomial.eval c p ≠ 0 := by
    simpa only [map_mul, mul_ne_zero_iff] using hne
  obtain ⟨hr, e, he, hce, hd, hk⟩ := hq c hc hprod.1
  have hce₀' : (assemblyCombination T c).mulVec e₀ ≠ 0 := by
    intro hz
    apply hprod.2
    rw [hp, hz]
    rfl
  obtain ⟨b, hbn, _, hbr, hb₀, hbe⟩ :=
    KernelBasePoint.distinct_fibres_meet T hT ell hell.1 c e₀ e he hce hce₀'
      hd₀ hd hk₀ hk
  obtain ⟨d, hds, a, ha, hbd⟩ := hscover b hb₀ hbn hbr
  have hde : (assemblyCombination T d).mulVec e = 0 := by
    change step3Evaluation T e b = 0 at hbe
    rw [hbd, map_smul] at hbe
    exact (smul_eq_zero.mp hbe).resolve_left ha
  refine ⟨hr, d, hds, ?_⟩
  rw [KernelBasePoint.rank_three_kernel_span _ hr e he hce]
  exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hde)

end Maxrank444
