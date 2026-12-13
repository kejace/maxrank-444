module

public import Maxrank444.Closure.Step1Pfaffian
public import Maxrank444.Closure.CommutingCentralReduction
public import Maxrank444.Closure.CentralMemberBlockReduction
public import Maxrank444.Closure.C2SpectralOpen
public import Maxrank444.Closure.Step3Quadratic
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Low-dimensional spans of persistent rank-two lifts

The invariant-plane arguments are those of §6.2, One and Two, of
`docs/research/step1_omega_pfaffian.md`, including the common-eigenline
clarification in audit Part B, P5. All auxiliary names are scoped here.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step1Closure.LiftSpanLowDimension

open scoped BigOperators Matrix Topology

@[elab_as_elim]
private lemma fin2_rec {motive : Fin 2 → Prop} (h0 : motive 0) (h1 : motive 1) : ∀ i, motive i := by
  rintro ⟨_ | _ | n, hn⟩; exacts [h0, h1, by omega]

@[elab_as_elim]
private lemma fin4_rec {motive : Fin 4 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2)
    (h3 : motive 3) : ∀ i, motive i := by
  rintro ⟨_ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, by omega]

abbrev Coeff := MvPolynomial (Fin 4) ℂ

/-- The specified domain, retaining both cyclicity and the denominator test. -/
def domain (T : Tensor3 ℂ 4 4 4) (r : Coeff) : Set AssemblyVector :=
  {c | AssemblyCyclic (assemblyCombination T c) ∧ MvPolynomial.eval c r ≠ 0}

/-- The actual lift, rather than its projective class. -/
def lift (T : Tensor3 ℂ 4 4 4) (r : Coeff) (a : Fin 4 → Coeff)
    (c : AssemblyVector) : AssemblyMatrix :=
  assemblyCombination T (fun i ↦ MvPolynomial.eval c (a i) / MvPolynomial.eval c r)

theorem lift_mem_span (T : Tensor3 ℂ 4 4 4) (r : Coeff) (a : Fin 4 → Coeff)
    {c : AssemblyVector} (hc : c ∈ domain T r) : lift T r a c ∈ liftFamilySpan T r a :=
  Submodule.subset_span ⟨c, hc.1, hc.2, rfl⟩

theorem lift_rank (T : Tensor3 ℂ 4 4 4) (r : Coeff) (a : Fin 4 → Coeff)
    (h : LiftFamilyData T r a) {c : AssemblyVector} (hc : c ∈ domain T r) :
    (lift T r a c).rank = 2 :=
  (h.2 c hc.1 hc.2).1

theorem lift_ne_zero (T : Tensor3 ℂ 4 4 4) (r : Coeff) (a : Fin 4 → Coeff)
    (h : LiftFamilyData T r a) {c : AssemblyVector} (hc : c ∈ domain T r) :
    lift T r a c ≠ 0 := by
  intro hz
  have hr := lift_rank T r a h hc
  rw [hz, Matrix.rank_zero] at hr
  exact (by decide : (0 : ℕ) ≠ 2) hr

theorem span_finrank_pos (T : Tensor3 ℂ 4 4 4) (r : Coeff) (a : Fin 4 → Coeff)
    (h : LiftFamilyData T r a) : 0 < Module.finrank ℂ (liftFamilySpan T r a) := by
  obtain ⟨c, hc⟩ := h.1
  apply Nat.pos_of_ne_zero
  intro hz
  have hb : liftFamilySpan T r a = ⊥ := Submodule.finrank_eq_zero.mp hz
  exact lift_ne_zero T r a h hc (by simpa [hb] using lift_mem_span T r a hc)

/-- Cyclicity is open, using any one cyclic vector as a local witness. -/
theorem domain_isOpen (T : Tensor3 ℂ 4 4 4) (r : Coeff) : IsOpen (domain T r) := by
  apply isOpen_iff_mem_nhds.mpr
  intro c hc
  obtain ⟨x, hx⟩ := hc.1
  have hf := ((CommutingCentralReduction.continuous_frame x).comp
    (CommutingCentralReduction.continuous_combination T)).matrix_det
  have hp := CommutingCentralReduction.continuous_polynomial r
  have he := (hf.continuousAt.eventually_ne
    ((Matrix.isUnit_iff_isUnit_det _).mp
      (CommutingCentralReduction.frame_isUnit _ _ hx)).ne_zero).and
        (hp.continuousAt.eventually_ne hc.2)
  apply Filter.mem_of_superset he
  intro d hd
  exact ⟨⟨x, Matrix.linearIndependent_col_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd.1))⟩, hd.2⟩

theorem lift_continuousAt (T : Tensor3 ℂ 4 4 4) (r : Coeff) (a : Fin 4 → Coeff)
    {c : AssemblyVector} (hc : MvPolynomial.eval c r ≠ 0) :
    ContinuousAt (lift T r a) c := by
  apply (CommutingCentralReduction.continuous_combination T).continuousAt.comp
  exact continuousAt_pi.mpr (fun i ↦
    (CommutingCentralReduction.continuous_polynomial (a i)).continuousAt.div
      (CommutingCentralReduction.continuous_polynomial r).continuousAt hc)

/-- Removing a proper linear subspace of parameters does not change the span
of the rational lifts. This justifies the spanning assertion in §6.2 Two. -/
theorem span_restrict_parameters (T : Tensor3 ℂ 4 4 4) (r : Coeff)
    (a : Fin 4 → Coeff) (E : Submodule ℂ AssemblyVector) (hE : E ≠ ⊤) :
    Submodule.span ℂ {B | ∃ c ∈ domain T r, c ∉ E ∧ B = lift T r a c} =
      liftFamilySpan T r a := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro B ⟨c, hc, _, rfl⟩
    exact lift_mem_span T r a hc
  · apply Submodule.span_le.mpr
    rintro B ⟨c, hc, hr, rfl⟩
    have hd : Dense (E : Set AssemblyVector)ᶜ := by
      apply interior_eq_empty_iff_dense_compl.mp
      by_contra hi
      exact hE (E.eq_top_of_nonempty_interior' (Set.nonempty_iff_ne_empty.mpr hi))
    let S := Submodule.span ℂ {B | ∃ c ∈ domain T r, c ∉ E ∧ B = lift T r a c}
    have hcl := hd.open_subset_closure_inter (domain_isOpen T r) ⟨hc, hr⟩
    have him := mem_closure_image (lift_continuousAt T r a hr) hcl
    apply S.isClosed_of_finiteDimensional.closure_subset_iff.mpr _ him
    rintro _ ⟨d, hd, rfl⟩
    exact Submodule.subset_span ⟨d, hd.1, hd.2, rfl⟩

/-- A rank-two lift is never zero, so the low-dimensional cases really start
at dimension one. -/
theorem span_finrank_cases (T : Tensor3 ℂ 4 4 4) (r : Coeff) (a : Fin 4 → Coeff)
    (h : LiftFamilyData T r a) (hd : Module.finrank ℂ (liftFamilySpan T r a) ≤ 2) :
    Module.finrank ℂ (liftFamilySpan T r a) = 1 ∨
      Module.finrank ℂ (liftFamilySpan T r a) = 2 := by
  have hp := span_finrank_pos T r a h
  omega

/-- Invariance is linear in the slice coefficients, hence continues from the
specified nonempty open to every individual slice. -/
theorem invariant_of_domain (T : Tensor3 ℂ 4 4 4) (r : Coeff)
    (hne : (domain T r).Nonempty) (K : Submodule ℂ AssemblyVector)
    (h : ∀ c ∈ domain T r, ∀ x ∈ K, (assemblyCombination T c).mulVec x ∈ K) :
    ∀ k, ∀ x ∈ K, (T k).mulVec x ∈ K := by
  let F (x : AssemblyVector) : AssemblyVector →ₗ[ℂ] AssemblyVector :=
    { toFun := fun c ↦ (assemblyCombination T c).mulVec x
      map_add' := by
        intro c d
        simp [assemblyCombination, add_smul, Finset.sum_add_distrib, Matrix.add_mulVec]
      map_smul' := by
        intro z c
        simp only [assemblyCombination, Pi.smul_apply, smul_eq_mul]
        rw [← Matrix.smul_mulVec, Finset.smul_sum]
        simp only [smul_smul, RingHom.id_apply] }
  intro k x hx
  have he : K.comap (F x) = ⊤ :=
    CommutingCentralReduction.submodule_continuation (domain T r) (domain_isOpen T r)
      hne _ (fun c hc ↦ h c hc x hx)
  have hm : Pi.single k 1 ∈ K.comap (F x) := by rw [he]; trivial
  simpa [F, assemblyCombination] using hm

/-- All nonzero members of a one-dimensional lift span have the same kernel
and image. The scalar is explicitly nonzero, so cancelling it is legitimate. -/
theorem lift_eq_smul_of_span_one (T : Tensor3 ℂ 4 4 4) (r : Coeff)
    (a : Fin 4 → Coeff) (h : LiftFamilyData T r a)
    (hd : Module.finrank ℂ (liftFamilySpan T r a) = 1)
    {c d : AssemblyVector} (hc : c ∈ domain T r) (hdomain : d ∈ domain T r) :
    ∃ z : ℂ, z ≠ 0 ∧ lift T r a d = z • lift T r a c := by
  have he := eq_span_singleton_of_mem_of_finrank_eq_one hd
    (lift_mem_span T r a hc) (lift_ne_zero T r a h hc)
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp
    (show lift T r a d ∈ Submodule.span ℂ {lift T r a c} from
      he ▸ lift_mem_span T r a hdomain)
  refine ⟨z, ?_, hz.symm⟩
  intro hz0
  exact lift_ne_zero T r a h hdomain (by simpa [hz0] using hz.symm)

/-- Dimension one makes the kernel and image invariant under the full slice
space; this supplies the continuation asserted in §6.2 One. -/
theorem fixed_planes_of_span_one (T : Tensor3 ℂ 4 4 4) (r : Coeff)
    (a : Fin 4 → Coeff) (h : LiftFamilyData T r a)
    (hd : Module.finrank ℂ (liftFamilySpan T r a) = 1)
    {c : AssemblyVector} (hc : c ∈ domain T r) :
    (∀ k, ∀ x, (lift T r a c).mulVec x = 0 →
      (lift T r a c).mulVec ((T k).mulVec x) = 0) ∧
    (∀ k, ∀ x ∈ LinearMap.range (lift T r a c).mulVecLin,
      (T k).mulVec x ∈ LinearMap.range (lift T r a c).mulVecLin) := by
  have hK : ∀ d ∈ domain T r, ∀ x ∈ LinearMap.ker (lift T r a c).mulVecLin,
      (assemblyCombination T d).mulVec x ∈ LinearMap.ker (lift T r a c).mulVecLin := by
    intro d hd' x hx
    obtain ⟨z, hz, he⟩ := lift_eq_smul_of_span_one T r a h hd hc hd'
    have hlocal := (h.2 d hd'.1 hd'.2).2.1 x
    change (lift T r a c).mulVec x = 0 at hx
    have hx' : (lift T r a d).mulVec x = 0 := by
      rw [he, Matrix.smul_mulVec, hx, smul_zero]
    have hz' := hlocal hx'
    change (lift T r a d).mulVec ((assemblyCombination T d).mulVec x) = 0 at hz'
    rw [he, Matrix.smul_mulVec, smul_eq_zero] at hz'
    exact hz'.resolve_left hz
  have hU : ∀ d ∈ domain T r,
      ∀ x ∈ LinearMap.range (lift T r a c).mulVecLin,
        (assemblyCombination T d).mulVec x ∈
          LinearMap.range (lift T r a c).mulVecLin := by
    rintro d hd' _ ⟨x, rfl⟩
    obtain ⟨z, hz, he⟩ := lift_eq_smul_of_span_one T r a h hd hc hd'
    obtain ⟨y, hy⟩ := (h.2 d hd'.1 hd'.2).2.2.1 x
    change (assemblyCombination T d).mulVec ((lift T r a d).mulVec x) =
      (lift T r a d).mulVec y at hy
    rw [he, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul] at hy
    exact ⟨y, (smul_right_injective AssemblyVector hz hy).symm⟩
  exact ⟨invariant_of_domain T r ⟨c, hc⟩ _ hK,
    invariant_of_domain T r ⟨c, hc⟩ _ hU⟩

/-- The two planes associated to a rank-two endomorphism have dimension two. -/
theorem planes_finrank (B : AssemblyMatrix) (hB : B.rank = 2) :
    Module.finrank ℂ (LinearMap.ker B.mulVecLin) = 2 ∧
      Module.finrank ℂ (LinearMap.range B.mulVecLin) = 2 := by
  have hn := B.mulVecLin.finrank_range_add_finrank_ker
  have hr : Module.finrank ℂ (LinearMap.range B.mulVecLin) = 2 := hB
  simp only [Module.finrank_pi, Fintype.card_fin, hr] at hn
  exact ⟨by omega, hr⟩

/-- Two invariant planes either coincide, are complementary, or already give
a common invariant line and therefore a small slice. -/
theorem invariant_planes_alternatives (T : Tensor3 ℂ 4 4 4)
    (K U : Submodule ℂ AssemblyVector)
    (hK : Module.finrank ℂ K = 2) (hU : Module.finrank ℂ U = 2)
    (hiK : ∀ k, ∀ x ∈ K, (T k).mulVec x ∈ K)
    (hiU : ∀ k, ∀ x ∈ U, (T k).mulVec x ∈ U) :
    AssemblySmallSlice T ∨ K = U ∨ IsCompl K U := by
  have hd : Module.finrank ℂ (K ⊓ U : Submodule ℂ AssemblyVector) ≤ 2 :=
    (Submodule.finrank_mono inf_le_left).trans_eq hK
  by_cases hzero : Module.finrank ℂ (K ⊓ U : Submodule ℂ AssemblyVector) = 0
  · exact Or.inr (Or.inr ((Submodule.isCompl_iff_disjoint K U (by simp [hK, hU])).mpr
      (disjoint_iff.mpr (Submodule.finrank_eq_zero.mp hzero))))
  by_cases hone : Module.finrank ℂ (K ⊓ U : Submodule ℂ AssemblyVector) = 1
  · exact Or.inl (CentralMemberBlockReduction.smallSlice_of_invariant_line T _ hone
      (fun k x hx ↦ ⟨hiK k x hx.1, hiU k x hx.2⟩))
  have htwo : Module.finrank ℂ (K ⊓ U : Submodule ℂ AssemblyVector) = 2 := by omega
  have heK : K ⊓ U = K := Submodule.eq_of_le_of_finrank_eq inf_le_left (htwo.trans hK.symm)
  have heU : K ⊓ U = U := Submodule.eq_of_le_of_finrank_eq inf_le_right (htwo.trans hU.symm)
  exact Or.inr (Or.inl (heK.symm.trans heU))

/-- The geometric trichotomy in dimension one, before choosing adapted block
coordinates. No generic-invariance hypothesis remains in the conclusion. -/
theorem span_one_planes (T : Tensor3 ℂ 4 4 4) (r : Coeff)
    (a : Fin 4 → Coeff) (h : LiftFamilyData T r a)
    (hd : Module.finrank ℂ (liftFamilySpan T r a) = 1) :
    ∃ c ∈ domain T r,
      AssemblySmallSlice T ∨
        LinearMap.ker (lift T r a c).mulVecLin = LinearMap.range (lift T r a c).mulVecLin ∨
        IsCompl (LinearMap.ker (lift T r a c).mulVecLin)
          (LinearMap.range (lift T r a c).mulVecLin) := by
  obtain ⟨c, hc⟩ := h.1
  have hp := fixed_planes_of_span_one T r a h hd hc
  have hdim := planes_finrank _ (lift_rank T r a h hc)
  exact ⟨c, hc, invariant_planes_alternatives T _ _ hdim.1 hdim.2 hp.1 hp.2⟩

/-- A basis adapted to two complementary planes, in the coordinate order used
by `blockUpper`. -/
def complementaryBasis (K U : Submodule ℂ AssemblyVector)
    (hK : Module.finrank ℂ K = 2) (hU : Module.finrank ℂ U = 2) (h : IsCompl K U) :
    Module.Basis (Fin 4) ℂ AssemblyVector :=
  (((Module.finBasisOfFinrankEq ℂ K hK).prod (Module.finBasisOfFinrankEq ℂ U hU)).map
    (K.prodEquivOfIsCompl U h)).reindex finSumFinEquiv

theorem complementaryBasis_left (K U : Submodule ℂ AssemblyVector)
    (hK : Module.finrank ℂ K = 2) (hU : Module.finrank ℂ U = 2) (h : IsCompl K U)
    (i : Fin 2) : complementaryBasis K U hK hU h (i.castAdd 2) =
      (Module.finBasisOfFinrankEq ℂ K hK i : AssemblyVector) := by
  simp only [complementaryBasis, Module.Basis.reindex_apply, Module.Basis.map_apply]
  rw [finSumFinEquiv_symm_apply_castAdd]
  simp [Module.Basis.prod_apply, Submodule.coe_prodEquivOfIsCompl']

theorem complementaryBasis_right (K U : Submodule ℂ AssemblyVector)
    (hK : Module.finrank ℂ K = 2) (hU : Module.finrank ℂ U = 2) (h : IsCompl K U)
    (i : Fin 2) : complementaryBasis K U hK hU h (i.natAdd 2) =
      (Module.finBasisOfFinrankEq ℂ U hU i : AssemblyVector) := by
  simp only [complementaryBasis, Module.Basis.reindex_apply, Module.Basis.map_apply]
  rw [finSumFinEquiv_symm_apply_natAdd]
  simp [Module.Basis.prod_apply, Submodule.coe_prodEquivOfIsCompl']

/-- The standard-coordinate matrix of any actual basis is an invertible matrix. -/
theorem basis_matrix_unit (b : Module.Basis (Fin 4) ℂ AssemblyVector) :
    ∃ P : AssemblyMatrixˣ, ∀ i j, P.val i j = b j i := by
  let b₀ := Pi.basisFun ℂ (Fin 4)
  let S := b₀.toMatrix b
  have hSV : S * b.toMatrix b₀ = 1 := b₀.toMatrix_mul_toMatrix_flip b
  have hu : IsUnit S := (Matrix.isUnit_iff_isUnit_det S).mpr
    (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one (by
      simpa only [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hSV)))
  obtain ⟨P, hP⟩ := hu
  exact ⟨P, fun i j ↦ by simp [hP, S, b₀, Module.Basis.toMatrix_apply]⟩

/-- Complementary invariant planes give the exact block-diagonal form required
by the target, including its invertible coordinate change. -/
theorem blockDiagonalForm_of_complementary_planes (T : Tensor3 ℂ 4 4 4)
    (K U : Submodule ℂ AssemblyVector)
    (hK : Module.finrank ℂ K = 2) (hU : Module.finrank ℂ U = 2) (h : IsCompl K U)
    (hiK : ∀ k, ∀ x ∈ K, (T k).mulVec x ∈ K)
    (hiU : ∀ k, ∀ x ∈ U, (T k).mulVec x ∈ U) : BlockDiagonalForm T := by
  classical
  let u := Module.finBasisOfFinrankEq ℂ K hK
  let v := Module.finBasisOfFinrankEq ℂ U hU
  let b := complementaryBasis K U hK hU h
  obtain ⟨P, hP⟩ := basis_matrix_unit b
  let X : Tensor3 ℂ 2 2 4 := fun k i j ↦
    u.repr ⟨(T k).mulVec (u j), hiK k (u j) (u j).property⟩ i
  let Z : Tensor3 ℂ 2 2 4 := fun k i j ↦
    v.repr ⟨(T k).mulVec (v j), hiU k (v j) (v j).property⟩ i
  have hu (k : Fin 4) (j : Fin 2) :
      ∑ i : Fin 2, X k i j • (u i : AssemblyVector) = (T k).mulVec (u j) := by
    exact congrArg Subtype.val
      (u.sum_repr ⟨(T k).mulVec (u j), hiK k (u j) (u j).property⟩)
  have hv (k : Fin 4) (j : Fin 2) :
      ∑ i : Fin 2, Z k i j • (v i : AssemblyVector) = (T k).mulVec (v j) := by
    exact congrArg Subtype.val
      (v.sum_repr ⟨(T k).mulVec (v j), hiU k (v j) (v j).property⟩)
  have hb0 : b 0 = (u 0 : AssemblyVector) := complementaryBasis_left K U hK hU h 0
  have hb1 : b 1 = (u 1 : AssemblyVector) := complementaryBasis_left K U hK hU h 1
  have hb2 : b 2 = (v 0 : AssemblyVector) := complementaryBasis_right K U hK hU h 0
  have hb3 : b 3 = (v 1 : AssemblyVector) := complementaryBasis_right K U hK hU h 1
  have hM (k : Fin 4) : T k * P.val = P.val * blockUpper (X k) 0 (Z k) := by
    ext i j
    have hcol : (T k * P.val) i j = (T k).mulVec (b j) i := by
      simp only [Matrix.mul_apply, hP, Matrix.mulVec, dotProduct]
    rw [hcol]
    cases j using fin4_rec
    · simpa [Matrix.mul_apply, hP, blockUpper, Fin.sum_univ_succ, hb0, hb1,
        hb2, hb3, mul_comm] using (congrFun (hu k 0) i).symm
    · simpa [Matrix.mul_apply, hP, blockUpper, Fin.sum_univ_succ, hb0, hb1,
        hb2, hb3, mul_comm] using (congrFun (hu k 1) i).symm
    · simpa [Matrix.mul_apply, hP, blockUpper, Fin.sum_univ_succ, hb0, hb1,
        hb2, hb3, mul_comm] using (congrFun (hv k 0) i).symm
    · simpa [Matrix.mul_apply, hP, blockUpper, Fin.sum_univ_succ, hb0, hb1,
        hb2, hb3, mul_comm] using (congrFun (hv k 1) i).symm
  refine ⟨P, X, Z, fun k ↦ ?_⟩
  calc
    T k = (T k * P.val) * P.inv := by rw [Matrix.mul_assoc, P.val_inv, Matrix.mul_one]
    _ = P.val * blockUpper (X k) 0 (Z k) * P.inv := by rw [hM]

/-- The affine-line restriction of a multivariate polynomial. -/
def onLine (p : Coeff) (c d : AssemblyVector) : Polynomial ℂ :=
  MvPolynomial.eval₂ Polynomial.C
    (fun i ↦ Polynomial.C (c i) + Polynomial.X * Polynomial.C (d i - c i)) p

theorem onLine_eval (p : Coeff) (c d : AssemblyVector) (t : ℂ) :
    (onLine p c d).eval t = MvPolynomial.eval (c + t • (d - c)) p := by
  induction p using MvPolynomial.induction_on with
  | C z => simp [onLine]
  | add p q hp hq =>
    simpa only [onLine, MvPolynomial.eval₂_add, Polynomial.eval_add, map_add] using
      congrArg₂ (· + ·) hp hq
  | mul_X p i hp =>
    simp only [onLine, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
      Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      map_mul, MvPolynomial.eval_X, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at *
    rw [hp]

/-- Polynomial continuation from a nonempty ordinary open, proved by exact
restriction to affine lines. -/
theorem polynomial_continuation (p : Coeff) (U : Set AssemblyVector)
    (ho : IsOpen U) (hne : U.Nonempty) (hz : ∀ c ∈ U, MvPolynomial.eval c p = 0) : p = 0 := by
  obtain ⟨c, hc⟩ := hne
  apply MvPolynomial.funext
  intro d
  let q := onLine p c d
  have hline : Continuous (fun t : ℂ ↦ c + t • (d - c)) := by fun_prop
  have hs : {t : ℂ | c + t • (d - c) ∈ U} ∈ 𝓝 0 :=
    hline.continuousAt.preimage_mem_nhds (ho.mem_nhds (by simpa using hc))
  have hq : q = 0 := Polynomial.eq_zero_of_infinite_isRoot q
    ((infinite_of_mem_nhds (0 : ℂ) hs).mono (fun t ht ↦ by
      change q.eval t = 0
      rw [onLine_eval]
      exact hz _ ht))
  have he := congrArg (Polynomial.eval (1 : ℂ)) hq
  simpa [q, onLine_eval] using he

/-- Every cyclic matrix admits a nonsingular symmetric symmetrizer. The
committed companion presentation transports the exact Frobenius pairing. -/
theorem exists_symmetrizer (M : AssemblyMatrix) (hc : AssemblyCyclic M) :
    ∃ ω : AssemblyMatrix, ω.transpose = ω ∧ ω.det ≠ 0 ∧ ω * M = M.transpose * ω := by
  obtain ⟨P, hP⟩ := C2SpectralOpen.exists_companion_intertwiner M hc
  let H := C2SpectralOpen.CyclicWitness.frobeniusMatrix M.charpoly
  have hH : H.transpose = H := by
    ext i j
    cases i using fin4_rec <;> cases j using fin4_rec <;> rfl
  have hdet : H.det = 1 := C2SpectralOpen.CyclicWitness.frobeniusMatrix_det _
  have hHC := C2SpectralOpen.CyclicWitness.frobeniusMatrix_selfAdjoint M.charpoly
  let ω := P.val.transpose * H * P.val
  refine ⟨ω, ?_, ?_, ?_⟩
  · simp only [ω, Matrix.transpose_mul, Matrix.transpose_transpose, hH, Matrix.mul_assoc]
  · simp only [ω, Matrix.det_mul, Matrix.det_transpose, hdet, mul_one]
    exact mul_ne_zero ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit).ne_zero
      ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit).ne_zero
  · have ht := congrArg Matrix.transpose hP
    simp only [Matrix.transpose_mul] at ht
    calc
      ω * M = P.val.transpose * (H * (P.val * M)) := by simp only [ω, Matrix.mul_assoc]
      _ = P.val.transpose * (H *
          (UpperBound.Step2Cyclic.companion M.charpoly * P.val)) := by rw [hP]
      _ = (P.val.transpose * (UpperBound.Step2Cyclic.companion M.charpoly).transpose) *
          H * P.val := by rw [← Matrix.mul_assoc H, hHC]; simp only [H, Matrix.mul_assoc]
      _ = M.transpose * ω := by rw [← ht]; simp only [ω, H, Matrix.mul_assoc]

/-- Equality of kernel and image is exactly the square-zero condition in the
rank-two equal-plane branch. -/
theorem squareZero_of_planes_eq (B : AssemblyMatrix)
    (h : LinearMap.ker B.mulVecLin = LinearMap.range B.mulVecLin) : B * B = 0 := by
  apply Matrix.mulVec_injective
  funext x
  rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
  have hx : B.mulVec x ∈ LinearMap.ker B.mulVecLin := by rw [h]; exact ⟨x, rfl⟩
  exact hx

/-- The annihilator test in `InvariantLiftAt` is an exact matrix identity when
the lift is square-zero. -/
theorem pairing_sandwich_zero (B ω : AssemblyMatrix) (hsq : B * B = 0)
    (hp : ∀ x : AssemblyVector, B.mulVec x = 0 →
      ∀ y : AssemblyVector, x ⬝ᵥ (ω * B).mulVec y = 0) :
    B.transpose * ω * B = 0 := by
  rw [Matrix.mul_assoc]
  apply Matrix.mulVec_injective
  funext y
  rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
  ext i
  change B.col i ⬝ᵥ (ω * B).mulVec y = 0
  apply hp
  have he : (B * B).col i = 0 := by rw [hsq]; rfl
  exact (show B.mulVec (B.col i) = (B * B).col i from rfl).trans he

/-- The annihilator identity for the moving representative continues to its
fixed nonzero generator in dimension one. -/
theorem fixed_pairing_of_span_one (T : Tensor3 ℂ 4 4 4) (r : Coeff)
    (a : Fin 4 → Coeff) (h : LiftFamilyData T r a)
    (hd : Module.finrank ℂ (liftFamilySpan T r a) = 1)
    {c : AssemblyVector} (hc : c ∈ domain T r)
    (hsq : lift T r a c * lift T r a c = 0) :
    ∀ d ∈ domain T r, ∀ ω : AssemblyMatrix, AssemblyCyclicData T d ω →
      (lift T r a c).transpose * ω * lift T r a c = 0 := by
  intro d hd' ω hω
  obtain ⟨z, hz, he⟩ := lift_eq_smul_of_span_one T r a h hd hc hd'
  have hsq' : lift T r a d * lift T r a d = 0 := by
    rw [he, Matrix.smul_mul, Matrix.mul_smul, hsq, smul_zero, smul_zero]
  have hp := pairing_sandwich_zero (lift T r a d) ω hsq'
    ((h.2 d hd'.1 hd'.2).2.2.2 ω hω)
  rw [he, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, smul_eq_zero] at hp
  exact hp.resolve_left (mul_ne_zero hz hz)

/-- In the rank-two square-zero frame, preservation of its kernel is the
vanishing of the lower-left block. -/
theorem upper_of_nilpotent_sandwich (A : AssemblyMatrix)
    (h : CentralMemberBlockReduction.nilpotentBlock * A *
      CentralMemberBlockReduction.nilpotentBlock = 0) :
    ∃ X Y Z : Matrix (Fin 2) (Fin 2) ℂ, A = blockUpper X Y Z := by
  let X : Matrix (Fin 2) (Fin 2) ℂ := !![A 0 0, A 0 1; A 1 0, A 1 1]
  let Y : Matrix (Fin 2) (Fin 2) ℂ := !![A 0 2, A 0 3; A 1 2, A 1 3]
  let Z : Matrix (Fin 2) (Fin 2) ℂ := !![A 2 2, A 2 3; A 3 2, A 3 3]
  have he (i j : Fin 4) := congrFun (congrFun h i) j
  have h20 : A 2 0 = 0 := by simpa [CentralMemberBlockReduction.nilpotentBlock,
    blockUpper, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] using he 0 2
  have h21 : A 2 1 = 0 := by simpa [CentralMemberBlockReduction.nilpotentBlock,
    blockUpper, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] using he 0 3
  have h30 : A 3 0 = 0 := by simpa [CentralMemberBlockReduction.nilpotentBlock,
    blockUpper, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] using he 1 2
  have h31 : A 3 1 = 0 := by simpa [CentralMemberBlockReduction.nilpotentBlock,
    blockUpper, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] using he 1 3
  refine ⟨X, Y, Z, ?_⟩
  ext i j
  cases i using fin4_rec <;> cases j using fin4_rec <;> simp [X, Y, Z, blockUpper, h20, h21, h30, h31]

/-- A nondegenerate symmetric pairing that makes the leading plane isotropic
identifies the two diagonal actions as dual actions. -/
theorem paired_blocks_charpoly (X Y Z : Matrix (Fin 2) (Fin 2) ℂ)
    (ω : AssemblyMatrix) (hs : ω.transpose = ω) (hd : ω.det ≠ 0)
    (hzero : ∀ i j : Fin 2, ω (i.castAdd 2) (j.castAdd 2) = 0)
    (ha : ω * blockUpper X Y Z = (blockUpper X Y Z).transpose * ω) :
    X.charpoly = Z.charpoly := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := !![ω 0 2, ω 0 3; ω 1 2, ω 1 3]
  have hs20 : ω 2 0 = ω 0 2 := congrFun (congrFun hs 0) 2
  have hs21 : ω 2 1 = ω 1 2 := congrFun (congrFun hs 1) 2
  have hs30 : ω 3 0 = ω 0 3 := congrFun (congrFun hs 0) 3
  have hs31 : ω 3 1 = ω 1 3 := congrFun (congrFun hs 1) 3
  have h00 : ω 0 0 = 0 := hzero 0 0
  have h01 : ω 0 1 = 0 := hzero 0 1
  have h10 : ω 1 0 = 0 := hzero 1 0
  have h11 : ω 1 1 = 0 := hzero 1 1
  have hH : H.det ≠ 0 := by
    have hi : Function.Injective H.transpose.mulVec := by
      change Function.Injective H.transpose.mulVecLin
      apply (injective_iff_map_eq_zero _).mpr
      intro v hv
      let w : AssemblyVector := ![v 0, v 1, 0, 0]
      have hw : ω.mulVec w = 0 := by
        ext i
        cases i using fin4_rec
        · simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, h00, h01]
        · simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, h10, h11]
        · simpa [w, H, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hs20, hs21] using
            congrFun hv 0
        · simpa [w, H, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hs30, hs31] using
            congrFun hv 1
      have hw0 : w = 0 :=
        (Matrix.mulVec_injective_iff_isUnit.mpr
          ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)))
            (hw.trans (Matrix.mulVec_zero ω).symm)
      ext i
      cases i using fin2_rec
      · exact congrFun hw0 0
      · exact congrFun hw0 1
    simpa only [Matrix.det_transpose] using
      ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hi)).ne_zero
  have hHZ : X.transpose * H = H * Z := by
    ext i j
    have he := congrFun (congrFun ha (i.castAdd 2)) (j.natAdd 2)
    cases i using fin2_rec <;> cases j using fin2_rec <;>
      simpa [H, blockUpper, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_succ, h00, h01, h10, h11] using he.symm
  simpa only [Matrix.charpoly_transpose] using Matrix.charpoly_eq_of_mul_eq_mul hH hHZ

/-- Universal two-by-two slice combination over the coefficient ring. -/
def polynomialMatrix (X : Tensor3 ℂ 2 2 4) : Matrix (Fin 2) (Fin 2) Coeff :=
  fun i j ↦ ∑ k, MvPolynomial.X k * MvPolynomial.C (X k i j)

theorem eval_polynomialMatrix (X : Tensor3 ℂ 2 2 4) (c : AssemblyVector) :
    (polynomialMatrix X).map (MvPolynomial.eval c) = ∑ k, c k • X k := by
  ext i j
  simp [polynomialMatrix, Matrix.sum_apply]

/-- Equality of the diagonal characteristic polynomials on a nonempty open
holds for every slice combination, as required by `EqualCharpolyBlocks`. -/
theorem charpoly_continuation (X Z : Tensor3 ℂ 2 2 4) (U : Set AssemblyVector)
    (ho : IsOpen U) (hne : U.Nonempty)
    (h : ∀ c ∈ U, (∑ k, c k • X k).charpoly = (∑ k, c k • Z k).charpoly) :
    ∀ c : AssemblyVector, (∑ k, c k • X k).charpoly = (∑ k, c k • Z k).charpoly := by
  intro c
  ext n
  let p : Coeff := (polynomialMatrix X).charpoly.coeff n -
    (polynomialMatrix Z).charpoly.coeff n
  have he (d : AssemblyVector) : MvPolynomial.eval d p =
      (∑ k, d k • X k).charpoly.coeff n - (∑ k, d k • Z k).charpoly.coeff n := by
    simp only [p, map_sub, ← Polynomial.coeff_map, ← Matrix.charpoly_map,
      eval_polynomialMatrix]
  have hp : p = 0 := polynomial_continuation p U ho hne (fun d hd ↦ by
    rw [he, h d hd, sub_self])
  have hv := congrArg (MvPolynomial.eval c) hp
  rw [he, map_zero] at hv
  exact sub_eq_zero.mp hv

/-- Symmetrizers transport by congruence under an arbitrary invertible frame. -/
theorem symmetrizer_in_frame (P : AssemblyMatrixˣ) (M ω : AssemblyMatrix)
    (hs : ω.transpose = ω) (hd : ω.det ≠ 0) (ha : ω * M = M.transpose * ω) :
    let η := P.val.transpose * ω * P.val
    let A := P.inv * M * P.val
    η.transpose = η ∧ η.det ≠ 0 ∧ η * A = A.transpose * η := by
  let η := P.val.transpose * ω * P.val
  let A := P.inv * M * P.val
  have hPA : P.val * A = M * P.val := by
    simp only [A, ← Matrix.mul_assoc, P.val_inv, Matrix.one_mul]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hs, Matrix.mul_assoc]
  · simp only [Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero
      ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit).ne_zero hd)
      ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit).ne_zero
  · calc
      η * A = P.val.transpose * ω * (P.val * A) := by simp only [η, Matrix.mul_assoc]
      _ = P.val.transpose * (ω * M) * P.val := by rw [hPA]; simp only [Matrix.mul_assoc]
      _ = (M * P.val).transpose * ω * P.val := by
        rw [ha, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = A.transpose * η := by
        rw [← hPA, Matrix.transpose_mul]; simp only [η, Matrix.mul_assoc]

/-- The isotropic sandwich becomes vanishing of the leading pairing block in
the square-zero frame. -/
theorem leading_zero_in_frame (P : AssemblyMatrixˣ) (B ω : AssemblyMatrix)
    (hB : B = P.val * CentralMemberBlockReduction.nilpotentBlock * P.inv)
    (hi : B.transpose * ω * B = 0) :
    ∀ i j : Fin 2, (P.val.transpose * ω * P.val) (i.castAdd 2) (j.castAdd 2) = 0 := by
  let N := CentralMemberBlockReduction.nilpotentBlock
  have hBP : B * P.val = P.val * N := by
    rw [hB]; simp only [Matrix.mul_assoc, P.inv_val, Matrix.mul_one, N]
  have hz : N.transpose * (P.val.transpose * ω * P.val) * N = 0 := by
    calc
      _ = (P.val * N).transpose * ω * (P.val * N) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (B * P.val).transpose * ω * (B * P.val) := by rw [hBP]
      _ = P.val.transpose * (B.transpose * ω * B) * P.val := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hi]; simp
  intro i j
  have he := congrFun (congrFun hz (i.natAdd 2)) (j.natAdd 2)
  cases i using fin2_rec <;> cases j using fin2_rec <;>
    simpa [N, CentralMemberBlockReduction.nilpotentBlock, blockUpper,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] using he

/-- A rank-two square-zero member whose kernel is invariant gives an upper
block frame with that member as the invertible corner. -/
theorem upper_frame (T : Tensor3 ℂ 4 4 4) (B : AssemblyMatrix)
    (hr : B.rank = 2) (hsq : B * B = 0)
    (hinv : ∀ k, ∀ x, B.mulVec x = 0 → B.mulVec ((T k).mulVec x) = 0) :
    ∃ (P : AssemblyMatrixˣ) (X Y Z : Tensor3 ℂ 2 2 4),
      B = P.val * CentralMemberBlockReduction.nilpotentBlock * P.inv ∧
      ∀ k, T k = P.val * blockUpper (X k) (Y k) (Z k) * P.inv := by
  obtain ⟨P, hB⟩ := CentralMemberBlockReduction.squareZero_normalForm B hsq hr
  have hBTB (k : Fin 4) : B * T k * B = 0 := by
    apply Matrix.mulVec_injective
    funext x
    have hx : B.mulVec (B.mulVec x) = 0 := by
      rw [Matrix.mulVec_mulVec, hsq, Matrix.zero_mulVec]
    simpa only [Matrix.mulVec_mulVec, Matrix.zero_mulVec, Matrix.mul_assoc] using
      hinv k (B.mulVec x) hx
  have hleft (A : AssemblyMatrix) : P.inv * (P.val * A) = A := by
    rw [← Matrix.mul_assoc, P.inv_val, Matrix.one_mul]
  have hN (k : Fin 4) : CentralMemberBlockReduction.nilpotentBlock *
      (P.inv * T k * P.val) * CentralMemberBlockReduction.nilpotentBlock = 0 := by
    have he := congrArg (fun A : AssemblyMatrix ↦ P.inv * A * P.val) (hBTB k)
    rw [hB] at he
    simpa only [Matrix.mul_assoc, hleft, P.inv_val, Matrix.mul_one,
      Matrix.mul_zero, Matrix.zero_mul] using he
  choose X Y Z he using fun k ↦ upper_of_nilpotent_sandwich _ (hN k)
  refine ⟨P, X, Y, Z, hB, fun k ↦ ?_⟩
  rw [← he k]
  symm
  calc
    P.val * (P.inv * T k * P.val) * P.inv =
        (P.val * P.inv) * T k * (P.val * P.inv) := by simp only [Matrix.mul_assoc]
    _ = T k := by rw [P.val_inv]; simp

/-- Summing upper block matrices is compatible with the slice coordinates. -/
theorem blockUpper_sum (X Y Z : Tensor3 ℂ 2 2 4) (c : AssemblyVector) :
    blockUpper (∑ k, c k • X k) (∑ k, c k • Y k) (∑ k, c k • Z k) =
      ∑ k, c k • blockUpper (X k) (Y k) (Z k) := by
  ext i j
  cases i using fin4_rec <;> cases j using fin4_rec <;> simp [blockUpper, Fin.sum_univ_succ]

/-- The equal-plane branch in dimension one supplies the full
`EqualCharpolyBlocks` interface, including continuation for every combination. -/
theorem equalBlocks_of_span_one_equal_planes (T : Tensor3 ℂ 4 4 4) (r : Coeff)
    (a : Fin 4 → Coeff) (h : LiftFamilyData T r a)
    (hd : Module.finrank ℂ (liftFamilySpan T r a) = 1)
    {c : AssemblyVector} (hc : c ∈ domain T r)
    (heq : LinearMap.ker (lift T r a c).mulVecLin =
      LinearMap.range (lift T r a c).mulVecLin) : EqualCharpolyBlocks T := by
  let B := lift T r a c
  have hsq : B * B = 0 := squareZero_of_planes_eq B heq
  have hi := fixed_planes_of_span_one T r a h hd hc
  obtain ⟨P, X, Y, Z, hB, hT⟩ := upper_frame T B (lift_rank T r a h hc) hsq hi.1
  refine ⟨P, X, Y, Z, (fun i ↦ MvPolynomial.eval c (a i) / MvPolynomial.eval c r),
    1, by simp, hT, hB, ?_⟩
  apply charpoly_continuation X Z (domain T r) (domain_isOpen T r) ⟨c, hc⟩
  intro d hd'
  let M := assemblyCombination T d
  obtain ⟨ω, hs, hdet, hself⟩ := exists_symmetrizer M hd'.1
  have hform := symmetrizer_in_frame P M ω hs hdet hself
  have hpair : B.transpose * ω * B = 0 :=
    fixed_pairing_of_span_one T r a h hd hc hsq d hd' ω ⟨hd'.1, hs, hdet, hself⟩
  have hlead := leading_zero_in_frame P B ω hB hpair
  have hsum : M = P.val *
      blockUpper (∑ k, d k • X k) (∑ k, d k • Y k) (∑ k, d k • Z k) * P.inv := by
    rw [blockUpper_sum]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, ← hT]
    rfl
  have hleft (A : AssemblyMatrix) : P.inv * (P.val * A) = A := by
    rw [← Matrix.mul_assoc, P.inv_val, Matrix.one_mul]
  have hframe : P.inv * M * P.val =
      blockUpper (∑ k, d k • X k) (∑ k, d k • Y k) (∑ k, d k • Z k) := by
    rw [hsum]
    simp only [Matrix.mul_assoc, hleft, P.inv_val, Matrix.mul_one]
  apply paired_blocks_charpoly _ _ _ _ hform.1 hform.2.1 hlead
  rw [← hframe]
  exact hform.2.2

/-- The low-dimensional conclusion is unconditional for dimension one. -/
theorem lowDimension_of_span_one (T : Tensor3 ℂ 4 4 4) (r : Coeff)
    (a : Fin 4 → Coeff) (h : LiftFamilyData T r a)
    (hd : Module.finrank ℂ (liftFamilySpan T r a) = 1) :
    AssemblySmallSlice T ∨ BlockDiagonalForm T ∨ EqualCharpolyBlocks T := by
  obtain ⟨c, hc, hsmall | hequal | hcompl⟩ := span_one_planes T r a h hd
  · exact Or.inl hsmall
  · exact Or.inr (Or.inr (equalBlocks_of_span_one_equal_planes T r a h hd hc hequal))
  · have hi := fixed_planes_of_span_one T r a h hd hc
    have hdim := planes_finrank _ (lift_rank T r a h hc)
    exact Or.inr (Or.inl (blockDiagonalForm_of_complementary_planes T _ _
      hdim.1 hdim.2 hcompl hi.1 hi.2))

/-- Dimension two admits two actual representatives spanning the lift space;
no projective limit or rank assumption on such a limit is used. -/
theorem spanning_pair_of_span_two (T : Tensor3 ℂ 4 4 4) (r : Coeff)
    (a : Fin 4 → Coeff) (h : LiftFamilyData T r a)
    (hd : Module.finrank ℂ (liftFamilySpan T r a) = 2) :
    ∃ c ∈ domain T r, ∃ d ∈ domain T r,
      Submodule.span ℂ {lift T r a c, lift T r a d} = liftFamilySpan T r a := by
  classical
  obtain ⟨c, hc⟩ := h.1
  let L := Submodule.span ℂ {lift T r a c}
  have hL : Module.finrank ℂ L = 1 := finrank_span_singleton (lift_ne_zero T r a h hc)
  have hex : ∃ d ∈ domain T r, lift T r a d ∉ L := by
    by_contra! hn
    have hle : liftFamilySpan T r a ≤ L := Submodule.span_le.mpr (by
      rintro B ⟨d, hd', hr, rfl⟩
      exact hn d ⟨hd', hr⟩)
    have hm := Submodule.finrank_mono hle
    rw [hd, hL] at hm
    omega
  obtain ⟨d, hd', hn⟩ := hex
  let S := Submodule.span ℂ {lift T r a c, lift T r a d}
  have hS : S ≤ liftFamilySpan T r a := Submodule.span_le.mpr
    (Set.pair_subset_iff.mpr ⟨lift_mem_span T r a hc, lift_mem_span T r a hd'⟩)
  have hLS : L ≤ S := Submodule.span_mono (by
    intro x hx
    exact Or.inl (Set.mem_singleton_iff.mp hx))
  have hlt : L < S := lt_of_le_of_ne hLS (by
    intro he
    apply hn
    rw [he]
    exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hdim := Submodule.finrank_lt_finrank_of_lt hlt
  rw [hL] at hdim
  refine ⟨c, hc, d, hd', Submodule.eq_of_le_of_finrank_le hS ?_⟩
  change Module.finrank ℂ (liftFamilySpan T r a) ≤ Module.finrank ℂ S
  rw [hd]
  omega

/-- If both the common kernel and the common cokernel vanish, addition of two
rank-two maps is invertible. This is the exact final contradiction in §6.2 Two. -/
theorem sum_isUnit_of_planes (B C : AssemblyMatrix) (hB : B.rank = 2) (hC : C.rank = 2)
    (hk : LinearMap.ker B.mulVecLin ⊓ LinearMap.ker C.mulVecLin = ⊥)
    (hu : LinearMap.range B.mulVecLin ⊔ LinearMap.range C.mulVecLin = ⊤) :
    IsUnit (B + C) := by
  have hdis : Disjoint (LinearMap.range B.mulVecLin) (LinearMap.range C.mulVecLin) := by
    apply disjoint_iff.mpr
    apply Submodule.finrank_eq_zero.mp
    have hd := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range B.mulVecLin) (LinearMap.range C.mulVecLin)
    rw [hu, finrank_top] at hd
    have hn : Module.finrank ℂ AssemblyVector = 4 := by simp
    rw [hn] at hd
    change 4 + Module.finrank ℂ
      (LinearMap.range B.mulVecLin ⊓ LinearMap.range C.mulVecLin :
        Submodule ℂ AssemblyVector) = B.rank + C.rank at hd
    rw [hB, hC] at hd
    exact Nat.add_left_cancel (show 4 + Module.finrank ℂ
      (LinearMap.range B.mulVecLin ⊓ LinearMap.range C.mulVecLin :
        Submodule ℂ AssemblyVector) = 4 + 0 by simpa using hd)
  apply Matrix.mulVec_injective_iff_isUnit.mp
  change Function.Injective (B + C).mulVecLin
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hsum : B.mulVec x + C.mulVec x = 0 := by
    simpa only [Matrix.mulVecLin_apply, Matrix.add_mulVec] using hx
  have hb : B.mulVec x = 0 := by
    have hm : B.mulVec x ∈ LinearMap.range B.mulVecLin ⊓ LinearMap.range C.mulVecLin :=
      ⟨⟨x, rfl⟩, ⟨-x, by
        simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_neg] using
          (eq_neg_of_add_eq_zero_left hsum).symm⟩⟩
    simpa only [hdis.eq_bot, Submodule.mem_bot] using hm
  have hc : C.mulVec x = 0 := by simpa only [hb, zero_add] using hsum
  have hm : x ∈ LinearMap.ker B.mulVecLin ⊓ LinearMap.ker C.mulVecLin := ⟨hb, hc⟩
  simpa only [hk, Submodule.mem_bot] using hm

/-- The standing pencil exclusion forces a common kernel or a proper common
image for any two actual rank-two slices. -/
theorem rankTwo_pair_planes (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (b c : AssemblyVector) (hb : (assemblyCombination T b).rank = 2)
    (hc : (assemblyCombination T c).rank = 2) :
    LinearMap.ker (assemblyCombination T b).mulVecLin ⊓
        LinearMap.ker (assemblyCombination T c).mulVecLin ≠ ⊥ ∨
      LinearMap.range (assemblyCombination T b).mulVecLin ⊔
        LinearMap.range (assemblyCombination T c).mulVecLin ≠ ⊤ := by
  by_contra! hn
  have hu := sum_isUnit_of_planes _ _ hb hc hn.1 hn.2
  have hd := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  exact hT.2.2 (gap_step3RankTwoPairDiagonalizable T ⟨b, c, hb, hc, hd⟩)

/-- Evaluation of a matrix at a fixed vector, as a linear map in the matrix. -/
def matrixAction (x : AssemblyVector) : AssemblyMatrix →ₗ[ℂ] AssemblyVector where
  toFun B := B.mulVec x
  map_add' B C := Matrix.add_mulVec B C x
  map_smul' z B := Matrix.smul_mulVec z B x

/-- The common kernel of a spanning pair is killed by the entire lift span. -/
theorem span_pair_kills (T : Tensor3 ℂ 4 4 4) (r : Coeff) (a : Fin 4 → Coeff)
    (B C : AssemblyMatrix)
    (hspan : Submodule.span ℂ {B, C} = liftFamilySpan T r a)
    {x : AssemblyVector} (hx : B.mulVec x = 0 ∧ C.mulVec x = 0) :
    ∀ D ∈ liftFamilySpan T r a, D.mulVec x = 0 := by
  have hle : liftFamilySpan T r a ≤ LinearMap.ker (matrixAction x) := by
    rw [← hspan]
    exact Submodule.span_le.mpr (Set.pair_subset_iff.mpr hx)
  exact fun D hD ↦ hle hD

/-- Once a complementary direction has been chosen, the density argument
proves its invariance on the common kernel. The coefficient of that direction
is explicitly required to be nonzero on the restricted parameter domain. -/
theorem common_kernel_invariant (T : Tensor3 ℂ 4 4 4) (r : Coeff)
    (a : Fin 4 → Coeff) (h : LiftFamilyData T r a) (B C N : AssemblyMatrix)
    (hspan : Submodule.span ℂ {B, C} = liftFamilySpan T r a)
    (E : Submodule ℂ AssemblyVector) (hE : E ≠ ⊤)
    (hdecomp : ∀ c : AssemblyVector, c ∉ E →
      ∃ (u v : ℂ) (D : AssemblyMatrix), v ≠ 0 ∧ D ∈ liftFamilySpan T r a ∧
        assemblyCombination T c = u • 1 + v • N + D) :
    ∀ x : AssemblyVector, B.mulVec x = 0 → C.mulVec x = 0 →
      B.mulVec (N.mulVec x) = 0 ∧ C.mulVec (N.mulVec x) = 0 := by
  intro x hBx hCx
  have hkill := span_pair_kills T r a B C hspan ⟨hBx, hCx⟩
  have hle : liftFamilySpan T r a ≤ LinearMap.ker (matrixAction (N.mulVec x)) := by
    rw [← span_restrict_parameters T r a E hE]
    apply Submodule.span_le.mpr
    rintro _ ⟨c, hc, hnot, rfl⟩
    obtain ⟨u, v, D, hv, hD, he⟩ := hdecomp c hnot
    have hb : (lift T r a c).mulVec x = 0 := hkill _ (lift_mem_span T r a hc)
    have hd : D.mulVec x = 0 := hkill D hD
    have hi := (h.2 c hc.1 hc.2).2.1 x hb
    change (lift T r a c).mulVec ((assemblyCombination T c).mulVec x) = 0 at hi
    rw [he, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, hd, add_zero, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, hb, smul_zero, zero_add, smul_eq_zero] at hi
    exact hi.resolve_left hv
  have hB : B ∈ liftFamilySpan T r a := hspan ▸ Submodule.subset_span (Set.mem_insert _ _)
  have hC : C ∈ liftFamilySpan T r a :=
    hspan ▸ Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  exact ⟨hle hB, hle hC⟩

/-- On a nonzero invariant subspace, actions in the span of the identity and
one endomorphism have a common eigenvector over `ℂ`. -/
theorem smallSlice_of_two_actions (T : Tensor3 ℂ 4 4 4) (N : AssemblyMatrix)
    (K : Submodule ℂ AssemblyVector) (hK : K ≠ ⊥)
    (hinv : ∀ x ∈ K, N.mulVec x ∈ K)
    (hact : ∀ k, ∃ u v : ℂ, ∀ x ∈ K, (T k).mulVec x = u • x + v • N.mulVec x) :
    AssemblySmallSlice T := by
  classical
  let : Nontrivial K := Submodule.nontrivial_iff_ne_bot.mpr hK
  let f : Module.End ℂ K := N.mulVecLin.restrict hinv
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  have hx0 : (x : AssemblyVector) ≠ 0 := fun hz ↦ hx.2 (Subtype.ext hz)
  have hNx : N.mulVec x = μ • (x : AssemblyVector) := congrArg Subtype.val hx.apply_eq_smul
  choose u v he using hact
  apply smallSlice_of_right_eigenvector T x hx0 (fun k ↦ u k + v k * μ)
  intro k
  rw [he k x x.property, hNx, smul_smul, ← add_smul]

/-- An identity cannot lie in the span of two standing rank-two slices: that
would make their common kernel zero and their common image the whole space. -/
theorem identity_not_in_rankTwo_span (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (b c : AssemblyVector) (hb : (assemblyCombination T b).rank = 2)
    (hc : (assemblyCombination T c).rank = 2) :
    (1 : AssemblyMatrix) ∉ Submodule.span ℂ {assemblyCombination T b, assemblyCombination T c} := by
  intro hi
  obtain ⟨u, v, he⟩ := Submodule.mem_span_pair.mp hi
  have hk : LinearMap.ker (assemblyCombination T b).mulVecLin ⊓
      LinearMap.ker (assemblyCombination T c).mulVecLin = ⊥ := by
    apply bot_unique
    intro x hx
    have hh := congrArg (fun A : AssemblyMatrix ↦ A.mulVec x) he
    simpa only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      show (assemblyCombination T b).mulVec x = 0 from hx.1,
      show (assemblyCombination T c).mulVec x = 0 from hx.2,
      smul_zero, add_zero, Submodule.mem_bot] using hh.symm
  have hu : LinearMap.range (assemblyCombination T b).mulVecLin ⊔
      LinearMap.range (assemblyCombination T c).mulVecLin = ⊤ := by
    apply top_unique
    intro x _
    have hh := congrArg (fun A : AssemblyMatrix ↦ A.mulVec x) he
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hh
    rw [← hh]
    exact Submodule.add_mem_sup
      (Submodule.smul_mem _ u (LinearMap.mem_range_self _ x))
      (Submodule.smul_mem _ v (LinearMap.mem_range_self _ x))
  exact (rankTwo_pair_planes T hT b c hb hc).elim (fun h ↦ h hk) (fun h ↦ h hu)

/-- Complete a two-dimensional coefficient space and the identity direction
to a frame. The exceptional hyperplane and nonzero coefficient are explicit. -/
theorem coefficient_complement (V : Submodule ℂ AssemblyVector)
    (hV : Module.finrank ℂ V = 2) (e : AssemblyVector) (he : e ∉ V) :
    ∃ (n : AssemblyVector) (E : Submodule ℂ AssemblyVector), E ≠ ⊤ ∧
      ∀ c : AssemblyVector, ∃ (u v : ℂ) (D : AssemblyVector), D ∈ V ∧
        c = u • e + v • n + D ∧ (c ∉ E → v ≠ 0) := by
  let E := V ⊔ Submodule.span ℂ {e}
  have hdE : Module.finrank ℂ E = 3 := (Submodule.finrank_sup_span_singleton he).trans (by rw [hV])
  have hE : E ≠ ⊤ := by intro hz; rw [hz, finrank_top] at hdE; norm_num at hdE
  obtain ⟨n, hn⟩ : ∃ n : AssemblyVector, n ∉ E := by
    by_contra! hz
    exact hE (top_unique (fun x _ ↦ hz x))
  have htop : E ⊔ Submodule.span ℂ {n} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Submodule.finrank_sup_span_singleton hn, hdE]
    simp
  refine ⟨n, E, hE, fun c ↦ ?_⟩
  have hc : c ∈ E ⊔ Submodule.span ℂ {n} := by rw [htop]; trivial
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hc
  obtain ⟨D, hD, w, hw, hDw⟩ := Submodule.mem_sup.mp hy
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp hw
  obtain ⟨v, hv⟩ := Submodule.mem_span_singleton.mp hz
  have heq : c = u • e + v • n + D := by rw [← hyz, ← hDw, ← hu, ← hv]; abel
  refine ⟨u, v, D, hD, heq, fun hc hv0 ↦ ?_⟩
  apply hc
  rw [heq, hv0, zero_smul, add_zero]
  exact E.add_mem (E.smul_mem u
    ((le_sup_right : Submodule.span ℂ {e} ≤ E) (Submodule.mem_span_singleton_self e)))
    ((le_sup_left : V ≤ E) hD)

/-- The coefficient frame gives all matrix decompositions used in dimension
two, with a single proper exceptional hyperplane. -/
theorem pair_complement (T : Tensor3 ℂ 4 4 4) (r : Coeff) (a : Fin 4 → Coeff)
    (hT : AssemblyStanding T) (b c : AssemblyVector)
    (hb : (assemblyCombination T b).rank = 2) (hc : (assemblyCombination T c).rank = 2)
    (hspan : Submodule.span ℂ {assemblyCombination T b, assemblyCombination T c} =
      liftFamilySpan T r a) (hd : Module.finrank ℂ (liftFamilySpan T r a) = 2) :
    ∃ (N : AssemblyMatrix) (E : Submodule ℂ AssemblyVector), E ≠ ⊤ ∧
      ∀ d : AssemblyVector, ∃ (u v : ℂ) (D : AssemblyMatrix), D ∈ liftFamilySpan T r a ∧
        assemblyCombination T d = u • 1 + v • N + D ∧ (d ∉ E → v ≠ 0) := by
  classical
  let F := CommutingCentralReduction.combination T
  let V := Submodule.span ℂ {b, c}
  have hmap : V.map F = liftFamilySpan T r a := by
    rw [Submodule.map_span, Set.image_pair]
    exact hspan
  have hVle : Module.finrank ℂ V ≤ 2 := by
    have hle := finrank_span_finset_le_card (R := ℂ) ({b, c} : Finset AssemblyVector)
    have hcard : ({b, c} : Finset AssemblyVector).card ≤ 2 := by
      rcases (Finset.card_pair_eq_one_or_two (a := b) (b := c)) with h | h <;> omega
    have hset : (({b, c} : Finset AssemblyVector) : Set AssemblyVector) = {b, c} := by
      ext x
      simp
    change Module.finrank ℂ (Submodule.span ℂ
      (({b, c} : Finset AssemblyVector) : Set AssemblyVector)) ≤ _ at hle
    rw [hset] at hle
    exact hle.trans hcard
  have hV : Module.finrank ℂ V = 2 := by
    have hle := Submodule.finrank_map_le F V
    rw [hmap, hd] at hle
    omega
  have hF0 : F (Pi.single 0 1) = 1 :=
    (CommutingCentralReduction.combination_single T 0).trans hT.1
  have he : (Pi.single 0 1 : AssemblyVector) ∉ V := by
    intro he
    have hm : F (Pi.single 0 1) ∈ V.map F := ⟨_, he, rfl⟩
    rw [hmap, hF0, ← hspan] at hm
    exact identity_not_in_rankTwo_span T hT b c hb hc hm
  obtain ⟨n, E, hE, hframe⟩ := coefficient_complement V hV (Pi.single 0 1) he
  refine ⟨F n, E, hE, fun d ↦ ?_⟩
  obtain ⟨u, v, D, hD, heq, hv⟩ := hframe d
  refine ⟨u, v, F D, ?_, ?_, hv⟩
  · rw [← hmap]
    exact ⟨D, hD, rfl⟩
  · have hh := congrArg F heq
    change F d = _
    simpa only [map_add, map_smul, hF0] using hh

/-- Left evaluation is linear in the matrix. -/
def leftAction (x : AssemblyVector) : AssemblyMatrix →ₗ[ℂ] AssemblyVector where
  toFun B := Matrix.vecMul x B
  map_add' B C := Matrix.vecMul_add B C x
  map_smul' z B := Matrix.vecMul_smul x z B

theorem span_pair_left_kills (T : Tensor3 ℂ 4 4 4) (r : Coeff) (a : Fin 4 → Coeff)
    (B C : AssemblyMatrix) (hspan : Submodule.span ℂ {B, C} = liftFamilySpan T r a)
    {x : AssemblyVector} (hx : Matrix.vecMul x B = 0 ∧ Matrix.vecMul x C = 0) :
    ∀ D ∈ liftFamilySpan T r a, Matrix.vecMul x D = 0 := by
  have hle : liftFamilySpan T r a ≤ LinearMap.ker (leftAction x) := by
    rw [← hspan]
    exact Submodule.span_le.mpr (Set.pair_subset_iff.mpr hx)
  exact fun D hD ↦ hle hD

/-- The dual continuation argument uses the actual invariant-image witnesses
of each lift, rather than an extra dual-family hypothesis. -/
theorem common_left_kernel_invariant (T : Tensor3 ℂ 4 4 4) (r : Coeff)
    (a : Fin 4 → Coeff) (h : LiftFamilyData T r a) (B C N : AssemblyMatrix)
    (hspan : Submodule.span ℂ {B, C} = liftFamilySpan T r a)
    (E : Submodule ℂ AssemblyVector) (hE : E ≠ ⊤)
    (hdecomp : ∀ c : AssemblyVector, c ∉ E →
      ∃ (u v : ℂ) (D : AssemblyMatrix), v ≠ 0 ∧ D ∈ liftFamilySpan T r a ∧
        assemblyCombination T c = u • 1 + v • N + D) :
    ∀ x : AssemblyVector, Matrix.vecMul x B = 0 → Matrix.vecMul x C = 0 →
      Matrix.vecMul (Matrix.vecMul x N) B = 0 ∧ Matrix.vecMul (Matrix.vecMul x N) C = 0 := by
  intro x hBx hCx
  have hkill := span_pair_left_kills T r a B C hspan ⟨hBx, hCx⟩
  have hle : liftFamilySpan T r a ≤ LinearMap.ker (leftAction (Matrix.vecMul x N)) := by
    rw [← span_restrict_parameters T r a E hE]
    apply Submodule.span_le.mpr
    rintro _ ⟨c, hc, hnot, rfl⟩
    obtain ⟨u, v, D, hv, hD, he⟩ := hdecomp c hnot
    have hb : Matrix.vecMul x (lift T r a c) = 0 := hkill _ (lift_mem_span T r a hc)
    have hd : Matrix.vecMul x D = 0 := hkill D hD
    have hi : Matrix.vecMul (Matrix.vecMul x (assemblyCombination T c)) (lift T r a c) = 0 := by
      ext j
      change Matrix.vecMul (Matrix.vecMul x (assemblyCombination T c)) (lift T r a c) j = (0 : ℂ)
      obtain ⟨y, hy⟩ := (h.2 c hc.1 hc.2).2.2.1 (Pi.single j 1)
      change (assemblyCombination T c).mulVec ((lift T r a c).mulVec (Pi.single j 1)) =
        (lift T r a c).mulVec y at hy
      have hp : x ⬝ᵥ (assemblyCombination T c).mulVec
          ((lift T r a c).mulVec (Pi.single j 1)) = 0 := by
        rw [hy, Matrix.dotProduct_mulVec, hb]
        simp
      simpa only [Matrix.dotProduct_mulVec, dotProduct_single, mul_one] using hp
    rw [he, Matrix.vecMul_add, Matrix.vecMul_add, Matrix.vecMul_smul,
      Matrix.vecMul_smul, Matrix.vecMul_one, hd, add_zero, Matrix.add_vecMul,
      Matrix.smul_vecMul, Matrix.smul_vecMul, hb, smul_zero, zero_add, smul_eq_zero] at hi
    exact hi.resolve_left hv
  have hB : B ∈ liftFamilySpan T r a := hspan ▸ Submodule.subset_span (Set.mem_insert _ _)
  have hC : C ∈ liftFamilySpan T r a :=
    hspan ▸ Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  exact ⟨hle hB, hle hC⟩

/-- A proper common image has a nonzero common left kernel. -/
theorem left_kernel_ne_bot (B C : AssemblyMatrix)
    (hU : LinearMap.range B.mulVecLin ⊔ LinearMap.range C.mulVecLin ≠ ⊤) :
    LinearMap.ker B.transpose.mulVecLin ⊓ LinearMap.ker C.transpose.mulVecLin ≠ ⊥ := by
  let U := LinearMap.range B.mulVecLin ⊔ LinearMap.range C.mulVecLin
  have hann : U.dualAnnihilator ≠ ⊥ := by simpa using hU
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hann
  let v : AssemblyVector := (dotProductEquiv ℂ (Fin 4)).symm f
  have hv0 : v ≠ 0 := by simpa [v] using hf0
  have hv : dotProductEquiv ℂ (Fin 4) v = f := (dotProductEquiv ℂ (Fin 4)).apply_symm_apply f
  have hz (A : AssemblyMatrix) (hA : LinearMap.range A.mulVecLin ≤ U) : Matrix.vecMul v A = 0 := by
    ext j
    change (dotProductEquiv ℂ (Fin 4) v) (A.col j) = 0
    rw [hv]
    apply (Submodule.mem_dualAnnihilator f).mp hf
    exact hA ⟨Pi.single j 1, by simp⟩
  have hb : B.transpose.mulVec v = 0 := by
    simpa only [Matrix.mulVec_transpose] using hz B le_sup_left
  have hc : C.transpose.mulVec v = 0 := by
    simpa only [Matrix.mulVec_transpose] using hz C le_sup_right
  intro he
  have hm : v ∈ LinearMap.ker B.transpose.mulVecLin ⊓ LinearMap.ker C.transpose.mulVecLin := ⟨hb, hc⟩
  rw [he, Submodule.mem_bot] at hm
  exact hv0 hm

/-- The common-left-eigenvector exit, with the same exact spectral argument
as its right-handed counterpart. -/
theorem smallSlice_of_two_left_actions (T : Tensor3 ℂ 4 4 4) (N : AssemblyMatrix)
    (K : Submodule ℂ AssemblyVector) (hK : K ≠ ⊥)
    (hinv : ∀ x ∈ K, Matrix.vecMul x N ∈ K)
    (hact : ∀ k, ∃ u v : ℂ, ∀ x ∈ K, Matrix.vecMul x (T k) = u • x + v • Matrix.vecMul x N) :
    AssemblySmallSlice T := by
  classical
  let : Nontrivial K := Submodule.nontrivial_iff_ne_bot.mpr hK
  let f : Module.End ℂ K := N.vecMulLinear.restrict hinv
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  have hx0 : (x : AssemblyVector) ≠ 0 := fun hz ↦ hx.2 (Subtype.ext hz)
  have hNx : Matrix.vecMul (x : AssemblyVector) N = μ • (x : AssemblyVector) :=
    congrArg Subtype.val hx.apply_eq_smul
  choose u v he using hact
  apply smallSlice_of_left_eigenvector T x hx0 (fun k ↦ u k + v k * μ)
  intro k
  rw [he k x x.property, hNx, smul_smul, ← add_smul]

/-- The two-dimensional case gives a small slice in one of the other modes.
All complements, open restrictions, invariant spaces, and eigenvectors are
derived from the original lift data. -/
theorem smallSlice_of_span_two (T : Tensor3 ℂ 4 4 4) (r : Coeff)
    (a : Fin 4 → Coeff) (hT : AssemblyStanding T) (h : LiftFamilyData T r a)
    (hd : Module.finrank ℂ (liftFamilySpan T r a) = 2) : AssemblySmallSlice T := by
  obtain ⟨c₀, hc₀, d₀, hd₀, hsp⟩ := spanning_pair_of_span_two T r a h hd
  let b : AssemblyVector := fun i ↦ MvPolynomial.eval c₀ (a i) / MvPolynomial.eval c₀ r
  let c : AssemblyVector := fun i ↦ MvPolynomial.eval d₀ (a i) / MvPolynomial.eval d₀ r
  let B := assemblyCombination T b
  let C := assemblyCombination T c
  have hB : B.rank = 2 := lift_rank T r a h hc₀
  have hC : C.rank = 2 := lift_rank T r a h hd₀
  have hspan : Submodule.span ℂ {B, C} = liftFamilySpan T r a := hsp
  obtain ⟨N, E, hE, hdecomp⟩ := pair_complement T r a hT b c hB hC hspan hd
  have hout (d : AssemblyVector) (hnot : d ∉ E) :
      ∃ (u v : ℂ) (D : AssemblyMatrix), v ≠ 0 ∧ D ∈ liftFamilySpan T r a ∧
        assemblyCombination T d = u • 1 + v • N + D := by
    obtain ⟨u, v, D, hD, he, hv⟩ := hdecomp d
    exact ⟨u, v, D, hv hnot, hD, he⟩
  have hright := common_kernel_invariant T r a h B C N hspan E hE hout
  have hleft := common_left_kernel_invariant T r a h B C N hspan E hE hout
  rcases rankTwo_pair_planes T hT b c hB hC with hk | hu
  · let K := LinearMap.ker B.mulVecLin ⊓ LinearMap.ker C.mulVecLin
    apply smallSlice_of_two_actions T N K hk
    · intro x hx
      exact hright x hx.1 hx.2
    · intro k
      obtain ⟨u, v, D, hD, he, _⟩ := hdecomp (Pi.single k 1)
      have he' : T k = u • 1 + v • N + D := by simpa [assemblyCombination] using he
      refine ⟨u, v, fun x hx ↦ ?_⟩
      have hz : D.mulVec x = 0 := span_pair_kills T r a B C hspan ⟨hx.1, hx.2⟩ D hD
      rw [he', Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, hz, add_zero]
  · let K := LinearMap.ker B.transpose.mulVecLin ⊓ LinearMap.ker C.transpose.mulVecLin
    apply smallSlice_of_two_left_actions T N K (left_kernel_ne_bot B C hu)
    · intro x hx
      have hx' : Matrix.vecMul x B = 0 ∧ Matrix.vecMul x C = 0 := by
        simpa only [K, Submodule.mem_inf, LinearMap.mem_ker,
          Matrix.mulVecLin_apply, Matrix.mulVec_transpose] using hx
      have hz := hleft x hx'.1 hx'.2
      change B.transpose.mulVec (Matrix.vecMul x N) = 0 ∧
        C.transpose.mulVec (Matrix.vecMul x N) = 0
      simpa only [Matrix.mulVec_transpose] using hz
    · intro k
      obtain ⟨u, v, D, hD, he, _⟩ := hdecomp (Pi.single k 1)
      have he' : T k = u • 1 + v • N + D := by simpa [assemblyCombination] using he
      refine ⟨u, v, fun x hx ↦ ?_⟩
      have hx' : Matrix.vecMul x B = 0 ∧ Matrix.vecMul x C = 0 := by
        simpa only [K, Submodule.mem_inf, LinearMap.mem_ker,
          Matrix.mulVecLin_apply, Matrix.mulVec_transpose] using hx
      have hz : Matrix.vecMul x D = 0 := span_pair_left_kills T r a B C hspan hx' D hD
      rw [he', Matrix.vecMul_add, Matrix.vecMul_add, Matrix.vecMul_smul,
        Matrix.vecMul_smul, Matrix.vecMul_one, hz, add_zero]

end Maxrank444.Step1Closure.LiftSpanLowDimension

namespace Maxrank444.Step1Closure

/-- The low-dimensional persistence reduction, with no additional gap hypotheses. -/
theorem gap_liftSpanLowDimension : Gap_LiftSpanLowDimension := by
  intro T r a hT hdata hdim
  rcases LiftSpanLowDimension.span_finrank_cases T r a hdata hdim with hone | htwo
  · exact LiftSpanLowDimension.lowDimension_of_span_one T r a hdata hone
  · exact Or.inl (LiftSpanLowDimension.smallSlice_of_span_two T r a hT hdata htwo)

end Maxrank444.Step1Closure
