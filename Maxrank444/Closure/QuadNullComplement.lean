module

public import Maxrank444.Closure.QuadNullFourRulingReduction
public import Maxrank444.Closure.QuadNullThreeMinors

/-!
# Complementary general points for the smooth null quadric

Exact principal-open selection and basis transport for §4.2 of
`docs/research/step3_final_closure.md`, as checked in §4 of `step3_audit.md`.
The construction of the isotropic rank-two plane and the open tests (9)
are inputs to this file.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.QuadNullComplement

open scoped BigOperators
open MvPolynomial QuadNullThreeMinors QuadNullFourRulingReduction

/-- The smooth quadratic is irreducible, by the rank obstruction to a
product of two linear forms. -/
theorem quadratic_irreducible (Q : AssemblyMatrix) (hQ : Q.transpose = Q)
    (hrank : Q.rank = 4) (h00 : Q 0 0 ≠ 0) : Irreducible (quadratic Q) := by
  have hd := quadratic_degree Q h00
  have hn : quadratic Q ≠ 0 := by
    intro hz
    simp [hz] at hd
  refine ⟨?_, ?_⟩
  · intro hu
    have := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
    omega
  · intro a b hab
    by_cases ha : IsUnit a
    · exact Or.inl ha
    by_cases hb : IsUnit b
    · exact Or.inr hb
    have ha0 : a ≠ 0 := by intro hz; exact hn (by rw [hab, hz, zero_mul])
    have hb0 : b ≠ 0 := by intro hz; exact hn (by rw [hab, hz, mul_zero])
    have hda := degree_pos_of_nonunit a ha0 ha
    have hdb := degree_pos_of_nonunit b hb0 hb
    have hsum : a.totalDegree + b.totalDegree = 2 := by
      rw [← totalDegree_mul_of_isDomain ha0 hb0, ← hab, hd]
    have hda1 : a.totalDegree ≤ 1 := by omega
    have hdb1 : b.totalDegree ≤ 1 := by omega
    have hfactor (c : AssemblyVector) :
        c ⬝ᵥ Q.mulVec c = linear a c * linear b c := by
      have hpos := congrArg (eval c) hab
      have hneg := congrArg (eval (-c)) hab
      have hzero := congrArg (eval (0 : AssemblyVector)) hab
      simp only [map_mul, eval_affine a hda1, eval_affine b hdb1,
        eval_quadratic, map_neg, map_zero, add_zero, Matrix.mulVec_zero,
        zero_dotProduct, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg,
        neg_neg] at hpos hneg hzero
      linear_combination (hpos + hneg) / 2 - hzero
    have hle := product_rank_le_two Q hQ (linear a) (linear b) hfactor
    omega

/-- A nonzero linear test cannot vanish on a nonempty principal open of
an irreducible quadratic hypersurface. -/
theorem open_linear_nonzero (F : Poly) (hF : Irreducible F)
    (hd : F.totalDegree = 2) (P : AssemblyVector → Prop)
    (hg : Step3GeneralOn {c | eval c F = 0} P)
    (f : AssemblyVector →ₗ[ℂ] ℂ) (hf : f ≠ 0) :
    Step3GeneralOn {c | eval c F = 0} (fun c ↦ P c ∧ f c ≠ 0) := by
  classical
  obtain ⟨q, hq, hP⟩ := hg
  have hex : ∃ c, eval c F = 0 ∧ eval c q ≠ 0 ∧ f c ≠ 0 := by
    by_contra! hn
    have hdiv : F ∣ linearPolynomial f := dvd_of_general_zero F _ hF
      ⟨q, hq, fun c hc hqc ↦ by
        change eval c (linearPolynomial f) = 0
        rw [eval_linearPolynomial]
        exact hn c hc hqc⟩
    have hne : linearPolynomial f ≠ 0 := by
      intro hz
      apply hf
      apply LinearMap.ext
      intro c
      have he := eval_linearPolynomial f c
      simpa only [hz, map_zero, LinearMap.zero_apply] using he.symm
    have hle := totalDegree_le_of_dvd_of_isDomain hdiv hne
    have hp := linearPolynomial_degree f
    omega
  obtain ⟨c, hc, hqc, hfc⟩ := hex
  refine ⟨q * linearPolynomial f, ⟨c, hc, ?_⟩, ?_⟩
  · simpa only [map_mul, eval_linearPolynomial] using mul_ne_zero hqc hfc
  · intro x hx hqx
    rw [map_mul, eval_linearPolynomial, mul_ne_zero_iff] at hqx
    exact ⟨hP x hx hqx.1, hqx.2⟩

/-- A proper linear subspace can be avoided inside the same principal open. -/
theorem open_outside_subspace (F : Poly) (hF : Irreducible F)
    (hd : F.totalDegree = 2) (P : AssemblyVector → Prop)
    (hg : Step3GeneralOn {c | eval c F = 0} P)
    (L : Submodule ℂ AssemblyVector) (hL : L < ⊤) :
    Step3GeneralOn {c | eval c F = 0} (fun c ↦ P c ∧ c ∉ L) := by
  obtain ⟨f, hf, hLf⟩ := L.exists_dual_map_eq_bot_of_lt_top hL inferInstance
  obtain ⟨q, hq, hP⟩ := open_linear_nonzero F hF hd P hg f hf
  refine ⟨q, hq, ?_⟩
  intro c hc hqc
  obtain ⟨hPc, hfc⟩ := hP c hc hqc
  refine ⟨hPc, ?_⟩
  intro hcL
  apply hfc
  have hm : f c ∈ L.map f := Submodule.mem_map.mpr ⟨c, hcL, rfl⟩
  simpa only [hLf, Submodule.mem_bot] using hm

/-- Two points in any prescribed nonempty principal open can be chosen
with independent projections modulo a plane and nonzero polar pairing. -/
theorem complementary_points (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : T 0 = 1) (hQ : Step3Quadratic T Q) (hfour : Q.rank = 4)
    (H : Submodule ℂ AssemblyVector) (hdim : Module.finrank ℂ H = 2)
    (P : AssemblyVector → Prop)
    (hg : Step3GeneralOn {c | c ⬝ᵥ Q.mulVec c = 0} P) :
    ∃ a b : AssemblyVector,
      a ⬝ᵥ Q.mulVec a = 0 ∧ b ⬝ᵥ Q.mulVec b = 0 ∧ P a ∧ P b ∧
      a ∉ H ∧ b ∉ H ⊔ Submodule.span ℂ {a} ∧ a ⬝ᵥ Q.mulVec b ≠ 0 := by
  classical
  have h00 := (step3_quadratic_identity_value T Q hT hQ).2
  have hF := quadratic_irreducible Q hQ.1 hfour h00
  have hd := quadratic_degree Q h00
  have hgen : Step3GeneralOn {c | eval c (quadratic Q) = 0} P := by
    simpa only [eval_quadratic] using hg
  have hHlt : H < ⊤ := Submodule.lt_top_of_finrank_lt_finrank (by rw [hdim]; simp)
  obtain ⟨q, ⟨a, ha, hqa⟩, hPa⟩ :=
    open_outside_subspace (quadratic Q) hF hd P hgen H hHlt
  obtain ⟨hPaa, haH⟩ := hPa a ha hqa
  have ha0 : a ≠ 0 := by
    intro hz
    exact haH (hz ▸ H.zero_mem)
  have hiQ : Function.Injective Q.mulVec := Matrix.mulVec_injective_of_isUnit
    (Matrix.mulVec_surjective_iff_isUnit.mp
      (Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hfour)))
  have hQa : Q.mulVec a ≠ 0 := by
    intro hz
    exact ha0 (hiQ (hz.trans (Matrix.mulVec_zero Q).symm))
  let f := dotProductBilin ℂ ℂ (Q.mulVec a)
  have hf : f ≠ 0 := by
    intro hz
    apply hQa
    funext i
    have he := LinearMap.congr_fun hz (Pi.single i 1)
    simpa [f] using he
  have hLlt : H ⊔ Submodule.span ℂ {a} < ⊤ :=
    Submodule.lt_top_of_finrank_lt_finrank (by
      rw [Submodule.finrank_sup_span_singleton haH, hdim]
      norm_num)
  have hsecond := open_outside_subspace (quadratic Q) hF hd P hgen
    (H ⊔ Submodule.span ℂ {a}) hLlt
  obtain ⟨r, ⟨b, hb, hrb⟩, hPb⟩ := open_linear_nonzero (quadratic Q) hF hd
    (fun c ↦ P c ∧ c ∉ H ⊔ Submodule.span ℂ {a}) hsecond f hf
  obtain ⟨⟨hPbb, hbH⟩, hfb⟩ := hPb b hb hrb
  have hpair : f b = a ⬝ᵥ Q.mulVec b := by
    change Q.mulVec a ⬝ᵥ b = _
    rw [dotProduct_comm]
    simpa only [hQ.1] using Matrix.dotProduct_transpose_mulVec Q b a
  exact ⟨a, b, (eval_quadratic Q a) ▸ ha, (eval_quadratic Q b) ▸ hb,
    hPaa, hPbb, haH, hbH, hpair ▸ hfb⟩

/-- Complete any nonzero member of the plane to a basis of that plane. -/
theorem complete_plane_member (H : Submodule ℂ AssemblyVector)
    (hdim : Module.finrank ℂ H = 2) (c : AssemblyVector)
    (hc : c ∈ H) (hc0 : c ≠ 0) :
    ∃ d ∈ H, LinearIndependent ℂ ![c, d] ∧
      Submodule.span ℂ (Set.range ![c, d]) = H := by
  classical
  have hex : ∃ d ∈ H, d ∉ Submodule.span ℂ {c} := by
    by_contra! hn
    have hle : H ≤ Submodule.span ℂ {c} := hn
    have hd := Submodule.finrank_mono hle
    rw [hdim, finrank_span_singleton hc0] at hd
    omega
  obtain ⟨d, hd, hdc⟩ := hex
  have hli : LinearIndependent ℂ ![c, d] :=
    (LinearIndependent.pair_iff' hc0).mpr (fun t ht ↦
      hdc (ht ▸ Submodule.smul_mem _ t (Submodule.subset_span (Set.mem_singleton c))))
  refine ⟨d, hd, hli, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    fin_cases i <;> assumption
  · rw [finrank_span_eq_card hli, hdim]
    rfl

/-- The two independent projections give a full coefficient frame. -/
theorem complement_frame (H : Submodule ℂ AssemblyVector)
    (c d a b : AssemblyVector) (hli : LinearIndependent ℂ ![c, d])
    (hspan : Submodule.span ℂ (Set.range ![c, d]) = H)
    (ha : a ∉ H) (hb : b ∉ H ⊔ Submodule.span ℂ {a}) :
    ∃ F : AssemblyMatrixˣ,
      F.val 0 = c ∧ F.val 1 = d ∧ F.val 2 = a ∧ F.val 3 = b := by
  classical
  have hla := hli.finSnoc (hspan.symm ▸ ha)
  have hs : Submodule.span ℂ (Set.range (Fin.snoc ![c, d] a)) =
      H ⊔ Submodule.span ℂ {a} := by
    rw [Fin.range_snoc, Submodule.span_insert, hspan, sup_comm]
  have hlb := hla.finSnoc (hs.symm ▸ hb)
  let M : AssemblyMatrix := Fin.snoc (Fin.snoc ![c, d] a) b
  change LinearIndependent ℂ M.row at hlb
  obtain ⟨F, hF⟩ := Matrix.linearIndependent_row_iff_isUnit.mp hlb
  exact ⟨F, hF ▸ rfl, hF ▸ rfl, hF ▸ rfl, hF ▸ rfl⟩

/-- A coefficient frame gives the required reduction, with its explicit
inverse in the direction of `AssemblyReducesTo`. -/
theorem reduces_of_frame (T : Tensor3 ℂ 4 4 4) (F : AssemblyMatrixˣ) :
    AssemblyReducesTo T (fun i ↦ assemblyCombination T (F.val i)) := by
  classical
  refine ⟨1, 1, F⁻¹, 0, ?_⟩
  change T = fun k ↦ (1 : AssemblyMatrix) *
    (∑ l, F.inv k l • assemblyCombination T (F.val l)) * 1
  funext k
  simp only [Matrix.one_mul, Matrix.mul_one]
  symm
  calc
    _ = ∑ j, (F.inv * F.val) k j • T j := by
      simp only [assemblyCombination, Finset.smul_sum, smul_smul,
        Matrix.mul_apply, Finset.sum_smul]
      exact Finset.sum_comm
    _ = T k := by
      simp only [F.inv_val, Matrix.one_apply, ite_smul, one_smul,
        zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Choose the common tested member in coefficient coordinates, using the
already proved simultaneous choice in the matrix image of `H`. -/
theorem choose_tested_coefficient {ι : Type*} [Fintype ι]
    (T : Tensor3 ℂ 4 4 4) (H : Submodule ℂ AssemblyVector)
    (e l : ι → AssemblyVector)
    (he : ∀ i, ∃ c : H, (assemblyCombination T c.val).mulVec (e i) ≠ 0)
    (hl : ∀ i, ∃ c : H, Matrix.vecMul (l i) (assemblyCombination T c.val) ≠ 0) :
    ∃ c : H, ∀ i, (assemblyCombination T c.val).mulVec (e i) ≠ 0 ∧
      Matrix.vecMul (l i) (assemblyCombination T c.val) ≠ 0 := by
  let A := QuadFrameTransport.frameMap T 1
  let K := H.map A
  have he' (i : ι) : ∃ C : K, C.val.mulVec (e i) ≠ 0 := by
    obtain ⟨c, hc⟩ := he i
    refine ⟨⟨A c.val, Submodule.mem_map.mpr ⟨c.val, c.property, rfl⟩⟩, ?_⟩
    simpa [A, QuadFrameTransport.frameMap_apply, step3InFrame] using hc
  have hl' (i : ι) : ∃ C : K, Matrix.vecMul (l i) C.val ≠ 0 := by
    obtain ⟨c, hc⟩ := hl i
    refine ⟨⟨A c.val, Submodule.mem_map.mpr ⟨c.val, c.property, rfl⟩⟩, ?_⟩
    simpa [A, QuadFrameTransport.frameMap_apply, step3InFrame] using hc
  obtain ⟨C, hC⟩ := choose_ruling_member K e l he' hl'
  obtain ⟨c, hcH, hcC⟩ := Submodule.mem_map.mp C.property
  refine ⟨⟨c, hcH⟩, ?_⟩
  intro i
  have hi := hC i
  rw [← hcC] at hi
  simpa [A, QuadFrameTransport.frameMap_apply, step3InFrame] using hi

/-- A rank-three slice has an exact nonzero outer-product adjugate whose
factors are its right and left null vectors. -/
theorem rank_three_adjugate_factors (B : AssemblyMatrix) (hB : B.rank = 3) :
    ∃ e l : AssemblyVector, B.adjugate = Matrix.vecMulVec e l ∧
      e ≠ 0 ∧ l ≠ 0 ∧ B.mulVec e = 0 ∧ Matrix.vecMul l B = 0 := by
  classical
  have hd : B.det = 0 := by
    by_contra hn
    have hr := Matrix.rank_of_det_ne_zero hn
    rw [hB] at hr
    norm_num at hr
  have hne : B.adjugate ≠ 0 := by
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
    have hentry := congrArg (fun A : AssemblyMatrix ↦ A 3 3) he
    change D.adjugate 3 3 = 0 at hentry
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix, hm, Matrix.det_one] at hentry
    norm_num at hentry
  have hmul : B * B.adjugate = 0 := by rw [Matrix.mul_adjugate, hd, zero_smul]
  have hmul' : B.adjugate * B = 0 := by rw [Matrix.adjugate_mul, hd, zero_smul]
  have hle : B.adjugate.rank ≤ 1 := by
    have hr := Matrix.rank_add_rank_le_card_of_mul_eq_zero hmul
    rw [hB] at hr
    norm_num at hr
    omega
  obtain ⟨e, l, hel⟩ := exists_outerProduct_of_matrix_rank_le_one B.adjugate hle
  change B.adjugate = Matrix.vecMulVec e l at hel
  have he : e ≠ 0 := by
    intro hz
    exact hne (by simp [hel, hz])
  have hl : l ≠ 0 := by
    intro hz
    exact hne (by simp [hel, hz])
  refine ⟨e, l, hel, he, hl, ?_, ?_⟩
  · rw [hel, Matrix.mul_vecMulVec, Matrix.vecMulVec_eq_zero] at hmul
    exact hmul.resolve_right hl
  · rw [hel, Matrix.vecMulVec_mul, Matrix.vecMulVec_eq_zero] at hmul'
    exact hmul'.resolve_left he

/-- Complete the smooth ruling reduction from a rank-two coefficient plane
and a nonempty principal open satisfying (9). The open hypotheses use arbitrary
nonzero null vectors, matching `QuadNullNonvanishing.general_null_tests`.

The construction selects the two complementary points, one common tested
member `C`, its companion `C′`, and the coefficient basis; the exact seed then
comes from `seed_of_ruling_slices`. -/
theorem seed_of_general_null_tests (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : T 0 = 1) (hQ : Step3Quadratic T Q) (hfour : Q.rank = 4)
    (H : Submodule ℂ AssemblyVector) (hdim : Module.finrank ℂ H = 2)
    (hHrank : ∀ c ∈ H, c ≠ 0 → (assemblyCombination T c).rank = 2)
    (hg : Step3GeneralOn {c | c ⬝ᵥ Q.mulVec c = 0} (fun c ↦
      (assemblyCombination T c).rank = 3 ∧
      (∀ e : AssemblyVector, e ≠ 0 → (assemblyCombination T c).mulVec e = 0 →
        ∃ d ∈ H, (assemblyCombination T d).mulVec e ≠ 0) ∧
      (∀ l : AssemblyVector, l ≠ 0 → Matrix.vecMul l (assemblyCombination T c) = 0 →
        ∃ d ∈ H, Matrix.vecMul l (assemblyCombination T d) ≠ 0))) :
    ∃ U, AssemblyReducesTo T U ∧ Nonempty (Step3QuadraticPencilSeed U) := by
  classical
  obtain ⟨a, b, ha, hb, hPa, hPb, haH, hbH, hab⟩ :=
    complementary_points T Q hT hQ hfour H hdim _ hg
  obtain ⟨ea, la, hadj, hea, hla, hAea, hlaA⟩ :=
    rank_three_adjugate_factors (assemblyCombination T a) hPa.1
  obtain ⟨eb, lb, hbdj, heb, hlb, hBeb, hlbB⟩ :=
    rank_three_adjugate_factors (assemblyCombination T b) hPb.1
  have he (i : Fin 2) : ∃ c : H,
      (assemblyCombination T c.val).mulVec ((![ea, eb] : Fin 2 → AssemblyVector) i) ≠ 0 := by
    fin_cases i
    · obtain ⟨c, hcH, hc⟩ := hPa.2.1 ea hea hAea
      exact ⟨⟨c, hcH⟩, hc⟩
    · obtain ⟨c, hcH, hc⟩ := hPb.2.1 eb heb hBeb
      exact ⟨⟨c, hcH⟩, hc⟩
  have hl (i : Fin 2) : ∃ c : H,
      Matrix.vecMul ((![la, lb] : Fin 2 → AssemblyVector) i)
        (assemblyCombination T c.val) ≠ 0 := by
    fin_cases i
    · obtain ⟨c, hcH, hc⟩ := hPa.2.2 la hla hlaA
      exact ⟨⟨c, hcH⟩, hc⟩
    · obtain ⟨c, hcH, hc⟩ := hPb.2.2 lb hlb hlbB
      exact ⟨⟨c, hcH⟩, hc⟩
  obtain ⟨c, hc⟩ := choose_tested_coefficient T H ![ea, eb] ![la, lb] he hl
  have hc0 : c.val ≠ 0 := by
    intro hz
    have ht := (hc 0).1
    simp [hz, assemblyCombination] at ht
  obtain ⟨d, hdH, hcd, hspan⟩ := complete_plane_member H hdim c.val c.property hc0
  obtain ⟨F, hF0, hF1, hF2, hF3⟩ := complement_frame H c.val d a b hcd hspan haH hbH
  let U : Tensor3 ℂ 4 4 4 := fun i ↦ assemblyCombination T (F.val i)
  refine ⟨U, reduces_of_frame T F, ?_⟩
  refine seed_of_ruling_slices U ?_ ?_ ((2 * (a ⬝ᵥ Q.mulVec b)) ^ 2)
    (pow_ne_zero 2 (mul_ne_zero (by norm_num) hab)) ?_ ?_ ?_
  · simpa only [U, hF0] using hHrank c.val c.property hc0
  · simpa only [U, hF1] using hHrank d hdH (hcd.ne_zero 1)
  · intro s t
    simpa only [U, hF2, hF3] using quadratic_pencil_determinant T Q hQ a b ha hb s t
  · simpa only [U, hF0, hF2] using product_test_of_null_vectors
      (assemblyCombination T c.val) (assemblyCombination T a).adjugate ea la
      hadj (hc 0).1 (hc 0).2
  · simpa only [U, hF0, hF3] using product_test_of_null_vectors
      (assemblyCombination T c.val) (assemblyCombination T b).adjugate eb lb
      hbdj (hc 1).1 (hc 1).2

end Maxrank444.QuadNullComplement
