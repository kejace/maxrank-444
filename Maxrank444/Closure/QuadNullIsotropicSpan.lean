module

public import Maxrank444.Closure.QuadNullFourRulingReduction
public import Maxrank444.Closure.QuadNullThreeMinors
public import Maxrank444.Closure.KernelBasePoint

/-!
# The rank-two isotropic plane on the smooth determinant quadric

The span and minors argument in §4.2 of `docs/research/step3_final_closure.md`,
audited in §4 of `docs/research/step3_audit.md`. The input is the general-point
existence of a polar-orthogonal rank-two slice. No assertion about the existence
of that slice is made here.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.QuadNullIsotropicSpan

open scoped BigOperators
open MvPolynomial QuadNullThreeMinors

/-- The coefficient-space span of every rank-two slice. -/
def rankTwoSpan (T : Tensor3 ℂ 4 4 4) : Submodule ℂ AssemblyVector :=
  Submodule.span ℂ {a | (assemblyCombination T a).rank = 2}

theorem rank_two_ne_zero (T : Tensor3 ℂ 4 4 4) (a : AssemblyVector)
    (ha : (assemblyCombination T a).rank = 2) : a ≠ 0 := by
  intro hz
  simp [hz, assemblyCombination] at ha

/-- Pairwise polar orthogonality extends to the entire coefficient span. -/
theorem span_totally_isotropic (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : AssemblyStanding T) (hQ : Step3Quadratic T Q) :
    ∀ x ∈ rankTwoSpan T, ∀ y ∈ rankTwoSpan T, x ⬝ᵥ Q.mulVec y = 0 := by
  intro x hx y hy
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    exact QuadNullFourRulingReduction.rank_two_pair_polar_zero T Q hT hQ x y hx hy
  | zero_left => simp
  | zero_right => simp
  | add_left x y z _ _ _ hx hy => simp [add_dotProduct, hx, hy]
  | add_right x y z _ _ _ hx hy => simp [Matrix.mulVec_add, dotProduct_add, hx, hy]
  | smul_left r x y _ _ h => simp [smul_dotProduct, h]
  | smul_right r x y _ _ h => simp [Matrix.mulVec_smul, dotProduct_smul, h]

/-- Nondegeneracy identifies coefficient vectors with linear polar forms. -/
theorem polar_injective (Q : AssemblyMatrix) (hrank : Q.rank = 4) :
    Function.Injective Q.mulVec := by
  exact Matrix.mulVec_injective_of_isUnit
    (Matrix.mulVec_surjective_iff_isUnit.mp
      (Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hrank)))

/-- Every totally isotropic subspace of a smooth four-dimensional quadric has
vector dimension at most two. -/
theorem isotropic_finrank_le_two (Q : AssemblyMatrix) (hrank : Q.rank = 4)
    (H : Submodule ℂ AssemblyVector)
    (hH : ∀ x ∈ H, ∀ y ∈ H, x ⬝ᵥ Q.mulVec y = 0) :
    Module.finrank ℂ H ≤ 2 := by
  let F : AssemblyVector →ₗ[ℂ] Module.Dual ℂ AssemblyVector :=
    (dotProductBilin ℂ ℂ).comp Q.mulVecLin
  have hiF : Function.Injective F := by
    intro a b hab
    apply polar_injective Q hrank
    ext i
    simpa [F] using congrArg
      (fun f : Module.Dual ℂ AssemblyVector ↦ f (Pi.single i 1)) hab
  have hsF : Function.Surjective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp hiF
  let G := H.dualRestrict.comp F
  have hsG : Function.Surjective G :=
    (Subspace.dualRestrict_surjective (W := H)).comp hsF
  have hd := G.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsG, finrank_top, Subspace.dual_finrank_eq] at hd
  have hle : H ≤ LinearMap.ker G := by
    intro y hy
    apply LinearMap.mem_ker.mpr
    ext z
    change Q.mulVec y ⬝ᵥ z.val = 0
    rw [dotProduct_comm]
    exact hH z.val z.property y hy
  have hl := Submodule.finrank_mono hle
  have hv : Module.finrank ℂ AssemblyVector = 4 := by simp
  rw [hv] at hd
  omega

/-- The rank-four quadratic polynomial is irreducible. The proof uses the
same degree and polarization argument as the rank-three restriction minors. -/
theorem quadratic_irreducible_four (Q : AssemblyMatrix) (hQ : Q.transpose = Q)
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

/-- A general quadric point cannot be polar-orthogonal to one of finitely
many projective rank-two points. Otherwise the irreducible quadratic divides
a product of nonzero linear polar forms, and hence divides one factor. -/
theorem no_finite_projective_cover (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : AssemblyStanding T) (hQ : Step3Quadratic T Q) (hfour : Q.rank = 4)
    (hg : Step3GeneralOn {c | c ⬝ᵥ Q.mulVec c = 0} (fun c ↦
      ∃ a : AssemblyVector, (assemblyCombination T a).rank = 2 ∧
        c ⬝ᵥ Q.mulVec a = 0))
    (s : Finset AssemblyVector) (hs : ∀ a ∈ s, a ≠ 0)
    (hcover : ∀ a, (assemblyCombination T a).rank = 2 →
      ∃ b ∈ s, ∃ t : ℂ, a = t • b) : False := by
  classical
  have h00 := (step3_quadratic_identity_value T Q hT.1 hQ).2
  have hirr := quadratic_irreducible_four Q hQ.1 hfour h00
  let f (a : AssemblyVector) : AssemblyVector →ₗ[ℂ] ℂ :=
    dotProductBilin ℂ ℂ (Q.mulVec a)
  have hlinear (a : AssemblyVector) (ha : a ≠ 0) :
      linearPolynomial (f a) ≠ 0 := by
    intro hz
    apply ha
    apply polar_injective Q hfour
    have hv : Q.mulVec a = 0 := by
      ext i
      have he := congrArg (eval (Pi.single i 1 : AssemblyVector)) hz
      simpa [eval_linearPolynomial, f] using he
    simpa using hv
  have hgeneral : Step3GeneralOn {c | eval c (quadratic Q) = 0}
      (fun c ↦ eval c (∏ a ∈ s, linearPolynomial (f a)) = 0) := by
    obtain ⟨q, hq, hgood⟩ := hg
    refine ⟨q, ?_, ?_⟩
    · simpa only [eval_quadratic] using hq
    · intro c hc hqc
      obtain ⟨a, ha, hca⟩ := hgood c (by simpa only [eval_quadratic] using hc) hqc
      obtain ⟨b, hb, t, hat⟩ := hcover a ha
      have ht : t ≠ 0 := by
        intro hz
        exact rank_two_ne_zero T a ha (by simp [hat, hz])
      rw [map_prod]
      apply Finset.prod_eq_zero hb
      rw [eval_linearPolynomial]
      change Q.mulVec b ⬝ᵥ c = 0
      rw [dotProduct_comm]
      have hm : t * (c ⬝ᵥ Q.mulVec b) = 0 := by
        simpa only [hat, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, mul_comm]
          using hca
      exact (mul_eq_zero.mp hm).resolve_left ht
  have hdiv := dvd_of_general_zero (quadratic Q) (∏ a ∈ s, linearPolynomial (f a))
    hirr hgeneral
  obtain ⟨a, ha, hda⟩ :=
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr).exists_mem_finset_dvd hdiv
  have hdeg := totalDegree_le_of_dvd_of_isDomain hda (hlinear a (hs a ha))
  rw [quadratic_degree Q h00] at hdeg
  have hsmall := linearPolynomial_degree (f a)
  omega

/-- The general polar-incidence hypothesis forces the isotropic span to be
a plane: a line would give a one-point projective cover. -/
theorem span_finrank_eq_two (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : AssemblyStanding T) (hQ : Step3Quadratic T Q) (hfour : Q.rank = 4)
    (hg : Step3GeneralOn {c | c ⬝ᵥ Q.mulVec c = 0} (fun c ↦
      ∃ a : AssemblyVector, (assemblyCombination T a).rank = 2 ∧
        c ⬝ᵥ Q.mulVec a = 0)) :
    Module.finrank ℂ (rankTwoSpan T) = 2 := by
  classical
  have hupper := isotropic_finrank_le_two Q hfour (rankTwoSpan T)
    (span_totally_isotropic T Q hT hQ)
  by_contra hn
  have hlow : Module.finrank ℂ (rankTwoSpan T) ≤ 1 := by omega
  obtain ⟨q, ⟨c, hc, hqc⟩, hgood⟩ := hg
  obtain ⟨a, ha, _⟩ := hgood c hc hqc
  have ha0 := rank_two_ne_zero T a ha
  have haH : a ∈ rankTwoSpan T := Submodule.subset_span ha
  have hle : Submodule.span ℂ ({a} : Set AssemblyVector) ≤ rankTwoSpan T := by
    apply Submodule.span_le.mpr
    intro b hb
    rcases Set.mem_singleton_iff.mp hb with rfl
    exact haH
  have heq : Submodule.span ℂ ({a} : Set AssemblyVector) = rankTwoSpan T :=
    Submodule.eq_of_le_of_finrank_le hle (by rw [finrank_span_singleton ha0]; exact hlow)
  apply no_finite_projective_cover T Q hT hQ hfour ⟨q, ⟨c, hc, hqc⟩, hgood⟩
    {a} (by simpa using ha0)
  intro b hb
  refine ⟨a, Finset.mem_singleton_self a, ?_⟩
  have hbH : b ∈ rankTwoSpan T := Submodule.subset_span hb
  rw [← heq] at hbH
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hbH
  exact ⟨t, ht.symm⟩

/-- The cubic cofactors on the plane force every nonzero member to have
rank two. A rank-three member would make their common projective zero set
finite, contradicting the general polar-incidence hypothesis. -/
theorem span_nonzero_rank_two (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : AssemblyStanding T) (hQ : Step3Quadratic T Q) (hfour : Q.rank = 4)
    (hg : Step3GeneralOn {c | c ⬝ᵥ Q.mulVec c = 0} (fun c ↦
      ∃ a : AssemblyVector, (assemblyCombination T a).rank = 2 ∧
        c ⬝ᵥ Q.mulVec a = 0)) :
    ∀ c ∈ rankTwoSpan T, c ≠ 0 → (assemblyCombination T c).rank = 2 := by
  classical
  intro c hc hc0
  have hdim := span_finrank_eq_two T Q hT hQ hfour hg
  have hnull := span_totally_isotropic T Q hT hQ c hc c hc
  have hdet : (assemblyCombination T c).det = 0 := by
    rw [hQ.2.2, hnull]
    norm_num
  have hlower : 2 ≤ (assemblyCombination T c).rank := by
    by_contra hh
    apply hT.2.1
    refine ⟨0, c, hc0, ?_⟩
    change (assemblyCombination T c).rank ≤ 1
    omega
  have hnotfour : (assemblyCombination T c).rank ≠ 4 := by
    intro hr
    have hu : IsUnit (assemblyCombination T c) :=
      Matrix.mulVec_surjective_iff_isUnit.mp
        (Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hr))
    exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)) hdet
  by_contra hne
  have hthree : (assemblyCombination T c).rank = 3 := by
    have hwidth := Matrix.rank_le_width (assemblyCombination T c)
    omega
  obtain ⟨s, hfinite, hs, hcover⟩ :=
    KernelBasePoint.finite_rank_two_representatives T (rankTwoSpan T) hdim c hc hthree
  apply no_finite_projective_cover T Q hT hQ hfour hg hfinite.toFinset
  · intro a ha
    exact (hs a (hfinite.mem_toFinset.mp ha)).1
  · intro a ha
    obtain ⟨b, hb, t, _, ht⟩ := hcover a (Submodule.subset_span ha)
      (rank_two_ne_zero T a ha) ha
    exact ⟨b, hfinite.mem_toFinset.mpr hb, t, ht⟩

/-- The rank-two coefficient span is a totally isotropic plane consisting
entirely of rank-two slices away from the origin. The only geometric input
beyond the standing hypotheses is the stated general polar incidence. -/
theorem rankTwoSpan_spec (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : AssemblyStanding T) (hQ : Step3Quadratic T Q) (hfour : Q.rank = 4)
    (hg : Step3GeneralOn {c | c ⬝ᵥ Q.mulVec c = 0} (fun c ↦
      ∃ a : AssemblyVector, (assemblyCombination T a).rank = 2 ∧
        c ⬝ᵥ Q.mulVec a = 0)) :
    Module.finrank ℂ (rankTwoSpan T) = 2 ∧
      (∀ x ∈ rankTwoSpan T, ∀ y ∈ rankTwoSpan T, x ⬝ᵥ Q.mulVec y = 0) ∧
      (∀ c ∈ rankTwoSpan T, c ≠ 0 → (assemblyCombination T c).rank = 2) := by
  exact ⟨span_finrank_eq_two T Q hT hQ hfour hg,
    span_totally_isotropic T Q hT hQ, span_nonzero_rank_two T Q hT hQ hfour hg⟩

/-- The polar complement of the rank-two span is the span itself. This is
the form of the plane statement used in the projection argument for (9). -/
theorem span_self_orthogonal (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : AssemblyStanding T) (hQ : Step3Quadratic T Q) (hfour : Q.rank = 4)
    (hg : Step3GeneralOn {c | c ⬝ᵥ Q.mulVec c = 0} (fun c ↦
      ∃ a : AssemblyVector, (assemblyCombination T a).rank = 2 ∧
        c ⬝ᵥ Q.mulVec a = 0))
    (x : AssemblyVector) (hx : ∀ y ∈ rankTwoSpan T, x ⬝ᵥ Q.mulVec y = 0) :
    x ∈ rankTwoSpan T := by
  exact QuadNullFourRulingReduction.isotropic_plane_self_orthogonal Q hQ.1 hfour
    (rankTwoSpan T) (span_finrank_eq_two T Q hT hQ hfour hg)
    (span_totally_isotropic T Q hT hQ) x hx

end Maxrank444.QuadNullIsotropicSpan
