module

public import Maxrank444.Closure.QuadNullFourRulingReduction
public import Maxrank444.Closure.QuadNullThreeMinors

/-!
# Nonvanishing of the null-vector tests on a smooth determinant quadric

Equation (9) of `docs/research/step3_final_closure.md`, §4.2.
The pointwise argument works outside any totally isotropic coefficient plane:
a common nonzero null vector would enlarge that plane to an isotropic subspace.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.QuadNullNonvanishing

open scoped BigOperators
open MvPolynomial
open QuadNullFourRulingReduction QuadNullThreeMinors

theorem combination_add (T : Tensor3 ℂ 4 4 4) (a b : AssemblyVector) :
    assemblyCombination T (a + b) = assemblyCombination T a + assemblyCombination T b := by
  simp only [assemblyCombination, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem quadratic_zero_right (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hQ : Step3Quadratic T Q) (c e : AssemblyVector) (he : e ≠ 0)
    (hc : (assemblyCombination T c).mulVec e = 0) : c ⬝ᵥ Q.mulVec c = 0 := by
  apply sq_eq_zero_iff.mp
  rw [← hQ.2.2 c]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨e, he, hc⟩

theorem quadratic_zero_left (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hQ : Step3Quadratic T Q) (c l : AssemblyVector) (hl : l ≠ 0)
    (hc : Matrix.vecMul l (assemblyCombination T c) = 0) : c ⬝ᵥ Q.mulVec c = 0 := by
  apply sq_eq_zero_iff.mp
  rw [← hQ.2.2 c]
  exact Matrix.exists_vecMul_eq_zero_iff.mp ⟨l, hl, hc⟩

theorem common_right_polar_zero (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hQ : Step3Quadratic T Q) (c d e : AssemblyVector) (he : e ≠ 0)
    (hc : (assemblyCombination T c).mulVec e = 0)
    (hd : (assemblyCombination T d).mulVec e = 0) : c ⬝ᵥ Q.mulVec d = 0 := by
  have hs : (assemblyCombination T (c + d)).mulVec e = 0 := by
    rw [combination_add, Matrix.add_mulVec, hc, hd, add_zero]
  have hp := quadratic_translate Q hQ.1 c d 1
  rw [one_smul, quadratic_zero_right T Q hQ (c + d) e he hs,
    quadratic_zero_right T Q hQ c e he hc,
    quadratic_zero_right T Q hQ d e he hd] at hp
  linear_combination -hp / 2

theorem common_left_polar_zero (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hQ : Step3Quadratic T Q) (c d l : AssemblyVector) (hl : l ≠ 0)
    (hc : Matrix.vecMul l (assemblyCombination T c) = 0)
    (hd : Matrix.vecMul l (assemblyCombination T d) = 0) : c ⬝ᵥ Q.mulVec d = 0 := by
  have hs : Matrix.vecMul l (assemblyCombination T (c + d)) = 0 := by
    rw [combination_add, Matrix.vecMul_add, hc, hd, add_zero]
  have hp := quadratic_translate Q hQ.1 c d 1
  rw [one_smul, quadratic_zero_left T Q hQ (c + d) l hl hs,
    quadratic_zero_left T Q hQ c l hl hc,
    quadratic_zero_left T Q hQ d l hl hd] at hp
  linear_combination -hp / 2

/-- Pointwise right-hand version of (9); no rank hypothesis on the slices of `H`
is needed once the coefficient plane is totally isotropic. -/
theorem right_test_of_outside (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hQ : Step3Quadratic T Q) (hfour : Q.rank = 4)
    (H : Submodule ℂ AssemblyVector) (hdim : Module.finrank ℂ H = 2)
    (hH : ∀ x ∈ H, ∀ y ∈ H, x ⬝ᵥ Q.mulVec y = 0)
    (c e : AssemblyVector) (hcH : c ∉ H) (he : e ≠ 0)
    (hc : (assemblyCombination T c).mulVec e = 0) :
    ∃ d ∈ H, (assemblyCombination T d).mulVec e ≠ 0 := by
  by_contra! h
  apply hcH
  apply isotropic_plane_self_orthogonal Q hQ.1 hfour H hdim hH c
  intro d hd
  exact common_right_polar_zero T Q hQ c d e he hc (h d hd)

/-- Pointwise left-hand version of (9). -/
theorem left_test_of_outside (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hQ : Step3Quadratic T Q) (hfour : Q.rank = 4)
    (H : Submodule ℂ AssemblyVector) (hdim : Module.finrank ℂ H = 2)
    (hH : ∀ x ∈ H, ∀ y ∈ H, x ⬝ᵥ Q.mulVec y = 0)
    (c l : AssemblyVector) (hcH : c ∉ H) (hl : l ≠ 0)
    (hc : Matrix.vecMul l (assemblyCombination T c) = 0) :
    ∃ d ∈ H, Matrix.vecMul l (assemblyCombination T d) ≠ 0 := by
  by_contra! h
  apply hcH
  apply isotropic_plane_self_orthogonal Q hQ.1 hfour H hdim hH c
  intro d hd
  exact common_left_polar_zero T Q hQ c d l hl hc (h d hd)

/-- The irreducibility argument for restriction minors also applies in rank four. -/
theorem quadratic_irreducible_of_rank_gt_two (Q : AssemblyMatrix)
    (hQ : Q.transpose = Q) (hrank : 2 < Q.rank) (h00 : Q 0 0 ≠ 0) :
    Irreducible (quadratic Q) := by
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
    exact (not_le_of_gt hrank (product_rank_le_two Q hQ (linear a) (linear b) hfactor)).elim

/-- A principal open on the smooth quadric can be refined to miss `H`.
The additional factor is a nonzero polar linear functional vanishing on `H`. -/
theorem general_avoid_plane (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : T 0 = 1) (hQ : Step3Quadratic T Q) (hfour : Q.rank = 4)
    (H : Submodule ℂ AssemblyVector) (hdim : Module.finrank ℂ H = 2)
    (hH : ∀ x ∈ H, ∀ y ∈ H, x ⬝ᵥ Q.mulVec y = 0)
    (P : AssemblyVector → Prop)
    (hg : Step3GeneralOn {c | c ⬝ᵥ Q.mulVec c = 0} P) :
    Step3GeneralOn {c | c ⬝ᵥ Q.mulVec c = 0} (fun c ↦ P c ∧ c ∉ H) := by
  classical
  have h00 := (step3_quadratic_identity_value T Q hT hQ).2
  let a : AssemblyVector := Pi.single 0 1
  have ha : a ∉ H := by
    intro ha
    have hz := hH a ha a ha
    apply h00
    simpa [a, dotProduct, Matrix.mulVec, Pi.single_apply] using hz
  obtain ⟨d, hd, had⟩ : ∃ d ∈ H, a ⬝ᵥ Q.mulVec d ≠ 0 := by
    by_contra! h
    exact ha (isotropic_plane_self_orthogonal Q hQ.1 hfour H hdim hH a h)
  let f : AssemblyVector →ₗ[ℂ] ℂ := dotProductBilin ℂ ℂ (Q.mulVec d)
  let p : Poly := linearPolynomial f
  have hp (c : AssemblyVector) : eval c p = c ⬝ᵥ Q.mulVec d := by
    rw [show p = linearPolynomial f from rfl, eval_linearPolynomial]
    change Q.mulVec d ⬝ᵥ c = c ⬝ᵥ Q.mulVec d
    exact dotProduct_comm _ _
  have hp0 : p ≠ 0 := by
    intro hz
    exact had (by rw [← hp a, hz, map_zero])
  have hdegree : p.totalDegree ≤ 1 := linearPolynomial_degree f
  have hirr := quadratic_irreducible_of_rank_gt_two Q hQ.1 (by omega) h00
  obtain ⟨q, hq, hgeneral⟩ := hg
  have hnonempty : ∃ c ∈ {c : AssemblyVector | c ⬝ᵥ Q.mulVec c = 0},
      eval c (q * p) ≠ 0 := by
    by_contra! hz
    have hdiv : quadratic Q ∣ p := dvd_of_general_zero (quadratic Q) p hirr
      ⟨q, by simpa only [eval_quadratic] using hq, ?_⟩
    · have hle := totalDegree_le_of_dvd_of_isDomain hdiv hp0
      rw [quadratic_degree Q h00] at hle
      omega
    · intro c hc hqc
      have hzero := hz c (by simpa only [eval_quadratic] using hc)
      rw [map_mul] at hzero
      exact (mul_eq_zero.mp hzero).resolve_left hqc
  refine ⟨q * p, hnonempty, ?_⟩
  intro c hc hcp
  have hparts := mul_ne_zero_iff.mp (show eval c q * eval c p ≠ 0 by simpa using hcp)
  refine ⟨hgeneral c hc hparts.1, ?_⟩
  intro hcH
  exact hparts.2 (by rw [hp]; exact hH c hcH d hd)

/-- Equation (9) on one nonempty principal open. The tests hold for every
nonzero choice of left and right null vectors, so no normalization is required.
The rank-two condition on the members of `H` is unnecessary for this step. -/
theorem general_null_tests (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : T 0 = 1) (hQ : Step3Quadratic T Q) (hfour : Q.rank = 4)
    (H : Submodule ℂ AssemblyVector) (hdim : Module.finrank ℂ H = 2)
    (hH : ∀ x ∈ H, ∀ y ∈ H, x ⬝ᵥ Q.mulVec y = 0)
    (hnull : Step3FixedNullLines T Q) :
    Step3GeneralOn {c | c ⬝ᵥ Q.mulVec c = 0} (fun c ↦
      (assemblyCombination T c).rank = 3 ∧
      (∀ e : AssemblyVector, e ≠ 0 → (assemblyCombination T c).mulVec e = 0 →
        ∃ d ∈ H, (assemblyCombination T d).mulVec e ≠ 0) ∧
      (∀ l : AssemblyVector, l ≠ 0 → Matrix.vecMul l (assemblyCombination T c) = 0 →
        ∃ d ∈ H, Matrix.vecMul l (assemblyCombination T d) ≠ 0)) := by
  obtain ⟨q, hq, hg⟩ := general_avoid_plane T Q hT hQ hfour H hdim hH _ hnull
  refine ⟨q, hq, ?_⟩
  intro c hc hqc
  obtain ⟨hfixed, houtside⟩ := hg c hc hqc
  refine ⟨hfixed.1, ?_, ?_⟩
  · intro e he hce
    exact right_test_of_outside T Q hQ hfour H hdim hH c e houtside he hce
  · intro l hl hcl
    exact left_test_of_outside T Q hQ hfour H hdim hH c l houtside hl hcl

end Maxrank444.QuadNullNonvanishing
