module

public import Maxrank444.Closure.ShiftCriterion
public import Maxrank444.Closure.VaryingKernelImage

/-!
# The fixed-image branch of the rank-two classification

The bordering minors and the fixed-image argument follow audit §4.2 in
`docs/research/step0_audit.md`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.FixedKernelImage

open scoped BigOperators
open Matrix

@[elab_as_elim]
private lemma fin2_rec {motive : Fin 2 → Prop} (h0 : motive 0) (h1 : motive 1) : ∀ i, motive i := by
  rintro ⟨_ | _ | n, hn⟩; exacts [h0, h1, by omega]

@[elab_as_elim]
private lemma fin3_rec {motive : Fin 3 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2) :
    ∀ i, motive i := by
  rintro ⟨_ | _ | _ | n, hn⟩; exacts [h0, h1, h2, by omega]

/-- The selected rank-two matrix in block coordinates. -/
def pivot : AssemblyMatrix := Matrix.diagonal ![1, 1, 0, 0]

/-- Products of two linear forms cannot vanish identically unless a factor does. -/
theorem linear_product {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f g : V →ₗ[ℂ] ℂ) (h : ∀ x, f x * g x = 0) : f = 0 ∨ g = 0 := by
  classical
  by_cases hf : f = 0
  · exact Or.inl hf
  right
  obtain ⟨a, ha⟩ : ∃ a, f a ≠ 0 := by
    by_contra! hz
    exact hf (LinearMap.ext hz)
  have hga : g a = 0 := (mul_eq_zero.mp (h a)).resolve_left ha
  apply LinearMap.ext
  intro x
  have hx := h x
  have hax := h (a + x)
  simp only [map_add, hga, zero_add] at hax
  change g x = 0
  exact (mul_eq_zero.mp (by linear_combination hax - hx : f a * g x = 0)).resolve_left ha

/-- The bordering minors of a rank-bounded space supply M1, M2, and M3. -/
theorem minor_conditions (L : Submodule ℂ AssemblyMatrix)
    (hL : ∀ B ∈ L, B.rank ≤ 2) (hp : pivot ∈ L)
    (B : AssemblyMatrix) (hB : B ∈ L) (i j : Fin 2) :
    B (i.natAdd 2) (j.natAdd 2) = 0 ∧
      B (i.natAdd 2) 0 * B 0 (j.natAdd 2) + B (i.natAdd 2) 1 * B 1 (j.natAdd 2) = 0 ∧
      B (i.natAdd 2) 0 * (B 1 1 * B 0 (j.natAdd 2) - B 0 1 * B 1 (j.natAdd 2)) +
      B (i.natAdd 2) 1 * (-B 1 0 * B 0 (j.natAdd 2) + B 0 0 * B 1 (j.natAdd 2)) = 0 := by
  have hr (t : ℂ) :
      (step0CompressionMinor (!![B 0 0, B 0 1; B 1 0, B 1 1])
        ![B 0 (j.natAdd 2), B 1 (j.natAdd 2)] ![B (i.natAdd 2) 0, B (i.natAdd 2) 1]
        (B (i.natAdd 2) (j.natAdd 2)) t).rank ≤ 2 := by
    have hs := (Matrix.rank_submatrix_le (t • pivot + B)
      (![0, 1, i.natAdd 2] : Fin 3 → Fin 4) (![0, 1, j.natAdd 2] : Fin 3 → Fin 4)).trans
      (hL _ (L.add_mem (L.smul_mem t hp) hB))
    convert hs using 1
    congr 1
    ext a b
    cases a using fin3_rec <;> cases b using fin3_rec <;>
      cases i using fin2_rec <;> cases j using fin2_rec <;>
      simp [step0CompressionMinor, pivot, Fin.natAdd]
  simpa [dotProduct, Matrix.mulVec, Matrix.adjugate_fin_two, Fin.sum_univ_succ, sub_eq_add_neg]
    using step0CompressionMinor_conditions _ _ _ _ hr

/-- A nonzero linear factor can be cancelled from a quadratic identity on a
vector space. Polynomial extensionality handles every specialization exactly. -/
theorem cancel_quadratic {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f g h r s : V →ₗ[ℂ] ℂ) (a : V) (ha : f a ≠ 0)
    (hz : ∀ x, f x * (g x * h x - r x * s x) = 0) :
    ∀ x, g x * h x - r x * s x = 0 := by
  intro x
  let p (l : V →ₗ[ℂ] ℂ) : Polynomial ℂ :=
    Polynomial.C (l x) + Polynomial.C (l a) * Polynomial.X
  have he (l : V →ₗ[ℂ] ℂ) (t : ℂ) : (p l).eval t = l (x + t • a) := by
    simp only [p, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, map_add, map_smul, smul_eq_mul]
    ring
  have hp : p f * (p g * p h - p r * p s) = 0 := by
    apply Polynomial.funext
    intro t
    simpa only [Polynomial.eval_mul, Polynomial.eval_sub, he, Polynomial.eval_zero]
      using hz (x + t • a)
  have hf : p f ≠ 0 := by
    intro hf
    have hc := congrArg (fun q : Polynomial ℂ ↦ q.coeff 1) hf
    exact ha (by simpa [p] using hc)
  have hq := (mul_eq_zero.mp hp).resolve_left hf
  have hc := congrArg (fun q : Polynomial ℂ ↦ q.eval 0) hq
  simpa [p] using hc

/-- Extend a nonzero vector to a block frame with that vector first. -/
theorem line_frame (u : AssemblyVector) (hu : u ≠ 0) :
    ∃ P : AssemblyMatrix, IsUnit P ∧ P.mulVec u = Pi.single 0 1 := by
  classical
  have hs : LinearIndepOn ℂ id ({u} : Set AssemblyVector) :=
    (linearIndepOn_singleton_iff ℂ).mpr hu
  let b₀ := Module.Basis.extend hs
  let e := b₀.indexEquiv (Pi.basisFun ℂ (Fin 4))
  let j : hs.extend (Set.subset_univ _) :=
    ⟨u, hs.subset_extend (Set.subset_univ _) (Set.mem_singleton u)⟩
  let b := (b₀.reindex e).reindex (Equiv.swap (e j) 0)
  have hb : b 0 = u := by
    simp only [b, Module.Basis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_right,
      Equiv.symm_apply_apply]
    exact Module.Basis.extend_apply_self hs j
  let P := b.toMatrix (Pi.basisFun ℂ (Fin 4))
  have hP : IsUnit P := by
    let := b.invertibleToMatrix (Pi.basisFun ℂ (Fin 4))
    exact isUnit_of_invertible P
  refine ⟨P, hP, ?_⟩
  change (b.toMatrix (Pi.basisFun ℂ (Fin 4))).mulVec u = _
  calc
    _ = ⇑(b.repr u) := (Pi.basisFun ℂ (Fin 4)).toMatrix_mulVec_repr b u
    _ = _ := by ext i; simp [← hb, Pi.single_apply, Finsupp.single_apply, eq_comm]

/-- Vanishing two-by-two minors give an exact rank-one factorization. -/
theorem rank_one_of_minors {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ)
    (h : ∀ i k j l, B i j * B k l - B i l * B k j = 0) : B.rank ≤ 1 := by
  classical
  by_cases hz : B = 0
  · simp [hz]
  obtain ⟨i, j, hij⟩ : ∃ i j, B i j ≠ 0 := by
    by_contra! hzero
    exact hz (by ext i j; exact hzero i j)
  have he : B = Matrix.vecMulVec (fun k ↦ B k j) (fun l ↦ B i l / B i j) := by
    ext k l
    change B k l = B k j * (B i l / B i j)
    rw [← mul_div_assoc]
    apply (eq_div_iff hij).mpr
    linear_combination h k i l j
  rw [he]
  exact Matrix.rank_vecMulVec_le _ _

/-- A column with image on the first coordinate line borders every quotient minor. -/
theorem fixed_image_minor (B : AssemblyMatrix) (hB : B.rank ≤ 2)
    (y : AssemblyVector) (hy : ∀ i : Fin 3, (B.mulVec y) i.succ = 0)
    (i k : Fin 3) (j l : Fin 4) :
    (B.mulVec y) 0 *
      (B i.succ j * B k.succ l - B i.succ l * B k.succ j) = 0 := by
  classical
  let C : Matrix (Fin 4) (Fin 3) ℂ := fun a b ↦
    ![y a, if a = j then 1 else 0, if a = l then 1 else 0] b
  let D : Matrix (Fin 3) (Fin 3) ℂ :=
    !![(B.mulVec y) 0, B 0 j, B 0 l;
       0, B i.succ j, B i.succ l; 0, B k.succ j, B k.succ l]
  have hc0 (a : Fin 4) : (B * C) a 0 = (B.mulVec y) a := rfl
  have hc1 (a : Fin 4) : (B * C) a 1 = B a j := by
    change (∑ x, B a x * (if x = j then 1 else 0)) = B a j
    simp
  have hc2 (a : Fin 4) : (B * C) a 2 = B a l := by
    change (∑ x, B a x * (if x = l then 1 else 0)) = B a l
    simp
  have hD : D = (B * C).submatrix ![0, i.succ, k.succ] id := by
    ext a b
    simp only [Matrix.submatrix_apply, id_eq]
    cases a using fin3_rec <;> cases b using fin3_rec <;> simp [D, hc0, hc1, hc2, hy]
  have hr : D.rank ≤ 2 := by
    rw [hD]
    exact (Matrix.rank_submatrix_le _ _ _).trans
      ((Matrix.rank_mul_le_left B C).trans hB)
  have hd : D.det = 0 := by
    by_contra hn
    have hf := Matrix.rank_of_det_ne_zero hn
    simp only [Fintype.card_fin] at hf
    omega
  simpa [D, Matrix.det_fin_three, mul_sub, mul_assoc] using hd

/-- The quotient by the first coordinate line, in block coordinates. -/
def tail : AssemblyMatrix →ₗ[ℂ] Matrix (Fin 3) (Fin 4) ℂ where
  toFun B := B.submatrix Fin.succ id
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem tail_apply (B : AssemblyMatrix) (i : Fin 3) (j : Fin 4) :
    tail B i j = B i.succ j := rfl

/-- Coordinate linear forms on the matrix space under consideration. -/
def entry (L : Submodule ℂ AssemblyMatrix) (i j : Fin 4) : L →ₗ[ℂ] ℂ where
  toFun B := B.val i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coefficient of the fixed image line for a chosen domain vector. -/
def restriction (L : Submodule ℂ AssemblyMatrix) (y : AssemblyVector) : L →ₗ[ℂ] ℂ where
  toFun B := (B.val.mulVec y) 0
  map_add' B C := by simp [Matrix.add_mulVec]
  map_smul' c B := by simp [Matrix.smul_mulVec]

/-- All quotient minors vanish, including at members whose restriction is zero. -/
theorem tail_rank_one (L : Submodule ℂ AssemblyMatrix)
    (hL : ∀ B ∈ L, B.rank ≤ 2) (y : AssemblyVector)
    (hy : ∀ B ∈ L, ∀ i : Fin 3, (B.mulVec y) i.succ = 0)
    (B₀ : AssemblyMatrix) (hB₀ : B₀ ∈ L) (hn : (B₀.mulVec y) 0 ≠ 0) :
    ∀ B ∈ L, (tail B).rank ≤ 1 := by
  intro B hB
  apply rank_one_of_minors
  intro i k j l
  exact cancel_quadratic (restriction L y)
    (entry L i.succ j) (entry L k.succ l)
    (entry L i.succ l) (entry L k.succ j) ⟨B₀, hB₀⟩ hn
    (fun C ↦ fixed_image_minor C.val (hL _ C.property) y (hy _ C.property) i k j l)
    ⟨B, hB⟩

/-- A three-coordinate vector has a nonzero annihilating row. -/
theorem orthogonal_three (s : Fin 3 → ℂ) :
    ∃ w : Fin 3 → ℂ, w ≠ 0 ∧ w ⬝ᵥ s = 0 := by
  classical
  by_cases h : s 0 = 0
  · exact ⟨Pi.single 0 1, by simp, by simp [dotProduct, Fin.sum_univ_succ, h]⟩
  · refine ⟨![-s 1, s 0, 0], ?_, ?_⟩
    · intro hz
      exact h (by simpa using congrFun hz 1)
    · simp [dotProduct, Fin.sum_univ_succ]; ring

/-- A common quotient image line leaves a nonzero common left kernel upstairs. -/
theorem common_left_of_tail_image (L : Submodule ℂ AssemblyMatrix)
    (s : Fin 3 → ℂ)
    (h : ∀ B ∈ L, ∃ r, tail B = Matrix.vecMulVec s r) :
    ∃ w : AssemblyVector, w ≠ 0 ∧ ∀ B ∈ L, Matrix.vecMul w B = 0 := by
  obtain ⟨w, hw, hws⟩ := orthogonal_three s
  refine ⟨Fin.cons 0 w, ?_, ?_⟩
  · intro hz
    apply hw
    ext i
    exact congrFun hz i.succ
  · intro B hB
    obtain ⟨r, hr⟩ := h B hB
    have he : Matrix.vecMul (Fin.cons 0 w) B = Matrix.vecMul w (tail B) := by
      ext j
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
    rw [he, hr, Matrix.vecMul_vecMulVec, hws, zero_smul]

/-- In normalized block coordinates the quotient rank-one classification gives
a common left kernel or the required compression into the first coordinate line. -/
theorem normalized_alternative (L : Submodule ℂ AssemblyMatrix)
    (hL : ∀ B ∈ L, B.rank ≤ 2) (y : AssemblyVector)
    (hy : ∀ B ∈ L, ∀ i : Fin 3, (B.mulVec y) i.succ = 0)
    (B₀ : AssemblyMatrix) (hB₀ : B₀ ∈ L) (hn : (B₀.mulVec y) 0 ≠ 0) :
    (∃ w : AssemblyVector, w ≠ 0 ∧ ∀ B ∈ L, Matrix.vecMul w B = 0) ∨
    ∃ v : AssemblyVector, v ≠ 0 ∧ ∀ B ∈ L, ∀ z, v ⬝ᵥ z = 0 →
      ∃ c : ℂ, B.mulVec z = c • Pi.single 0 1 := by
  classical
  let R := L.map tail
  have hR : ∀ M ∈ R, M.rank ≤ 1 := by
    rintro M ⟨B, hB, rfl⟩
    exact tail_rank_one L hL y hy B₀ hB₀ hn B hB
  rcases rank_le_one_space R hR with ⟨s, hs⟩ | ⟨v, hv⟩
  · exact Or.inl (common_left_of_tail_image L s
      (fun B hB ↦ hs (tail B) ⟨B, hB, rfl⟩))
  · by_cases hvn : v = 0
    · left
      apply common_left_of_tail_image L 0
      intro B hB
      obtain ⟨s, hs⟩ := hv (tail B) ⟨B, hB, rfl⟩
      exact ⟨0, by simpa [hvn] using hs⟩
    · right
      refine ⟨v, hvn, ?_⟩
      intro B hB z hz
      obtain ⟨s, hs⟩ := hv (tail B) ⟨B, hB, rfl⟩
      have ht : (tail B).mulVec z = 0 := by
        rw [hs, Matrix.vecMulVec_mulVec, hz]
        simp
      refine ⟨(B.mulVec z) 0, ?_⟩
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp
      · have hj := congrFun ht j
        change (∑ i : Fin 4, B j.succ i * z i) = 0 at hj
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hj

/-- Invertible row normalization acts linearly on the family. -/
def leftChange (P : AssemblyMatrix) : AssemblyMatrix →ₗ[ℂ] AssemblyMatrix where
  toFun B := P * B
  map_add' _ _ := Matrix.mul_add _ _ _
  map_smul' _ _ := Matrix.mul_smul _ _ _

@[simp] theorem leftChange_apply (P B : AssemblyMatrix) : leftChange P B = P * B := rfl

/-- Transport the normalized alternative back to the original fixed image line.
Only one domain vector with nonzero restriction is needed. -/
theorem fixed_image_alternative (L : Submodule ℂ AssemblyMatrix)
    (hL : ∀ B ∈ L, B.rank ≤ 2) (u : AssemblyVector) (hu : u ≠ 0)
    (y : AssemblyVector) (hfix : ∀ B ∈ L, ∃ c : ℂ, B.mulVec y = c • u)
    (B₀ : AssemblyMatrix) (hB₀ : B₀ ∈ L) (hn : B₀.mulVec y ≠ 0) :
    (∃ w : AssemblyVector, w ≠ 0 ∧ ∀ B ∈ L, Matrix.vecMul w B = 0) ∨
    ∃ v : AssemblyVector, v ≠ 0 ∧ ∀ B ∈ L, ∀ z, v ⬝ᵥ z = 0 →
      ∃ c : ℂ, B.mulVec z = c • u := by
  classical
  obtain ⟨P, hP, hPu⟩ := line_frame u hu
  let N := L.map (leftChange P)
  have hN : ∀ D ∈ N, D.rank ≤ 2 := by
    rintro D ⟨B, hB, rfl⟩
    exact (Matrix.rank_mul_le_right P B).trans (hL B hB)
  have htail : ∀ D ∈ N, ∀ i : Fin 3, (D.mulVec y) i.succ = 0 := by
    rintro D ⟨B, hB, rfl⟩ i
    obtain ⟨c, hc⟩ := hfix B hB
    simp only [leftChange_apply, ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_smul, hPu]
    simp
  obtain ⟨c₀, hc₀⟩ := hfix B₀ hB₀
  have hcn : c₀ ≠ 0 := by
    intro hc
    exact hn (by simpa [hc] using hc₀)
  have hnonzero : ((leftChange P B₀).mulVec y) 0 ≠ 0 := by
    simp only [leftChange_apply, ← Matrix.mulVec_mulVec, hc₀, Matrix.mulVec_smul, hPu]
    simpa using hcn
  rcases normalized_alternative N hN y htail (leftChange P B₀)
      ⟨B₀, hB₀, rfl⟩ hnonzero with ⟨w, hw, hker⟩ | ⟨v, hv, hcomp⟩
  · left
    refine ⟨Matrix.vecMul w P, ?_, ?_⟩
    · intro hz
      apply hw
      apply Matrix.vecMul_injective_of_isUnit hP
      simpa using hz
    · intro B hB
      rw [Matrix.vecMul_vecMul]
      exact hker (leftChange P B) ⟨B, hB, rfl⟩
  · right
    refine ⟨v, hv, ?_⟩
    intro B hB z hz
    obtain ⟨c, hc⟩ := hcomp (leftChange P B) ⟨B, hB, rfl⟩ z hz
    refine ⟨c, ?_⟩
    apply Matrix.mulVec_injective_of_isUnit hP
    rw [Matrix.mulVec_smul, hPu, Matrix.mulVec_mulVec]
    exact hc

end Maxrank444.FixedKernelImage

namespace Maxrank444

/-- The fixed-image branch of audit Theorem C is unconditional. -/
theorem gap_step0RankTwoFixedKernelImage : Gap_Step0RankTwoFixedKernelImage := by
  classical
  intro L _ hL A _ hAr hfixed
  by_cases hzero : ∀ B ∈ L, ∀ y, A.mulVec y = 0 → B.mulVec y = 0
  · have hdet : A.det = 0 := by
      by_contra hn
      have hf := Matrix.rank_of_det_ne_zero hn
      simp only [Fintype.card_fin] at hf
      omega
    obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    exact Or.inr (Or.inl ⟨v, hv, fun B hB ↦ hzero B hB v hAv⟩)
  · push Not at hzero
    obtain ⟨B₀, hB₀, y, hy, hn⟩ := hzero
    obtain ⟨u, hu, hfix⟩ := hfixed
    rcases FixedKernelImage.fixed_image_alternative L hL u hu y
        (fun B hB ↦ hfix B hB y hy) B₀ hB₀ hn with hleft | ⟨v, hv, hcomp⟩
    · exact Or.inl hleft
    · exact Or.inr (Or.inr ⟨u, v, hu, hv, hcomp⟩)

/-- The two kernel-image alternatives exhaust the rank-two classification. -/
theorem gap_step0RankTwoClassification : Gap_Step0RankTwoClassification :=
  gap_step0RankTwoClassification_of_fixed_varying
    gap_step0RankTwoFixedKernelImage gap_step0RankTwoVaryingKernelImage

theorem gap_step0NonincidentArrow : Gap_Step0NonincidentArrow :=
  gap_step0NonincidentArrow_of_coordinates_regularity_normalization
    gap_step0CompressionCoordinates gap_step0OffDiagonalRegularity
    gap_step0NormalizeArrowCoordinates

/-- Only additivity of the distinguished shift remains for Step 0. -/
theorem gap_step0Reduction_of_shiftAdditivity
    (hadd : Gap_Step0ShiftAdditivity) : Gap_Step0Reduction :=
  gap_step0Reduction_of_subgaps
    (gap_step0LinearShift_of_pointwise_uniqueness_additivity
      gap_step0PointwiseShift gap_step0ShiftUniqueness hadd)
    gap_step0RankTwoClassification gap_step0NonincidentArrow gap_step0ArrowPencil

end Maxrank444
