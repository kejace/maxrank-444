module

public import Maxrank444.Real.M2CDoubletAssembly
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Real singular-branch reductions

Tensor ranks in this file are over `ℝ`, with interleaved complex coordinates.
The real pencil bound, incidence dichotomy, large common-image cases, and
evaluation reduction for the two-plane case are proved here. Normal-form
transport is supplied separately from the existence of a normalizing frame.
-/

namespace Maxrank444.Real

open Matrix Filter Set
open scoped Topology

private theorem real_diagonal_factors
    (A : Matrix (Fin 4) (Fin 4) ℝ) (d : Fin 4 → ℝ)
    (hd : Function.Injective d)
    (he : ∀ i, Module.End.HasEigenvalue A.toLin' (d i)) :
    ∃ S V : Matrix (Fin 4) (Fin 4) ℝ,
      S * V = 1 ∧ A = S * diagonal d * V := by
  classical
  choose v hv using fun i ↦ (he i).exists_hasEigenvector
  let b := basisOfPiSpaceOfLinearIndependent
    (Module.End.eigenvectors_linearIndependent' A.toLin' d hd v hv)
  have hb (i : Fin 4) : A.toLin' (b i) = d i • b i := by
    simpa [b] using (hv i).apply_eq_smul
  let b₀ := Pi.basisFun ℝ (Fin 4)
  let S := b₀.toMatrix b
  let V := b.toMatrix b₀
  have hSV : S * V = 1 := b₀.toMatrix_mul_toMatrix_flip b
  refine ⟨S, V, hSV, ?_⟩
  have hAS : A * S = S * diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal]
    have hij := congrFun (hb j) i
    simpa [S, b₀, Module.Basis.toMatrix_apply, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm] using hij
  calc
    A = A * (S * V) := by rw [hSV, Matrix.mul_one]
    _ = S * diagonal d * V := by rw [← Matrix.mul_assoc, hAS]

private theorem real_pencil_perturbation
    (C D : Matrix (Fin 4) (Fin 4) ℝ) :
    ∃ t : ℝ, t ≠ 0 ∧ IsUnit (1 + t • D).det ∧
      ∃ d : Fin 4 → ℝ, Function.Injective d ∧
        ∀ i, (diagonal (fun j : Fin 4 ↦ (j.val : ℝ) + 1) - t • C -
          d i • (1 + t • D)).det = 0 := by
  let F (t x : ℝ) :=
    (diagonal (fun j : Fin 4 ↦ (j.val : ℝ) + 1) - t • C - x • (1 + t • D)).det
  let a (j : Fin 5) : ℝ := (j.val : ℝ) + 1 / 2
  have hbase (x : ℝ) : F 0 x = ∏ j : Fin 4, ((j.val : ℝ) + 1 - x) := by
    have hm : diagonal (fun j : Fin 4 ↦ (j.val : ℝ) + 1) - (0 : ℝ) • C -
        x • (1 + (0 : ℝ) • D) = diagonal (fun j : Fin 4 ↦ (j.val : ℝ) + 1 - x) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    exact congrArg Matrix.det hm |>.trans Matrix.det_diagonal
  have hF (j : Fin 5) : Continuous (fun t ↦ F t (a j)) := by
    unfold F
    fun_prop
  have hsign (j : Fin 5) : 0 < F 0 (a j) * F 0 (a j) := by
    rw [hbase]
    fin_cases j <;> norm_num [a, Fin.prod_univ_four]
  have hs : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, 0 < F t (a j) * F 0 (a j) := by
    rw [Filter.eventually_all]
    intro j
    exact ((hF j).mul_const (F 0 (a j))).continuousAt.eventually
      (isOpen_Ioi.mem_nhds (hsign j))
  have hu : ∀ᶠ t in 𝓝 (0 : ℝ), (1 + t • D).det ≠ 0 := by
    have hcont : Continuous (fun t : ℝ ↦ (1 + t • D).det) := by fun_prop
    exact hcont.continuousAt.eventually_ne (by simp)
  obtain ⟨ε, hε, heps⟩ := Metric.eventually_nhds_iff.mp (hs.and hu)
  let t := ε / 2
  have ht : t ≠ 0 := by dsimp [t]; positivity
  have hnear : dist t 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by dsimp [t]; positivity)]
    dsimp [t]
    linarith
  obtain ⟨hst, hut⟩ := heps hnear
  have hroot (i : Fin 4) : ∃ x ∈ Ioo ((i.val : ℝ) + 1 / 2)
      ((i.val : ℝ) + 3 / 2), F t x = 0 := by
    have hl := hst (Fin.castSucc i)
    have hr := hst i.succ
    have hc : Continuous (F t) := by unfold F; fun_prop
    have hab : (i.val : ℝ) + 1 / 2 ≤ (i.val : ℝ) + 3 / 2 := by linarith
    have hneg : F t ((i.val : ℝ) + 1 / 2) * F t ((i.val : ℝ) + 3 / 2) < 0 := by
      rw [hbase] at hl hr
      fin_cases i <;> norm_num [a, Fin.prod_univ_four] at hl hr ⊢ <;>
        first
        | exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
        | exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
    obtain ⟨x, hx, hfx⟩ : ∃ x ∈ Icc ((i.val : ℝ) + 1 / 2)
        ((i.val : ℝ) + 3 / 2), F t x = 0 := by
      rcases mul_neg_iff.mp hneg with h | h
      · exact intermediate_value_Icc' hab hc.continuousOn ⟨h.2.le, h.1.le⟩
      · exact intermediate_value_Icc hab hc.continuousOn ⟨h.1.le, h.2.le⟩
    refine ⟨x, ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩, hfx⟩
    · intro heq
      rw [heq, hfx, zero_mul] at hneg
      exact lt_irrefl _ hneg
    · intro heq
      rw [← heq, hfx, mul_zero] at hneg
      exact lt_irrefl _ hneg
  choose d hd hzero using hroot
  refine ⟨t, ht, isUnit_iff_ne_zero.mpr hut, d, ?_, hzero⟩
  intro i j hij
  by_contra hne
  have hlt : i < j ∨ j < i := lt_or_gt_of_ne hne
  rcases hlt with hlt | hlt
  · have hval : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hlt
    linarith [(hd i).2, (hd j).1]
  · have hval : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hlt
    linarith [(hd i).1, (hd j).2]

private theorem real_pencil_rank_le_four
    (C D : Matrix (Fin 4) (Fin 4) ℝ) :
    ∃ c d : Fin 4 → ℝ, HasRankLe (fun k : Fin 2 ↦
      if k = 0 then C - diagonal c else D - diagonal d) 4 := by
  obtain ⟨t, ht, hN, a, ha, he⟩ := real_pencil_perturbation C D
  let N : Matrix (Fin 4) (Fin 4) ℝ := 1 + t • D
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    diagonal (fun j : Fin 4 ↦ (j.val : ℝ) + 1) - t • C
  have heig (i : Fin 4) : Module.End.HasEigenvalue (N⁻¹ * M).toLin' (a i) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
      Polynomial.IsRoot, Matrix.eval_charpoly]
    have hm : scalar (Fin 4) (a i) - N⁻¹ * M = -(N⁻¹ * (M - a i • N)) := by
      simp [Matrix.mul_sub, Matrix.nonsing_inv_mul N hN,
        Matrix.scalar, Matrix.smul_one_eq_diagonal]
    rw [hm, Matrix.det_neg, Matrix.det_mul, he i, mul_zero, mul_zero]
  obtain ⟨S, V, hSV, hA⟩ := real_diagonal_factors (N⁻¹ * M) a ha heig
  have hh : HasRankLe (fun k : Fin 2 ↦
      S * diagonal (if k = 0 then a else fun _ ↦ 1) * V) 4 :=
    hasRankLe_mul_right V (hasRankLe_mul_left S (hasRankLe_of_diag _))
  have hp : HasRankLe (fun k : Fin 2 ↦ if k = 0 then M else N) 4 := by
    have hh' := hasRankLe_mul_left N hh
    convert hh' using 1
    funext k
    by_cases hk : k = 0
    · simp only [hk, ite_true, ← hA, Matrix.mul_nonsing_inv_cancel_left N M hN]
    · simp only [hk, ite_false, Matrix.diagonal_one, Matrix.mul_one, hSV]
  obtain ⟨u, v, w, hw⟩ := hp
  refine ⟨fun j ↦ t⁻¹ * ((j.val : ℝ) + 1), fun _ ↦ -t⁻¹,
    u, v, fun l k ↦ (if k = 0 then -t⁻¹ else t⁻¹) * w l k, ?_⟩
  intro k i j
  rw [show (∑ l, u l i * v l j * ((if k = 0 then -t⁻¹ else t⁻¹) * w l k)) =
    (if k = 0 then -t⁻¹ else t⁻¹) * ∑ l, u l i * v l j * w l k by
      rw [Finset.mul_sum]; congr 1; funext l; ring, ← hw]
  by_cases hk : k = 0 <;>
    simp [hk, M, N, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.add_apply] <;> split_ifs <;> field_simp <;> ring

/-- Two diagonal real slices leave a pencil that can be made real diagonalizable. -/
public theorem real_diagonal_first_slices_rank_le_eight
    (T : Tensor3 ℝ 4 4 4) (d₀ d₁ : Fin 4 → ℝ)
    (h₀ : T 0 = diagonal d₀) (h₁ : T 1 = diagonal d₁) : HasRankLe T 8 := by
  obtain ⟨d₂, d₃, u, v, w, hw⟩ := real_pencil_rank_le_four (T 2) (T 3)
  let R : Tensor3 ℝ 4 4 4 := fun k ↦
    if k = 2 then T 2 - diagonal d₂ else if k = 3 then T 3 - diagonal d₃ else 0
  have hr : HasRankLe R 4 := by
    refine ⟨u, v, fun l k ↦ if k = 2 then w l 0 else if k = 3 then w l 1 else 0, ?_⟩
    intro k i j
    fin_cases k
    · simp [R]
    · simp [R]
    · simpa [R] using hw 0 i j
    · simpa [R] using hw 1 i j
  have hd := hasRankLe_of_diag (![d₀, d₁, d₂, d₃] : Fin 4 → Fin 4 → ℝ)
  have hsplit : T = R + (fun k ↦ diagonal ((![d₀, d₁, d₂, d₃] :
      Fin 4 → Fin 4 → ℝ) k)) := by
    funext k
    fin_cases k <;> simp [R, h₀, h₁]
  rw [hsplit]
  exact hasRankLe_add hr hd

private theorem real_regular_diagonalizable_rank_le_eight
    (T : Tensor3 ℝ 4 4 4) (h₀ : T 0 = 1)
    (S : Matrix (Fin 4) (Fin 4) ℝ) (d : Fin 4 → ℝ)
    (hS : IsUnit S.det) (h₁ : T 1 = S * diagonal d * S⁻¹) :
    HasRankLe T 8 := by
  let U : Tensor3 ℝ 4 4 4 := fun k ↦ S⁻¹ * T k * S
  have hu₀ : U 0 = diagonal (fun _ ↦ 1) := by
    simp [U, h₀, Matrix.diagonal_one, Matrix.nonsing_inv_mul S hS]
  have hu₁ : U 1 = diagonal d := by
    simp [U, h₁, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul S hS,
      Matrix.nonsing_inv_mul_cancel_right S _ hS]
  have h := hasRankLe_mul_right S⁻¹ (hasRankLe_mul_left S
    (real_diagonal_first_slices_rank_le_eight U _ _ hu₀ hu₁))
  convert h using 1
  funext k
  simp [U, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv S hS,
    Matrix.mul_nonsing_inv_cancel_right S _ hS]

/-- The real four-plus-four lemma, allowing repeated real eigenvalues.
The regular diagonalizable pencil may occur anywhere in the real slice span. -/
public theorem real_four_plus_four_rank_le_eight
    (T : Tensor3 ℝ 4 4 4) (G B : Matrix (Fin 4) (Fin 4) ℝ)
    (hG : G ∈ Submodule.span ℝ (Set.range T))
    (hB : B ∈ Submodule.span ℝ (Set.range T))
    (hli : LinearIndependent ℝ (![G, B] : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ))
    (hunit : IsUnit G.det)
    (hdiag : ∃ S : Matrix (Fin 4) (Fin 4) ℝ, ∃ d : Fin 4 → ℝ,
      IsUnit S.det ∧ G⁻¹ * B = S * diagonal d * S⁻¹) : HasRankLe T 8 := by
  classical
  let F : (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℝ :=
    { toFun := fun c ↦ ∑ k, c k • T k
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum, smul_smul] }
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hG
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hB
  have hcomp : F ∘ (![g, b] : Fin 2 → Fin 4 → ℝ) = ![G, B] := by
    funext i
    fin_cases i
    · exact hg
    · exact hb
  have hgb : LinearIndependent ℝ (![g, b] : Fin 2 → Fin 4 → ℝ) :=
    LinearIndependent.of_comp F (hcomp ▸ hli)
  obtain ⟨c, hc⟩ := exists_linearIndependent_snoc_of_lt_finrank hgb
    (by simp : 2 < Module.finrank ℝ (Fin 4 → ℝ))
  obtain ⟨d, hd⟩ := exists_linearIndependent_snoc_of_lt_finrank hc
    (by simp : 3 < Module.finrank ℝ (Fin 4 → ℝ))
  let β := basisOfPiSpaceOfLinearIndependent hd
  let U : Tensor3 ℝ 4 4 4 := fun k ↦ F (β k)
  have hu₀ : U 0 = G := by simpa [U, β, F, Fin.snoc] using hg
  have hu₁ : U 1 = B := by simpa [U, β, F, Fin.snoc] using hb
  obtain ⟨S, a, hS, hdiag⟩ := hdiag
  have hnorm : HasRankLe (fun k ↦ G⁻¹ * U k) 8 := by
    refine real_regular_diagonalizable_rank_le_eight _ ?_ S a hS ?_
    · simp [hu₀, Matrix.nonsing_inv_mul G hunit]
    · simpa [hu₁] using hdiag
  have hu : HasRankLe U 8 := by
    have h := hasRankLe_mul_left G hnorm
    simpa only [Matrix.mul_nonsing_inv_cancel_left G _ hunit] using h
  have hr := hasRankLe_slice_map (fun k j ↦ β.repr (Pi.single k 1) j) hu
  convert hr using 1
  funext k
  have he := congrArg F (β.sum_repr (Pi.single k 1))
  have hs : F (Pi.single k 1) = T k := by simp [F]
  simpa only [map_sum, map_smul, hs] using he.symm

/-- The lower-row projection, viewed as a real linear map. -/
@[expose] public def m2cLowerRow :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] (Fin 2 → ℂ) where
  toFun X := X 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def topPart (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![X 0 0, X 0 1; 0, 0]

private theorem top_part_rank_le_six (T : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :
    HasRankLe (fun k ↦ realify₂ (topPart (T k))) 6 := by
  refine ⟨![![1, 0, 0, 0], ![0, 1, 0, 0], ![1, 1, 0, 0],
      ![1, 0, 0, 0], ![0, 1, 0, 0], ![1, 1, 0, 0]],
    ![![1, -1, 0, 0], ![1, 1, 0, 0], ![0, 1, 0, 0],
      ![0, 0, 1, -1], ![0, 0, 1, 1], ![0, 0, 0, 1]],
    ![fun k ↦ (T k 0 0).re, fun k ↦ (T k 0 0).im,
      fun k ↦ (T k 0 0).re - (T k 0 0).im,
      fun k ↦ (T k 0 1).re, fun k ↦ (T k 0 1).im,
      fun k ↦ (T k 0 1).re - (T k 0 1).im], ?_⟩
  intro k i j
  fin_cases i <;> fin_cases j <;>
    simp [realify₂, topPart, Fin.sum_univ_succ] <;> ring

/-- The common-image four-space costs six real rank-one terms. -/
public theorem m2c_common_image_rank_le_six
    (T : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ k j, T k 1 j = 0) : HasRankLe (fun k ↦ realify₂ (T k)) 6 := by
  have he (k : Fin 4) : topPart (T k) = T k := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [topPart, h]
  simpa only [he] using top_part_rank_le_six T

/-- Six terms for the top row and two for a fixed complex lower row. -/
public theorem m2c_lower_row_line_rank_le_eight
    (T : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (a : Fin 4 → ℝ) (β : Fin 2 → ℂ)
    (h : ∀ k j, T k 1 j = (a k : ℂ) * β j) :
    HasRankLe (fun k ↦ realify₂ (T k)) 8 := by
  let B : Tensor3 ℝ 4 4 4 := fun k ↦ realify₂ !![0, 0; T k 1 0, T k 1 1]
  have hb : HasRankLe B 2 := by
    refine ⟨![![0, 0, 1, 0], ![0, 0, 0, 1]],
      ![![(β 0).re, -(β 0).im, (β 1).re, -(β 1).im],
        ![(β 0).im, (β 0).re, (β 1).im, (β 1).re]], fun _ ↦ a, ?_⟩
    intro k i j
    fin_cases i <;> fin_cases j <;> simp [B, realify₂, h, Fin.sum_univ_two] <;> ring
  have he : (fun k ↦ realify₂ (T k)) = (fun k ↦ realify₂ (topPart (T k))) + B := by
    funext k
    ext i j
    fin_cases i <;> fin_cases j <;> simp [topPart, B, realify₂]
  rw [he]
  exact hasRankLe_add (top_part_rank_le_six T) hb

/-- The `d ≥ 3` common-image cases, expressed intrinsically by the kernel of
the lower-row projection. No condition on the determinant is needed. -/
public theorem m2c_common_image_codim_le_one_rank_le_eight
    (W : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ))
    (hW : Module.finrank ℝ W = 4)
    (hZ : 3 ≤ Module.finrank ℝ (LinearMap.ker (m2cLowerRow.domRestrict W)))
    (T : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (hT : ∀ k, T k ∈ W) :
    HasRankLe (fun k ↦ realify₂ (T k)) 8 := by
  classical
  let F := m2cLowerRow.domRestrict W
  have hdim : Module.finrank ℝ (LinearMap.range F) ≤ 1 := by
    have := F.finrank_range_add_finrank_ker
    change 3 ≤ Module.finrank ℝ (LinearMap.ker F) at hZ
    omega
  by_cases hz : Module.finrank ℝ (LinearMap.range F) = 0
  · apply hasRankLe_mono (m2c_common_image_rank_le_six T ?_) (by norm_num)
    intro k j
    have hf : F ⟨T k, hT k⟩ = 0 := by
      have he := (Submodule.finrank_eq_zero.mp hz)
      have hm := LinearMap.mem_range_self F ⟨T k, hT k⟩
      rwa [he, Submodule.mem_bot] at hm
    exact congrFun hf j
  · have hdim' : Module.finrank ℝ (LinearMap.range F) = 1 := by omega
    have : Nontrivial (LinearMap.range F) := Module.nontrivial_of_finrank_pos
      (by omega : 0 < Module.finrank ℝ (LinearMap.range F))
    obtain ⟨β, hβ⟩ := exists_ne (0 : LinearMap.range F)
    choose a ha using fun k ↦ exists_smul_eq_of_finrank_eq_one hdim' hβ
      (⟨F ⟨T k, hT k⟩, LinearMap.mem_range_self F _⟩ : LinearMap.range F)
    apply m2c_lower_row_line_rank_le_eight T a β.val
    intro k j
    exact (congrFun (congrArg Subtype.val (ha k)) j).symm

private theorem row_pair_evaluation (b c : Fin 2 → ℂ)
    (hli : LinearIndependent ℝ (![b, c] : Fin 2 → Fin 2 → ℂ)) :
    ∃ v : Fin 2 → ℂ, LinearIndependent ℝ
      (![dotProduct b v, dotProduct c v] : Fin 2 → ℂ) := by
  classical
  let M : Matrix (Fin 2) (Fin 2) ℂ := ![b, c]
  by_cases hM : M.det = 0
  · obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := Function.ne_iff.mp (hli.ne_zero 0)
    let v : Fin 2 → ℂ := Pi.single j (b j)⁻¹
    let ζ := c j / b j
    have hb : dotProduct b v = 1 := by
      change dotProduct b (Pi.single j (b j)⁻¹) = 1
      rw [dotProduct_single]
      exact mul_inv_cancel₀ hj
    have hc : dotProduct c v = ζ := by
      fin_cases j <;> simp [v, dotProduct, Pi.single_apply, ζ, div_eq_mul_inv]
    have he : c = ζ • b := by
      have hdet : b 0 * c 1 - b 1 * c 0 = 0 := by
        rw [Matrix.det_fin_two] at hM
        simpa [M] using hM
      ext i
      change c i = (c j / b j) * b i
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff hj).mpr
      fin_cases j <;> fin_cases i <;> dsimp <;>
        solve | linear_combination hdet | linear_combination -hdet
    let F : ℂ →ₗ[ℝ] (Fin 2 → ℂ) :=
      { toFun := fun z ↦ z • b
        map_add' := by intros; exact add_smul _ _ _
        map_smul' := by intros; ext i; simp [smul_eq_mul]; ring }
    have hcomp : F ∘ (![1, ζ] : Fin 2 → ℂ) = ![b, c] := by
      funext i
      fin_cases i <;> simp [F, he]
    refine ⟨v, ?_⟩
    rw [hb, hc]
    exact LinearIndependent.of_comp F (hcomp ▸ hli)
  · let v := M⁻¹ *ᵥ ![1, Complex.I]
    have he : M *ᵥ v = ![1, Complex.I] := by
      rw [show v = M⁻¹ *ᵥ ![1, Complex.I] from rfl, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM), Matrix.one_mulVec]
    have hb : dotProduct b v = 1 := congrFun he 0
    have hc : dotProduct c v = Complex.I := congrFun he 1
    refine ⟨v, ?_⟩
    rw [hb, hc, ← Complex.coe_basisOneI]
    exact Complex.basisOneI.linearIndependent

/-- Evaluation is a real isomorphism on some vector for every real row two-plane. -/
public theorem m2c_row_plane_evaluation_isomorphism
    (E : Submodule ℝ (Fin 2 → ℂ)) (hE : Module.finrank ℝ E = 2) :
    ∃ v : Fin 2 → ℂ, Function.Bijective
      (fun β : E ↦ dotProduct β.val v) := by
  classical
  let b := Module.finBasisOfFinrankEq ℝ E hE
  have hli : LinearIndependent ℝ
      (![((b 0).val), ((b 1).val)] : Fin 2 → Fin 2 → ℂ) := by
    have he : (fun i ↦ (b i).val) = ![(b 0).val, (b 1).val] := by
      funext i; fin_cases i <;> rfl
    rw [← he]
    exact b.linearIndependent.map' E.subtype (Submodule.ker_subtype _)
  obtain ⟨v, hv⟩ := row_pair_evaluation (b 0).val (b 1).val hli
  let F : E →ₗ[ℝ] ℂ :=
    { toFun := fun β ↦ dotProduct β.val v
      map_add' := by intros; exact add_dotProduct _ _ _
      map_smul' := by intros; exact smul_dotProduct _ _ _ }
  have hcomp : F ∘ b = ![dotProduct (b 0).val v, dotProduct (b 1).val v] := by
    funext i; fin_cases i <;> rfl
  have hinj : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hFb : LinearIndependent ℝ (F ∘ b) := hcomp ▸ hv
    have hh : ∑ i, b.repr x i • F (b i) = 0 := by
      have he := congrArg F (b.sum_repr x)
      simpa only [map_sum, map_smul, hx] using he
    have hz := Fintype.linearIndependent_iff.mp hFb (b.repr x) hh
    calc
      x = ∑ i, b.repr x i • b i := (b.sum_repr x).symm
      _ = 0 := by simp [hz]
  exact ⟨v, hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simpa using hE) (f := F)).mp hinj⟩

/-- Embed a complex row as a matrix with image in the first coordinate line. -/
@[expose] public def m2cTopRow :
    (Fin 2 → ℂ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun β := ![β, 0]
  map_add' b c := by
    ext i j
    change ![b + c, 0] i j = ![b, 0] i j + ![c, 0] i j
    fin_cases i <;> simp
  map_smul' r b := by
    ext i j
    change ![r • b, 0] i j = r • (![b, 0] i j)
    fin_cases i <;> simp

private theorem topRow_apply (β : Fin 2 → ℂ) : m2cTopRow β = ![β, 0] := rfl

/-- The explicit evaluation isomorphism in the `d = 2` common-image case.
It maps the singular two-plane onto `ℂe₁`, and the whole family of evaluation
maps is injectively parametrized by the complex input vector. -/
public theorem m2c_d_two_evaluation_isomorphism
    (W : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ))
    (hW : Module.finrank ℝ W = 4)
    (hZ : Module.finrank ℝ (W.comap m2cTopRow) = 2)
    (hsing : ∀ X ∈ W, X.det = 0 → m2cLowerRow X = 0) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      Function.Bijective (fun X : W ↦ X.val *ᵥ v) ∧
      Set.range (fun β : W.comap m2cTopRow ↦ m2cTopRow β.val *ᵥ v) =
        {y : Fin 2 → ℂ | y 1 = 0} ∧
      Function.Injective (fun w : Fin 2 → ℂ ↦ fun X : W ↦ X.val *ᵥ w) := by
  classical
  let E := W.comap m2cTopRow
  obtain ⟨v, hv⟩ := m2c_row_plane_evaluation_isomorphism E hZ
  have hv₀ : v ≠ 0 := by
    obtain ⟨β, hβ⟩ := hv.2 1
    intro hz
    simp [hz] at hβ
  let F : W →ₗ[ℝ] (Fin 2 → ℂ) :=
    { toFun := fun X ↦ X.val *ᵥ v
      map_add' := by intros; exact Matrix.add_mulVec _ _ _
      map_smul' := by intros; exact Matrix.smul_mulVec _ _ _ }
  have hinj : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro X hx
    have hd : X.val.det = 0 := by
      by_contra hdet
      have he := congrArg (fun y ↦ X.val⁻¹ *ᵥ y) hx
      change X.val⁻¹ *ᵥ (X.val *ᵥ v) = X.val⁻¹ *ᵥ 0 at he
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec, Matrix.mulVec_zero] at he
      exact hv₀ he
    have hl := hsing X.val X.property hd
    have he : m2cTopRow (X.val 0) = X.val := by
      ext i j
      fin_cases i
      · rfl
      · exact (congrFun hl j).symm
    have hm : X.val 0 ∈ E := by
      change m2cTopRow (X.val 0) ∈ W
      rw [he]
      exact X.property
    have hz : dotProduct (X.val 0) v = 0 := congrFun hx 0
    have hrow : (⟨X.val 0, hm⟩ : E) = 0 := hv.1 (by simpa using hz)
    have ht := congrArg (fun β : E ↦ m2cTopRow β.val) hrow
    apply Subtype.val_injective
    simpa only [he, Submodule.coe_zero, map_zero] using ht
  have hbij : Function.Bijective F := ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simpa [Module.finrank_pi_fintype] using hW) (f := F)).mp hinj⟩
  refine ⟨v, hv₀, hbij, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨β, rfl⟩
      change (m2cTopRow β.val *ᵥ v) 1 = 0
      simp [topRow_apply, Matrix.mulVec, dotProduct]
    · intro hy
      obtain ⟨β, hβ⟩ := hv.2 (y 0)
      refine ⟨β, ?_⟩
      ext i
      fin_cases i
      · exact hβ
      · change (m2cTopRow β.val *ᵥ v) 1 = y 1
        simpa [topRow_apply, Matrix.mulVec, dotProduct] using hy.symm
  · obtain ⟨X, hX⟩ := hbij.2 ![0, 1]
    have hdet : X.val.det ≠ 0 := by
      intro hd
      have hl := hsing X.val X.property hd
      have he := congrFun hX 1
      change dotProduct (X.val 1) v = 1 at he
      change X.val 1 = 0 at hl
      simp [hl] at he
    intro a b hab
    have he := congrFun hab X
    have hi := congrArg (fun y ↦ X.val⁻¹ *ᵥ y) he
    simpa only [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec] using hi

private def realifyLinear : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ]
    Matrix (Fin 4) (Fin 4) ℝ where
  toFun := realify₂
  map_add' A B := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [realify₂, add_comm]
  map_smul' r A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [realify₂]

private theorem realifyLinear_apply (X : Matrix (Fin 2) (Fin 2) ℂ) :
    realifyLinear X = realify₂ X := rfl

private theorem realify_injective : Function.Injective realifyLinear := by
  intro A B h
  ext i j
  apply Complex.ext
  · fin_cases i <;> fin_cases j
    · exact congrArg (fun X ↦ X 0 0) h
    · exact congrArg (fun X ↦ X 0 2) h
    · exact congrArg (fun X ↦ X 2 0) h
    · exact congrArg (fun X ↦ X 2 2) h
  · fin_cases i <;> fin_cases j
    · exact congrArg (fun X ↦ X 1 0) h
    · exact congrArg (fun X ↦ X 1 2) h
    · exact congrArg (fun X ↦ X 3 0) h
    · exact congrArg (fun X ↦ X 3 2) h

private theorem realify_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    realify₂ (A * B) = realify₂ A * realify₂ B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [realify₂, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four,
      Complex.mul_re, Complex.mul_im] <;> ring

private theorem realify_one : realify₂ 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [realify₂]

private theorem realify_unit (A : Matrix (Fin 2) (Fin 2) ℂ) (h : IsUnit A.det) :
    IsUnit (realify₂ A).det ∧ realify₂ A⁻¹ = (realify₂ A)⁻¹ := by
  have he : realify₂ A * realify₂ A⁻¹ = 1 := by
    rw [← realify_mul, Matrix.mul_nonsing_inv A h, realify_one]
  have hd := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_one] at hd
  exact ⟨isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hd),
    (Matrix.inv_eq_right_inv he).symm⟩

private theorem singular_projection_frame (P : Matrix (Fin 2) (Fin 2) ℂ)
    (hP : P.det = 0) (hQ : (1 - P).det = 0) :
    ∃ S : Matrix (Fin 2) (Fin 2) ℂ, IsUnit S.det ∧
      P * S = S * !![1, 0; 0, 0] := by
  simp [Matrix.det_fin_two] at hP hQ
  have ht : P 1 1 = 1 - P 0 0 := by linear_combination -hQ + hP
  have hbc : P 0 1 * P 1 0 = P 0 0 * (1 - P 0 0) := by
    rw [ht] at hP
    linear_combination -hP
  by_cases ha : P 0 0 = 0
  · have hz : P 0 1 * P 1 0 = 0 := by simpa [ha] using hbc
    refine ⟨!![P 0 1, 1; 1, -P 1 0], ?_, ?_⟩
    · have hd : (!![P 0 1, 1; 1, -P 1 0] : Matrix (Fin 2) (Fin 2) ℂ).det = -1 := by
        simp [Matrix.det_fin_two, -mul_eq_zero]
        exact hz
      rw [hd]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, ht, ha, -mul_eq_zero] <;> ring_nf <;>
        linear_combination hz
  · refine ⟨!![P 0 0, -P 0 1; P 1 0, P 0 0], ?_, ?_⟩
    · apply isUnit_iff_ne_zero.mpr
      have hd : (!![P 0 0, -P 0 1; P 1 0, P 0 0] : Matrix (Fin 2) (Fin 2) ℂ).det =
          P 0 0 := by
        simp [Matrix.det_fin_two, -mul_eq_zero]
        linear_combination hbc
      rwa [hd]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, ht] <;> ring_nf <;>
        solve | linear_combination hbc | linear_combination -hbc

/-- Two singular complex members with invertible sum give the real bound eight. -/
public theorem m2c_independent_singular_pair_rank_le_eight
    (T : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ)
    (h₁ : B₁ ∈ Submodule.span ℝ (Set.range T))
    (h₂ : B₂ ∈ Submodule.span ℝ (Set.range T))
    (hd₁ : B₁.det = 0) (hd₂ : B₂.det = 0) (hu : IsUnit (B₁ + B₂).det) :
    HasRankLe (fun k ↦ realify₂ (T k)) 8 := by
  let G := B₁ + B₂
  have hg : IsUnit G.det := hu
  have hgz : G.det ≠ 0 := isUnit_iff_ne_zero.mp hg
  have hbn : B₁ ≠ 0 := by
    intro hz
    exact hgz (by simpa [G, hz] using hd₂)
  have hli : LinearIndependent ℝ (![G, B₁] : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) := by
    apply linearIndependent_fin2.mpr
    refine ⟨hbn, ?_⟩
    intro r hr
    change r • B₁ = G at hr
    have hd : (r • B₁).det = 0 := by
      change ((r : ℂ) • B₁).det = 0
      rw [Matrix.det_smul, hd₁, mul_zero]
    exact hgz (hr ▸ hd)
  have hspan (B : Matrix (Fin 2) (Fin 2) ℂ)
      (hb : B ∈ Submodule.span ℝ (Set.range T)) :
      realify₂ B ∈ Submodule.span ℝ (Set.range (fun k ↦ realify₂ (T k))) := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hb
    apply (Submodule.mem_span_range_iff_exists_fun ℝ).mpr
    refine ⟨c, ?_⟩
    simpa only [map_sum, map_smul, realifyLinear_apply] using congrArg realifyLinear hc
  let P := G⁻¹ * B₁
  have hp : P.det = 0 := by simp [P, Matrix.det_mul, hd₁]
  have hq : (1 - P).det = 0 := by
    have he : 1 - P = G⁻¹ * B₂ := by
      rw [show B₂ = G - B₁ by dsimp [G]; abel, Matrix.mul_sub,
        Matrix.nonsing_inv_mul G hg]
    rw [he, Matrix.det_mul, hd₂, mul_zero]
  obtain ⟨S, hS, he⟩ := singular_projection_frame P hp hq
  have hP : P = S * !![1, 0; 0, 0] * S⁻¹ := by
    have h := congrArg (fun X ↦ X * S⁻¹) he
    simpa only [Matrix.mul_nonsing_inv_cancel_right S _ hS] using h
  have hli' := hli.map' realifyLinear (LinearMap.ker_eq_bot.mpr realify_injective)
  have hcomp : realifyLinear ∘ (![G, B₁] : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) =
      ![realify₂ G, realify₂ B₁] := by funext i; fin_cases i <;> rfl
  rw [hcomp] at hli'
  refine real_four_plus_four_rank_le_eight _ (realify₂ G) (realify₂ B₁)
    (hspan G (Submodule.add_mem _ h₁ h₂)) (hspan B₁ h₁) hli' (realify_unit G hg).1 ?_
  refine ⟨realify₂ S, ![1, 1, 0, 0], (realify_unit S hS).1, ?_⟩
  have hd : realify₂ (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) =
      diagonal (![1, 1, 0, 0] : Fin 4 → ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [realify₂]
  rw [← (realify_unit G hg).2, ← realify_mul]
  change realify₂ P = _
  rw [hP, realify_mul, realify_mul, hd,
    (realify_unit S hS).2]

/-- The single real invariant-plane hypothesis used for the remaining plane case. -/
@[expose] public def RealInvariantPlaneBound : Prop :=
  ∀ U : Tensor3 ℝ 4 4 4,
    (∃ c : Fin 4 → ℝ, IsUnit (∑ k, c k • U k)) →
    (∃ P Q : Submodule ℝ (Fin 4 → ℝ),
      Module.finrank ℝ P = 2 ∧ Module.finrank ℝ Q = 2 ∧
      ∀ k, ∀ v ∈ P, U k *ᵥ v ∈ Q) → HasRankLe U 8

private noncomputable def complexPairCoords : (Fin 2 → ℂ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun v := ![(v 0).re, (v 0).im, (v 1).re, (v 1).im]
  invFun x := ![(x 0 : ℂ) + Complex.I * x 1, (x 2 : ℂ) + Complex.I * x 3]
  left_inv v := by ext i; fin_cases i <;> apply Complex.ext <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' r x := by ext i; fin_cases i <;> simp

private theorem realify_action (X : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    complexPairCoords (X *ᵥ v) = realify₂ X *ᵥ complexPairCoords v := by
  ext i
  fin_cases i <;>
    simp [complexPairCoords, realify₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_four, Complex.mul_re, Complex.mul_im] <;> ring

/-- The `d = 2` common-image branch uses only the stated general real
invariant-plane bound. Transposing complex slices handles the common-kernel branch. -/
public theorem m2c_d_two_rank_le_eight_of_invPlane
    (invPlane : RealInvariantPlaneBound)
    (W : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ))
    (hW : Module.finrank ℝ W = 4)
    (hZ : Module.finrank ℝ (W.comap m2cTopRow) = 2)
    (hsing : ∀ X ∈ W, X.det = 0 → m2cLowerRow X = 0)
    (T : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (hT : ∀ k, T k ∈ W) :
    HasRankLe (fun k ↦ realify₂ (T k)) 8 := by
  classical
  obtain ⟨v, _, hbij, _, _⟩ := m2c_d_two_evaluation_isomorphism W hW hZ hsing
  let b := Module.finBasisOfFinrankEq ℝ W hW
  let S : (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    W.subtype.comp b.equivFun.symm.toLinearMap
  let A : Tensor3 ℝ 4 4 4 := fun k ↦ realify₂ (b k).val
  let U := modeB A
  have hS (s : Fin 4 → ℝ) : realify₂ (S s) = ∑ k, s k • A k := by
    have he : S s = ∑ k, s k • (b k).val := by
      simp [S, Module.Basis.equivFun_symm_apply]
    have hh := congrArg realifyLinear he
    simpa only [map_sum, map_smul, realifyLinear_apply] using hh
  have haction (s w : Fin 4 → ℝ) :
      (∑ j, w j • U j) *ᵥ s = realify₂ (S s) *ᵥ w := by
    rw [hS]
    ext i
    simp only [Matrix.mulVec, dotProduct, U, modeB, Matrix.of_apply,
      Matrix.sum_apply, Matrix.smul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1
    funext j
    congr 1
    funext k
    ring
  have hreg : IsUnit (∑ j, complexPairCoords v j • U j) := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro s t hst
    rw [haction, haction] at hst
    apply b.equivFun.symm.injective
    apply hbij.1
    apply complexPairCoords.injective
    change realify₂ (b.equivFun.symm s).val *ᵥ complexPairCoords v =
      realify₂ (b.equivFun.symm t).val *ᵥ complexPairCoords v at hst
    simpa only [realify_action] using hst
  let E := W.comap m2cTopRow
  let R : E →ₗ[ℝ] W := (m2cTopRow.comp E.subtype).codRestrict W (fun β ↦ β.property)
  let H : E →ₗ[ℝ] (Fin 4 → ℝ) := b.equivFun.toLinearMap.comp R
  have hH : Function.Injective H := by
    intro a c hac
    have he := b.equivFun.injective hac
    have hm := congrArg (fun X : W ↦ X.val 0) he
    exact Subtype.val_injective hm
  let J : ℂ →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun z ↦ ![z.re, z.im, 0, 0]
      map_add' := by intros; ext i; fin_cases i <;> simp
      map_smul' := by intros; ext i; fin_cases i <;> simp }
  have hJ : Function.Injective J := by
    intro z w he
    exact Complex.ext (congrFun he 0) (congrFun he 1)
  have hP : Module.finrank ℝ (LinearMap.range H) = 2 :=
    (LinearEquiv.ofInjective H hH).finrank_eq.symm.trans hZ
  have hQ : Module.finrank ℝ (LinearMap.range J) = 2 :=
    (LinearEquiv.ofInjective J hJ).finrank_eq.symm.trans Complex.finrank_real_complex
  have hplane : ∀ j, ∀ s ∈ LinearMap.range H, U j *ᵥ s ∈ LinearMap.range J := by
    intro j s hs
    obtain ⟨β, rfl⟩ := hs
    have heS : S (H β) = m2cTopRow β.val := by
      change (b.equivFun.symm (b.equivFun (R β))).val = _
      rw [b.equivFun.symm_apply_apply]
      rfl
    have he := haction (H β) (Pi.single j 1)
    have hu : U j *ᵥ H β = realify₂ (m2cTopRow β.val) *ᵥ Pi.single j 1 := by
      simpa [heS, Pi.single_apply, ite_smul] using he
    rw [hu]
    let w := complexPairCoords.symm (Pi.single j 1)
    refine ⟨dotProduct β.val w, ?_⟩
    have hw : complexPairCoords w = Pi.single j 1 := complexPairCoords.apply_symm_apply _
    rw [← hw, ← realify_action]
    ext i
    fin_cases i <;> simp [J, complexPairCoords, topRow_apply, Matrix.mulVec, dotProduct]
  have hu := invPlane U ⟨complexPairCoords v, hreg⟩
    ⟨LinearMap.range H, LinearMap.range J, hP, hQ, hplane⟩
  have ha : HasRankLe A 8 := by
    convert hasRankLe_modeB hu using 1
    rfl
  have hr := hasRankLe_slice_map (fun k j ↦ b.repr ⟨T k, hT k⟩ j) ha
  convert hr using 1
  funext k
  have he := congrArg (realifyLinear.comp W.subtype) (b.sum_repr ⟨T k, hT k⟩)
  change realify₂ (T k) = ∑ j, b.repr ⟨T k, hT k⟩ j • realify₂ (b j).val
  simpa only [map_sum, map_smul, LinearMap.comp_apply, Submodule.subtype_apply,
    realifyLinear_apply] using he.symm

private theorem rank_one_frame (X : Matrix (Fin 2) (Fin 2) ℂ)
    (hx : X ≠ 0) (hd : X.det = 0) :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, IsUnit A.det ∧ IsUnit B.det ∧
      A * X * B = !![1, 0; 0, 0] := by
  classical
  obtain ⟨i, j, hij⟩ : ∃ i j, X i j ≠ 0 := by
    by_contra! h
    exact hx (by ext i j; exact h i j)
  let J : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  let L : Matrix (Fin 2) (Fin 2) ℂ := if i = 0 then 1 else J
  let R : Matrix (Fin 2) (Fin 2) ℂ := if j = 0 then 1 else J
  have hl : IsUnit L.det := by dsimp [L]; split_ifs <;> norm_num [J, Matrix.det_fin_two]
  have hr : IsUnit R.det := by dsimp [R]; split_ifs <;> norm_num [J, Matrix.det_fin_two]
  let Y := L * X * R
  have hy : Y 0 0 ≠ 0 := by
    have he : Y 0 0 = X i j := by
      fin_cases i <;> fin_cases j <;>
        simp [Y, L, R, J, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    rwa [he]
  have hyd : Y.det = 0 := by simp [Y, Matrix.det_mul, hd]
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![(Y 0 0)⁻¹, 0; -Y 1 0 / Y 0 0, 1]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, -Y 0 1 / Y 0 0; 0, 1]
  have ha : IsUnit A.det := by simp [A, Matrix.det_fin_two, hy]
  have hb : IsUnit B.det := by simp [B, Matrix.det_fin_two]
  have he : A * Y * B = !![1, 0; 0, 0] := by
    rw [Matrix.det_fin_two] at hyd
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
      field_simp [hy] <;>
      solve | linear_combination hyd | linear_combination -hyd | ring
  exact ⟨A * L, R * B, by simpa [Matrix.det_mul] using ha.mul hl,
    by simpa [Matrix.det_mul] using hr.mul hb, by simpa [Y, Matrix.mul_assoc] using he⟩

/-- The two rulings of the singular locus: either an independent singular pair
exists, or invertible complex row and column operations put every singular
member into a fixed image line or a fixed kernel line. -/
public theorem m2c_singular_locus_dichotomy
    (W : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ))
    (hzero : ∃ X ∈ W, X ≠ 0 ∧ X.det = 0) :
    (∃ B₁ ∈ W, ∃ B₂ ∈ W, B₁.det = 0 ∧ B₂.det = 0 ∧ IsUnit (B₁ + B₂).det) ∨
    (∃ A B : Matrix (Fin 2) (Fin 2) ℂ, IsUnit A.det ∧ IsUnit B.det ∧
      ((∀ X ∈ W, X.det = 0 → m2cLowerRow (A * X * B) = 0) ∨
       (∀ X ∈ W, X.det = 0 → (A * X * B) 0 1 = 0 ∧ (A * X * B) 1 1 = 0))) := by
  classical
  by_cases hp : ∃ B₁ ∈ W, ∃ B₂ ∈ W,
      B₁.det = 0 ∧ B₂.det = 0 ∧ IsUnit (B₁ + B₂).det
  · exact Or.inl hp
  have hp' (X) (hX : X ∈ W) (Y) (hY : Y ∈ W) (hx : X.det = 0) (hy : Y.det = 0) :
      (X + Y).det = 0 := by
    by_contra hn
    exact hp ⟨X, hX, Y, hY, hx, hy, isUnit_iff_ne_zero.mpr hn⟩
  obtain ⟨X₀, h₀, hn₀, hd₀⟩ := hzero
  obtain ⟨A, B, ha, hb, he⟩ := rank_one_frame X₀ hn₀ hd₀
  let F : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun X ↦ A * X * B
      map_add' := by intros; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := by intros; simp }
  have hf (X) (hx : X.det = 0) : (F X).det = 0 := by
    change (A * X * B).det = 0
    simp [Matrix.det_mul, hx]
  have hs (X) (hX : X ∈ W) (hx : X.det = 0) : (F X) 1 1 = 0 := by
    have hsum : (F X + !![1, 0; 0, 0]).det = 0 := by
      rw [← he]
      change (F X + F X₀).det = 0
      rw [← map_add]
      exact hf _ (hp' X hX X₀ h₀ hx hd₀)
    have hdet := hf X hx
    rw [Matrix.det_fin_two] at hsum hdet
    simp only [Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, add_zero] at hsum
    linear_combination hsum - hdet
  refine Or.inr ⟨A, B, ha, hb, ?_⟩
  by_cases ht : ∃ X ∈ W, X.det = 0 ∧ (F X) 0 1 ≠ 0
  · obtain ⟨X, hX, hx, hx01⟩ := ht
    have hx10 : (F X) 1 0 = 0 := by
      have hd := hf X hx
      rw [Matrix.det_fin_two, hs X hX hx, mul_zero, zero_sub, neg_eq_zero] at hd
      exact (mul_eq_zero.mp hd).resolve_left hx01
    left
    intro Y hY hy
    have hsum := hf (X + Y) (hp' X hX Y hY hx hy)
    rw [map_add, Matrix.det_fin_two] at hsum
    have hy10 : (F Y) 1 0 = 0 := by
      have hyd := hf Y hy
      rw [Matrix.det_fin_two] at hyd
      have hmul : (F X) 0 1 * (F Y) 1 0 = 0 := by
        simp only [Matrix.add_apply] at hsum
        simp only [hs X hX hx, hs Y hY hy, hx10] at hsum hyd
        linear_combination hyd - hsum
      exact (mul_eq_zero.mp hmul).resolve_left hx01
    ext j
    fin_cases j
    · exact hy10
    · exact hs Y hY hy
  · right
    intro X hX hx
    exact ⟨by by_contra hn; exact ht ⟨X, hX, hx, hn⟩, hs X hX hx⟩

/-- Transport the established doublet bound from a normal-form spanning space. -/
public theorem m2c_rank_le_eight_of_normal_form
    (T : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (f₁ f₂ : ℂ)
    (hmod : Complex.normSq f₁ < Complex.normSq f₂) (him : ‖f₁‖ ≤ f₂.im)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) (ha : IsUnit A.det) (hb : IsUnit B.det)
    (hnf : ∀ k, A * T k * B ∈ Submodule.span ℝ (Set.range (W_nf f₁ f₂))) :
    HasRankLe (fun k ↦ realify₂ (T k)) 8 := by
  classical
  choose c hc using fun k ↦ (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hnf k)
  have h := hasRankLe_slice_map c (w_nf_realify_rank_le_eight f₁ f₂ hmod him)
  have hu : HasRankLe (fun k ↦ realify₂ (A * T k * B)) 8 := by
    convert h using 1
    funext k
    simpa only [map_sum, map_smul, realifyLinear_apply] using congrArg realifyLinear (hc k).symm
  have hr := hasRankLe_mul_right (realify₂ B⁻¹) (hasRankLe_mul_left (realify₂ A⁻¹) hu)
  convert hr using 1
  funext k
  rw [← realify_mul, ← realify_mul]
  congr 1
  simp [← Matrix.mul_assoc, Matrix.nonsing_inv_mul A ha,
    Matrix.mul_nonsing_inv_cancel_right B _ hb]

/-- Every real subspace of dimension at most four extends to a real four-space
inside `M₂(ℂ)`. This includes deficient slice spans. -/
public theorem m2c_extend_to_four_space
    (W : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ)) (hW : Module.finrank ℝ W ≤ 4) :
    ∃ V : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ), W ≤ V ∧ Module.finrank ℝ V = 4 := by
  have hext : ∀ n : ℕ, ∀ W : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ),
      Module.finrank ℝ W + n = 4 →
      ∃ V : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ), W ≤ V ∧ Module.finrank ℝ V = 4 := by
    intro n
    induction n with
    | zero => intro W hw; exact ⟨W, le_rfl, by simpa using hw⟩
    | succ n ih =>
      intro W hw
      have hdim : Module.finrank ℝ (Matrix (Fin 2) (Fin 2) ℂ) = 8 := by
        change Module.finrank ℝ (Fin 2 → Fin 2 → ℂ) = 8
        simp [Module.finrank_pi_fintype]
      obtain ⟨x, hx⟩ := W.exists_of_finrank_lt (by omega :
        Module.finrank ℝ W < Module.finrank ℝ (Matrix (Fin 2) (Fin 2) ℂ))
      have hn : x ∉ W := by simpa using hx 1 one_ne_zero
      let U := W ⊔ Submodule.span ℝ {x}
      have hu : Module.finrank ℝ U = Module.finrank ℝ W + 1 :=
        Submodule.finrank_sup_span_singleton hn
      obtain ⟨V, hv, hdimV⟩ := ih U (by omega)
      exact ⟨V, le_trans le_sup_left hv, hdimV⟩
  exact hext (4 - Module.finrank ℝ W) W (by omega)

/-- A four-slice tensor, including one with a deficient span, lies in a real four-space. -/
public theorem m2c_slices_in_four_space
    (T : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ W : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ),
      Module.finrank ℝ W = 4 ∧ ∀ k, T k ∈ W := by
  classical
  have hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range T)) ≤ 4 := by
    refine (finrank_span_le_card (Set.range T)).trans ?_
    simpa only [Set.toFinset_card, Fintype.card_fin] using Fintype.card_range_le T
  obtain ⟨W, hw, hd⟩ := m2c_extend_to_four_space _ hdim
  exact ⟨W, hd, fun k ↦ hw (Submodule.subset_span ⟨k, rfl⟩)⟩

end Maxrank444.Real
