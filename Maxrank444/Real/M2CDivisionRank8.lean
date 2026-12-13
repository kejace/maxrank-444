module

public import Maxrank444.Foundations.TensorRank
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Universal eight-term real decompositions for four complex quaternion phases

Coordinates use the ordered Hamilton basis `1, i, j, k`. Tensor decompositions use
`Maxrank444.HasRankLe`, with coefficients and all three factors over `ℝ`.
-/

@[expose] public section

namespace Maxrank444.Real

open Matrix

/-- The standard Hamilton basis. -/
def e (h : Fin 4) : Fin 4 → ℝ := fun i => if i = h then 1 else 0

/-- Hamilton left multiplication in coordinates. -/
def L (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![p 0, -p 1, -p 2, -p 3;
     p 1, p 0, -p 3, p 2;
     p 2, p 3, p 0, -p 1;
     p 3, -p 2, p 1, p 0]

/-- Hamilton right multiplication in coordinates. -/
def R (q : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![q 0, -q 1, -q 2, -q 3;
     q 1, q 0, q 3, -q 2;
     q 2, -q 3, q 0, q 1;
     q 3, q 2, -q 1, q 0]

/-- Quaternion multiplication. -/
def mul (p q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![p 0*q 0-p 1*q 1-p 2*q 2-p 3*q 3,
    p 0*q 1+p 1*q 0+p 2*q 3-p 3*q 2,
    p 0*q 2-p 1*q 3+p 2*q 0+p 3*q 1,
    p 0*q 3+p 1*q 2-p 2*q 1+p 3*q 0]

/-- A column of a square coordinate matrix. -/
def col (F : Matrix (Fin 4) (Fin 4) ℝ) (h : Fin 4) : Fin 4 → ℝ := fun i => F i h

/-- The signs in the quaternion projector's Hadamard expansion. -/
def hadamard : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, -1, -1, -1; 1, -1, 1, 1; 1, 1, -1, 1; 1, 1, 1, -1]

/-- The left factors of the conjugates of `R b * E₀₀ * R a`. -/
def frameU (b : Fin 4 → ℝ) (g : Fin 4) : Fin 4 → ℝ := mul (e g) b

/-- The right factors of the conjugates of `R b * E₀₀ * R a`. -/
def frameV (a : Fin 4 → ℝ) (g : Fin 4) : Fin 4 → ℝ :=
  fun j => ∑ k : Fin 4, R a 0 k * L (e g) j k

set_option maxHeartbeats 2000000 in
/-- The four rank-one generators recover a quaternion frame by Hadamard inversion.
No unit or nonvanishing hypotheses are needed for this polynomial identity. -/
theorem quaternion_hadamard_identity (a b : Fin 4 → ℝ) (h i j : Fin 4) :
    (L (e h) * R (mul (mul a (e h)) b)) i j =
      ∑ g : Fin 4, frameU b g i * frameV a g j * hadamard g h := by
  fin_cases h <;> fin_cases i <;> fin_cases j <;>
    simp [L, R, mul, e, frameU, frameV, hadamard, Matrix.mul_apply,
      Fin.sum_univ_four] <;> ring

open scoped Quaternion RealInnerProductSpace

private theorem quaternion_unit_reflection (u x : ℍ) (hu : ‖u‖ = 1) :
    Submodule.reflection (ℝ ∙ u)ᗮ x = -u * star x * u := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, hu]
  have hs : u.re ^ 2 + u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 = 1 := by
    simpa [Quaternion.normSq_def', hu] using Quaternion.normSq_eq_norm_mul_self u
  ext <;> simp [Quaternion.inner_def, QuaternionAlgebra.re_ofNat,
    QuaternionAlgebra.imI_ofNat, QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat] <;>
    first | linear_combination -x.re * hs | linear_combination -x.imI * hs |
      linear_combination -x.imJ * hs | linear_combination -x.imK * hs

private theorem quaternion_reflection_form (v : ℍ) :
    ∃ a b : ℍ, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧
      ((∀ x, Submodule.reflection (ℝ ∙ v)ᗮ x = a * x * b) ∨
       (∀ x, Submodule.reflection (ℝ ∙ v)ᗮ x = a * star x * b)) := by
  by_cases hv : v = 0
  · refine ⟨1, 1, norm_one, norm_one, Or.inl ?_⟩
    intro x
    simp [hv, Submodule.reflection_apply, Submodule.starProjection_top, two_mul]
  · let u : ℍ := (‖v‖⁻¹ : ℝ) • v
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, norm_inv, norm_ne_zero_iff.mpr hv]
    have hspan : ℝ ∙ u = ℝ ∙ v :=
      Submodule.span_singleton_smul_eq
        (isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hv))) v
    refine ⟨-u, u, by simpa using hu, hu, Or.inr ?_⟩
    intro x
    simpa only [hspan] using quaternion_unit_reflection u x hu

private theorem quaternion_isometry_form (φ : ℍ ≃ₗᵢ[ℝ] ℍ) :
    ∃ a b : ℍ, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧
      ((∀ x, φ x = a * x * b) ∨ (∀ x, φ x = a * star x * b)) := by
  obtain ⟨l, hl, rfl⟩ := φ.reflections_generate_dim
  clear hl
  induction l with
  | nil =>
    exact ⟨1, 1, norm_one, norm_one, Or.inl (fun x => by simp)⟩
  | cons v l ih =>
    simp only [List.map_cons, List.prod_cons]
    obtain ⟨a, b, ha, hb, ht⟩ := ih
    obtain ⟨c, d, hc, hd, hr⟩ := quaternion_reflection_form v
    rcases hr with hr | hr <;> rcases ht with ht | ht
    · refine ⟨c * a, b * d, by simp [hc, ha], by simp [hb, hd], Or.inl ?_⟩
      intro x
      change Submodule.reflection (ℝ ∙ v)ᗮ
        ((l.map (fun w : ℍ => Submodule.reflection (ℝ ∙ w)ᗮ)).prod x) = _
      rw [hr, ht]
      simp only [mul_assoc]
    · refine ⟨c * a, b * d, by simp [hc, ha], by simp [hb, hd], Or.inr ?_⟩
      intro x
      change Submodule.reflection (ℝ ∙ v)ᗮ
        ((l.map (fun w : ℍ => Submodule.reflection (ℝ ∙ w)ᗮ)).prod x) = _
      rw [hr, ht]
      simp only [mul_assoc]
    · refine ⟨c * star b, star a * d, by simp [hc, hb], by simp [ha, hd], Or.inr ?_⟩
      intro x
      change Submodule.reflection (ℝ ∙ v)ᗮ
        ((l.map (fun w : ℍ => Submodule.reflection (ℝ ∙ w)ᗮ)).prod x) = _
      rw [hr, ht]
      simp only [star_mul, mul_assoc]
    · refine ⟨c * star b, star a * d, by simp [hc, hb], by simp [ha, hd], Or.inl ?_⟩
      intro x
      change Submodule.reflection (ℝ ∙ v)ᗮ
        ((l.map (fun w : ℍ => Submodule.reflection (ℝ ∙ w)ᗮ)).prod x) = _
      rw [hr, ht]
      simp only [star_mul, star_star, mul_assoc]

private theorem orthogonal_quaternion_action (F : Matrix (Fin 4) (Fin 4) ℝ)
    (hF : Fᵀ * F = 1) :
    ∃ φ : ℍ ≃ₗᵢ[ℝ] ℍ, ∀ x,
      Quaternion.equivTuple ℝ (φ x) = F *ᵥ Quaternion.equivTuple ℝ x := by
  have hdot (x y : Fin 4 → ℝ) : (F *ᵥ x) ⬝ᵥ (F *ᵥ y) = x ⬝ᵥ y := by
    calc
      _ = (F *ᵥ y) ⬝ᵥ (F *ᵥ x) := dotProduct_comm _ _
      _ = x ⬝ᵥ (Fᵀ *ᵥ (F *ᵥ y)) := (dotProduct_transpose_mulVec F x _).symm
      _ = x ⬝ᵥ y := by rw [mulVec_mulVec, hF, one_mulVec]
  let f := Matrix.toEuclideanLin F
  have hi (x y : EuclideanSpace ℝ (Fin 4)) : ⟪f x, f y⟫ = ⟪x, y⟫ := by
    simpa [f, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply,
      RCLike.inner_apply, dotProduct] using hdot (WithLp.ofLp y) (WithLp.ofLp x)
  let ψ := (f.isometryOfInner hi).toLinearIsometryEquiv rfl
  let φ := (Quaternion.linearIsometryEquivTuple.trans ψ).trans
    Quaternion.linearIsometryEquivTuple.symm
  refine ⟨φ, ?_⟩
  intro x
  ext i; fin_cases i <;> rfl

private theorem coords_mul (a b : ℍ) :
    Quaternion.equivTuple ℝ (a * b) =
      mul (Quaternion.equivTuple ℝ a) (Quaternion.equivTuple ℝ b) := by
  ext i; fin_cases i <;> simp [Quaternion.equivTuple_apply, mul]

private theorem coords_unit (a : ℍ) (ha : ‖a‖ = 1) :
    ∑ i : Fin 4, (Quaternion.equivTuple ℝ a i) ^ 2 = 1 := by
  simpa [Fin.sum_univ_four, Quaternion.equivTuple_apply, Quaternion.normSq_def', ha]
    using Quaternion.normSq_eq_norm_mul_self a

private theorem mulVec_e (F : Matrix (Fin 4) (Fin 4) ℝ) (h : Fin 4) :
    F *ᵥ e h = col F h := by
  ext i
  simp [e, col, Matrix.mulVec, dotProduct]

/-- Every orthogonal quaternion frame is a left/right unit-quaternion frame,
possibly with conjugation of the standard basis. -/
theorem orthogonal_quaternion_frame_factorization (F : Matrix (Fin 4) (Fin 4) ℝ)
    (hF : Fᵀ * F = 1) :
    ∃ a b : Fin 4 → ℝ, (∑ i, a i ^ 2) = 1 ∧ (∑ i, b i ^ 2) = 1 ∧
      ((∀ h, col F h = mul (mul a (e h)) b) ∨
       (∀ h, col F h = mul (mul a ![(e h) 0, -(e h) 1, -(e h) 2, -(e h) 3]) b)) := by
  obtain ⟨φ, hφ⟩ := orthogonal_quaternion_action F hF
  obtain ⟨a, b, ha, hb, ht⟩ := quaternion_isometry_form φ
  refine ⟨Quaternion.equivTuple ℝ a, Quaternion.equivTuple ℝ b,
    coords_unit a ha, coords_unit b hb, ?_⟩
  rcases ht with ht | ht
  · left
    intro h
    have hx := hφ ((Quaternion.equivTuple ℝ).symm (e h))
    rw [ht, coords_mul, coords_mul] at hx
    simpa only [Equiv.apply_symm_apply, mulVec_e] using hx.symm
  · right
    intro h
    have hx := hφ ((Quaternion.equivTuple ℝ).symm (e h))
    rw [ht, coords_mul, coords_mul] at hx
    have he : ![(e h) 0, (e h) 1, (e h) 2, (e h) 3] = e h := by
      ext i; fin_cases i <;> rfl
    simpa [Quaternion.equivTuple_apply, he, mulVec_e] using hx.symm

private theorem mul_smul_left (a b : Fin 4 → ℝ) (c : ℝ) :
    mul (c • a) b = c • mul a b := by
  ext i; fin_cases i <;> simp [mul] <;> ring

private theorem mul_smul_right (a b : Fin 4 → ℝ) (c : ℝ) :
    mul a (c • b) = c • mul a b := by
  ext i; fin_cases i <;> simp [mul] <;> ring

private theorem R_linear (x y : Fin 4 → ℝ) (a b : ℝ) :
    R (a • x + b • y) = a • R x + b • R y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [R] <;> ring

private theorem R_smul (x : Fin 4 → ℝ) (a : ℝ) : R (a • x) = a • R x := by
  simpa only [zero_smul, add_zero] using R_linear x 0 a 0

private theorem conjugate_basis (h : Fin 4) :
    ![(e h) 0, -(e h) 1, -(e h) 2, -(e h) 3] =
      (if h = 0 then (1 : ℝ) else -1) • e h := by
  fin_cases h <;> ext i <;> fin_cases i <;> norm_num [e]

/-- Any orthogonal quaternion frame gives four real tensor terms. Both orientations
are included; conjugation only changes the slice coefficients' signs. -/
theorem quaternion_frame_tensorRank_le_four (F : Matrix (Fin 4) (Fin 4) ℝ)
    (hF : Fᵀ * F = 1) :
    HasRankLe (fun h => L (e h) * R (col F h)) 4 := by
  obtain ⟨a, b, _, _, hf⟩ := orthogonal_quaternion_frame_factorization F hF
  rcases hf with hf | hf
  · refine ⟨frameU b, frameV a, fun g h => hadamard g h, ?_⟩
    intro h i j
    dsimp only
    rw [hf h]
    exact quaternion_hadamard_identity a b h i j
  · refine ⟨frameU b, frameV a,
      fun g h => (if h = 0 then (1 : ℝ) else -1) * hadamard g h, ?_⟩
    intro h i j
    dsimp only
    rw [hf h, conjugate_basis, mul_smul_right, mul_smul_left, R_smul, Matrix.mul_smul]
    change (if h = 0 then (1 : ℝ) else -1) * _ = _
    rw [quaternion_hadamard_identity, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    ring

/-- The matrix-span formulation of the quaternion frame lemma. -/
theorem quaternion_frame_span_rank_le_four (F : Matrix (Fin 4) (Fin 4) ℝ)
    (hF : Fᵀ * F = 1) :
    ∃ u v : Fin 4 → Fin 4 → ℝ, ∀ h,
      L (e h) * R (col F h) ∈
        Submodule.span ℝ (Set.range (fun g => Matrix.vecMulVec (u g) (v g))) := by
  obtain ⟨u, v, w, hw⟩ := quaternion_frame_tensorRank_le_four F hF
  dsimp only at hw
  refine ⟨u, v, ?_⟩
  intro h
  have heq : L (e h) * R (col F h) =
      ∑ g : Fin 4, w g h • Matrix.vecMulVec (u g) (v g) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    rw [hw h i j]
    apply Finset.sum_congr rfl
    intro g _
    ring
  rw [heq]
  exact Submodule.sum_mem _ (fun g _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩))

private theorem scale_slices {T : Tensor3 ℝ 4 4 4} {r : ℕ}
    (ht : HasRankLe T r) (c : Fin 4 → ℝ) :
    HasRankLe (fun h => c h • T h) r := by
  obtain ⟨u, v, w, hw⟩ := ht
  refine ⟨u, v, fun g h => w g h * c h, ?_⟩
  intro h i j
  change c h * T h i j = _
  rw [hw h i j, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  ring

/-- Two orthogonal frames covering the right factors give eight real tensor terms. -/
theorem m2c_four_phase_tensorRank_le_eight_of_two_frames
    (q : Fin 4 → Fin 4 → ℝ) (F G : Matrix (Fin 4) (Fin 4) ℝ)
    (hF : Fᵀ * F = 1) (hG : Gᵀ * G = 1)
    (hq : ∀ h, q h ∈ Submodule.span ℝ ({col F h, col G h} : Set (Fin 4 → ℝ))) :
    HasRankLe (fun h => L (e h) * R (q h)) 8 := by
  choose a b hab using fun h => Submodule.mem_span_pair.mp (hq h)
  have heq : (fun h => L (e h) * R (q h)) =
      (fun h => a h • (L (e h) * R (col F h))) +
      (fun h => b h • (L (e h) * R (col G h))) := by
    funext h
    change L (e h) * R (q h) = _ + _
    rw [← hab h, R_linear, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
  rw [heq]
  exact hasRankLe_add (scale_slices (quaternion_frame_tensorRank_le_four F hF) a)
    (scale_slices (quaternion_frame_tensorRank_le_four G hG) b)

/-- The nontrivial phase in the hard division-space example. -/
noncomputable def hardPhase : Fin 4 → ℝ := ![4 / 5, 3 / 5, 0, 0]

/-- Right factors for the slices `I, Lᵢ, Lⱼ R_q, Lₖ R_q`. -/
noncomputable def hardPhases (h : Fin 4) : Fin 4 → ℝ := if h.val < 2 then e 0 else hardPhase

/-- The bilinear map `a₊ x + a₋ x q` of the hard example. -/
noncomputable def hardB (a x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  mul ![a 0, a 1, 0, 0] x + mul (mul ![0, 0, a 2, a 3] x) hardPhase

/-- Complex structures in each of the three modes of the hard example. -/
theorem hard_m2c_three_mode_complex_structures (a x : Fin 4 → ℝ) :
    hardB a (mul x (e 1)) = mul (hardB a x) (e 1) ∧
    hardB (mul (e 1) a) x = mul (e 1) (hardB a x) ∧
    hardB (mul a (e 1)) x = hardB a (mul (e 1) x) := by
  constructor
  · ext i; fin_cases i <;> simp [hardB, hardPhase, mul, e] <;> ring
  · constructor
    · ext i; fin_cases i <;> simp [hardB, hardPhase, mul, e] <;> ring
    · ext i; fin_cases i <;> simp [hardB, hardPhase, mul, e] <;> ring

private noncomputable def hardFrameR : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     0, 1 / Real.sqrt 2, 0, -1 / Real.sqrt 2;
     0, 0, 1, 0;
     0, 1 / Real.sqrt 2, 0, 1 / Real.sqrt 2]

private theorem hard_frame_orthogonal : hardFrameRᵀ * hardFrameR = 1 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [hardFrameR, Matrix.mul_apply, Fin.sum_univ_four] <;>
    field_simp [hn2] <;> nlinarith

private theorem action_entry (a b : Fin 4 → ℝ) (i h : Fin 4) :
    (L a * R b) i h = mul (mul a (e h)) b i := by
  fin_cases i <;> fin_cases h <;>
    simp [L, R, mul, e, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private theorem det_L (a : Fin 4 → ℝ) : (L a).det = (∑ i, a i ^ 2) ^ 2 := by
  rw [Matrix.det_succ_row_zero]
  norm_num [L, Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]
  ring

private theorem det_R (a : Fin 4 → ℝ) : (R a).det = (∑ i, a i ^ 2) ^ 2 := by
  rw [Matrix.det_succ_row_zero]
  norm_num [R, Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]
  ring

/-- The unit-quaternion factorization of `SO(4)`. -/
theorem so_four_quaternion_factorization (F : Matrix (Fin 4) (Fin 4) ℝ)
    (hF : Fᵀ * F = 1) (hdet : F.det = 1) :
    ∃ a b : Fin 4 → ℝ, (∑ i, a i ^ 2) = 1 ∧ (∑ i, b i ^ 2) = 1 ∧
      L a * R b = F := by
  obtain ⟨a, b, ha, hb, hf⟩ := orthogonal_quaternion_frame_factorization F hF
  refine ⟨a, b, ha, hb, ?_⟩
  rcases hf with hf | hf
  · ext i h
    rw [action_entry]
    exact (congrFun (hf h) i).symm
  · have heq : F = (L a * R b) * Matrix.diagonal ![1, -1, -1, -1] := by
      ext i h
      have hx := congrFun (hf h) i
      rw [conjugate_basis, mul_smul_right, mul_smul_left] at hx
      fin_cases h <;> simpa [Matrix.mul_diagonal, action_entry, col] using hx
    have hd := congrArg Matrix.det heq
    rw [Matrix.det_mul, Matrix.det_mul, det_L, det_R, ha, hb, Matrix.det_diagonal] at hd
    norm_num [Fin.prod_univ_succ] at hd
    linarith

private theorem complete_three_columns (r : Fin 4 → EuclideanSpace ℝ (Fin 4))
    (hr : ∀ h, h ≠ 3 → r h ≠ 0)
    (ho : ∀ h k, h ≠ 3 → k ≠ 3 → h ≠ k → ⟪r h, r k⟫ = 0) :
    ∃ F : Matrix (Fin 4) (Fin 4) ℝ, Fᵀ * F = 1 ∧
      ∀ h, h ≠ 3 → ‖r h‖ • col F h = fun i => r h i := by
  let v h := (‖r h‖⁻¹ : ℝ) • r h
  have hv : Orthonormal ℝ (({h : Fin 4 | h ≠ 3} : Set (Fin 4)).domRestrict v) := by
    apply orthonormal_iff_ite.mpr
    intro i j
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl, real_inner_self_eq_norm_sq]
      have hn : ‖v i.val‖ = 1 := by
        simp [v, norm_smul, norm_inv, norm_ne_zero_iff.mpr (hr i.val i.property)]
      simp only [Set.domRestrict_apply, hn, one_pow]
    · rw [ite_eq_right hij]
      change ⟪(‖r i.val‖⁻¹ : ℝ) • r i.val, (‖r j.val‖⁻¹ : ℝ) • r j.val⟫ = 0
      rw [inner_smul_left, inner_smul_right,
        ho i.val j.val i.property j.property (fun h => hij (Subtype.ext h))]
      simp
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨fun i h => b h i, ?_, ?_⟩
  · ext i j
    change (∑ k : Fin 4, b i k * b j k) = if i = j then 1 else 0
    simpa [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
      using (orthonormal_iff_ite.mp b.orthonormal) i j
  · intro h hh
    ext i
    change ‖r h‖ * b h i = r h i
    rw [hb h hh]
    change ‖r h‖ * (‖r h‖⁻¹ * r h i) = r h i
    rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hr h hh)), one_mul]

private theorem complete_three_coordinate_columns (r : Fin 4 → Fin 4 → ℝ)
    (hr : ∀ h, h ≠ 3 → r h ≠ 0)
    (ho : ∀ h k, h ≠ 3 → k ≠ 3 → h ≠ k → r h ⬝ᵥ r k = 0) :
    ∃ F : Matrix (Fin 4) (Fin 4) ℝ, Fᵀ * F = 1 ∧
      ∀ h, h ≠ 3 → ∃ c : ℝ, c • col F h = r h := by
  obtain ⟨F, hF, hc⟩ := complete_three_columns (fun h => WithLp.toLp 2 (r h))
    (fun h hh hz => hr h hh (congrArg WithLp.ofLp hz)) (by
      intro h k hh hk hhk
      simpa [PiLp.inner_apply, RCLike.inner_apply, dotProduct, mul_comm]
        using ho h k hh hk hhk)
  exact ⟨F, hF, fun h hh => ⟨‖WithLp.toLp 2 (r h)‖, hc h hh⟩⟩

private noncomputable def genericFrameT : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 1; 2/3, 2/3, 1/3, 0; -2/3, 1/3, 2/3, 0; 1/3, -2/3, 2/3, 0]

private noncomputable def genericY (c s : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let d a b := c a * c b + s a * s b
  ![(-d 0 1 * s 2 - d 0 2 * s 1 + d 1 2 * s 0) / (2 * s 1 * s 2),
    (-d 0 1 * s 2 + d 0 2 * s 1 - d 1 2 * s 0) / (2 * s 0 * s 2),
    (d 0 1 * s 2 - d 0 2 * s 1 - d 1 2 * s 0) / (2 * s 0 * s 1)]

private noncomputable def genericR (c s : Fin 3 → ℝ) (a : Fin 3) : Fin 4 → ℝ :=
  ![c a, s a, 0, 0] + (![3/2, 3/2, 3] a * genericY c s a) •
    col genericFrameT a.castSucc

private theorem generic_frame_orthogonal : genericFrameTᵀ * genericFrameT = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [genericFrameT, Matrix.mul_apply, Fin.sum_univ_four]

private theorem generic_raw_nonzero (c s : Fin 3 → ℝ) (hs : ∀ a, s a ≠ 0) :
    ∀ a, genericR c s a ≠ 0 := by
  intro a hz
  fin_cases a
  · have hx := congrArg (fun v : Fin 4 → ℝ => v 1 + v 2) hz
    norm_num [genericR, genericFrameT, col] at hx
    exact hs 0 (by linarith)
  · have hx := congrArg (fun v : Fin 4 → ℝ => v 1 + v 3) hz
    norm_num [genericR, genericFrameT, col] at hx
    exact hs 1 (by linarith)
  · have hx := congrArg (fun v : Fin 4 → ℝ => v 1 - v 2 / 2) hz
    norm_num [genericR, genericFrameT, col] at hx
    exact hs 2 (by linarith)

private theorem generic_raw_orthogonal (c s : Fin 3 → ℝ) (hs : ∀ a, s a ≠ 0)
    (a b : Fin 3) (hab : a ≠ b) : genericR c s a ⬝ᵥ genericR c s b = 0 := by
  fin_cases a <;> fin_cases b <;> try exact False.elim (hab rfl)
  all_goals
    simp [genericR, genericY, genericFrameT, col, dotProduct, Fin.sum_univ_four]
    field_simp [hs 0, hs 1, hs 2]
    ring

/-- The rational two-frame construction when the distinguished phase is on the real
axis and the other three phases have nonzero imaginary coordinates. -/
theorem exists_two_frames_normalized_generic (q : Fin 4 → Fin 4 → ℝ)
    (hp : ∀ h, q h 2 = 0 ∧ q h 3 = 0) (hq : q 3 1 = 0)
    (hs : ∀ h, h ≠ 3 → q h 1 ≠ 0) :
    ∃ F G : Matrix (Fin 4) (Fin 4) ℝ, Fᵀ * F = 1 ∧ Gᵀ * G = 1 ∧
      ∀ h, q h ∈ Submodule.span ℝ ({col F h, col G h} : Set (Fin 4 → ℝ)) := by
  let c (a : Fin 3) := q a.castSucc 0
  let s (a : Fin 3) := q a.castSucc 1
  have hsn : ∀ a, s a ≠ 0 := fun a => hs a.castSucc (Fin.castSucc_ne_last a)
  let r (h : Fin 4) := if ht : h.val < 3 then genericR c s ⟨h.val, ht⟩ else 0
  have hr : ∀ h, h ≠ 3 → r h ≠ 0 := by
    intro h hh
    have hv : h.val < 3 := by omega
    simpa [r, hv] using generic_raw_nonzero c s hsn ⟨h.val, hv⟩
  have ho : ∀ h k, h ≠ 3 → k ≠ 3 → h ≠ k → r h ⬝ᵥ r k = 0 := by
    intro h k hh hk hhk
    have hv : h.val < 3 := by omega
    have kv : k.val < 3 := by omega
    simpa [r, hv, kv] using generic_raw_orthogonal c s hsn ⟨h.val, hv⟩ ⟨k.val, kv⟩
      (fun he => hhk (Fin.ext (congrArg (fun x : Fin 3 => x.val) he)))
  obtain ⟨F, hF, hc⟩ := complete_three_coordinate_columns r hr ho
  refine ⟨F, genericFrameT, hF, generic_frame_orthogonal, ?_⟩
  intro h
  by_cases hh : h = 3
  · subst h
    apply Submodule.mem_span_pair.mpr
    refine ⟨0, q 3 0, ?_⟩
    ext i; fin_cases i <;> simp [col, genericFrameT, hq, (hp 3).1, (hp 3).2]
  · have hv : h.val < 3 := by omega
    let a : Fin 3 := ⟨h.val, hv⟩
    have ha : a.castSucc = h := Fin.ext rfl
    have hrh : r h = genericR c s a := by simp [r, hv, a]
    have hqh : ![c a, s a, 0, 0] = q h := by
      ext i; fin_cases i <;> simp [c, s, ha, (hp h).1, (hp h).2]
    obtain ⟨d, hd⟩ := hc h hh
    apply Submodule.mem_span_pair.mpr
    refine ⟨d, -(![3/2, 3/2, 3] a * genericY c s a), ?_⟩
    rw [hd, hrh]
    simp only [genericR, ha, hqh, neg_smul, add_neg_cancel_right]

private def FrameCover (q : Fin 4 → Fin 4 → ℝ) : Prop :=
  ∃ F G : Matrix (Fin 4) (Fin 4) ℝ, Fᵀ * F = 1 ∧ Gᵀ * G = 1 ∧
    ∀ h, q h ∈ Submodule.span ℝ ({col F h, col G h} : Set (Fin 4 → ℝ))

private theorem frame_cover_reindex (q : Fin 4 → Fin 4 → ℝ) (σ : Equiv.Perm (Fin 4))
    (hc : FrameCover (fun h => q (σ h))) : FrameCover q := by
  obtain ⟨F, G, hF, hG, hq⟩ := hc
  have orth (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : Mᵀ * M = 1) :
      (Matrix.of fun i j => M i (σ.symm j))ᵀ * (Matrix.of fun i j => M i (σ.symm j)) = 1 := by
    ext i j
    change (∑ k, M k (σ.symm i) * M k (σ.symm j)) = if i = j then 1 else 0
    have hh := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A (σ.symm i) (σ.symm j)) hM
    change (∑ k, M k (σ.symm i) * M k (σ.symm j)) =
      (if σ.symm i = σ.symm j then 1 else 0) at hh
    simpa only [σ.symm.injective.eq_iff] using hh
  refine ⟨Matrix.of fun i j => F i (σ.symm j), Matrix.of fun i j => G i (σ.symm j),
    orth F hF, orth G hG, ?_⟩
  intro h
  change q h ∈ Submodule.span ℝ ({col F (σ.symm h), col G (σ.symm h)} : Set (Fin 4 → ℝ))
  simpa using hq (σ.symm h)

private theorem frame_cover_transport (q : Fin 4 → Fin 4 → ℝ)
    (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : Aᵀ * A = 1)
    (hc : FrameCover (fun h => A *ᵥ q h)) : FrameCover q := by
  obtain ⟨F, G, hF, hG, hq⟩ := hc
  have hAA : A * Aᵀ = 1 := mul_eq_one_comm.mp hA
  have orth (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : Mᵀ * M = 1) :
      (Aᵀ * M)ᵀ * (Aᵀ * M) = 1 := by
    calc
      _ = Mᵀ * ((A * Aᵀ) * M) := by simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [hAA, one_mul, hM]
  refine ⟨Aᵀ * F, Aᵀ * G, orth F hF, orth G hG, ?_⟩
  intro h
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp (hq h)
  apply Submodule.mem_span_pair.mpr
  refine ⟨a, b, ?_⟩
  change a • (Aᵀ *ᵥ col F h) + b • (Aᵀ *ᵥ col G h) = q h
  rw [← mulVec_smul, ← mulVec_smul, ← mulVec_add, hab, mulVec_mulVec, hA, one_mulVec]

private theorem frame_cover_real (q : Fin 4 → Fin 4 → ℝ)
    (hp : ∀ h, q h 2 = 0 ∧ q h 3 = 0) (hr : ∀ h, q h 1 = 0) : FrameCover q := by
  let F : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1/2, 1/2, 1/2, 1/2; 1/2, -1/2, 1/2, -1/2;
       1/2, 1/2, -1/2, -1/2; 1/2, -1/2, -1/2, 1/2]
  let G : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1/2, 1/2, 1/2, 1/2; -1/2, 1/2, -1/2, 1/2;
       -1/2, -1/2, 1/2, 1/2; -1/2, 1/2, 1/2, -1/2]
  have hF : Fᵀ * F = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [F, Matrix.mul_apply, Fin.sum_univ_four]
  have hG : Gᵀ * G = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [G, Matrix.mul_apply, Fin.sum_univ_four]
  refine ⟨F, G, hF, hG, ?_⟩
  intro h
  apply Submodule.mem_span_pair.mpr
  refine ⟨q h 0, q h 0, ?_⟩
  ext i
  fin_cases h <;> fin_cases i <;> simp [F, G, col, hr, hp] <;> ring

private theorem frame_cover_unit_pairs (c s : ℝ) (hu : c^2 + s^2 = 1) (hs : s ≠ 0) :
    FrameCover (fun h => if h.val < 2 then e 0 else ![c, s, 0, 0]) := by
  let n := Real.sqrt (1 + c^2)
  have hn : n ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg c]))
  have hnq : n^2 = 1 + c^2 := Real.sq_sqrt (by nlinarith [sq_nonneg c])
  have hc1 := congrArg (fun z : ℝ => c * z) hu
  have hc2 := congrArg (fun z : ℝ => c^2 * z) hu
  have hn2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  let G : Matrix (Fin 4) (Fin 4) ℝ :=
    !![0, -s/n, c, c*s/n; 0, c/n, s, -c^2/n; 1, 0, 0, 0; 0, c/n, 0, 1/n]
  have hG : Gᵀ * G = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [G, Matrix.mul_apply, Fin.sum_univ_four] <;>
      field_simp [hn] <;> nlinarith
  refine ⟨hardFrameR, G, hard_frame_orthogonal, hG, ?_⟩
  intro h
  apply Submodule.mem_span_pair.mpr
  refine ⟨![1, c * Real.sqrt 2 / s, 0, -Real.sqrt 2 / s] h,
    ![0, -n/s, 1, n/s] h, ?_⟩
  fin_cases h <;> ext i <;> fin_cases i <;> norm_num [G, hardFrameR, col, e] <;>
    field_simp [hs, hn, hn2] <;> nlinarith

private theorem normalize_phase (p : Fin 4 → ℝ) (hp : p 2 = 0 ∧ p 3 = 0) (hz : p ≠ 0) :
    ∃ n c s : ℝ, n ≠ 0 ∧ c^2 + s^2 = 1 ∧ p 0 = n*c ∧ p 1 = n*s := by
  have hpos : 0 < p 0 ^ 2 + p 1 ^ 2 := by
    by_contra h
    have hx : p 0 = 0 := by nlinarith [sq_nonneg (p 1)]
    have hy : p 1 = 0 := by nlinarith [sq_nonneg (p 0)]
    apply hz
    ext i; fin_cases i <;> simp [hx, hy, hp.1, hp.2]
  let n := Real.sqrt (p 0 ^ 2 + p 1 ^ 2)
  have hn : n ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hnq : n^2 = p 0 ^ 2 + p 1 ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  refine ⟨n, p 0 / n, p 1 / n, hn, ?_, ?_, ?_⟩
  · field_simp [hn]
    nlinarith
  · simpa [mul_comm] using (div_mul_cancel₀ (p 0) hn).symm
  · simpa [mul_comm] using (div_mul_cancel₀ (p 1) hn).symm

private def phaseRotation (c s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![c, s, 0, 0; -s, c, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

private def cross (x y : Fin 4 → ℝ) : ℝ := x 0 * y 1 - x 1 * y 0

private theorem rotation_orthogonal (c s : ℝ) (hu : c^2 + s^2 = 1) :
    (phaseRotation c s)ᵀ * phaseRotation c s = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [phaseRotation, Matrix.mul_apply, Fin.sum_univ_four] <;> nlinarith

private theorem rotation_planar (c s : ℝ) (x : Fin 4 → ℝ) :
    (phaseRotation c s *ᵥ x) 2 = x 2 ∧ (phaseRotation c s *ᵥ x) 3 = x 3 := by
  simp [phaseRotation, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private theorem rotation_cross (c s : ℝ) (hu : c^2 + s^2 = 1) (x y : Fin 4 → ℝ) :
    cross (phaseRotation c s *ᵥ x) (phaseRotation c s *ᵥ y) = cross x y := by
  simp [cross, phaseRotation, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  linear_combination (x 0 * y 1 - x 1 * y 0) * hu

private theorem frame_cover_singleton (q : Fin 4 → Fin 4 → ℝ)
    (hp : ∀ h, q h 2 = 0 ∧ q h 3 = 0) (hn : ∀ h, q h ≠ 0)
    (k : Fin 4) (hd : ∀ h, h ≠ k → cross (q h) (q k) ≠ 0) : FrameCover q := by
  obtain ⟨n, c, s, _, hu, hx, hy⟩ := normalize_phase (q k) (hp k) (hn k)
  have hz : (phaseRotation c s *ᵥ q k) 1 = 0 := by
    simp [phaseRotation, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hx, hy]
    ring
  apply frame_cover_transport q (phaseRotation c s) (rotation_orthogonal c s hu)
  apply frame_cover_reindex (fun h => phaseRotation c s *ᵥ q h) (Equiv.swap k 3)
  apply exists_two_frames_normalized_generic
  · intro h
    have ht := rotation_planar c s (q (Equiv.swap k 3 h))
    exact ⟨ht.1.trans (hp _).1, ht.2.trans (hp _).2⟩
  · simpa using hz
  · intro h hh hzero
    have hk : Equiv.swap k 3 h ≠ k := by
      intro he
      apply hh
      simpa using congrArg (Equiv.swap k 3) he
    apply hd _ hk
    rw [← rotation_cross c s hu]
    simp [cross, hzero, hz]

private theorem cross_swap (x y : Fin 4 → ℝ) : cross x y = -cross y x := by
  dsimp [cross]; ring

private theorem frame_cover_pairs (q : Fin 4 → Fin 4 → ℝ)
    (hp : ∀ h, q h 2 = 0 ∧ q h 3 = 0) (h0 : q 0 1 = 0) (h1 : q 1 1 = 0)
    (hs : q 2 1 ≠ 0) (hd : cross (q 2) (q 3) = 0) : FrameCover q := by
  obtain ⟨n, c, s, hn, hu, hx, hy⟩ := normalize_phase (q 2) (hp 2)
    (fun he => hs (congrFun he 1))
  have hsu : s ≠ 0 := by
    intro hz
    apply hs
    rw [hy, hz, mul_zero]
  have hd' : c * q 3 1 - s * q 3 0 = 0 := by
    change q 2 0 * q 3 1 - q 2 1 * q 3 0 = 0 at hd
    rw [hx, hy] at hd
    have he : n * (c * q 3 1 - s * q 3 0) = 0 := by nlinarith
    exact (mul_eq_zero.mp he).resolve_left hn
  obtain ⟨F, G, hF, hG, hc⟩ := frame_cover_unit_pairs c s hu hsu
  refine ⟨F, G, hF, hG, ?_⟩
  intro h
  have heq : q h = ![q 0 0, q 1 0, n, q 3 1 / s] h •
      (if h.val < 2 then e 0 else ![c, s, 0, 0]) := by
    fin_cases h <;> ext i <;> fin_cases i <;> norm_num [e, h0, h1, hp, hx, hy] <;>
      (field_simp [hsu]; first | done | nlinarith)
  rw [heq]
  exact Submodule.smul_mem _ _ (hc h)

private theorem frame_cover_normalized (q : Fin 4 → Fin 4 → ℝ)
    (hp : ∀ h, q h 2 = 0 ∧ q h 3 = 0) (hn : ∀ h, q h ≠ 0)
    (h0 : q 0 1 = 0) : FrameCover q := by
  have hfirst (h : Fin 4) (hr : q h 1 = 0) : q h 0 ≠ 0 := by
    intro hz
    apply hn h
    ext i; fin_cases i <;> simp [hz, hr, (hp h).1, (hp h).2]
  by_cases h1 : q 1 1 = 0 <;> by_cases h2 : q 2 1 = 0 <;> by_cases h3 : q 3 1 = 0
  · exact frame_cover_real q hp (by intro h; fin_cases h <;> assumption)
  · apply frame_cover_singleton q hp hn 3
    intro h hh
    fin_cases h <;> simp_all [cross]
  · apply frame_cover_singleton q hp hn 2
    intro h hh
    fin_cases h <;> simp_all [cross]
  · by_cases hd : cross (q 3) (q 2) = 0
    · exact frame_cover_pairs q hp h0 h1 h2 (by rw [cross_swap, hd, neg_zero])
    · apply frame_cover_singleton q hp hn 2
      intro h hh
      fin_cases h <;> simp_all [cross]
  · apply frame_cover_singleton q hp hn 1
    intro h hh
    fin_cases h <;> simp_all [cross]
  · by_cases hd : cross (q 3) (q 1) = 0
    · apply frame_cover_reindex q (Equiv.swap 1 2)
      exact frame_cover_pairs _ (fun h => hp _) (by simpa [Equiv.swap_apply_def] using h0)
        (by simpa [Equiv.swap_apply_def] using h2) (by simpa [Equiv.swap_apply_def] using h1)
        (by simpa [Equiv.swap_apply_def] using (show cross (q 1) (q 3) = 0 by rw [cross_swap, hd, neg_zero]))
    · apply frame_cover_singleton q hp hn 1
      intro h hh
      fin_cases h <;> simp_all [cross]
  · by_cases hd : cross (q 2) (q 1) = 0
    · apply frame_cover_reindex q (Equiv.swap 1 3)
      exact frame_cover_pairs _ (fun h => hp _) (by simpa [Equiv.swap_apply_def] using h0)
        (by simpa [Equiv.swap_apply_def] using h3) (by simpa [Equiv.swap_apply_def] using h2) (by simpa [Equiv.swap_apply_def] using hd)
    · apply frame_cover_singleton q hp hn 1
      intro h hh
      fin_cases h <;> simp_all [cross]
  · apply frame_cover_singleton q hp hn 0
    intro h hh
    fin_cases h <;> simp_all [cross]

/-- Any four nonzero complex phases are covered, column by column, by two real
orthogonal quaternion frames. -/
theorem exists_two_frames_spanning_complex_phases (q : Fin 4 → Fin 4 → ℝ)
    (h₂ : ∀ h, q h 2 = 0) (h₃ : ∀ h, q h 3 = 0) (h₀ : ∀ h, q h ≠ 0) :
    ∃ F G : Matrix (Fin 4) (Fin 4) ℝ, Fᵀ * F = 1 ∧ Gᵀ * G = 1 ∧
      ∀ h, q h ∈ Submodule.span ℝ ({col F h, col G h} : Set (Fin 4 → ℝ)) := by
  change FrameCover q
  obtain ⟨n, c, s, _, hu, hx, hy⟩ := normalize_phase (q 0) ⟨h₂ 0, h₃ 0⟩ (h₀ 0)
  have hA := rotation_orthogonal c s hu
  have hz : (phaseRotation c s *ᵥ q 0) 1 = 0 := by
    simp [phaseRotation, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hx, hy]
    ring
  apply frame_cover_transport q (phaseRotation c s) hA
  apply frame_cover_normalized _ _ _ hz
  · intro h
    exact ⟨(rotation_planar c s (q h)).1.trans (h₂ h),
      (rotation_planar c s (q h)).2.trans (h₃ h)⟩
  · intro h he
    apply h₀ h
    have hi := congrArg (fun v => (phaseRotation c s)ᵀ *ᵥ v) he
    simpa only [mulVec_mulVec, hA, one_mulVec, mulVec_zero] using hi

/-- Universal real rank at most eight for four nonzero complex right phases. -/
theorem m2c_four_phase_tensorRank_le_eight (q : Fin 4 → Fin 4 → ℝ)
    (h₂ : ∀ h, q h 2 = 0) (h₃ : ∀ h, q h 3 = 0) (h₀ : ∀ h, q h ≠ 0) :
    HasRankLe (fun h => L (e h) * R (q h)) 8 := by
  obtain ⟨F, G, hF, hG, hc⟩ := exists_two_frames_spanning_complex_phases q h₂ h₃ h₀
  exact m2c_four_phase_tensorRank_le_eight_of_two_frames q F G hF hG hc

/-- The universal bound instantiated on `I, Lᵢ, Lⱼ R_q, Lₖ R_q`, with `q = 4/5 + 3i/5`. -/
theorem hard_m2c_tensorRank_le_eight :
    HasRankLe ![1, L (e 1), L (e 2) * R hardPhase, L (e 3) * R hardPhase] 8 := by
  have ht := m2c_four_phase_tensorRank_le_eight hardPhases
    (by intro h; fin_cases h <;> norm_num [hardPhases, hardPhase, e])
    (by intro h; fin_cases h <;> norm_num [hardPhases, hardPhase, e])
    (by
      intro h hz
      have he := congrFun hz 0
      fin_cases h <;> norm_num [hardPhases, hardPhase, e] at he)
  have heq : (fun h => L (e h) * R (hardPhases h)) =
      ![1, L (e 1), L (e 2) * R hardPhase, L (e 3) * R hardPhase] := by
    ext h i j
    fin_cases h <;> fin_cases i <;> fin_cases j <;>
      norm_num [hardPhases, hardPhase, e, L, R, Matrix.mul_apply, Fin.sum_univ_four]
  rwa [heq] at ht

end Maxrank444.Real
