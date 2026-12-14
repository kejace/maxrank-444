module

public import Maxrank444.Real.RealInvariantPlane
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

/-!
# Real determinant isometries and full invariant-plane blocks

The determinant-preserver classification uses the images of the four matrix
units, after normalizing the identity and a rank-one projection.

Preparatory results establish opposite determinant signs, normalization of
proportional determinant forms, and reduction of the transpose branch. The
four-point interpolation certificate and polynomial-root lemma formalize
algebraic steps in the equal-block construction.

The nonproportional common-root avoidance and the general equal-block
parameter existence and lift assembly remain to be formalized.
-/

namespace Maxrank444.Real

open Matrix

private abbrev R2 := Matrix (Fin 2) (Fin 2) ℝ

private theorem unital_det_form (F : R2 →ₗ[ℝ] R2) (hdet : ∀ X, (F X).det = X.det) (hI : F 1 = 1) (hE : F !![1, 0; 0, 0]
    = !![1, 0; 0, 0]) : ∃ A B : R2, A.det * B.det = 1 ∧ ((∀ X, F X = A * X * B) ∨ (∀ X, F X = A * Xᵀ * B)) := by
  let E₁₁ : R2 := !![1, 0; 0, 0]
  let E₁₂ : R2 := !![0, 1; 0, 0]
  let E₂₁ : R2 := !![0, 0; 1, 0]
  let E₂₂ : R2 := !![0, 0; 0, 1]
  have h₁₁ : F E₁₁ = E₁₁ := hE
  have h₂₂ : F E₂₂ = E₂₂ := by
    have he : E₂₂ = 1 - E₁₁ := by ext i j; fin_cases i <;> fin_cases j <;> simp [E₁₁, E₂₂]
    rw [he, map_sub, hI, h₁₁]
  let U := F E₁₂
  let V := F E₂₁
  have hu := hdet E₁₂
  have hv := hdet E₂₁
  have hu₁ := hdet (E₁₁ + E₁₂)
  have hu₂ := hdet (E₂₂ + E₁₂)
  have hv₁ := hdet (E₁₁ + E₂₁)
  have hv₂ := hdet (E₂₂ + E₂₁)
  have huv := hdet (E₁₂ + E₂₁)
  simp only [map_add, h₁₁, h₂₂] at hu₁ hu₂ hv₁ hv₂ huv
  change U.det = _ at hu
  change V.det = _ at hv
  change (E₁₁ + U).det = _ at hu₁
  change (E₂₂ + U).det = _ at hu₂
  change (E₁₁ + V).det = _ at hv₁
  change (E₂₂ + V).det = _ at hv₂
  change (U + V).det = _ at huv
  simp [E₁₁, E₁₂, E₂₁, E₂₂, Matrix.det_fin_two] at hu hv hu₁ hu₂ hv₁ hv₂ huv
  have hu₀₀ : U 0 0 = 0 := by linear_combination hu₂ - hu
  have hu₁₁ : U 1 1 = 0 := by linear_combination hu₁ - hu
  have hv₀₀ : V 0 0 = 0 := by linear_combination hv₂ - hv
  have hv₁₁ : V 1 1 = 0 := by linear_combination hv₁ - hv
  simp only [hu₀₀, hu₁₁, hv₀₀, hv₁₁] at hu hv huv
  simp only [zero_mul, add_zero, zero_sub] at hu hv huv
  have hcross : U 0 1 * V 1 0 + U 1 0 * V 0 1 = 1 := by linear_combination -huv + hu + hv
  have hrep (X : R2) :
      F X = X 0 0 • E₁₁ + X 0 1 • U + X 1 0 • V + X 1 1 • E₂₂ := by
    have hx : X = X 0 0 • E₁₁ + X 0 1 • E₁₂ +
        X 1 0 • E₂₁ + X 1 1 • E₂₂ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E₁₁, E₁₂, E₂₁, E₂₂]
    conv_lhs => rw [hx]
    simp only [map_add, map_smul, h₁₁, h₂₂, U, V]
  by_cases hb : U 0 1 = 0
  · have hce : V 0 1 * U 1 0 = 1 := by simpa [hb, mul_comm] using hcross
    have he : V 0 1 ≠ 0 := left_ne_zero_of_mul_eq_one hce
    have hf : V 1 0 = 0 := by apply (mul_eq_zero.mp (neg_eq_zero.mp hv)).resolve_left he
    refine ⟨!![V 0 1, 0; 0, 1], !![U 1 0, 0; 0, 1], ?_, Or.inr ?_⟩
    · simpa [Matrix.det_fin_two] using hce
    · intro X; rw [hrep]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [E₁₁, E₂₂, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
          hu₀₀, hu₁₁, hv₀₀, hv₁₁, hb, hf] <;> ring_nf; linear_combination -X 0 0 * hce
  · have hc : U 1 0 = 0 := by
      apply (mul_eq_zero.mp (neg_eq_zero.mp hu)).resolve_left hb
    have hbf : U 0 1 * V 1 0 = 1 := by simpa [hc] using hcross
    have hf : V 1 0 ≠ 0 := right_ne_zero_of_mul_eq_one hbf
    have he : V 0 1 = 0 := by apply (mul_eq_zero.mp (neg_eq_zero.mp hv)).resolve_right hf
    refine ⟨!![U 0 1, 0; 0, 1], !![V 1 0, 0; 0, 1], ?_, Or.inl ?_⟩
    · simpa [Matrix.det_fin_two] using hbf
    · intro X; rw [hrep]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [E₁₁, E₂₂, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
          hu₀₀, hu₁₁, hv₀₀, hv₁₁, hc, he] <;> ring_nf; linear_combination -X 0 0 * hbf

private theorem projection_conjugator (P : R2) (hP : P.det = 0) (hQ : (1 - P).det = 0) : ∃ S : R2, IsUnit S.det ∧ P * S
    = S * !![1, 0; 0, 0] := by
  simp [Matrix.det_fin_two] at hP hQ
  have ht : P 1 1 = 1 - P 0 0 := by linear_combination -hQ + hP
  have hbc : P 0 1 * P 1 0 = P 0 0 * (1 - P 0 0) := by
    rw [ht] at hP
    linear_combination -hP
  by_cases ha : P 0 0 = 0
  · have hz : P 0 1 * P 1 0 = 0 := by simpa [ha] using hbc
    refine ⟨!![P 0 1, 1; 1, -P 1 0], ?_, ?_⟩
    · have hd : (!![P 0 1, 1; 1, -P 1 0] : R2).det = -1 := by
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
      have hd : (!![P 0 0, -P 0 1; P 1 0, P 0 0] : R2).det = P 0 0 := by
        simp [Matrix.det_fin_two, -mul_eq_zero]
        linear_combination hbc
      rwa [hd]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, ht] <;> ring_nf <;>
        first | linear_combination hbc | linear_combination -hbc

/-- Every real-linear determinant isometry of two by two matrices is a left/right
multiplication, possibly composed with transposition. -/
public theorem real_det_isometry_is_mul_or_transpose
    (Φ : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : ∀ X, (Φ X).det = X.det) :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A.det * B.det = 1 ∧
      ((∀ X, Φ X = A * X * B) ∨ (∀ X, Φ X = A * Xᵀ * B)) := by
  let M := Φ 1
  have hMd : M.det = 1 := (hdet 1).trans Matrix.det_one
  have hM : IsUnit M.det := by rw [hMd]; exact isUnit_one
  let ψ : R2 →ₗ[ℝ] R2 := (LinearMap.mulLeft ℝ M⁻¹).comp Φ
  have hψ (X : R2) : (ψ X).det = X.det := by
    change (M⁻¹ * Φ X).det = X.det
    rw [Matrix.det_mul, hdet]
    have h := M.det_nonsing_inv_mul_det hM
    rw [hMd, mul_one] at h
    rw [h, one_mul]
  have hψI : ψ 1 = 1 := M.nonsing_inv_mul hM
  let P := ψ !![1, 0; 0, 0]
  have hP : P.det = 0 := by simpa [P, Matrix.det_fin_two] using hψ !![1, 0; 0, 0]
  have hQ : (1 - P).det = 0 := by
    have h := hψ (1 - !![1, 0; 0, 0])
    simpa [map_sub, hψI, P, Matrix.det_fin_two] using h
  obtain ⟨S, hS, hPS⟩ := projection_conjugator P hP hQ
  let F : R2 →ₗ[ℝ] R2 :=
    (LinearMap.mulRight ℝ S).comp ((LinearMap.mulLeft ℝ S⁻¹).comp ψ)
  have hFI : F 1 = 1 := by
    change S⁻¹ * ψ 1 * S = 1
    rw [hψI, Matrix.mul_one, S.nonsing_inv_mul hS]
  have hFE : F !![1, 0; 0, 0] = !![1, 0; 0, 0] := by
    change S⁻¹ * P * S = _
    rw [Matrix.mul_assoc, hPS, ← Matrix.mul_assoc, S.nonsing_inv_mul hS, Matrix.one_mul]
  have hFdet (X : R2) : (F X).det = X.det := by
    change (S⁻¹ * ψ X * S).det = X.det
    rw [Matrix.det_mul, Matrix.det_mul, hψ]
    calc
      S⁻¹.det * X.det * S.det = (S⁻¹.det * S.det) * X.det := by ring
      _ = X.det := by rw [S.det_nonsing_inv_mul_det hS, one_mul]
  obtain ⟨A, B, hAB, hform⟩ := unital_det_form F hFdet hFI hFE
  have hrec (X : R2) : Φ X = M * S * F X * S⁻¹ := by
    change Φ X = M * S * (S⁻¹ * (M⁻¹ * Φ X) * S) * S⁻¹
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S S⁻¹, S.mul_nonsing_inv hS, Matrix.one_mul,
      Matrix.mul_one,
      ← Matrix.mul_assoc M M⁻¹, M.mul_nonsing_inv hM, Matrix.one_mul]
  refine ⟨M * S * A, B * S⁻¹, ?_, ?_⟩
  · simp only [Matrix.det_mul]
    calc
      M.det * S.det * A.det * (B.det * S⁻¹.det) =
          M.det * (A.det * B.det) * (S⁻¹.det * S.det) := by ring
      _ = 1 := by rw [hMd, hAB, S.det_nonsing_inv_mul_det hS]; norm_num
  · rcases hform with hform | hform
    · exact Or.inl (fun X => by rw [hrec, hform]; simp only [Matrix.mul_assoc])
    · exact Or.inr (fun X => by rw [hrec, hform]; simp only [Matrix.mul_assoc])

private theorem nearby_det_nonzero (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : 0 < f 0) (X : R2) :
    ∃ t : ℝ, 0 < f t ∧ (X + t • (1 : R2)).det ≠ 0 := by
  have hp : ∀ᶠ t in nhds (0 : ℝ), 0 < f t :=
    continuousAt_const.eventually_lt hf.continuousAt hpos
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp hp
  have hp_pos : 0 < f (ε / 2) := he (by simp [abs_of_pos hε]; linarith)
  have hp_neg : 0 < f (-ε / 2) := he (by
    rw [Real.dist_eq, sub_zero, show -ε / 2 = -(ε / 2) by ring, abs_neg,
      abs_of_pos (by positivity : 0 < ε / 2)]
    linarith)
  by_cases h₀ : X.det = 0
  · by_cases hplus : (X + (ε / 2) • (1 : R2)).det = 0
    · refine ⟨-ε / 2, hp_neg, ?_⟩
      intro hminus
      simp [Matrix.det_fin_two] at h₀ hplus hminus
      nlinarith [sq_pos_of_pos hε]
    · exact ⟨ε / 2, hp_pos, hplus⟩
  · exact ⟨0, hpos, by simpa using h₀⟩

private theorem full_blocks_strict_sign
    (P Z : (Fin 4 → ℝ) ≃ₗ[ℝ] R2) (σ : ℝ) (hσ : σ ≠ 0) :
    ∃ x : Fin 4 → ℝ, 0 < σ * (P x).det ∧ (Z x).det ≠ 0 := by
  let x := P.symm !![σ, 0; 0, 1]
  let w := Z.symm 1
  let f (t : ℝ) := σ * (P (x + t • w)).det
  have hf : Continuous f := by
    have hc := P.toLinearMap.continuous_of_finiteDimensional
    have hc' : Continuous (fun t : ℝ ↦ P (x + t • w)) :=
      hc.comp (by fun_prop)
    exact continuous_const.mul hc'.matrix_det
  have hpos : 0 < f 0 := by
    simpa [f, x, Matrix.det_fin_two] using mul_self_pos.mpr hσ
  obtain ⟨t, ht, hz⟩ := nearby_det_nonzero f hf hpos (Z x)
  refine ⟨x + t • w, ht, ?_⟩
  simpa only [map_add, map_smul, w, Z.apply_symm_apply] using hz

/-- Two surjective real full blocks have points at which both determinant
signs reverse. This part of §E.2a does not require nonproportionality. -/
public theorem real_full_blocks_opposite_signs
    (P Z : (Fin 4 → ℝ) ≃ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ u v : Fin 4 → ℝ,
      (P u).det * (P v).det < 0 ∧ (Z u).det * (Z v).det < 0 := by
  obtain ⟨p, hp, hzp⟩ := full_blocks_strict_sign P Z 1 one_ne_zero
  obtain ⟨n, hn, hzn⟩ := full_blocks_strict_sign P Z (-1) (by norm_num)
  simp only [one_mul] at hp
  have hn' : (P n).det < 0 := by linarith
  rcases lt_or_gt_of_ne hzp with hpz | hpz
  · rcases lt_or_gt_of_ne hzn with hnz | hnz
    · obtain ⟨w, hw, hpw⟩ := full_blocks_strict_sign Z P 1 one_ne_zero
      simp only [one_mul] at hw
      rcases lt_or_gt_of_ne hpw with hwp | hwp
      · exact ⟨p, w, mul_neg_of_pos_of_neg hp hwp, mul_neg_of_neg_of_pos hpz hw⟩
      · exact ⟨n, w, mul_neg_of_neg_of_pos hn' hwp, mul_neg_of_neg_of_pos hnz hw⟩
    · exact ⟨p, n, mul_neg_of_pos_of_neg hp hn', mul_neg_of_neg_of_pos hpz hnz⟩
  · rcases lt_or_gt_of_ne hzn with hnz | hnz
    · exact ⟨p, n, mul_neg_of_pos_of_neg hp hn', mul_neg_of_pos_of_neg hpz hnz⟩
    · obtain ⟨w, hw, hpw⟩ := full_blocks_strict_sign Z P (-1) (by norm_num)
      have hw' : (Z w).det < 0 := by linarith
      rcases lt_or_gt_of_ne hpw with hwp | hwp
      · exact ⟨p, w, mul_neg_of_pos_of_neg hp hwp, mul_neg_of_pos_of_neg hpz hw'⟩
      · exact ⟨n, w, mul_neg_of_neg_of_pos hn' hwp, mul_neg_of_pos_of_neg hnz hw'⟩

/-- Normalization at a common identity member removes the proportionality
constant between the two determinant forms. -/
public theorem real_proportional_full_blocks_det_eq
    (P Z : (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (e : Fin 4 → ℝ) (hP : P e = 1) (hZ : Z e = 1)
    (hprop : ∃ c : ℝ, ∀ x, (Z x).det = c * (P x).det) :
    ∀ x, (Z x).det = (P x).det := by
  obtain ⟨c, hc⟩ := hprop
  have he := hc e
  rw [hP, hZ, Matrix.det_one, mul_one] at he
  simpa only [← he, one_mul] using hc

/-- For equal determinant forms, the transpose branch is discharged by the
existing eight-term certificate. The remaining branch is multiplication by
invertible real frames on the left and right. -/
public theorem real_equal_det_blocks_reduction
    (P Z : (Fin 4 → ℝ) ≃ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (Y : (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : ∀ x, (Z x).det = (P x).det) :
    (∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      A.det * B.det = 1 ∧ ∀ x, Z x = A * P x * B) ∨
    HasRankLe (fun k ↦ doubletBlocks (P (Pi.single k 1))
      (Y (Pi.single k 1)) 0 (Z (Pi.single k 1))) 8 := by
  let Φ := Z.toLinearMap.comp P.symm.toLinearMap
  have hΦ (X : R2) : (Φ X).det = X.det := by
    change (Z (P.symm X)).det = X.det
    rw [hdet, P.apply_symm_apply]
  obtain ⟨A, B, hAB, hform | hform⟩ :=
    real_det_isometry_is_mul_or_transpose Φ hΦ
  · refine Or.inl ⟨A, B, hAB, ?_⟩
    intro x
    simpa only [Φ, LinearMap.comp_apply, LinearEquiv.coe_coe,
      P.symm_apply_apply] using hform (P x)
  · apply Or.inr
    have hB : IsUnit B.det := isUnit_iff_ne_zero.mpr (by
      intro hz
      rw [hz, mul_zero] at hAB
      exact zero_ne_one hAB)
    have hZ (x : Fin 4 → ℝ) : Z x = A * (P x)ᵀ * B := by
      simpa only [Φ, LinearMap.comp_apply, LinearEquiv.coe_coe,
        P.symm_apply_apply] using hform (P x)
    have h := real_transpose_equivalent_blocks_rank_le_eight
      (fun k ↦ P (Pi.single k 1)) (Y.comp P.symm.toLinearMap)
      1 1 A B (by simp) hB
    simpa only [Matrix.one_mul, Matrix.mul_one, LinearMap.comp_apply,
      LinearEquiv.coe_coe, P.symm_apply_apply, hZ] using h

/-- The pole-avoidance and denominator-clearing step in §E.3. A real root of
the interpolation polynomial gives the two required weight equations once
the offsets are distinct and the reciprocal coefficients have full support. -/
public theorem real_four_weights_of_polynomial_root
    (a b r : Fin 4 → ℝ) (d : ℝ)
    (ha : ∑ i, a i = 0) (har : ∑ i, a i * r i = 0)
    (hb : ∀ i, b i ≠ 0) (hr : Function.Injective r)
    (hroot : (∑ i, b i * ∏ j ∈ Finset.univ.erase i, (d + r j)) = 0) :
    ∃ h : Fin 4 → ℝ, (∀ i, h i ≠ 0) ∧
      (∑ i, a i * h i) = 0 ∧ (∑ i, b i / h i) = 0 := by
  let h (i : Fin 4) := d + r i
  have hh (i : Fin 4) : h i ≠ 0 := by
    intro hi
    have hother (j : Fin 4) (hji : j ≠ i) : h j ≠ 0 := by
      intro hj
      apply hji
      apply hr
      dsimp only [h] at hi hj
      linarith
    have hn : b i * ∏ j ∈ Finset.univ.erase i, h j ≠ 0 := by
      apply mul_ne_zero (hb i)
      exact Finset.prod_ne_zero_iff.mpr (fun j hj ↦
        hother j (Finset.mem_erase.mp hj).1)
    apply hn
    change (∑ j, b j * ∏ k ∈ Finset.univ.erase j, h k) = 0 at hroot
    rw [Finset.sum_eq_single i] at hroot
    · exact hroot
    · intro j _ hji
      have hz : ∏ k ∈ Finset.univ.erase j, h k = 0 :=
        Finset.prod_eq_zero (by simp [Ne.symm hji]) hi
      rw [hz, mul_zero]
    · simp
  refine ⟨h, hh, ?_, ?_⟩
  · simp only [h, mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, ha, har, zero_mul, zero_add]
  · have hprod : (∏ i, h i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hh i)
    apply (mul_eq_zero.mp (show (∑ i, b i / h i) * (∏ i, h i) = 0 from ?_)).resolve_right hprod
    rw [Finset.sum_mul]
    calc
      (∑ i, b i / h i * ∏ j, h j) =
          ∑ i, b i * ∏ j ∈ Finset.univ.erase i, h j := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.mul_prod_erase Finset.univ h (Finset.mem_univ i)]
        field_simp [hh i]
      _ = 0 := hroot

/-- The four equally spaced interpolation nodes and the weights prescribed
in the scalar branch of §E.3 give two invertible symmetric moment matrices. -/
public theorem real_four_point_interpolation_certificate :
    let z : Fin 4 → ℝ := ![0, 1, 2, 3]
    let t : Fin 4 → ℝ := ![-1 / 6, 1 / 2, -1 / 2, 1 / 6]
    let h : Fin 4 → ℝ := ![1, 1, 2, 2]
    let V : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun i ↦ vecMulVec (![1, z i]) (![1, z i])
    Function.Injective z ∧
      (∀ i, t i = 1 / ∏ j ∈ Finset.univ.erase i, (z i - z j)) ∧
      (∀ i, h i ≠ 0) ∧ (∑ i, t i • V i) = 0 ∧
      IsUnit (∑ i, (t i * h i) • V i).det ∧
      IsUnit (∑ i, (t i / h i) • V i).det := by
  have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j he
    fin_cases i <;> fin_cases j <;> norm_num at he <;> rfl
  · intro i
    fin_cases i <;> norm_num [huniv, Finset.erase_insert, Finset.erase_insert_of_ne, Finset.erase_singleton]
  · intro i
    fin_cases i <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_four, vecMulVec]
  · norm_num [Fin.sum_univ_four, vecMulVec, Matrix.det_fin_two, isUnit_iff_ne_zero,
      Matrix.vecHead, Matrix.vecTail, Pi.smul_apply]
  · norm_num [Fin.sum_univ_four, vecMulVec, Matrix.det_fin_two, isUnit_iff_ne_zero,
      Matrix.vecHead, Matrix.vecTail, Pi.smul_apply]

/-- The quadratic `det[v, S v]` vanishes identically precisely when `S` is
scalar. Thus the scalar branch in §E.3 has no symmetry constraint on its
moment matrices. -/
public theorem real_ruling_quadratic_vanish_iff_scalar
    (S : Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ z : ℝ, (!![1, (S *ᵥ ![1, z]) 0; z, (S *ᵥ ![1, z]) 1]).det = 0) ↔
      ∃ c : ℝ, S = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  constructor
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h (-1)
    simp [Matrix.det_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h₀ h₁ h₂
    have hs : S 0 1 = 0 := by linarith
    have hd : S 1 1 = S 0 0 := by linarith
    refine ⟨S 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h₀, hs, hd]
  · rintro ⟨c, rfl⟩ z
    simp [Matrix.det_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Bijectivity follows from determinant preservation alone; it need not be
assumed separately in the real determinant-isometry classification. -/
public theorem real_det_isometry_bijective
    (Φ : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : ∀ X, (Φ X).det = X.det) : Function.Bijective Φ := by
  obtain ⟨A, B, hAB, hform⟩ := real_det_isometry_is_mul_or_transpose Φ hdet
  have hA : IsUnit A.det := IsUnit.of_mul_eq_one B.det hAB
  have hB : IsUnit B.det := IsUnit.of_mul_eq_one A.det (by simpa [mul_comm] using hAB)
  have hsurj : Function.Surjective Φ := by
    intro Y
    rcases hform with hform | hform
    · refine ⟨A⁻¹ * Y * B⁻¹, ?_⟩
      rw [hform]
      simp [← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA,
        Matrix.nonsing_inv_mul_cancel_right B _ hB]
    · refine ⟨(A⁻¹ * Y * B⁻¹)ᵀ, ?_⟩
      rw [hform, Matrix.transpose_transpose]
      simp [← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA,
        Matrix.nonsing_inv_mul_cancel_right B _ hB]
  exact ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩

end Maxrank444.Real
