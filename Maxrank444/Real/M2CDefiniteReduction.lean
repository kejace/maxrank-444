module

public import Maxrank444.Real.M2CHatDuality
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.Push
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Real rank and the definite determinant reduction

All tensor ranks in this module are over `ℝ`. Complex matrices use the
interleaved realification `realify₂` and the quaternion basis `sigma`.

Calabi is proved by explicit null curves, Dines convexity, and strict separation.
A positive definite determinant combination then gives simultaneous congruence;
the determinant isometry classification transports the four-phase rank bound.
-/

namespace Maxrank444.Real

open Matrix

/-- Realification commutes with multiplication. -/
private theorem realify₂_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) : realify₂ (A * B) = realify₂ A * realify₂ B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [realify₂, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four,
      Complex.mul_re, Complex.mul_im] <;> ring

/-- Realification commutes with real changes of slice coordinates. -/
private theorem realify₂_sum_smul (c : Fin 4 → ℝ) (X : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) : realify₂ (∑ h, (c h : ℂ) • X
    h) = ∑ h, c h • realify₂ (X h) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [realify₂, Fin.sum_univ_four]

/-- Complex left and right multiplication do not increase real tensor rank. -/
private theorem realify₂_rank_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) {T : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ} {r : ℕ} (h :
    HasRankLe (fun k => realify₂ (T k)) r) : HasRankLe (fun k => realify₂ (A * T k * B)) r := by
  simpa only [realify₂_mul] using
    hasRankLe_mul_right (realify₂ B) (hasRankLe_mul_left (realify₂ A) h)

/-- Real changes of slice coordinates do not increase real tensor rank. -/
private theorem realify₂_rank_slice_map (S : Matrix (Fin 4) (Fin 4) ℝ) {T : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ} {r : ℕ} (h
    : HasRankLe (fun k => realify₂ (T k)) r) : HasRankLe (fun k => realify₂ (∑ j, (S k j : ℂ) • T j)) r := by
  simpa only [realify₂_sum_smul] using hasRankLe_slice_map S h

/-- Transposition of complex slices preserves the real rank bound. -/
private theorem realify₂_rank_transpose {T : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ} {r : ℕ} (h : HasRankLe (fun k => realify₂
    (T k)) r) : HasRankLe (fun k => realify₂ ((T k)ᵀ)) r := by
  let J : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1, -1, 1, -1]
  have he (X : Matrix (Fin 2) (Fin 2) ℂ) :
      realify₂ (Xᵀ) = J * (realify₂ X)ᵀ * J := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [realify₂, J, Matrix.mul_apply, Fin.sum_univ_four]
  simpa only [he] using
    hasRankLe_mul_right J (hasRankLe_mul_left J (hasRankLe_transpose h))

/-- The quaternion four-phase bound in complex matrix coordinates. -/
private theorem m2c_phase_realify_rank_le_eight (w : Fin 4 → ℂ) (hw : ∀ h, w h ≠ 0) : HasRankLe (fun h => realify₂ (w h
    • sigma h)) 8 := by
  let q : Fin 4 → Fin 4 → ℝ := fun h => ![(w h).re, (w h).im, 0, 0]
  have hq : ∀ h, q h ≠ 0 := by
    intro h hz; apply hw h
    apply Complex.ext
    · simpa [q] using congrFun hz 0
    · simpa [q] using congrFun hz 1
  have ht := m2c_four_phase_tensorRank_le_eight q (by intro h; rfl)
    (by intro h; rfl) hq
  have he (h : Fin 4) :
      C₀ * (L (e h) * R (q h)) * C₀ = realify₂ (w h • sigma h) := by
    ext i j
    fin_cases h <;> fin_cases i <;> fin_cases j <;>
      simp [C₀, L, R, e, q, sigma, realify₂, Matrix.mul_apply,
        Fin.sum_univ_four, Complex.mul_re, Complex.mul_im]
  simpa only [he] using hasRankLe_mul_right C₀ (hasRankLe_mul_left C₀ ht)

private theorem simultaneous_congruence (P Q : Matrix (Fin 4) (Fin 4) ℝ) (hP : P.PosDef) (hQ : Q.IsSymm) : ∃ b :
    Module.Basis (Fin 4) ℝ (Fin 4 → ℝ), ∃ lam : Fin 4 → ℝ, (∀ i j, dotProduct (b i) (P *ᵥ b j) = if i = j then 1 else 0)
    ∧ (∀ i j, dotProduct (b i) (Q *ᵥ b j) = if i = j then lam i else 0) := by
  let : NormedAddCommGroup (Fin 4 → ℝ) := P.toNormedAddCommGroup hP
  let : SeminormedAddCommGroup (Fin 4 → ℝ) := P.toSeminormedAddCommGroup hP.posSemidef
  let : InnerProductSpace ℝ (Fin 4 → ℝ) := P.toInnerProductSpace hP.posSemidef
  have hin (x y : Fin 4 → ℝ) : inner ℝ x y = dotProduct x (P *ᵥ y) := by
    change dotProduct (P *ᵥ y) (star x) = _
    simpa only [star_trivial] using dotProduct_comm (P *ᵥ y) x
  let D : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) := (P⁻¹ * Q).toLin'
  have he (x : Fin 4 → ℝ) : P *ᵥ D x = Q *ᵥ x := by
    dsimp only [D]
    rw [Matrix.toLin'_apply, mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit), one_mul]
  have hpS : P.IsSymm := hP.isHermitian.isSymm
  have hd : LinearMap.IsSymmetric (𝕜 := ℝ) (E := Fin 4 → ℝ) D := by
    intro x y; rw [hin, hin, he]
    calc
      dotProduct (D x) (P *ᵥ y) = dotProduct y (P *ᵥ D x) := by
        simpa only [hpS.eq] using dotProduct_transpose_mulVec P (D x) y
      _ = dotProduct y (Q *ᵥ x) := by rw [he]
      _ = dotProduct x (Q *ᵥ y) := by
        simpa only [hQ.eq] using dotProduct_transpose_mulVec Q y x
  have hn : Module.finrank ℝ (Fin 4 → ℝ) = 4 := by simp
  let b := hd.eigenvectorBasis hn
  let lam := hd.eigenvalues hn
  have hb (i j : Fin 4) : dotProduct (b i) (P *ᵥ b j) = if i = j then 1 else 0 := by
    rw [← hin]
    exact b.inner_eq_ite i j
  refine ⟨b.toBasis, lam, hb, ?_⟩
  intro i j; change dotProduct (b i) (Q *ᵥ b j) = _
  rw [← he, show D (b j) = lam j • b j from hd.apply_eigenvectorBasis hn j,
    mulVec_smul, dotProduct_smul, hb]
  split_ifs with hij
  · subst j
    simp
  · simp

private noncomputable def detMatrix (T : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ := fun i j =>
  ((T i 0 0 * T j 1 1 - T i 0 1 * T j 1 0) +
    (T j 0 0 * T i 1 1 - T j 0 1 * T i 1 0)) / 2

private theorem detMatrix_symm (T : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) : (detMatrix T).IsSymm := by
  ext i j
  simp only [transpose_apply, detMatrix, add_comm]

private theorem det_sum_eq (T : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (c : Fin 4 → ℂ) : (∑ h, c h • T h).det = ∑ i, ∑ j, c i
    * detMatrix T i j * c j := by
  simp [Matrix.det_fin_two, detMatrix, Fin.sum_univ_four]
  ring

private theorem detMatrix_synth (T : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (S : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) :
    detMatrix (fun h => ∑ k, S h k • T k) i j = ∑ k, ∑ l, S i k * detMatrix T k l * S j l := by
  simp [detMatrix, Fin.sum_univ_four]
  ring

private abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

private theorem unital_det_form (F : M2 →ₗ[ℂ] M2) (hdet : ∀ X, (F X).det = X.det) (hI : F 1 = 1) (hE : F !![1, 0; 0, 0]
    = !![1, 0; 0, 0]) : ∃ A B : M2, A.det * B.det = 1 ∧ ((∀ X, F X = A * X * B) ∨ (∀ X, F X = A * Xᵀ * B)) := by
  let E₁₁ : M2 := !![1, 0; 0, 0]
  let E₁₂ : M2 := !![0, 1; 0, 0]
  let E₂₁ : M2 := !![0, 0; 1, 0]
  let E₂₂ : M2 := !![0, 0; 0, 1]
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
  have hrep (X : M2) :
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

private theorem projection_conjugator (P : M2) (hP : P.det = 0) (hQ : (1 - P).det = 0) : ∃ S : M2, IsUnit S.det ∧ P * S
    = S * !![1, 0; 0, 0] := by
  simp [Matrix.det_fin_two] at hP hQ
  have ht : P 1 1 = 1 - P 0 0 := by linear_combination -hQ + hP
  have hbc : P 0 1 * P 1 0 = P 0 0 * (1 - P 0 0) := by
    rw [ht] at hP
    linear_combination -hP
  by_cases ha : P 0 0 = 0
  · have hz : P 0 1 * P 1 0 = 0 := by simpa [ha] using hbc
    refine ⟨!![P 0 1, 1; 1, -P 1 0], ?_, ?_⟩
    · have hd : (!![P 0 1, 1; 1, -P 1 0] : M2).det = -1 := by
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
      have hd : (!![P 0 0, -P 0 1; P 1 0, P 0 0] : M2).det = P 0 0 := by
        simp [Matrix.det_fin_two, -mul_eq_zero]
        linear_combination hbc
      rwa [hd]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, ht] <;> ring_nf <;>
        first | linear_combination hbc | linear_combination -hbc

/-- Every complex-linear determinant isometry of two by two matrices is a left/right
multiplication, possibly composed with transposition. -/
public theorem det_isometry_is_mul_or_transpose
    (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hdet : ∀ X, (Φ X).det = X.det) :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A.det * B.det = 1 ∧
      ((∀ X, Φ X = A * X * B) ∨ (∀ X, Φ X = A * Xᵀ * B)) := by
  let M := Φ 1
  have hMd : M.det = 1 := (hdet 1).trans Matrix.det_one
  have hM : IsUnit M.det := by rw [hMd]; exact isUnit_one
  let ψ : M2 →ₗ[ℂ] M2 := (LinearMap.mulLeft ℂ M⁻¹).comp Φ
  have hψ (X : M2) : (ψ X).det = X.det := by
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
  let F : M2 →ₗ[ℂ] M2 :=
    (LinearMap.mulRight ℂ S).comp ((LinearMap.mulLeft ℂ S⁻¹).comp ψ)
  have hFI : F 1 = 1 := by
    change S⁻¹ * ψ 1 * S = 1
    rw [hψI, Matrix.mul_one, S.nonsing_inv_mul hS]
  have hFE : F !![1, 0; 0, 0] = !![1, 0; 0, 0] := by
    change S⁻¹ * P * S = _
    rw [Matrix.mul_assoc, hPS, ← Matrix.mul_assoc, S.nonsing_inv_mul hS, Matrix.one_mul]
  have hFdet (X : M2) : (F X).det = X.det := by
    change (S⁻¹ * ψ X * S).det = X.det
    rw [Matrix.det_mul, Matrix.det_mul, hψ]
    calc
      S⁻¹.det * X.det * S.det = (S⁻¹.det * S.det) * X.det := by ring
      _ = X.det := by rw [S.det_nonsing_inv_mul_det hS, one_mul]
  obtain ⟨A, B, hAB, hform⟩ := unital_det_form F hFdet hFI hFE
  have hrec (X : M2) : Φ X = M * S * F X * S⁻¹ := by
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

/-- Complex determinant isometries do not increase real tensor rank. -/
public theorem m2c_det_preserver_rank_le
    (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hdet : ∀ X, (Φ X).det = X.det)
    {T : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ} {r : ℕ}
    (h : HasRankLe (fun k => realify₂ (T k)) r) :
    HasRankLe (fun k => realify₂ (Φ (T k))) r := by
  obtain ⟨A, B, _, hform | hform⟩ := det_isometry_is_mul_or_transpose Φ hdet
  · simpa only [hform] using realify₂_rank_mul A B h
  · simpa only [hform] using realify₂_rank_mul A B (realify₂_rank_transpose h)

private theorem complex_gram_of_congruence (H : Matrix (Fin 4) (Fin 4) ℂ) (a b : ℝ) (hab : a^2 + b^2 ≠ 0) (v :
    Module.Basis (Fin 4) ℝ (Fin 4 → ℝ)) (lam : Fin 4 → ℝ) (hr : ∀ i j, dotProduct (v i) ((a • H.map Complex.re + b •
    H.map Complex.im) *ᵥ v j) = if i = j then 1 else 0) (hi : ∀ i j, dotProduct (v i) (((-b) • H.map Complex.re + a •
    H.map Complex.im) *ᵥ v j) = if i = j then lam i else 0) : ∃ z : Fin 4 → ℂ, (∀ i, z i ≠ 0) ∧ ∀ i j, (∑ k, ∑ l, (v i k
    : ℂ) * H k l * (v j l : ℂ)) = if i = j then z i else 0 := by
  let G (i j : Fin 4) : ℂ := ∑ k, ∑ l, (v i k : ℂ) * H k l * (v j l : ℂ)
  have hgr (i j : Fin 4) : (G i j).re =
      dotProduct (v i) (H.map Complex.re *ᵥ v j) := by
    simp [G, dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  have hgi (i j : Fin 4) : (G i j).im =
      dotProduct (v i) (H.map Complex.im *ᵥ v j) := by
    simp [G, dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  have hp (i j : Fin 4) : a * (G i j).re + b * (G i j).im =
      if i = j then 1 else 0 := by
    rw [hgr, hgi]
    simpa only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul] using hr i j
  have hq (i j : Fin 4) : -b * (G i j).re + a * (G i j).im =
      if i = j then lam i else 0 := by
    rw [hgr, hgi]
    simpa only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul] using hi i j
  let z (i : Fin 4) : ℂ := ⟨(a - b * lam i) / (a^2 + b^2),
    (b + a * lam i) / (a^2 + b^2)⟩
  have hz (i : Fin 4) : a * (z i).re + b * (z i).im = 1 := by
    dsimp only [z]
    field_simp [hab]
    ring
  refine ⟨z, fun i he => ?_, ?_⟩
  · have ht := hz i
    rw [he] at ht
    norm_num at ht
  · intro i j; change G i j = _
    have hp' := hp i j
    have hq' := hq i j
    by_cases hij : i = j
    · subst j
      simp only [ite_true] at hp' hq' ⊢
      apply Complex.ext
      · change (G i i).re = (a - b * lam i) / (a^2 + b^2)
        apply (eq_div_iff hab).mpr
        linear_combination a * hp' - b * hq'
      · change (G i i).im = (b + a * lam i) / (a^2 + b^2)
        apply (eq_div_iff hab).mpr
        linear_combination b * hp' + a * hq'
    · simp only [hij, ite_false] at hp' hq' ⊢
      apply Complex.ext <;> simp only [Complex.zero_re, Complex.zero_im]
      · apply (mul_left_cancel₀ hab)
        linear_combination a * hp' - b * hq'
      · apply (mul_left_cancel₀ hab)
        linear_combination b * hp' + a * hq'

private theorem det_coeff (Y : Matrix (Fin 2) (Fin 2) ℂ) : Y.det = ∑ h, (quaternionCoeffs Y h)^2 := by
  apply Complex.ext <;>
    simp [Matrix.det_fin_two, quaternionCoeffs, Fin.sum_univ_four,
      Complex.div_re, Complex.div_im, pow_two] <;> ring

private theorem coeff_sigma (w : ℂ) (h k : Fin 4) : quaternionCoeffs (w • sigma h) k = if k = h then w else 0 := by
  fin_cases h <;> fin_cases k <;> apply Complex.ext <;>
    simp [quaternionCoeffs, sigma, Complex.div_re, Complex.div_im] <;> ring

private noncomputable def coeffLinear :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun := quaternionCoeffs
  map_add' Y Z := by
    ext h
    fin_cases h <;> simp [quaternionCoeffs, add_div] <;> ring
  map_smul' c Y := by
    ext h
    fin_cases h <;> simp [quaternionCoeffs] <;> ring

private noncomputable def phaseMap (w : Fin 4 → ℂ)
    (X : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun Y := ∑ h, (coeffLinear Y h / w h) • X h
  map_add' Y Z := by
    simp only [map_add, Pi.add_apply, add_div, add_smul, Finset.sum_add_distrib]
  map_smul' c Y := by
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc,
      mul_smul, Finset.smul_sum, RingHom.id_apply]

private theorem exists_phaseMap (w : Fin 4 → ℂ) (hw : ∀ h, w h ≠ 0) (X : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (hdet : ∀ c :
    Fin 4 → ℂ, (∑ h, c h • X h).det = ∑ h, (w h)^2 * (c h)^2) : ∃ Phi : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2)
    (Fin 2) ℂ, (∀ Y, (Phi Y).det = Y.det) ∧ (∀ h, Phi (w h • sigma h) = X h) := by
  refine ⟨phaseMap w X, ?_, ?_⟩
  · intro Y; change (∑ h, (quaternionCoeffs Y h / w h) • X h).det = Y.det
    rw [hdet, det_coeff]
    apply Finset.sum_congr rfl
    intro h _
    field_simp [hw h]
  · intro h; change (∑ k, (quaternionCoeffs (w h • sigma h) k / w k) • X k) = X h
    simp [coeff_sigma, ite_div, ite_smul, hw]

private theorem rank_of_basis (T : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (v : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ)) (ht :
    HasRankLe (fun h => realify₂ (∑ k, (v h k : ℂ) • T k)) 8) : HasRankLe (fun k => realify₂ (T k)) 8 := by
  let S : Matrix (Fin 4) (Fin 4) ℝ := fun k h => v.repr (e k) h
  have hv (k l : Fin 4) : (∑ h, S k h * v h l) = e k l := by
    have he := congrFun (v.sum_repr (e k)) l
    simpa only [S, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using he
  have he (k : Fin 4) :
      (∑ h, (S k h : ℂ) • (∑ l, (v h l : ℂ) • T l)) = T k := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_sum, hv]
    simp [e, ite_smul]
  simpa only [he] using realify₂_rank_slice_map S ht

private theorem rank_le_eight_of_definite (T : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (a b : ℝ) (hP : (a • (detMatrix T).map
    Complex.re + b • (detMatrix T).map Complex.im).PosDef) : HasRankLe (fun k => realify₂ (T k)) 8 := by
  let H := detMatrix T
  have hab : a^2 + b^2 ≠ 0 := by
    intro hd
    have ha : a = 0 := by nlinarith [sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a]
    have he := hP.dotProduct_mulVec_pos (x := e 0) (by
      intro he
      have hz := congrFun he 0
      simp [e] at hz)
    simp [ha, hb] at he
  have hQ : ((-b) • H.map Complex.re + a • H.map Complex.im).IsSymm :=
    (((detMatrix_symm T).map Complex.re).smul (-b)).add
      (((detMatrix_symm T).map Complex.im).smul a)
  obtain ⟨v, lam, hr, hi⟩ := simultaneous_congruence
    (a • H.map Complex.re + b • H.map Complex.im)
    ((-b) • H.map Complex.re + a • H.map Complex.im) hP hQ
  obtain ⟨z, hz, hgram⟩ := complex_gram_of_congruence H a b hab v lam hr hi
  choose w hw using fun i => IsAlgClosed.exists_pow_nat_eq (z i) (n := 2) (by decide)
  have hw0 (i : Fin 4) : w i ≠ 0 := by
    intro he; apply hz i
    simpa [he] using (hw i).symm
  let S : Matrix (Fin 4) (Fin 4) ℂ := fun h k => (v h k : ℂ)
  let X : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := fun h => ∑ k, S h k • T k
  have hXgram (i j : Fin 4) : detMatrix X i j = if i = j then z i else 0 := by
    rw [detMatrix_synth]
    exact hgram i j
  have hXdet (c : Fin 4 → ℂ) :
      (∑ h, c h • X h).det = ∑ h, (w h)^2 * (c h)^2 := by
    rw [det_sum_eq]
    simp only [hXgram, mul_ite, ite_mul, mul_zero, zero_mul]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    apply Finset.sum_congr rfl
    intro i _; rw [hw]
    ring
  obtain ⟨Phi, hdet, himages⟩ := exists_phaseMap w hw0 X hXdet
  have hXrank : HasRankLe (fun h => realify₂ (X h)) 8 := by
    simpa only [himages] using
      m2c_det_preserver_rank_le Phi hdet (m2c_phase_realify_rank_le_eight w hw0)
  exact rank_of_basis T v hXrank

section Calabi

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private theorem pair_sign_li (B : LinearMap.BilinForm ℝ E) (_hs : B.IsSymm) (x y : E)
    (hx : 0 < B x x) (hy : B y y < 0) : LinearIndependent ℝ ![x, y] := by
  refine (LinearIndependent.pair_iff'
    (show x ≠ 0 from fun h => by simp [h] at hx)).mpr ?_
  intro a ha
  have hq := congrArg (fun z => B z z) ha
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hq
  nlinarith [mul_nonneg (sq_nonneg a) hx.le]

private theorem null_segment_contra (B₁ B₂ : LinearMap.BilinForm ℝ E) (hB₁ : B₁.IsSymm) (hdiv : ∀ x : E, x ≠ 0 → B₁ x x
    ≠ 0 ∨ B₂ x x ≠ 0) (u v : E) (hu : 0 < B₁ u u) (hv : B₁ v v < 0) (hu₂ : B₂ u u = 0) (hv₂ : B₂ v v = 0) (huv : B₂ u v
    = 0) (hvu : B₂ v u = 0) : False := by
  let γ (t : ℝ) := (1-t) • u + t • v
  let f (t : ℝ) := B₁ (γ t) (γ t)
  have hf : Continuous f := by
    dsimp [f, γ]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    fun_prop
  have hf₀ : 0 < f 0 := by simpa [f, γ] using hu
  have hf₁ : f 1 < 0 := by simpa [f, γ] using hv
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' (a := (0:ℝ)) (b := 1) (by norm_num)
    hf.continuousOn (show (0:ℝ) ∈ Set.Icc (f 1) (f 0) from ⟨hf₁.le,hf₀.le⟩)
  have hn : γ t ≠ 0 := by
    intro hz
    obtain ⟨h₁,h₂⟩ := (LinearIndependent.pair_iff.mp (pair_sign_li B₁ hB₁ u v hu hv))
      (1-t) t hz
    linarith
  have h₂ : B₂ (γ t) (γ t) = 0 := by simp [γ, map_add, map_smul, hu₂, hv₂, huv, hvu]
  exact (hdiv (γ t) hn).elim (fun h => h he) (fun h => h h₂)

private theorem exists_common_orthogonal [FiniteDimensional ℝ E] (hdim : 2 < Module.finrank ℝ E) (B :
    LinearMap.BilinForm ℝ E) (u v : E) : ∃ w : E, w ≠ 0 ∧ B u w = 0 ∧ B v w = 0 := by
  let F := (B u).prod (B v)
  have h₁ := F.finrank_range_add_finrank_ker
  have h₂ := Submodule.finrank_le F.range
  have h₃ : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  have hk : 0 < Module.finrank ℝ F.ker := by omega
  obtain ⟨w,hw⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := F.ker)).mp hk
  refine ⟨w, ?_, ?_, ?_⟩
  · exact fun h => hw (Subtype.ext h)
  · exact congrArg Prod.fst w.property
  · exact congrArg Prod.snd w.property

private theorem null_opposite_contra [FiniteDimensional ℝ E] (hdim : 2 < Module.finrank ℝ E) (B₁ B₂ :
    LinearMap.BilinForm ℝ E) (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm) (hdiv : ∀ x : E, x ≠ 0 → B₁ x x ≠ 0 ∨ B₂ x x ≠ 0) (u v
    : E) (hu : 0 < B₁ u u) (hv : B₁ v v < 0) (hu₂ : B₂ u u = 0) (hv₂ : B₂ v v = 0) : False := by
  by_cases huv : B₂ u v = 0
  · exact null_segment_contra B₁ B₂ hB₁ hdiv u v hu hv hu₂ hv₂ huv
      ((hB₂.eq v u).trans huv)
  obtain ⟨w, hw, huw, hvw⟩ := exists_common_orthogonal hdim B₂ u v
  have hwu : B₂ w u = 0 := (hB₂.eq w u).trans huw
  have hwv : B₂ w v = 0 := (hB₂.eq w v).trans hvw
  by_cases hw₂ : B₂ w w = 0
  · have hw₁ : B₁ w w ≠ 0 := (hdiv w hw).resolve_right (not_not.mpr hw₂)
    rcases lt_or_gt_of_ne hw₁ with hneg | hpos
    · exact null_segment_contra B₁ B₂ hB₁ hdiv u w hu hneg hu₂ hw₂ huw hwu
    · exact null_segment_contra B₁ B₂ hB₁ hdiv w v hpos hv hw₂ hv₂ hwv hvw
  let a := -(B₂ w w) / (2 * B₂ u v)
  have ha : a ≠ 0 := div_ne_zero (neg_ne_zero.mpr hw₂) (mul_ne_zero (by norm_num) huv)
  have hae : 2 * B₂ u v * a + B₂ w w = 0 := by
    dsimp [a]
    field_simp
    ring
  let γ (t : ℝ) := ((1-t)^2) • u + (a*t^2) • v + (t*(1-t)) • w
  let f (t : ℝ) := B₁ (γ t) (γ t)
  have hf : Continuous f := by
    dsimp [f, γ]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    fun_prop
  have hf₀ : 0 < f 0 := by simpa [f, γ] using hu
  have hf₁ : f 1 < 0 := by simpa [f, γ, map_smul, mul_assoc] using mul_neg_of_pos_of_neg (mul_self_pos.mpr ha) hv
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' (a := (0:ℝ)) (b := 1) (by norm_num)
    hf.continuousOn (show (0:ℝ) ∈ Set.Icc (f 1) (f 0) from ⟨hf₁.le,hf₀.le⟩)
  have hn : γ t ≠ 0 := by
    intro hz
    by_cases ht₁ : t=1
    · have hv₀ : v ≠ 0 := by intro h; simp [h] at hv
      have hn' : γ t ≠ 0 := by simpa [γ, ht₁] using smul_ne_zero ha hv₀
      exact hn' hz
    · have hb := congrArg (fun z => B₂ z v) hz
      simp only [γ, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, map_zero, LinearMap.zero_apply, hv₂, hwv, mul_zero, add_zero] at hb
      exact (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm ht₁))) huv) hb
  have h₂ : B₂ (γ t) (γ t) = 0 := by
    simp only [γ, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, hu₂, hv₂, huw, hwu, hvw, hwv, mul_zero, add_zero, zero_add,
      hB₂.eq v u]
    linear_combination t^2*(1-t)^2*hae
  exact (hdiv (γ t) hn).elim (fun h => h he) (fun h => h h₂)

private theorem no_opposite [FiniteDimensional ℝ E] (hdim : 2 < Module.finrank ℝ E) (B₁ B₂ : LinearMap.BilinForm ℝ E)
    (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm) (hdiv : ∀ x : E, x ≠ 0 → B₁ x x ≠ 0 ∨ B₂ x x ≠ 0) (u v : E) (hu : u ≠ 0) (c : ℝ)
    (hc : 0 < c) (he₁ : B₁ v v = -c * B₁ u u) (he₂ : B₂ v v = -c * B₂ u u) : False := by
  let p := B₁ u u
  let q := B₂ u u
  have hpq : 0 < p*p+q*q := by
    rcases hdiv u hu with h | h
    · have := mul_self_pos.mpr h
      dsimp [p,q]; nlinarith [sq_nonneg (B₂ u u)]
    · have := mul_self_pos.mpr h
      dsimp [p,q]; nlinarith [sq_nonneg (B₁ u u)]
  let C₁ := p • B₁ + q • B₂
  let C₂ := (-q) • B₁ + p • B₂
  have hC₁ : C₁.IsSymm := (hB₁.smul p).add (hB₂.smul q)
  have hC₂ : C₂.IsSymm := (hB₁.smul (-q)).add (hB₂.smul p)
  have hCdiv : ∀ x : E, x ≠ 0 → C₁ x x ≠ 0 ∨ C₂ x x ≠ 0 := by
    intro x hx
    by_contra h
    push Not at h
    simp only [C₁,C₂,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at h
    have h₁ : B₁ x x=0 := by
      have hz : (p*p+q*q)*B₁ x x=0 := by linear_combination p*h.1-q*h.2
      exact (mul_eq_zero.mp hz).resolve_left hpq.ne'
    have h₂ : B₂ x x=0 := by
      have hz : (p*p+q*q)*B₂ x x=0 := by linear_combination q*h.1+p*h.2
      exact (mul_eq_zero.mp hz).resolve_left hpq.ne'
    exact (hdiv x hx).elim (fun h => h h₁) (fun h => h h₂)
  apply null_opposite_contra hdim C₁ C₂ hC₁ hC₂ hCdiv u v
  · simpa [C₁,p,q] using hpq
  · simp only [C₁,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,he₁,he₂]
    have hneg := mul_neg_of_neg_of_pos (neg_neg_of_pos hc) hpq
    dsimp [p,q] at hneg ⊢
    nlinarith
  · simp [C₂,p,q]; ring
  · simp [C₂,he₁,he₂,p,q]; ring

private theorem exists_smul_plane (x y : ℝ × ℝ) (hy : y ≠ 0) (h : x.1*y.2-x.2*y.1=0) : ∃ a : ℝ, x=a • y := by
  by_cases hy₁ : y.1=0
  · have hy₂ : y.2≠0 := by intro hz; apply hy; exact Prod.ext hy₁ hz
    refine ⟨x.2/y.2, Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_fst, smul_eq_mul, hy₁,mul_zero]
      rw [hy₁] at h
      exact (mul_eq_zero.mp (by linarith : x.1*y.2=0)).resolve_right hy₂
    · simp [hy₂]
  · refine ⟨x.1/y.1,Prod.ext (by simp [hy₁]) ?_⟩
    simp only [Prod.smul_snd,smul_eq_mul]
    field_simp
    nlinarith

private theorem joint_scale (B₁ B₂ : LinearMap.BilinForm ℝ E) (u : E) (hu : u ≠ 0) (s : ℝ × ℝ) (a : ℝ) (ha : 0<a) (he :
    (B₁ u u,B₂ u u)=a • s) : ∃ z : E, z ≠ 0 ∧ (B₁ z z,B₂ z z)=s := by
  let r := Real.sqrt a
  have hr : r ≠0 := ne_of_gt (Real.sqrt_pos.mpr ha)
  have hrr : r*r=a := by simpa [r,pow_two] using Real.sq_sqrt ha.le
  refine ⟨r⁻¹ • u,smul_ne_zero (inv_ne_zero hr) hu,?_⟩
  apply Prod.ext
  · have h := congrArg Prod.fst he
    simp only [Prod.smul_fst,smul_eq_mul] at h
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
    rw [h,←hrr]
    field_simp
  · have h := congrArg Prod.snd he
    simp only [Prod.smul_snd,smul_eq_mul] at h
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
    rw [h,←hrr]
    field_simp

private theorem joint_add [FiniteDimensional ℝ E] (hdim : 2 < Module.finrank ℝ E) (B₁ B₂ : LinearMap.BilinForm ℝ E) (hB₁
    : B₁.IsSymm) (hB₂ : B₂.IsSymm) (hdiv : ∀ x : E, x ≠ 0 → B₁ x x ≠ 0 ∨ B₂ x x ≠ 0) (x y : E) (hx : x ≠0) : ∃ z : E, z
    ≠0 ∧ (B₁ z z,B₂ z z)=(B₁ x x,B₂ x x)+(B₁ y y,B₂ y y) := by
  let Q (z:E) := (B₁ z z,B₂ z z)
  have hQ₀ : Q 0=0 := by simp [Q]
  let s := Q x+Q y
  have hs : s≠0 := by
    intro h
    have he : Q y = -Q x := eq_neg_of_add_eq_zero_right h
    exact no_opposite hdim B₁ B₂ hB₁ hB₂ hdiv x y hx 1 (by norm_num)
      (by simpa [Q] using congrArg Prod.fst he) (by simpa [Q] using congrArg Prod.snd he)
  let u (t:ℝ) := (1-t) • x+t • y
  let v (t:ℝ) := (-t) • x+(1-t) • y
  let f (t:ℝ) := (Q (u t)).1*s.2-(Q (u t)).2*s.1
  have hf : Continuous f := by
    dsimp [f,Q,u]
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    fun_prop
  have hfe : f 1= -f 0 := by dsimp [f,Q,u,s]; simp; ring
  have hfzero : (0:ℝ)∈Set.uIcc (f 0) (f 1) := by
    rw [hfe]
    rcases le_total (f 0) 0 with h|h
    · exact Set.mem_uIcc.mpr (Or.inl ⟨h,by linarith⟩)
    · exact Set.mem_uIcc.mpr (Or.inr ⟨by linarith,h⟩)
  obtain ⟨t,ht,he⟩ := intermediate_value_uIcc hf.continuousOn hfzero
  obtain ⟨a,ha⟩ := exists_smul_plane (Q (u t)) s hs he
  let d := (1-t)^2+t^2
  have hd : 0<d := by dsimp [d]; nlinarith [sq_nonneg t,sq_nonneg (1-t)]
  have huv : Q (u t)+Q (v t)=d • s := by apply Prod.ext <;> simp [Q,u,v,d,s,map_add,map_smul] <;> ring
  have hn (z:E) (c:ℝ) (hc:0<c) (he:Q z=c • s) : z ≠0 := by
    intro hz; rw [hz,hQ₀] at he
    exact (smul_ne_zero hc.ne' hs) he.symm
  by_cases hapos : 0<a
  · exact joint_scale B₁ B₂ (u t) (hn _ _ hapos ha) s a hapos ha
  have hda : 0<d-a := by linarith
  have hv : Q (v t)=(d-a) • s := by
    rw [ha] at huv
    exact (eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using huv)).trans (by module)
  exact joint_scale B₁ B₂ (v t) (hn _ _ hda hv) s (d-a) hda hv

private theorem compact_convexHull_plane (K : Set (ℝ × ℝ)) (hK : IsCompact K) : IsCompact (convexHull ℝ K) := by
  let S (n : Fin 4) := {w : Fin n.val → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hS (n : Fin 4) : IsCompact (S n) := by
    have hc := isCompact_range (show Continuous
      (fun t : Convexity.StdSimplex ℝ (Fin n.val) => fun i => t.weights i) by fun_prop)
    rw [Convexity.StdSimplex.range_toFun_comp_weights] at hc
    simpa only [S, Set.ofPred_and, Set.ofPred_forall] using hc
  let P (n : Fin 4) := S n ×ˢ {z : Fin n.val → ℝ × ℝ | ∀ i, z i ∈ K}
  let F (n : Fin 4) (p : (Fin n.val → ℝ) × (Fin n.val → ℝ × ℝ)) :=
    ∑ i, p.1 i • p.2 i
  have heq : convexHull ℝ K = ⋃ n : Fin 4, F n '' P n := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨ι,hι,z,w,hz,hli,hw,hws,hwz⟩ := eq_pos_convex_span_of_mem_convexHull hx
      let := hι
      have hc := hli.card_le_finrank_succ
      have hc' := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
      have hdim : Module.finrank ℝ (ℝ × ℝ)=2 := by simp
      let n : Fin 4 := ⟨Fintype.card ι,by omega⟩
      let e := Fintype.equivFin ι
      apply Set.mem_iUnion.mpr
      refine ⟨n,⟨(w ∘ e.symm,z ∘ e.symm),?_,?_⟩⟩
      · constructor
        · exact ⟨fun i => (hw _).le,(e.symm.sum_comp w).trans hws⟩
        · intro i; exact hz (Set.mem_range_self _)
      · exact (e.symm.sum_comp (fun i => w i • z i)).trans hwz
    · intro x hx
      obtain ⟨n,⟨p,hp,rfl⟩⟩ := Set.mem_iUnion.mp hx
      exact mem_convexHull_of_exists_fintype p.1 p.2 hp.1.1 hp.1.2 hp.2 rfl
  rw [heq]
  apply isCompact_iUnion
  intro n; apply IsCompact.image ((hS n).prod (isCompact_pi_infinite fun _ => hK))
  dsimp [F]
  fun_prop

/-- Calabi's two-form theorem: two symmetric forms on `ℝ⁴` without a common
nonzero isotropic vector have a positive definite real linear combination. -/
public theorem calabi_two_forms_definite
    (q₁ q₂ : Matrix (Fin 4) (Fin 4) ℝ) (h₁ : q₁.IsSymm) (h₂ : q₂.IsSymm)
    (hcommon : ∀ x : Fin 4 → ℝ, x ≠ 0 →
      dotProduct x (q₁ *ᵥ x) ≠ 0 ∨ dotProduct x (q₂ *ᵥ x) ≠ 0) :
    ∃ a b : ℝ, ∀ x : Fin 4 → ℝ, x ≠ 0 →
      0 < dotProduct x ((a • q₁ + b • q₂) *ᵥ x) := by
  let B₁ := q₁.toBilin'
  let B₂ := q₂.toBilin'
  have hB₁ : B₁.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr h₁
  have hB₂ : B₂.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr h₂
  have hdiv : ∀ x : Fin 4 → ℝ, x ≠ 0 → B₁ x x ≠ 0 ∨ B₂ x x ≠ 0 := by
    simpa only [B₁,B₂,Matrix.toBilin'_apply'] using hcommon
  let Q (x : Fin 4 → ℝ) := (B₁ x x, B₂ x x)
  have hQcont : Continuous Q := by
    dsimp [Q,B₁,B₂]
    simp only [Matrix.toBilin'_apply]
    fun_prop
  let C : ConvexCone ℝ (ℝ × ℝ) := {
    carrier := {p | ∃ x : Fin 4 → ℝ, x ≠ 0 ∧ Q x=p}
    smul_mem' := by
      intro c hc p hp
      obtain ⟨x,hx,rfl⟩ := hp
      have hr : Real.sqrt c ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc)
      have hrr : Real.sqrt c*Real.sqrt c=c := by simpa [pow_two] using Real.sq_sqrt hc.le
      refine ⟨Real.sqrt c • x,smul_ne_zero hr hx,?_⟩
      apply Prod.ext <;>
        simp only [Q,map_smul,LinearMap.smul_apply,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      all_goals rw [←mul_assoc,hrr]
    add_mem' := by
      intro p hp q hq
      obtain ⟨x,hx,rfl⟩ := hp
      obtain ⟨y,hy,rfl⟩ := hq
      exact joint_add (by simp) B₁ B₂ hB₁ hB₂ hdiv x y hx }
  let K := Q '' Metric.sphere (0 : Fin 4 → ℝ) 1
  have hK : IsCompact K := (isCompact_sphere (0 : Fin 4 → ℝ) 1).image hQcont
  have hKC : K ⊆ C := by
    rintro p ⟨x,hx,rfl⟩
    refine ⟨x,?_,rfl⟩
    intro hz; simp [hz] at hx
  have hHC : convexHull ℝ K ⊆ C := convexHull_min hKC C.convex
  have hzero : (0 : ℝ × ℝ) ∉ convexHull ℝ K := by
    intro h
    obtain ⟨x,hx,he⟩ := hHC h
    exact (hdiv x hx).elim (fun hh => hh (congrArg Prod.fst he))
      (fun hh => hh (congrArg Prod.snd he))
  obtain ⟨f,u,hfu,hpos⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ K) (compact_convexHull_plane K hK).isClosed hzero
  have hu : 0<u := by simpa using hfu
  refine ⟨f (1,0),f (0,1),?_⟩
  intro x hx
  let y := ‖x‖⁻¹ • x
  have hy : y ∈ Metric.sphere (0 : Fin 4 → ℝ) 1 := by simp [y,norm_smul,norm_ne_zero_iff.mpr hx]
  have hfy : 0<f (Q y) := hu.trans (hpos (Q y) (subset_convexHull ℝ K ⟨y,hy,rfl⟩))
  have hQy : Q y=(‖x‖⁻¹*‖x‖⁻¹) • Q x := by apply Prod.ext <;> simp [Q,y,map_smul,mul_assoc]
  have hfx : 0<f (Q x) := by
    rw [hQy,map_smul,smul_eq_mul] at hfy
    exact pos_of_mul_pos_right hfy (by positivity : (0:ℝ)≤‖x‖⁻¹*‖x‖⁻¹)
  have hfexp : f (Q x)=f (1,0)*B₁ x x+f (0,1)*B₂ x x := by
    have he : Q x=B₁ x x • (1,0)+B₂ x x • (0,1) := by apply Prod.ext <;> simp [Q]
    rw [he,map_add,map_smul,map_smul]
    simp only [smul_eq_mul]
    ring
  rw [hfexp] at hfx
  simpa only [B₁,B₂,Matrix.toBilin'_apply',Matrix.add_mulVec,Matrix.smul_mulVec,
    dotProduct_add,dotProduct_smul,smul_eq_mul] using hfx

end Calabi

/-- Every real division four-space of complex two by two matrices has real
tensor rank at most eight after interleaved realification. -/
public theorem m2c_division_realify_rank_le_eight
    (T : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (hdiv : ∀ c : Fin 4 → ℝ, c ≠ 0 → (∑ k, (c k : ℂ) • T k).det ≠ 0) :
    HasRankLe (fun k => realify₂ (T k)) 8 := by
  let q₁ := (detMatrix T).map Complex.re
  let q₂ := (detMatrix T).map Complex.im
  have h₁ : q₁.IsSymm := (detMatrix_symm T).map Complex.re
  have h₂ : q₂.IsSymm := (detMatrix_symm T).map Complex.im
  have hpair (x : Fin 4 → ℝ) :
      (∑ k, (x k : ℂ) • T k).det.re = dotProduct x (q₁ *ᵥ x) ∧
      (∑ k, (x k : ℂ) • T k).det.im = dotProduct x (q₂ *ᵥ x) := by
    rw [det_sum_eq]
    constructor <;> simp [q₁, q₂, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hn (x : Fin 4 → ℝ) (hx : x ≠ 0) :
      dotProduct x (q₁ *ᵥ x) ≠ 0 ∨ dotProduct x (q₂ *ᵥ x) ≠ 0 := by
    by_contra h
    rcases not_or.mp h with ⟨hr, hi⟩
    exact hdiv x hx (Complex.ext ((hpair x).1.trans (not_not.mp hr))
      ((hpair x).2.trans (not_not.mp hi)))
  obtain ⟨a, b, hp⟩ := calabi_two_forms_definite q₁ q₂ h₁ h₂ hn
  apply rank_le_eight_of_definite T a b
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr ((h₁.smul a).add (h₂.smul b)))
  intro x hx
  simpa only [star_trivial] using hp x hx

end Maxrank444.Real
