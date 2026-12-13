module

public import Maxrank444.Closure.DegreeThree
public import Maxrank444.Closure.CommonKernel443

/-!
# Support coordinates for the Schur 4 × 4 × 3 construction

The argument follows §1.1 of `docs/research/step1_omega_pfaffian.md`,
the proof of Proposition seven in `docs/paper/maxrank444.tex`, and
§1 of `docs/research/step1_audit_partA.md`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444

open scoped BigOperators

private theorem crossing443_support_values :
    Fin.lastCases (0 : ℂ) (fun _ : Fin 3 ↦ 1) = ![1, 1, 1, 0] := by
  ext i
  fin_cases i <;> rfl

/-- A matrix supported on the leading block factors through that block. -/
theorem crossing443_supported_factor
    (M : Matrix (Fin 4) (Fin 4) ℂ)
    (hr : ∀ j, M 3 j = 0) (hc : ∀ i, M i 3 = 0) :
    M = (1 : Matrix (Fin 4) (Fin 4) ℂ).submatrix
        id Fin.castSucc * M.submatrix Fin.castSucc Fin.castSucc *
      (1 : Matrix (Fin 4) (Fin 4) ℂ).submatrix Fin.castSucc id := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply,
      Matrix.submatrix_apply, hr, hc]

/-- An eigenvalue shift lowers the rank of a supported three-by-three block. -/
theorem crossing443_supported_shift
    (M : Matrix (Fin 4) (Fin 4) ℂ)
    (hr : ∀ j, M 3 j = 0) (hc : ∀ i, M i 3 = 0) :
    ∃ z : ℂ,
      (z • Matrix.diagonal (Fin.lastCases 0 (fun _ : Fin 3 ↦ (1 : ℂ))) - M).rank ≤ 2 := by
  classical
  let D := M.submatrix Fin.castSucc Fin.castSucc
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root D.charpoly (by simp [D])
  have hdet : (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - D).det = 0 := by
    simpa [Polynomial.IsRoot, Matrix.eval_charpoly, Matrix.scalar_apply,
      Matrix.smul_one_eq_diagonal] using hz
  let N := z • Matrix.diagonal (Fin.lastCases 0 (fun _ : Fin 3 ↦ (1 : ℂ))) - M
  have hn : N.submatrix Fin.castSucc Fin.castSucc = z • 1 - D := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N, D, crossing443_support_values]
  have hnr : ∀ j, N 3 j = 0 := by
    intro j
    simp [N, crossing443_support_values, Matrix.diagonal_apply, hr]
  have hnc : ∀ i, N i 3 = 0 := by
    intro i
    fin_cases i <;> simp [N, crossing443_support_values, hc]
  have hfac := crossing443_supported_factor N hnr hnc
  refine ⟨z, ?_⟩
  change N.rank ≤ 2
  rw [hfac]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_right _ _).trans (by
      rw [hn]
      exact matrix_rank_le_of_det_eq_zero _ hdet))

/-- If all cross minors vanish and neither family is zero, both families have
one common annihilating coefficient vector. -/
theorem crossing443_common_form {I J : Type*}
    (p₀ p₁ : I → ℂ) (q₀ q₁ : J → ℂ)
    (hp : ∃ i, p₀ i ≠ 0 ∨ p₁ i ≠ 0)
    (hq : ∃ j, q₀ j ≠ 0 ∨ q₁ j ≠ 0)
    (h : ∀ i j, p₀ i * q₁ j - p₁ i * q₀ j = 0) :
    ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧
      (∀ i, s * p₀ i + t * p₁ i = 0) ∧
      (∀ j, s * q₀ j + t * q₁ j = 0) := by
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ := hq
  by_cases hi₀ : p₀ i = 0
  · have hi₁ : p₁ i ≠ 0 := by simpa [hi₀] using hi
    have hq₀ (k : J) : q₀ k = 0 := by
      apply (mul_eq_zero.mp (show p₁ i * q₀ k = 0 by
        simpa [hi₀] using h i k)).resolve_left hi₁
    have hj₁ : q₁ j ≠ 0 := by simpa [hq₀ j] using hj
    refine ⟨1, 0, Or.inl one_ne_zero, ?_, ?_⟩
    · intro k
      have hk : p₀ k = 0 := (mul_eq_zero.mp (show p₀ k * q₁ j = 0 by
        simpa [hq₀ j] using h k j)).resolve_right hj₁
      simp [hk]
    · intro k
      simp [hq₀ k]
  · have hj₀ : q₀ j ≠ 0 := by
      intro hz
      have hj₁ : q₁ j ≠ 0 := by simpa [hz] using hj
      exact (mul_ne_zero hi₀ hj₁) (by simpa [hz] using h i j)
    refine ⟨-p₁ i, p₀ i, Or.inr hi₀, ?_, ?_⟩
    · intro k
      apply (mul_eq_zero.mp (show q₀ j * (-p₁ i * p₀ k + p₀ i * p₁ k) = 0 by
        linear_combination p₀ k * h i j - p₀ i * h k j)).resolve_left hj₀
    · intro k
      linear_combination h i k

/-- A nonzero combination of the last two slices cannot lose both cross blocks. -/
theorem crossing443_no_supported_member
    (T : Tensor3 ℂ 4 4 3)
    (h₀ : T 0 = Matrix.diagonal (Fin.lastCases 0 (fun _ : Fin 3 ↦ 1)))
    (hmin : ∀ a : Fin 3 → ℂ, a ≠ 0 → 3 ≤ (∑ k, a k • T k).rank)
    (s t : ℂ) (hst : s ≠ 0 ∨ t ≠ 0)
    (hr : ∀ j, (s • T 1 + t • T 2) 3 j = 0)
    (hc : ∀ i, (s • T 1 + t • T 2) i 3 = 0) : False := by
  obtain ⟨z, hz⟩ := crossing443_supported_shift (s • T 1 + t • T 2) hr hc
  have ha : (![z, -s, -t] : Fin 3 → ℂ) ≠ 0 := by
    intro hh
    have hs := congrFun hh (1 : Fin 3)
    have ht := congrFun hh (2 : Fin 3)
    simp at hs ht
    exact hst.elim (fun h ↦ h hs) (fun h ↦ h ht)
  have heq : (∑ k, (![z, -s, -t] : Fin 3 → ℂ) k • T k) =
      z • Matrix.diagonal (Fin.lastCases 0 (fun _ : Fin 3 ↦ 1)) -
        (s • T 1 + t • T 2) := by
    ext i j
    simp [Fin.sum_univ_succ, h₀, sub_eq_add_neg, add_comm]
  have hl := hmin _ ha
  rw [heq] at hl
  omega

/-- Vanishing cross minors force the common-form exception excluded by minimum rank. -/
theorem crossing443_exists_cross_minor
    (T : Tensor3 ℂ 4 4 3)
    (h₀ : T 0 = Matrix.diagonal (Fin.lastCases 0 (fun _ : Fin 3 ↦ 1)))
    (hmin : ∀ a : Fin 3 → ℂ, a ≠ 0 → 3 ≤ (∑ k, a k • T k).rank)
    (hp : ∃ i, T 1 i 3 ≠ 0 ∨ T 2 i 3 ≠ 0)
    (hq : ∃ j, T 1 3 j ≠ 0 ∨ T 2 3 j ≠ 0) :
    ∃ i j, T 1 i 3 * T 2 3 j - T 2 i 3 * T 1 3 j ≠ 0 := by
  by_contra hn
  push Not at hn
  obtain ⟨s, t, hst, hp', hq'⟩ := crossing443_common_form
    (fun i ↦ T 1 i 3) (fun i ↦ T 2 i 3)
    (fun j ↦ T 1 3 j) (fun j ↦ T 2 3 j) hp hq hn
  exact crossing443_no_supported_member T h₀ hmin s t hst hq' hp'

private theorem crossing443_support_value (i : Fin 4) :
    Fin.lastCases (0 : ℂ) (fun _ : Fin 3 ↦ 1) i = (if i = 3 then 0 else 1 : ℂ) := by
  fin_cases i <;> rfl

/-- Move any support coordinate carrying independent cross forms to coordinate two. -/
theorem crossing443_frame_of_diagonal_minor
    (T : Tensor3 ℂ 4 4 3)
    (h₀ : T 0 = Matrix.diagonal (Fin.lastCases 0 (fun _ : Fin 3 ↦ 1)))
    (i : Fin 4) (hi : i ≠ 3)
    (hminor : T 1 i 3 * T 2 3 i - T 2 i 3 * T 1 3 i ≠ 0) :
    ∃ (U : Tensor3 ℂ 4 4 3) (P Q : Matrix (Fin 4) (Fin 4) ℂ),
      Schur443Conditions U ∧ ∀ k, T k = P * U k * Q := by
  classical
  let e := Equiv.swap (2 : Fin 4) i
  have he3 : e 3 = 3 :=
    Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 2) hi.symm
  have he2 : e 2 = i := Equiv.swap_apply_left _ _
  have hfix (a : Fin 4) : e a = 3 ↔ a = 3 := by
    constructor
    · intro h
      exact e.injective (h.trans he3.symm)
    · intro h
      simpa [h] using he3
  let U : Tensor3 ℂ 4 4 3 := fun k ↦ (T k).submatrix e e
  have hU₀ : U 0 = Matrix.diagonal (Fin.lastCases 0 (fun _ : Fin 3 ↦ 1)) := by
    dsimp only [U]
    rw [h₀, Matrix.submatrix_diagonal_equiv]
    congr 1
    funext a
    simp only [Function.comp_apply, crossing443_support_value, hfix]
  refine ⟨U, (1 : Matrix (Fin 4) (Fin 4) ℂ).submatrix e.symm id,
    (1 : Matrix (Fin 4) (Fin 4) ℂ).submatrix id e.symm,
    ⟨hU₀, Or.inr (Or.inl ?_)⟩, ?_⟩
  · simpa only [U, Matrix.submatrix_apply, he2, he3] using hminor
  · intro k
    change T k = (1 : Matrix (Fin 4) (Fin 4) ℂ).submatrix e.symm (Equiv.refl _) *
      U k * (1 : Matrix (Fin 4) (Fin 4) ℂ).submatrix (Equiv.refl _) e.symm
    rw [Matrix.one_submatrix_mul e.symm (Equiv.refl _),
      Matrix.mul_submatrix_one (Equiv.refl _) e.symm]
    ext a b
    simp [U, Matrix.submatrix_apply]

/-- A support shear turns a mixed cross minor into a diagonal one, while fixing
the normalized slice and retaining an explicit inverse reconstruction. -/
theorem crossing443_frame_of_mixed_minor
    (T : Tensor3 ℂ 4 4 3)
    (h₀ : T 0 = Matrix.diagonal (Fin.lastCases 0 (fun _ : Fin 3 ↦ 1)))
    (i j : Fin 4) (hi : i ≠ 3) (hj : j ≠ 3)
    (hminor : T 1 j 3 * T 2 3 i - T 2 j 3 * T 1 3 i ≠ 0)
    (hdiag : T 1 i 3 * T 2 3 i - T 2 i 3 * T 1 3 i = 0) :
    ∃ (U : Tensor3 ℂ 4 4 3) (P Q : Matrix (Fin 4) (Fin 4) ℂ),
      Schur443Conditions U ∧ ∀ k, T k = P * U k * Q := by
  classical
  have hij : i ≠ j := by
    intro he
    subst j
    exact hminor hdiag
  let E : Matrix (Fin 4) (Fin 4) ℂ := Matrix.single i j 1
  let K : Matrix (Fin 4) (Fin 4) ℂ := Matrix.single 3 3 1
  let A : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.diagonal (Fin.lastCases 0 (fun _ : Fin 3 ↦ 1))
  let L : Matrix (Fin 4) (Fin 4) ℂ := 1 + E
  let R : Matrix (Fin 4) (Fin 4) ℂ := 1 - E
  have hEE : E * E = 0 :=
    Matrix.single_mul_single_of_ne 1 i j i hij.symm 1
  have hKE : K * E = 0 :=
    Matrix.single_mul_single_of_ne 1 3 3 i hi.symm 1
  have hEK : E * K = 0 :=
    Matrix.single_mul_single_of_ne 1 i j 3 hj 1
  have hAK : A = 1 - K := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [A, K, crossing443_support_values, Matrix.single]
  have hAE : A * E = E := by
    rw [hAK, Matrix.sub_mul, Matrix.one_mul, hKE, sub_zero]
  have hEA : E * A = E := by
    rw [hAK, Matrix.mul_sub, Matrix.mul_one, hEK, sub_zero]
  have hRL : R * L = 1 := by
    simp [R, L, Matrix.sub_mul, Matrix.mul_add, hEE]
  let V : Tensor3 ℂ 4 4 3 := fun k ↦ L * T k * R
  have hV₀ : V 0 = A := by
    change L * T 0 * R = A
    rw [h₀]
    change (1 + E) * A * (1 - E) = A
    simp [Matrix.add_mul, Matrix.mul_sub, hEA, hAE, hEE]
  have hp (M : Matrix (Fin 4) (Fin 4) ℂ) :
      (L * M * R) i 3 = M i 3 + M j 3 := by
    dsimp only [L, R, E]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply,
      Matrix.mul_single_apply_of_ne 1 i j i 3 hj.symm]
    simp [Matrix.add_mul]
  have hq (M : Matrix (Fin 4) (Fin 4) ℂ) : (L * M * R) 3 i = M 3 i := by
    dsimp only [L, R, E]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply,
      Matrix.mul_single_apply_of_ne 1 i j 3 i hij]
    simp [Matrix.add_mul, Matrix.single_mul_apply_of_ne 1 i j 3 i hi.symm M]
  have hcross : V 1 i 3 * V 2 3 i - V 2 i 3 * V 1 3 i ≠ 0 := by
    simp only [V, hp, hq]
    have heq : (T 1 i 3 + T 1 j 3) * T 2 3 i -
        (T 2 i 3 + T 2 j 3) * T 1 3 i =
        (T 1 i 3 * T 2 3 i - T 2 i 3 * T 1 3 i) +
        (T 1 j 3 * T 2 3 i - T 2 j 3 * T 1 3 i) := by ring
    rw [heq, hdiag, zero_add]
    exact hminor
  obtain ⟨U, P, Q, hU, hrec⟩ := crossing443_frame_of_diagonal_minor V hV₀ i hi hcross
  refine ⟨U, R * P, Q * L, hU, ?_⟩
  intro k
  calc
    T k = R * V k * L := by
      change T k = R * (L * T k * R) * L
      simp only [← Matrix.mul_assoc, hRL, Matrix.one_mul]
      rw [Matrix.mul_assoc, hRL, Matrix.mul_one]
    _ = (R * P) * U k * (Q * L) := by rw [hrec]; simp only [Matrix.mul_assoc]

/-- Unconditional support-coordinate selection for the minimum-rank-three branch.
The common-form exception is eliminated by an eigenvalue shift of its supported member. -/
theorem gap_schur443CrossingFrame : Schur443CrossingFrameGap := by
  classical
  intro T h₀ hmin
  by_cases hbr : T 1 3 3 ≠ 0 ∨ T 2 3 3 ≠ 0
  · exact ⟨T, 1, 1, ⟨h₀, Or.inl hbr⟩, fun k ↦ by simp⟩
  by_cases hrow : (∀ j, T 1 3 j = 0) ∧ ∀ j, T 2 3 j = 0
  · exact ⟨T, 1, 1, ⟨h₀, Or.inr (Or.inr (Or.inl hrow))⟩, fun k ↦ by simp⟩
  by_cases hcol : (∀ i, T 1 i 3 = 0) ∧ ∀ i, T 2 i 3 = 0
  · exact ⟨T, 1, 1, ⟨h₀, Or.inr (Or.inr (Or.inr hcol))⟩, fun k ↦ by simp⟩
  push Not at hbr
  have hp : ∃ i, T 1 i 3 ≠ 0 ∨ T 2 i 3 ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hcol ⟨fun i ↦ (hn i).1, fun i ↦ (hn i).2⟩
  have hq : ∃ j, T 1 3 j ≠ 0 ∨ T 2 3 j ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hrow ⟨fun j ↦ (hn j).1, fun j ↦ (hn j).2⟩
  obtain ⟨i, j, hminor⟩ := crossing443_exists_cross_minor T h₀ hmin hp hq
  have hi : i ≠ 3 := by
    intro he
    apply hminor
    simp [he, hbr.1, hbr.2]
  have hj : j ≠ 3 := by
    intro he
    apply hminor
    simp [he, hbr.1, hbr.2]
  by_cases hdiag : T 1 j 3 * T 2 3 j - T 2 j 3 * T 1 3 j = 0
  · exact crossing443_frame_of_mixed_minor T h₀ j i hj hi hminor hdiag
  · exact crossing443_frame_of_diagonal_minor T h₀ j hj hdiag

/-- Combine rank-three normalization with the crossing frame. -/
theorem gap_schur443Coordinates : Schur443CoordinatesGap :=
  gap_schur443Coordinates_of_subgaps gap_schur443RankThreeFrame gap_schur443CrossingFrame

/-- The moving-kernel perturbation is the only remaining input to the 443 bound. -/
theorem maxRankLe_complex_443_seven_of_moving
    (hmoving : Singular443MovingKernelPerturbationGap) : MaxRankLe ℂ 4 4 3 7 :=
  maxRankLe_complex_443_seven_of_gap
    ⟨gap_regular443NormalForm,
      gap_singular443RankThree_of_subgaps gap_singular443CommonKernel hmoving,
      gap_exceptional443Splitting, gap_schur443Coordinates⟩

end Maxrank444
