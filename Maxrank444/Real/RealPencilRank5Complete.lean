module

public import Maxrank444.Real.RealPencilRank5
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Center
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic

/-!
# Real four-by-four matrix pencils

The regular bound follows from elementary companion perturbations, a quadratic
relation when all three-vector Krylov families are dependent, and complementary
spectral projections. The singular bound uses matrix rank normalization,
determinant coefficients, and embedded three-by-two pencil certificates.
-/

namespace Maxrank444.Real

open Matrix Module

private theorem identity_pencil_transport {n r : ℕ}
    (C K : Matrix (Fin n) (Fin n) ℝ) (b : Basis (Fin n) ℝ (Fin n → ℝ))
    (hK : LinearMap.toMatrix b b C.toLin' = K)
    (hr : HasRankLe (![1, K] : Tensor3 ℝ n n 2) r) :
    HasRankLe (![1, C] : Tensor3 ℝ n n 2) r := by
  let b₀ := Pi.basisFun ℝ (Fin n)
  have hSV : b₀.toMatrix b * b.toMatrix b₀ = 1 := b₀.toMatrix_mul_toMatrix_flip b
  have hrec : C = b₀.toMatrix b * K * b.toMatrix b₀ := by
    rw [← hK, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
    exact (LinearMap.toMatrix'_toLin' C).symm
  have ht := hasRankLe_mul_right (b.toMatrix b₀)
    (hasRankLe_mul_left (b₀.toMatrix b) hr)
  convert ht using 1
  funext k
  fin_cases k
  · change (1 : Matrix (Fin n) (Fin n) ℝ) = b₀.toMatrix b * 1 * b.toMatrix b₀
    rw [Matrix.mul_one, hSV]
  · exact hrec

private theorem companion_three_rank (a : Fin 3 → ℝ) :
    HasRankLe (![1, !![0, 0, a 0; 1, 0, a 1; 0, 1, a 2]] :
      Tensor3 ℝ 3 3 2) 4 := by
  let D : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 1, 0, -2; 0, 1, 3]
  let S : Matrix (Fin 3) (Fin 3) ℝ := !![2, 0, 0; -3, -2, -1; 1, 1, 1]
  have hdet : IsUnit S.det := by
    norm_num [S, Matrix.det_fin_three]
  apply real_identity_pencil_rank_of_rankOne_diagonalization _ D S S⁻¹ ![0, 1, 2]
    ![a 0, a 1 + 2, a 2 - 3] (Pi.single 2 1) (S.mul_nonsing_inv hdet)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [D, S, Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [D]

private theorem companion_two_one_rank (a₀ a₁ α v₀ v₁ : ℝ) :
    HasRankLe (![1, !![0, a₀, v₀; 1, a₁, v₁; 0, 0, α]] :
      Tensor3 ℝ 3 3 2) 4 := by
  let b₀ := -(α + 1) * (α + 2)
  let b₁ := 2 * α + 3
  let y₁ := (v₀ + α * v₁) / 2
  let y₀ := (α - b₁) * y₁ - v₁
  let D : Matrix (Fin 3) (Fin 3) ℝ := !![0, b₀, v₀; 1, b₁, v₁; 0, 0, α]
  let S : Matrix (Fin 3) (Fin 3) ℝ :=
    !![α + 1 - b₁, α + 2 - b₁, y₀; 1, 1, y₁; 0, 0, 1]
  have hdet : S.det = -1 := by
    simp [S, Matrix.det_fin_three]
    ring
  apply real_identity_pencil_rank_of_rankOne_diagonalization _ D S S⁻¹
    ![α + 1, α + 2, α] ![a₀ - b₀, a₁ - b₁, 0] (Pi.single 1 1)
    (S.mul_nonsing_inv (by rw [hdet]; norm_num))
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, S, b₀, b₁, y₀, y₁, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [D]

private theorem companion_three_one_rank (a v : Fin 3 → ℝ) (α : ℝ) :
    HasRankLe (![1,
      !![0, 0, a 0, v 0; 1, 0, a 1, v 1; 0, 1, a 2, v 2; 0, 0, 0, α]] :
      Tensor3 ℝ 4 4 2) 5 := by
  let b₀ := (α + 1) * (α + 2) * (α + 3)
  let b₁ := -((α + 1) * (α + 2) + (α + 1) * (α + 3) + (α + 2) * (α + 3))
  let b₂ := 3 * α + 6
  let y₂ := -(v 0 + α * v 1 + α ^ 2 * v 2) / 6
  let y₁ := (α - b₂) * y₂ - v 2
  let y₀ := (α ^ 2 - α * b₂ - b₁) * y₂ - α * v 2 - v 1
  let D : Matrix (Fin 4) (Fin 4) ℝ :=
    !![0, 0, b₀, v 0; 1, 0, b₁, v 1; 0, 1, b₂, v 2; 0, 0, 0, α]
  let S : Matrix (Fin 4) (Fin 4) ℝ :=
    !![(α + 1)^2 - b₂ * (α + 1) - b₁,
       (α + 2)^2 - b₂ * (α + 2) - b₁,
       (α + 3)^2 - b₂ * (α + 3) - b₁, y₀;
       α + 1 - b₂, α + 2 - b₂, α + 3 - b₂, y₁;
       1, 1, 1, y₂; 0, 0, 0, 1]
  have hdet : S.det = -2 := by
    rw [Matrix.det_succ_row S 3]
    simp [S, Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
    ring
  apply real_identity_pencil_rank_of_rankOne_diagonalization _ D S S⁻¹
    ![α + 1, α + 2, α + 3, α] ![a 0 - b₀, a 1 - b₁, a 2 - b₂, 0]
    (Pi.single 2 1) (S.mul_nonsing_inv (by rw [hdet]; norm_num))
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, S, b₀, b₁, b₂, y₀, y₁, y₂, Matrix.mul_apply, Fin.sum_univ_four] <;>
      ring_nf
    simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [D]

private theorem dependent_snoc_coefficients {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (x : Fin m → ℝ) (hv : LinearIndependent ℝ v)
    (hx : ¬ LinearIndependent ℝ (Fin.snoc v x)) :
    ∃ a : Fin n → ℝ, x = ∑ i, a i • v i := by
  have hmem : x ∈ Submodule.span ℝ (Set.range v) := by
    by_contra hn
    exact hx (hv.finSnoc hn)
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  exact ⟨a, ha.symm⟩

set_option maxHeartbeats 800000 in
/-- Every real three-by-three identity pencil has tensor rank at most four. -/
public theorem real_three_by_three_pencil_rank_le_four
    (M : Matrix (Fin 3) (Fin 3) ℝ) :
    HasRankLe (![1, M] : Tensor3 ℝ 3 3 2) 4 := by
  classical
  by_cases h₃ : ∃ w, LinearIndependent ℝ ![w, M *ᵥ w, M *ᵥ (M *ᵥ w)]
  · obtain ⟨w, hw⟩ := h₃
    let b := basisOfPiSpaceOfLinearIndependent hw
    let a := b.repr (M *ᵥ b 2)
    apply identity_pencil_transport M _ b _ (companion_three_rank a)
    have hb₀ : M.toLin' (b 0) = b 1 := by simp [b, Matrix.toLin'_apply]
    have hb₁ : M.toLin' (b 1) = b 2 := by simp [b, Matrix.toLin'_apply]
    ext i j
    fin_cases j <;> fin_cases i <;>
      simp [a, LinearMap.toMatrix_apply, hb₀, hb₁, Matrix.toLin'_apply]
  push Not at h₃
  by_cases h₂ : ∃ w, LinearIndependent ℝ ![w, M *ᵥ w]
  · obtain ⟨w, hw⟩ := h₂
    have hn : ¬ LinearIndependent ℝ (Fin.snoc ![w, M *ᵥ w] (M *ᵥ (M *ᵥ w))) := by
      intro hh
      apply h₃ w
      convert hh using 1
      ext i
      fin_cases i <;> rfl
    obtain ⟨a, ha⟩ := dependent_snoc_coefficients _ _ hw hn
    obtain ⟨z, hz⟩ := exists_linearIndependent_snoc_of_lt_finrank hw (by simp)
    have hz' : LinearIndependent ℝ ![w, M *ᵥ w, z] := by
      convert hz using 1
      ext i
      fin_cases i <;> rfl
    let b := basisOfPiSpaceOfLinearIndependent hz'
    let c := b.repr (M *ᵥ b 2)
    apply identity_pencil_transport M _ b _
      (companion_two_one_rank (a 0) (a 1) (c 2) (c 0) (c 1))
    have hb₀ : M.toLin' (b 0) = b 1 := by simp [b, Matrix.toLin'_apply]
    have hb₁ : M.toLin' (b 1) = a 0 • b 0 + a 1 • b 1 := by
      simpa [b, Matrix.toLin'_apply, Fin.sum_univ_two] using ha
    ext i j
    fin_cases j <;> fin_cases i <;>
      simp [c, LinearMap.toMatrix_apply, hb₀, hb₁, Matrix.toLin'_apply]
  push Not at h₂
  obtain ⟨μ, hμ⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
    (f := M.toLin') h₂
  have hM : M = μ • 1 := by
    apply Matrix.toLin'.injective
    simpa [Module.End.one_eq_id] using hμ
  apply hasRankLe_mono (real_identity_pencil_rank_of_diagonalization M 1 1
    (fun _ => μ) (by simp) _ ) (by omega)
  simp [hM, Matrix.smul_one_eq_diagonal]

private theorem regular_rank_of_krylov_three
    (C : Matrix (Fin 4) (Fin 4) ℝ) (w : Fin 4 → ℝ)
    (hw : LinearIndependent ℝ ![w, C *ᵥ w, C *ᵥ (C *ᵥ w)])
    (hn : ¬ LinearIndependent ℝ
      ![w, C *ᵥ w, C *ᵥ (C *ᵥ w), C *ᵥ (C *ᵥ (C *ᵥ w))]) :
    HasRankLe (![1, C] : Tensor3 ℝ 4 4 2) 5 := by
  classical
  have hn' : ¬ LinearIndependent ℝ (Fin.snoc ![w, C *ᵥ w, C *ᵥ (C *ᵥ w)]
      (C *ᵥ (C *ᵥ (C *ᵥ w)))) := by
    intro hh
    apply hn
    convert hh using 1
    ext i
    fin_cases i <;> rfl
  obtain ⟨a, ha⟩ := dependent_snoc_coefficients _ _ hw hn'
  obtain ⟨z, hz⟩ := exists_linearIndependent_snoc_of_lt_finrank hw (by simp)
  have hz' : LinearIndependent ℝ ![w, C *ᵥ w, C *ᵥ (C *ᵥ w), z] := by
    convert hz using 1
    ext i
    fin_cases i <;> rfl
  let b := basisOfPiSpaceOfLinearIndependent hz'
  let v := b.repr (C *ᵥ b 3)
  apply identity_pencil_transport C _ b _
    (companion_three_one_rank a ![v 0, v 1, v 2] (v 3))
  have hb₀ : C.toLin' (b 0) = b 1 := by simp [b, Matrix.toLin'_apply]
  have hb₁ : C.toLin' (b 1) = b 2 := by simp [b, Matrix.toLin'_apply]
  have hb₂ : C.toLin' (b 2) = a 0 • b 0 + a 1 • b 1 + a 2 • b 2 := by
    simpa [b, Matrix.toLin'_apply, Fin.sum_univ_three] using ha
  ext i j
  fin_cases j <;> fin_cases i <;>
    simp [v, LinearMap.toMatrix_apply, hb₀, hb₁, hb₂, Matrix.toLin'_apply]

private theorem krylov_minor_zero {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ)
    (hn : ∀ u, ¬ LinearIndependent ℝ ![u, C *ᵥ u, C *ᵥ (C *ᵥ u)])
    (u : Fin n → ℝ) (r : Fin 3 → Fin n) :
    Matrix.det (Matrix.of ![u ∘ r, (C *ᵥ u) ∘ r, (C *ᵥ (C *ᵥ u)) ∘ r] :
      Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
  apply Matrix.det_eq_zero_of_not_linearIndependent_rows
  intro hi
  apply hn u
  apply LinearIndependent.of_comp (LinearMap.funLeft ℝ ℝ r)
  convert hi using 1
  ext k l
  fin_cases k <;> rfl

private theorem cubic_zero_coefficients (a b c : ℝ)
    (h : ∀ t : ℝ, a * t + b * t ^ 2 + c * t ^ 3 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h₁ := h 1
  have h₂ := h (-1)
  have h₃ := h 2
  norm_num at h₁ h₂ h₃
  constructor
  · linarith
  constructor <;> linarith

private def two_step_matrix (a b : ℝ) (x y : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, a, x 0, y 0; 1, b, x 1, y 1; 0, 0, x 2, y 2; 0, 0, x 3, y 3]

set_option maxHeartbeats 1600000 in
private theorem two_step_quadratic (a b : ℝ) (x y : Fin 4 → ℝ)
    (hn : ∀ u, ¬ LinearIndependent ℝ ![u, two_step_matrix a b x y *ᵥ u,
      two_step_matrix a b x y *ᵥ (two_step_matrix a b x y *ᵥ u)]) :
    two_step_matrix a b x y * two_step_matrix a b x y =
      a • 1 + b • two_step_matrix a b x y := by
  let K := two_step_matrix a b x y
  let r₀ := a * x 1 + x 0 * x 2 + y 0 * x 3 - b * x 0
  let r₁ := x 0 + x 1 * x 2 + y 1 * x 3
  let r₂ := x 2 ^ 2 + y 2 * x 3 - b * x 2 - a
  let r₃ := x 3 * x 2 + y 3 * x 3 - b * x 3
  let s₀ := a * y 1 + x 0 * y 2 + y 0 * y 3 - b * y 0
  let s₁ := y 0 + x 1 * y 2 + y 1 * y 3
  let s₂ := x 2 * y 2 + y 2 * y 3 - b * y 2
  let s₃ := x 3 * y 2 + y 3 ^ 2 - b * y 3 - a
  have hr₂ := cubic_zero_coefficients r₂ (x 1 * r₂ - x 2 * r₁ - r₀)
      (x 0 * r₁ - x 1 * r₀) (by
    intro t
    convert krylov_minor_zero K hn ![1, 0, t, 0] ![0, 1, 2] using 1
    rw [Matrix.det_fin_three]
    simp [K, two_step_matrix, r₀, r₁, r₂,
      dotProduct, Fin.sum_univ_four, Function.comp_def]
    ring)
  have hr₃ := cubic_zero_coefficients r₃ (x 1 * r₃ - x 3 * r₁) 0 (by
    intro t
    convert krylov_minor_zero K hn ![1, 0, t, 0] ![0, 1, 3] using 1
    rw [Matrix.det_fin_three]
    simp [K, two_step_matrix, r₁, r₃,
      dotProduct, Fin.sum_univ_four, Function.comp_def]
    ring)
  have hs₃ := cubic_zero_coefficients s₃ (y 1 * s₃ - y 3 * s₁ - s₀)
      (y 0 * s₁ - y 1 * s₀) (by
    intro t
    convert krylov_minor_zero K hn ![1, 0, 0, t] ![0, 1, 3] using 1
    rw [Matrix.det_fin_three]
    simp [K, two_step_matrix, s₀, s₁, s₃,
      dotProduct, Fin.sum_univ_four, Function.comp_def]
    ring)
  have hs₂ := cubic_zero_coefficients s₂ (y 1 * s₂ - y 2 * s₁) 0 (by
    intro t
    convert krylov_minor_zero K hn ![1, 0, 0, t] ![0, 1, 2] using 1
    rw [Matrix.det_fin_three]
    simp [K, two_step_matrix, s₁, s₂,
      dotProduct, Fin.sum_univ_four, Function.comp_def]
    ring)
  have hr₀ : r₀ + x 2 * r₁ = 0 := by
    have hh := hr₂.2.1
    rw [hr₂.1, mul_zero] at hh
    linear_combination -hh
  have hxr : x 3 * r₁ = 0 := by
    have hh := hr₃.2.1
    rw [hr₃.1, mul_zero] at hh
    linear_combination -hh
  have hr₁ : r₁ = 0 := by
    have hh : r₁ ^ 2 = 0 := by
      calc
        _ = (x 0 * r₁ - x 1 * r₀) + x 1 * (r₀ + x 2 * r₁) +
            y 1 * (x 3 * r₁) := by dsimp [r₁]; ring
        _ = 0 := by rw [hr₂.2.2, hr₀, hxr]; ring
    exact sq_eq_zero_iff.mp hh
  have hr₀' : r₀ = 0 := by simpa [hr₁] using hr₀
  have hs₀ : s₀ + y 3 * s₁ = 0 := by
    have hh := hs₃.2.1
    rw [hs₃.1, mul_zero] at hh
    linear_combination -hh
  have hys : y 2 * s₁ = 0 := by
    have hh := hs₂.2.1
    rw [hs₂.1, mul_zero] at hh
    linear_combination -hh
  have hs₁ : s₁ = 0 := by
    have hh : s₁ ^ 2 = 0 := by
      calc
        _ = (y 0 * s₁ - y 1 * s₀) + y 1 * (s₀ + y 3 * s₁) +
            x 1 * (y 2 * s₁) := by dsimp [s₁]; ring
        _ = 0 := by rw [hs₃.2.2, hs₀, hys]; ring
    exact sq_eq_zero_iff.mp hh
  have hs₀' : s₀ = 0 := by simpa [hs₁] using hs₀
  have hr₂' := hr₂.1
  have hr₃' := hr₃.1
  have hs₂' := hs₂.1
  have hs₃' := hs₃.1
  dsimp [r₀, r₁, r₂, r₃, s₀, s₁, s₂, s₃] at hr₀' hr₁ hr₂' hr₃' hs₀' hs₁ hs₂' hs₃'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [two_step_matrix, Matrix.mul_apply, Fin.sum_univ_four]
  all_goals nlinarith only [hr₀', hr₁, hr₂', hr₃', hs₀', hs₁, hs₂', hs₃']

private theorem exists_quad_eq_of_no_krylov3
    (C : Matrix (Fin 4) (Fin 4) ℝ)
    (hn : ∀ w, ¬ LinearIndependent ℝ ![w, C *ᵥ w, C *ᵥ (C *ᵥ w)]) :
    ∃ a b : ℝ, C * C = a • 1 + b • C := by
  classical
  by_cases h₂ : ∃ w, LinearIndependent ℝ ![w, C *ᵥ w]
  · obtain ⟨w, hw⟩ := h₂
    have hn' : ¬ LinearIndependent ℝ (Fin.snoc ![w, C *ᵥ w] (C *ᵥ (C *ᵥ w))) := by
      intro hh
      apply hn w
      convert hh using 1
      ext i
      fin_cases i <;> rfl
    obtain ⟨a, ha⟩ := dependent_snoc_coefficients _ _ hw hn'
    obtain ⟨z, hz⟩ := exists_linearIndependent_snoc_of_lt_finrank hw (by simp)
    obtain ⟨t, ht⟩ := exists_linearIndependent_snoc_of_lt_finrank hz (by simp)
    have ht' : LinearIndependent ℝ ![w, C *ᵥ w, z, t] := by
      convert ht using 1
      ext i
      fin_cases i <;> rfl
    let b := basisOfPiSpaceOfLinearIndependent ht'
    let x : Fin 4 → ℝ := b.repr (C *ᵥ b 2)
    let y : Fin 4 → ℝ := b.repr (C *ᵥ b 3)
    let K := two_step_matrix (a 0) (a 1) x y
    have hK : LinearMap.toMatrix b b C.toLin' = K := by
      have hb₀ : C.toLin' (b 0) = b 1 := by simp [b, Matrix.toLin'_apply]
      have hb₁ : C.toLin' (b 1) = a 0 • b 0 + a 1 • b 1 := by
        simpa [b, Matrix.toLin'_apply, Fin.sum_univ_two] using ha
      ext i j
      fin_cases j <;> fin_cases i <;>
        simp [K, two_step_matrix, x, y, LinearMap.toMatrix_apply,
          hb₀, hb₁, Matrix.toLin'_apply]
    have hact (v : Fin 4 → ℝ) : K *ᵥ b.equivFun v = b.equivFun (C *ᵥ v) := by
      simpa [hK, Matrix.toLin'_apply] using
        LinearMap.toMatrix_mulVec_repr b b C.toLin' v
    have hnK (u : Fin 4 → ℝ) : ¬ LinearIndependent ℝ ![u, K *ᵥ u, K *ᵥ (K *ᵥ u)] := by
      intro hi
      let v := b.equivFun.symm u
      have hu : b.equivFun v = u := b.equivFun.apply_symm_apply u
      have hTu : K *ᵥ u = b.equivFun (C *ᵥ v) := by rw [← hu]; exact hact v
      have hTTu : K *ᵥ (K *ᵥ u) = b.equivFun (C *ᵥ (C *ᵥ v)) := by
        rw [hTu]; exact hact _
      apply hn v
      apply LinearIndependent.of_comp b.equivFun.toLinearMap
      convert hi using 1
      funext i
      fin_cases i
      · exact hu
      · exact hTu.symm
      · exact hTTu.symm
    have hquad := two_step_quadratic (a 0) (a 1) x y hnK
    refine ⟨a 0, a 1, ?_⟩
    apply Matrix.toLin'.injective
    apply (LinearMap.toMatrix b b).injective
    simp only [map_add, map_smul, Matrix.toLin'_mul, Matrix.toLin'_one,
      ← Module.End.mul_eq_comp, LinearMap.toMatrix_mul, LinearMap.toMatrix_id, hK]
    exact hquad
  push Not at h₂
  obtain ⟨μ, hμ⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
    (f := C.toLin') h₂
  have hC : C = μ • 1 := by
    apply Matrix.toLin'.injective
    simpa [Module.End.one_eq_id] using hμ
  refine ⟨μ ^ 2, 0, ?_⟩
  simp [hC, smul_smul, pow_two]

private theorem scalar_matrix_rank {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin p → ℝ) :
    HasRankLe (fun k => w k • A) (finrank ℝ (LinearMap.range A.toLin')) := by
  classical
  let S := LinearMap.range A.toLin'
  let b := Module.finBasis ℝ S
  let col (j : Fin n) : S := ⟨A.toLin' (Pi.single j 1), ⟨_, rfl⟩⟩
  refine ⟨fun l => (b l).val, fun l j => b.repr (col j) l, fun _ => w, ?_⟩
  intro k i j
  have hh : ∑ l, b.repr (col j) l * (b l).val i = A i j := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, col, Matrix.toLin'_apply, mulVec_single_one,
      Matrix.col_apply] using
      congrArg (fun z : S => z.val i) (b.sum_repr (col j))
  change w k * A i j = _
  rw [← hh, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

private theorem complementary_projection_rank {n : ℕ}
    (P Q : Matrix (Fin n) (Fin n) ℝ) (a b : ℝ)
    (hsum : P + Q = 1) (hprod : P * Q = 0) :
    HasRankLe (![1, a • P + b • Q] : Tensor3 ℝ n n 2) n := by
  have hrange : LinearMap.range Q.toLin' = LinearMap.ker P.toLin' := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      change P *ᵥ (Q *ᵥ v) = 0
      rw [mulVec_mulVec, hprod, zero_mulVec]
    · intro v hv
      refine ⟨v, ?_⟩
      change Q *ᵥ v = v
      have he := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M *ᵥ v) hsum
      have hv' : P *ᵥ v = 0 := hv
      simpa only [add_mulVec, one_mulVec, hv', zero_add] using he
  have hdim : finrank ℝ (LinearMap.range P.toLin') +
      finrank ℝ (LinearMap.range Q.toLin') = n := by
    rw [hrange]
    simpa only [Module.finrank_pi, Fintype.card_fin] using
      P.toLin'.finrank_range_add_finrank_ker
  have ht := hasRankLe_add (scalar_matrix_rank P (![1, a] : Fin 2 → ℝ))
    (scalar_matrix_rank Q (![1, b] : Fin 2 → ℝ))
  rw [hdim] at ht
  convert ht using 1
  funext k
  fin_cases k
  · simpa using hsum.symm
  · rfl

private theorem positive_square_rank
    (C : Matrix (Fin 4) (Fin 4) ℝ) (μ lam : ℝ)
    (hD : (C - μ • 1) * (C - μ • 1) = lam • 1) (hlam : 0 < lam) :
    HasRankLe (![1, C] : Tensor3 ℝ 4 4 2) 5 := by
  let D := C - μ • 1
  let s := Real.sqrt lam
  have hs : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hlam)
  have hsq : s ^ 2 = lam := Real.sq_sqrt hlam.le
  let P := (2 * s)⁻¹ • (D + s • 1)
  let Q := (2 * s)⁻¹ • (s • 1 - D)
  have hsum : P + Q = 1 := by
    ext i j
    simp only [P, Q, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hprod : P * Q = 0 := by
    change D * D = lam • 1 at hD
    dsimp [P, Q]
    simp only [Matrix.smul_mul, Matrix.mul_smul, mul_sub, add_mul,
      mul_one, one_mul, hD, smul_smul]
    rw [← hsq]
    module
  have hC : (μ + s) • P + (μ - s) • Q = C := by
    ext i j
    simp only [P, Q, D, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hr := complementary_projection_rank P Q (μ + s) (μ - s) hsum hprod
  rw [hC] at hr
  exact hasRankLe_mono hr (by omega)

/-- A nonexceptional real four-by-four identity pencil has rank at most five. -/
public theorem real_regular_pencil_rank_le_five
    (C : Matrix (Fin 4) (Fin 4) ℝ) (h : ¬ IsExceptionalMatrix C) :
    HasRankLe (![(1 : Matrix (Fin 4) (Fin 4) ℝ), C] : Tensor3 ℝ 4 4 2) 5 := by
  classical
  by_cases h₄ : ∃ w, LinearIndependent ℝ
      ![w, C *ᵥ w, C *ᵥ (C *ᵥ w), C *ᵥ (C *ᵥ (C *ᵥ w))]
  · obtain ⟨w, hw⟩ := h₄
    exact real_regular_pencil_rank_le_five_of_cyclic C w hw
  push Not at h₄
  by_cases h₃ : ∃ w, LinearIndependent ℝ ![w, C *ᵥ w, C *ᵥ (C *ᵥ w)]
  · obtain ⟨w, hw⟩ := h₃
    exact regular_rank_of_krylov_three C w hw (h₄ w)
  push Not at h₃
  obtain ⟨a, b, hab⟩ := exists_quad_eq_of_no_krylov3 C h₃
  let μ := b / 2
  have hD : (C - μ • 1) * (C - μ • 1) = (a + μ ^ 2) • 1 := by
    simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      mul_one, one_mul, smul_smul, hab]
    dsimp [μ]
    module
  rcases lt_trichotomy (a + μ ^ 2) 0 with hneg | hzero | hpos
  · exact False.elim (h ⟨μ, a + μ ^ 2, hD, Or.inl hneg⟩)
  · apply real_regular_pencil_rank_le_five_of_square_zero C μ _ h
    simpa [hzero] using hD
  · exact positive_square_rank C μ (a + μ ^ 2) hD hpos

/-- Normalization by an invertible first slice preserves the rank-five bound. -/
public theorem real_pencil_rank_le_five_of_unit
    (G B : Matrix (Fin 4) (Fin 4) ℝ) (hG : IsUnit G.det)
    (h : ¬ IsExceptionalMatrix (G⁻¹ * B)) :
    HasRankLe (![G, B] : Tensor3 ℝ 4 4 2) 5 := by
  have ht := hasRankLe_mul_left G (real_regular_pencil_rank_le_five (G⁻¹ * B) h)
  convert ht using 1
  funext k
  fin_cases k
  · simp
  · exact (G.mul_nonsing_inv_cancel_left B hG).symm

private def singular_first : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1, 1, 1, 0]

private def singular_block (M : Matrix (Fin 3) (Fin 3) ℝ)
    (c r : Fin 3 → ℝ) (d : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![M 0 0, M 0 1, M 0 2, c 0; M 1 0, M 1 1, M 1 2, c 1;
     M 2 0, M 2 1, M 2 2, c 2; r 0, r 1, r 2, d]

private theorem quartic_zero_coefficients (a b c d : ℝ)
    (h : ∀ t : ℝ, a * t + b * t ^ 2 + c * t ^ 3 + d * t ^ 4 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have h₁ := h 1
  have h₂ := h (-1)
  have h₃ := h 2
  have h₄ := h (-2)
  norm_num at h₁ h₂ h₃ h₄
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

set_option maxHeartbeats 2000000 in
private theorem singular_block_constraints (M : Matrix (Fin 3) (Fin 3) ℝ)
    (c r : Fin 3 → ℝ) (d : ℝ)
    (h : ∀ t : ℝ, (singular_first + t • singular_block M c r d).det = 0) :
    d = 0 ∧ r ⬝ᵥ c = 0 ∧ r ⬝ᵥ (M *ᵥ c) = 0 ∧
      r ⬝ᵥ (M *ᵥ (M *ᵥ c)) = 0 := by
  let tr := M 0 0 + M 1 1 + M 2 2
  let σ := M 0 0 * M 1 1 + M 0 0 * M 2 2 + M 1 1 * M 2 2 -
    M 0 1 * M 1 0 - M 0 2 * M 2 0 - M 1 2 * M 2 1
  have hc := quartic_zero_coefficients d (d * tr - r ⬝ᵥ c)
      (d * σ - tr * (r ⬝ᵥ c) + r ⬝ᵥ (M *ᵥ c))
      (d * M.det - r ⬝ᵥ (M *ᵥ (M *ᵥ c)) + tr * (r ⬝ᵥ (M *ᵥ c)) -
        σ * (r ⬝ᵥ c)) (by
    intro t
    convert h t using 1
    rw [Matrix.det_succ_row_zero (singular_first + t • singular_block M c r d)]
    simp [singular_first, singular_block, tr, σ, Fin.sum_univ_four,
      Matrix.det_fin_three, Fin.succAbove, Matrix.submatrix_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring)
  refine ⟨hc.1, ?_⟩
  have hrc : r ⬝ᵥ c = 0 := by
    have hh := hc.2.1
    rw [hc.1, zero_mul] at hh
    exact neg_eq_zero.mp (by simpa using hh)
  have hmc : r ⬝ᵥ (M *ᵥ c) = 0 := by
    have hh := hc.2.2.1
    simpa only [hc.1, hrc, zero_mul, mul_zero, sub_zero, zero_add] using hh
  refine ⟨hrc, hmc, ?_⟩
  have hh := hc.2.2.2
  simpa only [hc.1, hrc, hmc, zero_mul, mul_zero, sub_zero, add_zero,
    zero_sub, neg_eq_zero] using hh

private theorem singular_zero_column_rank (M : Matrix (Fin 3) (Fin 3) ℝ)
    (r : Fin 3 → ℝ) :
    HasRankLe (![singular_first, singular_block M 0 r 0] : Tensor3 ℝ 4 4 2) 5 := by
  let L : Matrix (Fin 4) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, 0, 1; 0, 0, 0]
  have ht := hasRankLe_add (hasRankLe_mul_right Lᵀ (hasRankLe_mul_left L
    (real_three_by_three_pencil_rank_le_four M)))
    (hasRankLe_rankOne ![0, 0, 0, 1] ![r 0, r 1, r 2, 0] (![0, 1] : Fin 2 → ℝ))
  convert ht using 1
  ext k i j
  simp only [Pi.add_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    rankOne, Matrix.of_apply]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [L, singular_first, singular_block, Fin.sum_univ_three]

private theorem singular_eigenvector_form_rank (lam a b c d e f r s : ℝ)
    (hrow : r ≠ 0 ∨ s ≠ 0) :
    HasRankLe (![singular_first,
      !![lam, a, b, 1; 0, c, d, 0; 0, e, f, 0; 0, r, s, 0]] :
      Tensor3 ℝ 4 4 2) 5 := by
  let L : Matrix (Fin 4) (Fin 3) ℝ := !![0, 0, 0; 1, 0, 0; 0, 1, 0; 0, 0, 1]
  let R : Matrix (Fin 2) (Fin 4) ℝ := !![0, 1, 0, 0; 0, 0, 1, 0]
  have ht := hasRankLe_add (hasRankLe_mul_right R (hasRankLe_mul_left L
    (real_three_by_two_pencil_rank_le_three c d e f r s hrow)))
    (hasRankLe_add (hasRankLe_rankOne ![1, 0, 0, 0] ![1, 0, 0, 0] ![1, lam])
      (hasRankLe_rankOne ![1, 0, 0, 0] ![0, a, b, 1] (![0, 1] : Fin 2 → ℝ)))
  convert ht using 1
  ext k i j
  simp only [Pi.add_apply, Matrix.add_apply, Matrix.mul_apply,
    rankOne, Matrix.of_apply]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [L, R, singular_first, Fin.sum_univ_three, Fin.sum_univ_two]

private theorem singular_krylov_form_rank (a b : ℝ) (v : Fin 3 → ℝ) :
    HasRankLe (![singular_first,
      !![0, a, v 0, 1; 1, b, v 1, 0; 0, 0, v 2, 0; 0, 0, 1, 0]] :
      Tensor3 ℝ 4 4 2) 5 := by
  let L : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0; 0, 0]
  let R : Matrix (Fin 3) (Fin 4) ℝ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1]
  have ht := hasRankLe_add (hasRankLe_mul_right R (hasRankLe_mul_left L
    (hasRankLe_transpose (real_three_by_two_pencil_rank_le_three 0 1 a b 1 0
      (Or.inl one_ne_zero)))))
    (hasRankLe_add (hasRankLe_rankOne ![0, 0, 1, 0] ![0, 0, 1, 0] ![1, 0])
      (hasRankLe_rankOne ![v 0, v 1, v 2, 1] ![0, 0, 1, 0] (![0, 1] : Fin 2 → ℝ)))
  convert ht using 1
  ext k i j
  simp only [Pi.add_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    rankOne, Matrix.of_apply]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [L, R, singular_first, Fin.sum_univ_three, Fin.sum_univ_two]

private def lift_three (P : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ := singular_block P 0 0 1

private theorem lift_three_block_mul (P Q M : Matrix (Fin 3) (Fin 3) ℝ)
    (c r : Fin 3 → ℝ) (d : ℝ) :
    lift_three P * singular_block M c r d * lift_three Q =
      singular_block (P * M * Q) (P *ᵥ c) (r ᵥ* Q) d := by
  ext i j
  simp only [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [lift_three, singular_block, Matrix.mul_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
      Fin.sum_univ_four, Fin.sum_univ_three]

private theorem singular_frame_rank (M P Q : Matrix (Fin 3) (Fin 3) ℝ)
    (c r : Fin 3 → ℝ) (hPQ : P * Q = 1)
    (ht : HasRankLe (![singular_first,
      singular_block (Q * M * P) (Q *ᵥ c) (r ᵥ* P) 0] : Tensor3 ℝ 4 4 2) 5) :
    HasRankLe (![singular_first, singular_block M c r 0] : Tensor3 ℝ 4 4 2) 5 := by
  have hrec : P * (Q * M * P) * Q = M := by
    calc
      _ = (P * Q) * M * (P * Q) := by noncomm_ring
      _ = M := by simp [hPQ]
  have hr := hasRankLe_mul_right (lift_three Q) (hasRankLe_mul_left (lift_three P) ht)
  convert hr using 1
  funext k
  fin_cases k
  · change singular_first = lift_three P * singular_first * lift_three Q
    have he : singular_first = singular_block 1 0 0 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [singular_first, singular_block]
    rw [he, lift_three_block_mul]
    simp [hPQ]
  · change singular_block M c r 0 =
      lift_three P * singular_block (Q * M * P) (Q *ᵥ c) (r ᵥ* P) 0 * lift_three Q
    rw [lift_three_block_mul, hrec, mulVec_mulVec, hPQ, one_mulVec,
      vecMul_vecMul, hPQ, vecMul_one]

private theorem singular_basis_rank (M : Matrix (Fin 3) (Fin 3) ℝ)
    (c r : Fin 3 → ℝ) (b : Basis (Fin 3) ℝ (Fin 3 → ℝ))
    (ht : HasRankLe (![singular_first, singular_block (LinearMap.toMatrix b b M.toLin')
      (fun i => b.repr c i) (fun j => r ⬝ᵥ b j) 0] : Tensor3 ℝ 4 4 2) 5) :
    HasRankLe (![singular_first, singular_block M c r 0] : Tensor3 ℝ 4 4 2) 5 := by
  let b₀ := Pi.basisFun ℝ (Fin 3)
  let P := b₀.toMatrix b
  let Q := b.toMatrix b₀
  have hPQ : P * Q = 1 := b₀.toMatrix_mul_toMatrix_flip b
  apply singular_frame_rank M P Q c r hPQ
  have hM : Q * M * P = LinearMap.toMatrix b b M.toLin' := by
    simpa only [P, Q, b₀, LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin'] using
      basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b b₀ b b₀ M.toLin'
  have hc : Q *ᵥ c = fun i => b.repr c i := by
    ext i
    simpa only [Q, b₀, Matrix.mulVec, dotProduct, Pi.basisFun_repr] using
      congrFun ((Pi.basisFun ℝ (Fin 3)).toMatrix_mulVec_repr b c) i
  have hr : r ᵥ* P = fun j => r ⬝ᵥ b j := by
    ext j
    simp [P, b₀, Module.Basis.toMatrix_apply, Matrix.vecMul, dotProduct]
  simpa only [hM, hc, hr] using ht

private theorem singular_rank_of_eigenvector (M : Matrix (Fin 3) (Fin 3) ℝ)
    (c r : Fin 3 → ℝ) (hc : c ≠ 0) (hr : r ≠ 0) (hrc : r ⬝ᵥ c = 0)
    (hn : ¬ LinearIndependent ℝ ![c, M *ᵥ c]) :
    HasRankLe (![singular_first, singular_block M c r 0] : Tensor3 ℝ 4 4 2) 5 := by
  classical
  have hc' : LinearIndependent ℝ (![c] : Fin 1 → Fin 3 → ℝ) := .of_subsingleton 0 hc
  have hn' : ¬ LinearIndependent ℝ (Fin.snoc ![c] (M *ᵥ c)) := by
    intro hh
    apply hn
    convert hh using 1
    ext i
    fin_cases i <;> rfl
  obtain ⟨a, ha⟩ := dependent_snoc_coefficients _ _ hc' hn'
  have he : M *ᵥ c = a 0 • c := by simpa using ha
  obtain ⟨z, hz⟩ := exists_linearIndependent_snoc_of_lt_finrank hc' (by simp)
  obtain ⟨t, ht⟩ := exists_linearIndependent_snoc_of_lt_finrank hz (by simp)
  have ht' : LinearIndependent ℝ ![c, z, t] := by
    convert ht using 1
    ext i
    fin_cases i <;> rfl
  let b := basisOfPiSpaceOfLinearIndependent ht'
  let K := LinearMap.toMatrix b b M.toLin'
  have hb₀ : M.toLin' (b 0) = a 0 • b 0 := by
    simpa [b, Matrix.toLin'_apply] using he
  have hcol (i : Fin 3) : K i 0 = ![a 0, 0, 0] i := by
    fin_cases i <;> simp [K, LinearMap.toMatrix_apply, hb₀]
  have hcoord (i : Fin 3) : b.repr c i = ![1, 0, 0] i := by
    have hbc : c = b 0 := by simp [b]
    rw [hbc]
    fin_cases i <;> simp
  have hrow₀ : r ⬝ᵥ b 0 = 0 := by simpa [b] using hrc
  have hrow : r ⬝ᵥ b 1 ≠ 0 ∨ r ⬝ᵥ b 2 ≠ 0 := by
    by_contra hh
    push Not at hh
    apply hr
    funext j
    change r j = 0
    have hh' := congrArg (fun v : Fin 3 → ℝ => r ⬝ᵥ v) (b.sum_repr (Pi.single j 1))
    simpa only [Fin.sum_univ_three, dotProduct_add, dotProduct_smul, hrow₀,
      hh.1, hh.2, smul_zero, zero_add, add_zero, dotProduct_single, mul_one] using hh'.symm
  apply singular_basis_rank M c r b
  change HasRankLe (![singular_first, singular_block K _ _ 0] : Tensor3 ℝ 4 4 2) 5
  convert singular_eigenvector_form_rank (a 0) (K 0 1) (K 0 2) (K 1 1) (K 1 2)
    (K 2 1) (K 2 2) (r ⬝ᵥ b 1) (r ⬝ᵥ b 2) hrow using 1
  ext k i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [singular_block, hcol, hcoord, hrow₀]

private theorem singular_rank_of_krylov_pair (M : Matrix (Fin 3) (Fin 3) ℝ)
    (c r : Fin 3 → ℝ) (hr : r ≠ 0)
    (hrc : r ⬝ᵥ c = 0) (hrmc : r ⬝ᵥ (M *ᵥ c) = 0)
    (hrmmc : r ⬝ᵥ (M *ᵥ (M *ᵥ c)) = 0)
    (hw : LinearIndependent ℝ ![c, M *ᵥ c]) :
    HasRankLe (![singular_first, singular_block M c r 0] : Tensor3 ℝ 4 4 2) 5 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, r j ≠ 0 := Function.ne_iff.mp hr
  let z : Fin 3 → ℝ := Pi.single j (r j)⁻¹
  have hrz : r ⬝ᵥ z = 1 := by simp [z, hj]
  have hnz : z ∉ Submodule.span ℝ (Set.range ![c, M *ᵥ c]) := by
    intro hz
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz
    have hh := congrArg (fun v : Fin 3 → ℝ => r ⬝ᵥ v) ha
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      dotProduct_add, dotProduct_smul, hrc, hrmc, hrz, smul_zero, zero_add] at hh
    norm_num at hh
  have hb : LinearIndependent ℝ ![c, M *ᵥ c, z] := by
    convert hw.finSnoc hnz using 1
    ext i
    fin_cases i <;> rfl
  let b := basisOfPiSpaceOfLinearIndependent hb
  let a := b.repr (M *ᵥ b 1)
  let v := b.repr (M *ᵥ b 2)
  have hrow₀ : r ⬝ᵥ b 0 = 0 := by simpa [b] using hrc
  have hrow₁ : r ⬝ᵥ b 1 = 0 := by simpa [b] using hrmc
  have hrow₂ : r ⬝ᵥ b 2 = 1 := by simpa [b] using hrz
  have hrepr (u : Fin 3 → ℝ) : b.repr u 2 = r ⬝ᵥ u := by
    have hh := congrArg (fun v : Fin 3 → ℝ => r ⬝ᵥ v) (b.sum_repr u)
    simpa only [Fin.sum_univ_three, dotProduct_add, dotProduct_smul,
      hrow₀, hrow₁, hrow₂, smul_zero, zero_add, smul_eq_mul, mul_one, mul_zero] using hh
  have ha₂ : b.repr (M *ᵥ b 1) 2 = 0 := by
    rw [hrepr]
    simpa [b] using hrmmc
  have hM : LinearMap.toMatrix b b M.toLin' =
      !![0, a 0, v 0; 1, a 1, v 1; 0, 0, v 2] := by
    have hb₀ : M.toLin' (b 0) = b 1 := by simp [b, Matrix.toLin'_apply]
    ext i j
    fin_cases j <;> fin_cases i <;>
      simp [a, v, LinearMap.toMatrix_apply, hb₀, Matrix.toLin'_apply, ha₂]
  have hcoord (i : Fin 3) : b.repr c i = ![1, 0, 0] i := by
    have hbc : c = b 0 := by simp [b]
    rw [hbc]
    fin_cases i <;> simp
  apply singular_basis_rank M c r b
  convert singular_krylov_form_rank (a 0) (a 1) v using 1
  ext k i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [singular_block, hM, hcoord, hrow₀, hrow₁, hrow₂]

private theorem singular_normalized_rank (B : Matrix (Fin 4) (Fin 4) ℝ)
    (hsing : ∀ t : ℝ, (singular_first + t • B).det = 0) :
    HasRankLe (![singular_first, B] : Tensor3 ℝ 4 4 2) 5 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := B.submatrix Fin.castSucc Fin.castSucc
  let c : Fin 3 → ℝ := fun i => B i.castSucc 3
  let r : Fin 3 → ℝ := fun j => B 3 j.castSucc
  have hB : B = singular_block M c r (B 3 3) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨hd, hrc, hrmc, hrmmc⟩ := singular_block_constraints M c r (B 3 3)
    (by simpa only [← hB] using hsing)
  rw [hB, hd]
  by_cases hc : c = 0
  · simpa only [hc] using singular_zero_column_rank M r
  by_cases hr : r = 0
  · have ht := hasRankLe_transpose (singular_zero_column_rank Mᵀ c)
    convert ht using 1
    ext k i j
    simp only [Matrix.transpose_apply]
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [singular_first, singular_block, hr]
  by_cases hw : LinearIndependent ℝ ![c, M *ᵥ c]
  · exact singular_rank_of_krylov_pair M c r hr hrc hrmc hrmmc hw
  · exact singular_rank_of_eigenvector M c r hc hr hrc hw

private theorem pencil_submatrix_rank {m n m' n' p r : ℕ}
    (f : Fin m' → Fin m) (g : Fin n' → Fin n)
    {T : Tensor3 ℝ m n p} (ht : HasRankLe T r) :
    HasRankLe (fun k => (T k).submatrix f g) r := by
  obtain ⟨u, v, w, h⟩ := ht
  exact ⟨fun l i => u l (f i), fun l j => v l (g j), w, fun k i j => h k (f i) (g j)⟩

private theorem singular_rank_three (A B : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : finrank ℝ (LinearMap.range A.toLin') = 3)
    (hsing : ∀ s t : ℝ, (s • A + t • B).det = 0) :
    HasRankLe (![A, B] : Tensor3 ℝ 4 4 2) 5 := by
  classical
  have hArank : A.rank = 3 := by
    rw [Matrix.rank_eq_finrank_range_toLin A (Pi.basisFun ℝ (Fin 4))
      (Pi.basisFun ℝ (Fin 4)), Matrix.toLin_eq_toLin']
    exact hA
  have hex := Matrix.exists_rank_normal_form A
  rw [hArank] at hex
  obtain ⟨V, U, e, hV, hU, hform⟩ := hex
  change Fin 4 ≃ Fin 3 ⊕ Fin 1 at e
  change V * A * U = (Matrix.fromBlocks
    (1 : Matrix (Fin 3) (Fin 3) ℝ) (0 : Matrix (Fin 3) (Fin 1) ℝ)
    (0 : Matrix (Fin 1) (Fin 3) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ)).submatrix e e at hform
  let p : Fin 4 ≃ Fin 4 := e.trans finSumFinEquiv
  let B' := (V * B * U).submatrix p.symm p.symm
  have hp (i : Fin 4) : e (p.symm i) =
      (finSumFinEquiv : Fin 3 ⊕ Fin 1 ≃ Fin 4).symm i := by
    change e (e.symm _) = _
    exact e.apply_symm_apply _
  have hfirst : (V * A * U).submatrix p.symm p.symm = singular_first := by
    rw [hform]
    ext i j
    simp only [Matrix.submatrix_apply, hp]
    fin_cases i <;> fin_cases j <;>
      norm_num [singular_first, Matrix.fromBlocks, finSumFinEquiv, Fin.addCases,
        Matrix.of_apply, Matrix.one_apply, Fin.ext_iff]
  have ht := singular_normalized_rank B' (by
    intro t
    have hm : singular_first + t • B' =
        (V * (A + t • B) * U).submatrix p.symm p.symm := by
      rw [← hfirst]
      ext i j
      simp only [B', mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply]
    rw [hm, Matrix.det_submatrix_equiv_self, Matrix.det_mul, Matrix.det_mul]
    have hh : (A + t • B).det = 0 := by simpa using hsing 1 t
    simp only [hh, mul_zero, zero_mul])
  have ht' : HasRankLe (![V * A * U, V * B * U] : Tensor3 ℝ 4 4 2) 5 := by
    convert pencil_submatrix_rank p p ht using 1
    ext k i j
    fin_cases k <;> simp [← hfirst, B', Matrix.submatrix_apply]
  have hVdet := (Matrix.isUnit_iff_isUnit_det V).mp hV
  have hUdet := (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hh := hasRankLe_mul_right U⁻¹ (hasRankLe_mul_left V⁻¹ ht')
  convert hh using 1
  funext k
  fin_cases k <;>
    simp [← Matrix.mul_assoc, V.nonsing_inv_mul hVdet]
  all_goals rw [Matrix.mul_assoc, U.mul_nonsing_inv hUdet, Matrix.mul_one]

private theorem singular_finrank_le_three (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hdet : A.det = 0) : finrank ℝ (LinearMap.range A.toLin') ≤ 3 := by
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hk : LinearMap.ker A.toLin' ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨v, hAv, hv⟩
  have hpos := Submodule.one_le_finrank_iff.mpr hk
  have hdim := A.toLin'.finrank_range_add_finrank_ker
  simp only [Module.finrank_pi, Fintype.card_fin] at hdim
  omega

/-- A real four-by-four pencil consisting entirely of singular matrices has rank at most five. -/
public theorem real_singular_pencil_rank_le_five
    (A B : Matrix (Fin 4) (Fin 4) ℝ)
    (hsing : ∀ s t : ℝ, (s • A + t • B).det = 0) :
    HasRankLe (![A, B] : Tensor3 ℝ 4 4 2) 5 := by
  have hA₃ := singular_finrank_le_three A (by simpa using hsing 1 0)
  have hB₃ := singular_finrank_le_three B (by simpa using hsing 0 1)
  by_cases hA : finrank ℝ (LinearMap.range A.toLin') ≤ 2
  · by_cases hB : finrank ℝ (LinearMap.range B.toLin') ≤ 2
    · have ht := hasRankLe_add (scalar_matrix_rank A (![1, 0] : Fin 2 → ℝ))
        (scalar_matrix_rank B (![0, 1] : Fin 2 → ℝ))
      apply hasRankLe_mono _ (show finrank ℝ (LinearMap.range A.toLin') +
        finrank ℝ (LinearMap.range B.toLin') ≤ 5 by omega)
      convert ht using 1
      funext k
      fin_cases k <;> simp
    · have ht := singular_rank_three B A (by omega) (fun s t => by
        simpa only [add_comm] using hsing t s)
      have hh := hasRankLe_slice_map (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) ht
      convert hh using 1
      funext k
      fin_cases k <;> simp [Fin.sum_univ_two]
  · exact singular_rank_three A B (by omega) hsing

/-- A real four-by-four pencil has rank at most five whenever its regular
normalizations avoid the exceptional quadratic types. -/
public theorem real_pencil_rank_le_five
    (A B : Matrix (Fin 4) (Fin 4) ℝ)
    (h : ∀ s t s' t' : ℝ,
      IsUnit (s • A + t • B).det → s * t' - t * s' ≠ 0 →
      ¬ IsExceptionalMatrix ((s • A + t • B)⁻¹ * (s' • A + t' • B))) :
    HasRankLe (![A, B] : Tensor3 ℝ 4 4 2) 5 := by
  classical
  by_cases hsing : ∀ s t : ℝ, (s • A + t • B).det = 0
  · exact real_singular_pencil_rank_le_five A B hsing
  push Not at hsing
  obtain ⟨s, t, hunit⟩ := hsing
  let G := s • A + t • B
  have hG : IsUnit G.det := isUnit_iff_ne_zero.mpr hunit
  have hst : s * s + t * t ≠ 0 := by
    intro hz
    have hs : s = 0 := by nlinarith [sq_nonneg s, sq_nonneg t]
    have ht : t = 0 := by nlinarith [sq_nonneg s, sq_nonneg t]
    exact hunit (by simp [hs, ht])
  have ht := real_pencil_rank_le_five_of_unit G ((-t) • A + s • B) hG
    (h s t (-t) s hG (by simpa only [mul_neg, sub_neg_eq_add] using hst))
  let R : Matrix (Fin 2) (Fin 2) ℝ := (s * s + t * t)⁻¹ • !![s, -t; t, s]
  have hr := hasRankLe_slice_map R ht
  convert hr using 1
  ext k i j
  simp only [Fin.sum_univ_two]
  fin_cases k
  · change A i j = ((s * s + t * t)⁻¹ * s) * (s * A i j + t * B i j) +
      ((s * s + t * t)⁻¹ * -t) * (-t * A i j + s * B i j)
    calc
      A i j = (s * s + t * t) * (s * s + t * t)⁻¹ * A i j := by
        rw [mul_inv_cancel₀ hst, one_mul]
      _ = _ := by ring
  · change B i j = ((s * s + t * t)⁻¹ * t) * (s * A i j + t * B i j) +
      ((s * s + t * t)⁻¹ * s) * (-t * A i j + s * B i j)
    calc
      B i j = (s * s + t * t) * (s * s + t * t)⁻¹ * B i j := by
        rw [mul_inv_cancel₀ hst, one_mul]
      _ = _ := by ring

end Maxrank444.Real
