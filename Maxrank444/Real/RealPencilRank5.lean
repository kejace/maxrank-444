module

public import Maxrank444.Foundations.TensorRank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# Real matrix pencils and exceptional rank-one perturbations

The exceptional rank-one escape and its range/kernel consequence are proved
without trace or characteristic-polynomial arguments. The pencil constructions
cover diagonalizations, cyclic matrices, square-zero nonexceptional shifts, and
the rectangular rank-three reduction. The general regular and singular
four-by-four classifications are not supplied here.
-/

namespace Maxrank444.Real

open Matrix

/-- A pencil with a supplied real diagonalization uses one term per column. -/
public theorem real_identity_pencil_rank_of_diagonalization {n : ℕ}
    (D S V : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (hSV : S * V = 1) (hD : D * S = S * diagonal d) :
    HasRankLe (![(1 : Matrix (Fin n) (Fin n) ℝ), D] : Tensor3 ℝ n n 2) n := by
  have hrec : D = S * diagonal d * V := by
    calc
      D = D * (S * V) := by rw [hSV, mul_one]
      _ = S * diagonal d * V := by rw [← mul_assoc, hD]
  have hr := hasRankLe_mul_right V (hasRankLe_mul_left S
    (hasRankLe_of_diag (![fun _ : Fin n => (1 : ℝ), d] : Fin 2 → Fin n → ℝ)))
  convert hr using 1
  funext k
  fin_cases k
  · simp [hSV]
  · exact hrec

/-- Adding an outer product to a real diagonalizable pencil costs one term. -/
public theorem real_identity_pencil_rank_of_rankOne_diagonalization {n : ℕ}
    (C D S V : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (u v : Fin n → ℝ) (hSV : S * V = 1)
    (hD : D * S = S * diagonal d)
    (hC : C = D + Matrix.of (fun i j => u i * v j)) :
    HasRankLe (![(1 : Matrix (Fin n) (Fin n) ℝ), C] : Tensor3 ℝ n n 2) (n + 1) := by
  have hr := hasRankLe_add (real_identity_pencil_rank_of_diagonalization D S V d hSV hD)
    (hasRankLe_rankOne u v (![0, 1] : Fin 2 → ℝ))
  convert hr using 1
  funext k i j
  fin_cases k
  · simp [rankOne]
  · change C i j = D i j + u i * v j * 1
    simp only [hC, Matrix.add_apply, Matrix.of_apply, mul_one]

/-- Prescribing the four roots `1, 2, 3, 4` changes only the last column. -/
public theorem real_companion_four_pencil_rank_le_five (a : Fin 4 → ℝ) :
    HasRankLe (![(1 : Matrix (Fin 4) (Fin 4) ℝ),
      !![0, 0, 0, a 0; 1, 0, 0, a 1; 0, 1, 0, a 2; 0, 0, 1, a 3]] :
        Tensor3 ℝ 4 4 2) 5 := by
  let K (b : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
    !![0, 0, 0, b 0; 1, 0, 0, b 1; 0, 1, 0, b 2; 0, 0, 1, b 3]
  let b : Fin 4 → ℝ := ![-24, 50, -35, 10]
  let S : Matrix (Fin 4) (Fin 4) ℝ :=
    (1 / 6 : ℝ) • !![24, -36, 24, -6; -26, 57, -42, 11;
      9, -24, 21, -6; -1, 3, -3, 1]
  let V : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, 1, 1, 1; 1, 2, 4, 8; 1, 3, 9, 27; 1, 4, 16, 64]
  have hSV : S * V = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [S, V, Matrix.mul_apply, Fin.sum_univ_four]
  have hK : K b * S = S * diagonal ![1, 2, 3, 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [K, b, S, Matrix.mul_apply, Fin.sum_univ_four]
  apply real_identity_pencil_rank_of_rankOne_diagonalization (K a) (K b) S V
    ![1, 2, 3, 4] (a - b) (Pi.single 3 1) hSV hK
  ext i j
  fin_cases i <;> fin_cases j <;> simp [K, b]

/-- The full Krylov-basis branch of the regular pencil theorem. -/
public theorem real_regular_pencil_rank_le_five_of_cyclic
    (C : Matrix (Fin 4) (Fin 4) ℝ) (w : Fin 4 → ℝ)
    (hli : LinearIndependent ℝ ![w, C *ᵥ w, C *ᵥ (C *ᵥ w),
      C *ᵥ (C *ᵥ (C *ᵥ w))]) :
    HasRankLe (![(1 : Matrix (Fin 4) (Fin 4) ℝ), C] : Tensor3 ℝ 4 4 2) 5 := by
  classical
  let b := basisOfPiSpaceOfLinearIndependent hli
  let a := b.repr (C *ᵥ b 3)
  let K : Matrix (Fin 4) (Fin 4) ℝ :=
    !![0, 0, 0, a 0; 1, 0, 0, a 1; 0, 1, 0, a 2; 0, 0, 1, a 3]
  have hb₀ : C.toLin' (b 0) = b 1 := by simp [b, Matrix.toLin'_apply]
  have hb₁ : C.toLin' (b 1) = b 2 := by simp [b, Matrix.toLin'_apply]
  have hb₂ : C.toLin' (b 2) = b 3 := by simp [b, Matrix.toLin'_apply]
  have hK : LinearMap.toMatrix b b C.toLin' = K := by
    ext i j
    fin_cases j <;> fin_cases i <;>
      simp [K, a, LinearMap.toMatrix_apply, hb₀, hb₁, hb₂, Matrix.toLin'_apply]
  let b₀ := Pi.basisFun ℝ (Fin 4)
  have hSV : b₀.toMatrix b * b.toMatrix b₀ = 1 := b₀.toMatrix_mul_toMatrix_flip b
  have hrec : C = b₀.toMatrix b * K * b.toMatrix b₀ := by
    rw [← hK, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
    exact (LinearMap.toMatrix'_toLin' C).symm
  have hr := hasRankLe_mul_right (b.toMatrix b₀)
    (hasRankLe_mul_left (b₀.toMatrix b) (real_companion_four_pencil_rank_le_five a))
  convert hr using 1
  funext k
  fin_cases k
  · change (1 : Matrix (Fin 4) (Fin 4) ℝ) = b₀.toMatrix b * 1 * b.toMatrix b₀
    rw [Matrix.mul_one, hSV]
  · exact hrec

/-- A uniform three-term certificate for the normalized rectangular pencil. -/
public theorem real_three_by_two_normalized_rank_le_three (a b c d : ℝ) :
    HasRankLe (![!![1, 0; 0, 1; 0, 0], !![a, b; c, d; 0, 1]] :
      Tensor3 ℝ 3 2 2) 3 := by
  refine ⟨![![1, -1, 0], ![0, 1, 0], ![b, d - a - c, 1]],
    ![![1, 0], ![1, 1], ![0, 1]],
    ![![1, a], ![1, a + c], ![0, 1]], ?_⟩
  intro k i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three]

private theorem three_by_two_rank_of_last_ne_zero (a b c d r s : ℝ) (hs : s ≠ 0) :
    HasRankLe (![!![1, 0; 0, 1; 0, 0], !![a, b; c, d; r, s]] :
      Tensor3 ℝ 3 2 2) 3 := by
  let P : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; -r / s, 1 / s, 0; 0, 0, 1]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; r, s]
  have hr := hasRankLe_mul_right Q (hasRankLe_mul_left P
    (real_three_by_two_normalized_rank_le_three
      (a - b * r / s) (b / s)
      (r * a + s * c - (r * b + s * d) * r / s) ((r * b + s * d) / s)))
  convert hr using 1
  funext k i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals field_simp
  all_goals ring

/-- A nonzero bottom row gives the rectangular rank-three pencil bound. -/
public theorem real_three_by_two_pencil_rank_le_three (a b c d r s : ℝ)
    (hrow : r ≠ 0 ∨ s ≠ 0) :
    HasRankLe (![!![1, 0; 0, 1; 0, 0], !![a, b; c, d; r, s]] :
      Tensor3 ℝ 3 2 2) 3 := by
  rcases hrow with hr | hs
  · let P : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 0; 0, 0, 1]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    have ht := hasRankLe_mul_right Q (hasRankLe_mul_left P
      (three_by_two_rank_of_last_ne_zero d c b a s r hr))
    convert ht using 1
    funext k i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two]
  · exact three_by_two_rank_of_last_ne_zero a b c d r s hs

/-- The two exceptional real quadratic types, allowing scalar translations. -/
@[expose] public def IsExceptionalMatrix (C : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∃ μ lam : ℝ,
    let C₀ := C - μ • (1 : Matrix (Fin 4) (Fin 4) ℝ)
    C₀ * C₀ = lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) ∧
    (lam < 0 ∨ (lam = 0 ∧ ¬ ∃ u v : Fin 4 → ℝ,
      C₀ = Matrix.of (fun i j => u i * v j)))

/-- The nonexceptional square-zero branch needs four diagonal terms and one
outer-product term. -/
public theorem real_regular_pencil_rank_le_five_of_square_zero
    (C : Matrix (Fin 4) (Fin 4) ℝ) (μ : ℝ)
    (hD : (C - μ • 1) * (C - μ • 1) = 0) (h : ¬ IsExceptionalMatrix C) :
    HasRankLe (![(1 : Matrix (Fin 4) (Fin 4) ℝ), C] : Tensor3 ℝ 4 4 2) 5 := by
  have hr : ∃ u v : Fin 4 → ℝ, C - μ • 1 = Matrix.of (fun i j => u i * v j) := by
    by_contra hn
    exact h ⟨μ, 0, by simpa using hD, Or.inr ⟨rfl, hn⟩⟩
  obtain ⟨u, v, huv⟩ := hr
  apply real_identity_pencil_rank_of_rankOne_diagonalization C (μ • 1) 1 1
    (fun _ => μ) u v (by simp) (by simp [Matrix.smul_one_eq_diagonal])
  exact (sub_eq_iff_eq_add.mp huv).trans (add_comm _ _)

private theorem common_annihilator
    (D : Matrix (Fin 4) (Fin 4) ℝ) (y : Fin 4 → ℝ) :
    ∃ z : Fin 4 → ℝ, z ≠ 0 ∧ dotProduct y z = 0 ∧
      dotProduct y (D *ᵥ z) = 0 := by
  let F : Matrix (Fin 2) (Fin 4) ℝ := ![y, y ᵥ* D]
  have hk : LinearMap.ker F.toLin' ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨z, hz, hnz⟩ := (Submodule.ne_bot_iff _).mp hk
  have he : F *ᵥ z = 0 := hz
  refine ⟨z, hnz, ?_, ?_⟩
  · exact congrFun he 0
  · have h := congrFun he 1
    change (y ᵥ* D) ⬝ᵥ z = 0 at h
    simpa only [dotProduct_mulVec] using h

private theorem nonpositive_square_eigen
    (D : Matrix (Fin 4) (Fin 4) ℝ) (lam a : ℝ)
    (hD : D * D = lam • 1) (hlam : lam ≤ 0)
    (v : Fin 4 → ℝ) (hv : v ≠ 0) (he : D *ᵥ v = a • v) :
    lam = 0 ∧ a = 0 := by
  have hs : lam • v = (a * a) • v := by
    calc
      lam • v = (D * D) *ᵥ v := by rw [hD, smul_mulVec, one_mulVec]
      _ = D *ᵥ (D *ᵥ v) := (mulVec_mulVec _ _ _).symm
      _ = (a * a) • v := by rw [he, mulVec_smul, he, smul_smul]
  have h := smul_left_injective ℝ hv hs
  constructor <;> nlinarith [sq_nonneg a]

private theorem nonpositive_square_shift
    (D R : Matrix (Fin 4) (Fin 4) ℝ) (lam t δ κ : ℝ)
    (hD : D * D = lam • 1) (hlam : lam ≤ 0) (hκ : κ ≤ 0)
    (v : Fin 4 → ℝ) (hv : v ≠ 0)
    (hRv : R *ᵥ v = 0) (hRDv : R *ᵥ (D *ᵥ v) = 0)
    (hE : (D + t • R - δ • 1) * (D + t • R - δ • 1) = κ • 1) :
    δ = 0 := by
  have he := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M *ᵥ v) hE
  simp only [← mulVec_mulVec, sub_mulVec, add_mulVec, smul_mulVec,
    one_mulVec, mulVec_sub, mulVec_smul, hRv, hRDv,
    smul_zero, add_zero] at he
  rw [mulVec_mulVec, hD, smul_mulVec, one_mulVec] at he
  by_contra hδ
  have hδ' : 2 * δ ≠ 0 := mul_ne_zero (by norm_num) hδ
  let a := (lam + δ * δ - κ) / (2 * δ)
  have hDv : D *ᵥ v = a • v := by
    ext i
    have hi := congrFun he i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    dsimp [a]
    rw [div_mul_eq_mul_div, eq_div_iff hδ']
    nlinarith [hi]
  obtain ⟨hlam0, ha0⟩ := nonpositive_square_eigen D lam a hD hlam v hv hDv
  have hDv0 : D *ᵥ v = 0 := by simpa [ha0] using hDv
  simp only [hlam0, zero_smul, hDv0, smul_zero, sub_zero, zero_sub,
    smul_neg, smul_smul, neg_neg] at he
  have hkδ : δ * δ = κ := smul_left_injective ℝ hv he
  exact hδ (by nlinarith [sq_nonneg δ])

private theorem exceptional_perturbation_square
    (C : Matrix (Fin 4) (Fin 4) ℝ) (x y : Fin 4 → ℝ)
    (μ lam : ℝ)
    (hD : (C - μ • 1) * (C - μ • 1) = lam • 1) (hlam : lam ≤ 0)
    (hall : ∀ t : ℝ, IsExceptionalMatrix (C + t • vecMulVec x y)) :
    ∀ t : ℝ, (C - μ • 1 + t • vecMulVec x y) *
      (C - μ • 1 + t • vecMulVec x y) = lam • 1 := by
  let D := C - μ • 1
  let R := vecMulVec x y
  obtain ⟨v, hv, hyv, hyDv⟩ := common_annihilator D y
  have hRv : R *ᵥ v = 0 := by simp [R, vecMulVec_mulVec, hyv]
  have hRDv : R *ᵥ (D *ᵥ v) = 0 := by
    change vecMulVec x y *ᵥ (D *ᵥ v) = 0
    rw [vecMulVec_mulVec, hyDv]
    simp
  intro t
  obtain ⟨ν, κ, hE, hκ⟩ := hall t
  have hκ0 : κ ≤ 0 := by rcases hκ with h | ⟨h, _⟩ <;> linarith
  have hid : D + t • R - (ν - μ) • 1 = C + t • R - ν • 1 := by
    dsimp [D]
    module
  have hE' : (D + t • R - (ν - μ) • 1) *
      (D + t • R - (ν - μ) • 1) = κ • 1 := by rw [hid]; exact hE
  have hshift := nonpositive_square_shift D R lam t (ν - μ) κ hD hlam hκ0
    v hv hRv hRDv hE'
  simp only [hshift, zero_smul, sub_zero] at hE'
  have he := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M *ᵥ v) hE'
  simp only [← mulVec_mulVec, add_mulVec, smul_mulVec,
    hRv, hRDv, smul_zero, add_zero] at he
  rw [mulVec_mulVec, hD, smul_mulVec, one_mulVec] at he
  have heκ : lam = κ := smul_left_injective ℝ hv he
  exact heκ ▸ hE'

/-- If every rank-one perturbation remains exceptional, its left factor is
annihilated by the centered square-zero matrix. -/
public theorem exceptional_rankOne_perturbation_eigen
    (C : Matrix (Fin 4) (Fin 4) ℝ) (x y : Fin 4 → ℝ)
    (hx : x ≠ 0) (hy : y ≠ 0)
    (hC : IsExceptionalMatrix C)
    (hall : ∀ t : ℝ, IsExceptionalMatrix (C + t • Matrix.of (fun i j => x i * y j))) :
    ∃ μ : ℝ,
      let C₀ := C - μ • (1 : Matrix (Fin 4) (Fin 4) ℝ)
      C₀ * C₀ = 0 ∧
      (¬ ∃ u v : Fin 4 → ℝ, C₀ = Matrix.of (fun i j => u i * v j)) ∧
      C₀ *ᵥ x = 0 := by
  obtain ⟨μ, lam, hD, htype⟩ := hC
  have hlam : lam ≤ 0 := by rcases htype with h | ⟨h, _⟩ <;> linarith
  let D := C - μ • (1 : Matrix (Fin 4) (Fin 4) ℝ)
  let R := vecMulVec x y
  have hs := exceptional_perturbation_square C x y μ lam hD hlam hall
  have hp : (D + R) * (D + R) = lam • 1 := by simpa only [one_smul] using hs 1
  have hm : (D - R) * (D - R) = lam • 1 := by
    simpa only [neg_one_smul, ← sub_eq_add_neg] using hs (-1)
  have hanti : D * R + R * D = 0 := by
    ext i j
    have hpij := congrFun (congrFun hp i) j
    have hmij := congrFun (congrFun hm i) j
    simp only [mul_add, add_mul, mul_sub, sub_mul] at hpij hmij
    change (D * D) i j + (R * D) i j + ((D * R) i j + (R * R) i j) = _ at hpij
    change (D * D) i j - (R * D) i j - ((D * R) i j - (R * R) i j) = _ at hmij
    change (D * R) i j + (R * D) i j = 0
    linarith
  obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := Function.ne_iff.mp hy
  let a := -(y ᵥ* D) j / y j
  have hDx : D *ᵥ x = a • x := by
    ext i
    have hij := congrFun (congrFun hanti i) j
    change (D * vecMulVec x y + vecMulVec x y * D) i j = 0 at hij
    rw [mul_vecMulVec, vecMulVec_mul] at hij
    change (D *ᵥ x) i * y j + x i * (y ᵥ* D) j = 0 at hij
    change (D *ᵥ x) i = a * x i
    dsimp [a]
    rw [div_mul_eq_mul_div, eq_div_iff hj]
    nlinarith [hij]
  obtain ⟨hlam0, ha0⟩ := nonpositive_square_eigen D lam a hD hlam x hx hDx
  refine ⟨μ, ?_, ?_, ?_⟩
  · simpa only [hlam0, zero_smul] using hD
  · rcases htype with h | ⟨_, h⟩
    · exact False.elim (by linarith)
    · exact h
  · simpa only [ha0, zero_smul] using hDx

private theorem outer_product_of_range_finrank_le_one
    (D : Matrix (Fin 4) (Fin 4) ℝ)
    (hD : Module.finrank ℝ (LinearMap.range D.toLin') ≤ 1) :
    ∃ u v : Fin 4 → ℝ, D = Matrix.of (fun i j => u i * v j) := by
  classical
  let S := LinearMap.range D.toLin'
  obtain ⟨u, hu⟩ := finrank_le_one_iff.mp hD
  let col (j : Fin 4) : S := ⟨D.toLin' (Pi.single j 1), ⟨_, rfl⟩⟩
  choose v hv using fun j => hu (col j)
  refine ⟨u.val, v, ?_⟩
  ext i j
  have h := congrArg (fun z : S => z.val i) (hv j)
  simpa [col, Matrix.toLin'_apply, mulVec_single_one, mul_comm] using h.symm

/-- A square-zero real four-by-four matrix that is not an outer product has
the same two-dimensional range and kernel. -/
public theorem square_zero_not_rankOne_range_eq_ker
    (D : Matrix (Fin 4) (Fin 4) ℝ) (hD : D * D = 0)
    (hnot : ¬ ∃ u v : Fin 4 → ℝ, D = Matrix.of (fun i j => u i * v j)) :
    LinearMap.range D.toLin' = LinearMap.ker D.toLin' ∧
      Module.finrank ℝ (LinearMap.range D.toLin') = 2 ∧
      Module.finrank ℝ (LinearMap.ker D.toLin') = 2 := by
  have hle : LinearMap.range D.toLin' ≤ LinearMap.ker D.toLin' := by
    rintro _ ⟨v, rfl⟩
    change D *ᵥ (D *ᵥ v) = 0
    rw [mulVec_mulVec, hD, zero_mulVec]
  have hsum := D.toLin'.finrank_range_add_finrank_ker
  have hdim := Submodule.finrank_mono hle
  have hlarge : ¬ Module.finrank ℝ (LinearMap.range D.toLin') ≤ 1 :=
    fun h => hnot (outer_product_of_range_finrank_le_one D h)
  have hr : Module.finrank ℝ (LinearMap.range D.toLin') = 2 := by
    simp only [Module.finrank_pi, Fintype.card_fin] at hsum
    omega
  have hk : Module.finrank ℝ (LinearMap.ker D.toLin') = 2 := by
    simp only [Module.finrank_pi, Fintype.card_fin] at hsum
    omega
  exact ⟨Submodule.eq_of_le_of_finrank_le hle (by omega), hr, hk⟩

end Maxrank444.Real
