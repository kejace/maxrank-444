module

public import Maxrank444.Foundations.TensorRank
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Tactic.FinCases

/-!
# Diagonalizable pencils and diagonal perturbations

The diagonal perturbation argument is Lemma 3.1 of `references/OMR2026/PROOF.md`.
The resulting eight-term decomposition is Lemma D of `docs/research/step0_audit.md`.
We use a polynomial adjugate family and a resultant to keep the perturbation argument algebraic.
-/

@[expose] public section

namespace Maxrank444

open scoped BigOperators Polynomial

/-- A common left and right factor of diagonal slices gives an explicit rank bound. -/
theorem hasRankLe_diagonal_factors {K : Type*} [CommRing K] {m p : ℕ}
    (U V : Matrix (Fin m) (Fin m) K) (d : Fin p → Fin m → K) :
    HasRankLe (fun k ↦ U * Matrix.diagonal (d k) * V) m :=
  hasRankLe_mul_right V (hasRankLe_mul_left U (hasRankLe_of_diag d))

/-- In particular, a simultaneously diagonalizable four-by-four pencil has rank at most four. -/
theorem hasRankLe_pencil_of_diagonal_factors
    (B₁ B₂ U V : Matrix (Fin 4) (Fin 4) ℂ) (d₁ d₂ : Fin 4 → ℂ)
    (h₁ : B₁ = U * Matrix.diagonal d₁ * V)
    (h₂ : B₂ = U * Matrix.diagonal d₂ * V) :
    HasRankLe (fun k : Fin 2 ↦ if k = 0 then B₁ else B₂) 4 := by
  have h := hasRankLe_diagonal_factors U V (fun k : Fin 2 ↦ if k = 0 then d₁ else d₂)
  simpa only [h₁, h₂, apply_ite, ite_mul] using h

private theorem hasRankLe_slice_smul {K : Type*} [CommSemiring K] {m n p r : ℕ}
    {T : Tensor3 K m n p} (h : HasRankLe T r) (a : Fin p → K) :
    HasRankLe (fun k ↦ a k • T k) r := by
  rcases h with ⟨u, v, w, hw⟩
  refine ⟨u, v, fun l k ↦ a k * w l k, ?_⟩
  intro k i j
  change a k * T k i j = _
  rw [hw, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

private theorem diagonal_factors_of_separable
    (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.charpoly.Separable) :
    ∃ S V : Matrix (Fin 4) (Fin 4) ℂ, ∃ d : Fin 4 → ℂ,
      S * V = 1 ∧ A = S * Matrix.diagonal d * V := by
  classical
  have hc : Fintype.card (A.charpoly.rootSet ℂ) = Fintype.card (Fin 4) := by
    rw [Polynomial.card_rootSet_eq_natDegree hA (IsAlgClosed.splits _)]
    simp
  let e : Fin 4 ≃ A.charpoly.rootSet ℂ := (Fintype.equivOfCardEq hc).symm
  let d : Fin 4 → ℂ := fun i ↦ (e i).val
  have hd : Function.Injective d := Subtype.val_injective.comp e.injective
  have he (i : Fin 4) : Module.End.HasEigenvalue A.toLin' (d i) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    simpa [d, Polynomial.IsRoot, Polynomial.aeval_def] using
      Polynomial.aeval_eq_zero_of_mem_rootSet (e i).property
  choose v hv using fun i ↦ (he i).exists_hasEigenvector
  let b := basisOfPiSpaceOfLinearIndependent
    (Module.End.eigenvectors_linearIndependent' A.toLin' d hd v hv)
  have hb (i : Fin 4) : A.toLin' (b i) = d i • b i := by
    simpa [b] using (hv i).apply_eq_smul
  let b₀ := Pi.basisFun ℂ (Fin 4)
  let S := b₀.toMatrix b
  let V := b.toMatrix b₀
  have hSV : S * V = 1 := b₀.toMatrix_mul_toMatrix_flip b
  refine ⟨S, V, d, hSV, ?_⟩
  have hAS : A * S = S * Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal]
    have hij := congrFun (hb j) i
    simpa [S, b₀, Module.Basis.toMatrix_apply, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm] using hij
  calc
    A = A * (S * V) := by rw [hSV, Matrix.mul_one]
    _ = S * Matrix.diagonal d * V := by rw [← Matrix.mul_assoc, hAS]

private theorem eval_charpoly_resultant
    (A : Matrix (Fin 4) (Fin 4) ℂ[X]) (t : ℂ) :
    (Polynomial.evalRingHom t) (A.charpoly.resultant A.charpoly.derivative) =
      ((Polynomial.evalRingHom t).mapMatrix A).charpoly.resultant
        ((Polynomial.evalRingHom t).mapMatrix A).charpoly.derivative := by
  have hmap : (Polynomial.evalRingHom t).mapMatrix A = A.map (Polynomial.evalRingHom t) := rfl
  rw [hmap]
  have h := Polynomial.resultant_map_map A.charpoly A.charpoly.derivative
    A.charpoly.natDegree A.charpoly.derivative.natDegree (Polynomial.evalRingHom t)
  rw [← Polynomial.derivative_map, ← Matrix.charpoly_map] at h
  simpa only [Polynomial.natDegree_derivative, Matrix.charpoly_natDegree_eq_dim] using h.symm

private theorem exists_separable_adjugate_perturbation
    (B₁ B₂ : Matrix (Fin 4) (Fin 4) ℂ) :
    ∃ t : ℂ, t ≠ 0 ∧ (1 + t • B₂).det ≠ 0 ∧
      ((1 + t • B₂).adjugate *
        (Matrix.diagonal (fun i : Fin 4 ↦ (i.val : ℂ) + 1) - t • B₁)).charpoly.Separable := by
  classical
  let d : Fin 4 → ℂ := fun i ↦ (i.val : ℂ) + 1
  let N : Matrix (Fin 4) (Fin 4) ℂ[X] :=
    1 + (Polynomial.X : ℂ[X]) • Polynomial.C.mapMatrix B₂
  let M : Matrix (Fin 4) (Fin 4) ℂ[X] :=
    Polynomial.C.mapMatrix (Matrix.diagonal d) -
      (Polynomial.X : ℂ[X]) • Polynomial.C.mapMatrix B₁
  have hN (t : ℂ) : (Polynomial.evalRingHom t).mapMatrix N = 1 + t • B₂ := by
    ext i j
    simp only [N, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, apply_ite,
      Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_zero]
  have hM (t : ℂ) : (Polynomial.evalRingHom t).mapMatrix M = Matrix.diagonal d - t • B₁ := by
    ext i j
    simp only [M, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, apply_ite,
      Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C]
  let A := N.adjugate * M
  have hA (t : ℂ) : (Polynomial.evalRingHom t).mapMatrix A =
      (1 + t • B₂).adjugate * (Matrix.diagonal d - t • B₁) := by
    rw [show A = N.adjugate * M from rfl, map_mul,
      (Polynomial.evalRingHom t).map_adjugate, hN, hM]
  have hA₀ : (Polynomial.evalRingHom (0 : ℂ)).mapMatrix A = Matrix.diagonal d := by
    simp [hA, Matrix.adjugate_one]
  have hd : Function.Injective d := by
    intro i j hij
    apply Fin.ext
    have hc : (i.val : ℂ) = (j.val : ℂ) := add_right_cancel hij
    exact_mod_cast hc
  have hs : (Matrix.diagonal d).charpoly.Separable := by
    rw [Matrix.charpoly_diagonal, Polynomial.separable_prod_X_sub_C_iff]
    exact hd
  let R := A.charpoly.resultant A.charpoly.derivative
  have hR₀ : (Polynomial.evalRingHom (0 : ℂ)) R ≠ 0 := by
    rw [show R = A.charpoly.resultant A.charpoly.derivative from rfl,
      eval_charpoly_resultant, hA₀]
    exact Polynomial.resultant_ne_zero _ _ hs
  have hR : R ≠ 0 := by
    intro h
    exact hR₀ (by rw [h, map_zero])
  have hdet : N.det ≠ 0 := by
    intro h
    have h₀ := (Polynomial.evalRingHom (0 : ℂ)).map_det N
    rw [h, map_zero, hN] at h₀
    simp at h₀
  have hp : Polynomial.X * N.det * R ≠ 0 :=
    mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero hdet) hR
  obtain ⟨t, ht⟩ : ∃ t : ℂ, (Polynomial.X * N.det * R).eval t ≠ 0 := by
    by_contra! h
    exact hp (Polynomial.funext fun t ↦ by simpa using h t)
  have ht' : t ≠ 0 ∧ (Polynomial.evalRingHom t) N.det ≠ 0 ∧
      (Polynomial.evalRingHom t) R ≠ 0 := by
    simpa only [Polynomial.eval_mul, Polynomial.eval_X, ne_eq, mul_eq_zero,
      not_or, and_assoc, Polynomial.coe_evalRingHom] using ht
  refine ⟨t, ht'.1, ?_, ?_⟩
  · have hdetₜ := (Polynomial.evalRingHom t).map_det N
    rw [hN] at hdetₜ
    exact hdetₜ ▸ ht'.2.1
  · have hres := ht'.2.2
    rw [show R = A.charpoly.resultant A.charpoly.derivative from rfl,
      eval_charpoly_resultant, hA] at hres
    exact (Polynomial.isUnit_resultant_iff_isCoprime (Matrix.charpoly_monic _)).mp
      (isUnit_iff_ne_zero.mpr hres)

/-- Universal diagonal perturbation of a complex four-by-four matrix pencil (Lemma 3.1). -/
theorem exists_diagonal_perturbation_rank_le_four
    (B₁ B₂ : Matrix (Fin 4) (Fin 4) ℂ) :
    ∃ d₁ d₂ : Fin 4 → ℂ,
      HasRankLe (fun k : Fin 2 ↦
        if k = 0 then B₁ - Matrix.diagonal d₁ else B₂ - Matrix.diagonal d₂) 4 := by
  classical
  obtain ⟨t, ht, hdet, hs⟩ := exists_separable_adjugate_perturbation B₁ B₂
  let a : Fin 4 → ℂ := fun i ↦ (i.val : ℂ) + 1
  let N : Matrix (Fin 4) (Fin 4) ℂ := 1 + t • B₂
  let M : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal a - t • B₁
  obtain ⟨S, V, d, hSV, hA⟩ := diagonal_factors_of_separable (N.adjugate * M) hs
  have h := hasRankLe_pencil_of_diagonal_factors (N.adjugate * M) 1 S V d
    (fun _ ↦ 1) hA (by simpa only [Matrix.diagonal_one, Matrix.mul_one] using hSV.symm)
  have hN := hasRankLe_mul_left N h
  have hscaled := hasRankLe_slice_smul hN
    (fun k : Fin 2 ↦ if k = 0 then -(t⁻¹ * N.det⁻¹) else t⁻¹)
  refine ⟨fun i ↦ t⁻¹ * a i, fun _ ↦ -t⁻¹, ?_⟩
  convert hscaled using 1
  funext k
  by_cases hk : k = 0
  · simp only [hk, ite_true]
    rw [← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul,
      smul_smul]
    have hc : -(t⁻¹ * N.det⁻¹) * N.det = -t⁻¹ := by
      simp [show N.det ≠ 0 from hdet]
    rw [hc]
    ext i j
    simp only [M, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> field_simp <;> ring
  · simp only [hk, ite_false, Matrix.mul_one]
    ext i j
    simp only [N, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> field_simp <;> ring

private theorem hasRankLe_pencil_extend
    (A B : Matrix (Fin 4) (Fin 4) ℂ)
    (h : HasRankLe (fun k : Fin 2 ↦ if k = 0 then A else B) 4) :
    HasRankLe (fun k : Fin 4 ↦ if k = 2 then A else if k = 3 then B else 0) 4 := by
  rcases h with ⟨u, v, w, hw⟩
  refine ⟨u, v, fun l k ↦ if k = 2 then w l 0 else if k = 3 then w l 1 else 0, ?_⟩
  intro k i j
  fin_cases k
  · simp
  · simp
  · simpa using hw 0 i j
  · simpa using hw 1 i j

/-- Four slices with the first two diagonal admit an eight-term decomposition. -/
theorem hasRankLe_eight_of_diagonal_first_slices
    (T : Tensor3 ℂ 4 4 4) (d₀ d₁ : Fin 4 → ℂ)
    (h₀ : T 0 = Matrix.diagonal d₀) (h₁ : T 1 = Matrix.diagonal d₁) :
    HasRankLe T 8 := by
  obtain ⟨d₂, d₃, hp⟩ := exists_diagonal_perturbation_rank_le_four (T 2) (T 3)
  have hr := hasRankLe_pencil_extend _ _ hp
  let D : Fin 4 → Fin 4 → ℂ := ![d₀, d₁, d₂, d₃]
  have hd := hasRankLe_of_diag D
  have hsum := hasRankLe_add hr hd
  have hsplit : T =
      (fun k : Fin 4 ↦ if k = 2 then T 2 - Matrix.diagonal d₂
        else if k = 3 then T 3 - Matrix.diagonal d₃ else 0) +
      (fun k ↦ Matrix.diagonal (D k)) := by
    funext k
    fin_cases k <;> simp [D, h₀, h₁]
  rw [hsplit]
  exact hsum

/-- Lemma D: an identity slice and a diagonalizable slice imply tensor rank at most eight.
Repeated eigenvalues are allowed. -/
theorem hasRankLe_eight_of_diagonalizable_regular_pencil
    (T : Tensor3 ℂ 4 4 4) (h₀ : T 0 = 1)
    (h₁ : ∃ S : Matrix (Fin 4) (Fin 4) ℂ, ∃ d : Fin 4 → ℂ,
      IsUnit S.det ∧ T 1 = S * Matrix.diagonal d * S⁻¹) :
    HasRankLe T 8 := by
  obtain ⟨S, d, hS, hd⟩ := h₁
  let B : Tensor3 ℂ 4 4 4 := fun k ↦ S⁻¹ * T k * S
  have hB₀ : B 0 = Matrix.diagonal (fun _ ↦ 1) := by
    simp [B, h₀, Matrix.diagonal_one, Matrix.nonsing_inv_mul _ hS]
  have hB₁ : B 1 = Matrix.diagonal d := by
    change S⁻¹ * T 1 * S = _
    rw [hd, Matrix.mul_assoc S, Matrix.nonsing_inv_mul_cancel_left S _ hS,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul S hS, Matrix.mul_one]
  have hB := hasRankLe_eight_of_diagonal_first_slices B _ _ hB₀ hB₁
  have h := hasRankLe_mul_right S⁻¹ (hasRankLe_mul_left S hB)
  convert h using 1
  funext k
  dsimp only [B]
  simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv S hS, Matrix.one_mul,
    Matrix.mul_nonsing_inv_cancel_right S _ hS]

end Maxrank444
