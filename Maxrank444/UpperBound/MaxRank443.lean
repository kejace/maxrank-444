module

public import Maxrank444.Foundations.TensorRank
public import Maxrank444.UpperBound.DiagonalizablePencil
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Algebra.Module.PID
public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination

/-!
# Slice removal for the complex four-by-four-by-three rank bound

Deleting a frontal slice that is an outer product adds at most one term to an exact tensor
decomposition. The argument works over any commutative semiring and in every mode.

The elementary pencil cases and the assembly of a supplied Schur perturbation are also proved.
The unconditional bound `MaxRankLe ℂ 4 4 3 7` is not proved in this module. Its use in the
rank-one-slice reductions below is an explicit hypothesis. The outstanding steps from §1.1 of
`docs/research/step1_omega_pfaffian.md` are the general regular-pencil construction, the
normal-rank-three singular-pencil construction, the exceptional rank-two-slice reduction,
and existence of the supported diagonal perturbations in the Schur case.
-/

@[expose] public section

namespace Maxrank444

open scoped BigOperators Polynomial

@[elab_as_elim]
private lemma fin2_rec {motive : Fin 2 → Prop} (h0 : motive 0) (h1 : motive 1) : ∀ i, motive i := by
  rintro ⟨_ | _ | n, hn⟩; exacts [h0, h1, by omega]

@[elab_as_elim]
private lemma fin3_rec {motive : Fin 3 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2) :
    ∀ i, motive i := by
  rintro ⟨_ | _ | _ | n, hn⟩; exacts [h0, h1, h2, by omega]

@[elab_as_elim]
private lemma fin4_rec {motive : Fin 4 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2)
    (h3 : motive 3) : ∀ i, motive i := by
  rintro ⟨_ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, by omega]

private lemma fin2_0 {α} (a b : α) : ![a, b] 0 = a := rfl
private lemma fin2_1 {α} (a b : α) : ![a, b] 1 = b := rfl
private lemma fin3_0 {α} (a b c : α) : ![a, b, c] 0 = a := rfl
private lemma fin3_1 {α} (a b c : α) : ![a, b, c] 1 = b := rfl
private lemma fin3_2 {α} (a b c : α) : ![a, b, c] 2 = c := rfl
private lemma fin4_0 {α} (a b c d : α) : ![a, b, c, d] 0 = a := rfl
private lemma fin4_1 {α} (a b c d : α) : ![a, b, c, d] 1 = b := rfl
private lemma fin4_2 {α} (a b c d : α) : ![a, b, c, d] 2 = c := rfl
private lemma fin4_3 {α} (a b c d : α) : ![a, b, c, d] 3 = d := rfl

/-- Multiples of one matrix use at most its ordinary matrix rank many tensor terms. -/
theorem hasRankLe_matrix_smul {K : Type*} [Field K] {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (c : Fin p → K) :
    HasRankLe (fun k ↦ c k • A) A.rank := by
  classical
  let S := Submodule.span K (Set.range A.col)
  let b := Module.finBasis K S
  let x (j : Fin n) : S := ⟨A.col j, Submodule.subset_span ⟨j, rfl⟩⟩
  have hA : A.rank = Module.finrank K S := Matrix.rank_eq_finrank_span_cols A
  rw [hA]
  refine ⟨fun l i ↦ (b l).val i, fun l j ↦ b.repr (x j) l, fun _ ↦ c, ?_⟩
  intro k i j
  have h := congrArg (fun y : S ↦ y.val i) (b.sum_repr (x j))
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at h
  change (∑ l, b.repr (x j) l * (b l).val i) = A i j at h
  change c k * A i j = _
  rw [← h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- A singular square matrix loses at least one ordinary matrix-rank term. -/
theorem matrix_rank_le_of_det_eq_zero {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (hA : A.det = 0) : A.rank ≤ n := by
  by_contra h
  have hfull : A.rank = Fintype.card (Fin (n + 1)) :=
    le_antisymm (Matrix.rank_le_card_width A)
      (by simpa using Nat.succ_le_of_lt (lt_of_not_ge h))
  have hu := Matrix.mulVec_surjective_iff_isUnit.mp
    (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hfull)
  exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp hu)) hA

/-- Matrix rank at most one gives an outer-product factorization, including the zero case. -/
theorem exists_outerProduct_of_matrix_rank_le_one {K : Type*} [Field K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (hA : A.rank ≤ 1) :
    ∃ (u : Fin m → K) (v : Fin n → K), A = Matrix.of (fun i j ↦ u i * v j) := by
  classical
  let S := Submodule.span K (Set.range A.col)
  have hS : Module.finrank K S ≤ 1 := by
    simpa only [Matrix.rank_eq_finrank_span_cols] using hA
  obtain ⟨u, hu⟩ := finrank_le_one_iff.mp hS
  have hcol (j : Fin n) : A.col j ∈ S := Submodule.subset_span ⟨j, rfl⟩
  choose v hv using fun j ↦ hu ⟨A.col j, hcol j⟩
  refine ⟨u.val, v, ?_⟩
  ext i j
  have h := congrArg (fun x : S ↦ x.val i) (hv j)
  simpa [mul_comm] using h.symm

/-- Restoring a last slice given as an outer product costs at most one tensor term. -/
theorem hasRankLe_of_rankOne_last_slice {K : Type*} [CommSemiring K]
    {m n p r : ℕ} (T : Tensor3 K m n (p + 1))
    (u : Fin m → K) (v : Fin n → K)
    (hT : T (Fin.last p) = Matrix.of (fun i j ↦ u i * v j))
    (hrest : HasRankLe (fun k : Fin p ↦ T k.castSucc) r) :
    HasRankLe T (r + 1) := by
  rcases hrest with ⟨a, b, c, hrest⟩
  refine ⟨Fin.lastCases u a, Fin.lastCases v b,
    Fin.lastCases (fun k ↦ if k = Fin.last p then 1 else 0)
      (fun l ↦ Fin.lastCases 0 (c l)), ?_⟩
  intro k i j
  induction k using Fin.lastCases with
  | last => simp [Fin.sum_univ_castSucc, hT]
  | cast k => simpa [Fin.sum_univ_castSucc] using hrest k i j

/-- Restoring a last slice costs at most its ordinary matrix rank. -/
theorem hasRankLe_of_last_slice {K : Type*} [Field K] {m n p r : ℕ}
    (T : Tensor3 K m n (p + 1))
    (hrest : HasRankLe (fun k : Fin p ↦ T k.castSucc) r) :
    HasRankLe T (r + (T (Fin.last p)).rank) := by
  classical
  have hzero : HasRankLe
      (fun k : Fin (p + 1) ↦ Fin.lastCases 0 (fun l ↦ T l.castSucc) k) r := by
    rcases hrest with ⟨a, b, c, hrest⟩
    refine ⟨a, b, fun l ↦ Fin.lastCases 0 (c l), ?_⟩
    intro k i j
    induction k using Fin.lastCases with
    | last => simp
    | cast k => simpa using hrest k i j
  have hlast := hasRankLe_matrix_smul (T (Fin.last p))
    (fun k : Fin (p + 1) ↦ if k = Fin.last p then 1 else 0)
  convert hasRankLe_add hzero hlast using 1
  funext k
  induction k using Fin.lastCases with
  | last => simp
  | cast k => simp

/-- Separate matrix decompositions of two slices give an exact pencil decomposition. -/
theorem hasRankLe_pencil_le_sum_matrix_ranks {K : Type*} [Field K] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) K) :
    HasRankLe (fun k : Fin 2 ↦ if k = 0 then A else B) (A.rank + B.rank) := by
  have hA := hasRankLe_matrix_smul A (fun k : Fin 2 ↦ if k = 0 then 1 else 0)
  have hB := hasRankLe_matrix_smul B (fun k : Fin 2 ↦ if k = 0 then 0 else 1)
  convert hasRankLe_add hA hB using 1
  funext k
  by_cases hk : k = 0 <;> simp [hk]

/-- Over the complex numbers an invertible slice has a singular affine partner. -/
theorem exists_singular_shift_of_regular_matrix
    (A B : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.det ≠ 0) :
    ∃ lam : ℂ, (lam • A - B).det = 0 := by
  obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_root (A⁻¹ * B).charpoly (by simp)
  have hdet : (Matrix.scalar (Fin 4) lam - A⁻¹ * B).det = 0 := by
    simpa only [Polynomial.IsRoot, Matrix.eval_charpoly] using hlam
  have hs : Matrix.scalar (Fin 4) lam = lam • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  have hm : lam • A - B = A * (Matrix.scalar (Fin 4) lam - A⁻¹ * B) := by
    rw [hs, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA), Matrix.one_mul]
  exact ⟨lam, by rw [hm, Matrix.det_mul, hdet, mul_zero]⟩

/-- The elementary seven-term pencil bound, sufficient for dependent triples.
A singular member costs at most three terms, and its partner costs at most four. -/
theorem hasRankLe_pencil_seven (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    HasRankLe (fun k : Fin 2 ↦ if k = 0 then A else B) 7 := by
  have hwidth (M : Matrix (Fin 4) (Fin 4) ℂ) : M.rank ≤ 4 := Matrix.rank_le_width M
  by_cases hA : A.det = 0
  · exact hasRankLe_mono (hasRankLe_pencil_le_sum_matrix_ranks A B)
      (Nat.add_le_add (matrix_rank_le_of_det_eq_zero A hA) (hwidth B))
  · obtain ⟨lam, hlam⟩ := exists_singular_shift_of_regular_matrix A B hA
    have hp := hasRankLe_mono (hasRankLe_pencil_le_sum_matrix_ranks A (lam • A - B))
      (Nat.add_le_add (hwidth A) (matrix_rank_le_of_det_eq_zero _ hlam))
    let R : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; lam, -1]
    convert hasRankLe_slice_map R hp using 1
    funext k
    rw [Fin.sum_univ_two]
    cases k using fin2_rec <;> simp [R]

/-- A four-dimensional companion matrix, with the freely chosen last column. -/
def companionFour (a : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, a 0; 1, 0, 0, a 1; 0, 1, 0, a 2; 0, 0, 1, a 3]

private theorem mul_diag_mul_apply {K : Type*} [CommRing K] {n : ℕ}
    (U V : Matrix (Fin n) (Fin n) K) (d : Fin n → K) (i j : Fin n) :
    (U * Matrix.diagonal d * V) i j = ∑ l : Fin n, U i l * d l * V l j := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]

private theorem int_mul_diag_mul_eq (s : ℤ) (hs : (s : ℂ) ≠ 0)
    (M U V : Matrix (Fin 4) (Fin 4) ℤ) (d : Fin 4 → ℤ)
    (h : ∀ i j : Fin 4, s * M i j =
      U i 0 * d 0 * V 0 j + U i 1 * d 1 * V 1 j +
        U i 2 * d 2 * V 2 j + U i 3 * d 3 * V 3 j) :
    (Int.castRingHom ℂ).mapMatrix M =
      ((s : ℂ)⁻¹ • (Int.castRingHom ℂ).mapMatrix U) * Matrix.diagonal (fun l ↦ (d l : ℂ)) *
        (Int.castRingHom ℂ).mapMatrix V := by
  ext i j
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_diag_mul_apply,
    Fin.sum_univ_four]
  have hij := congrArg (Int.castRingHom ℂ) (h i j)
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, map_add, map_mul, eq_intCast] at hij ⊢
  rw [← hij, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]

private def comp4U_Z : Matrix (Fin 4) (Fin 4) ℤ :=
  !![24, -36, 24, -6; -26, 57, -42, 11; 9, -24, 21, -6; -1, 3, -3, 1]

private def comp4V_Z : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 1, 1, 1; 1, 2, 4, 8; 1, 3, 9, 27; 1, 4, 16, 64]

private def comp4I_Z : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

private def comp4M0_Z : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, 0, -24; 1, 0, 0, 50; 0, 1, 0, -35; 0, 0, 1, 10]

private theorem comp4_h1_Z :
    ∀ i j : Fin 4, 6 * comp4I_Z i j =
      comp4U_Z i 0 * 1 * comp4V_Z 0 j + comp4U_Z i 1 * 1 * comp4V_Z 1 j +
        comp4U_Z i 2 * 1 * comp4V_Z 2 j + comp4U_Z i 3 * 1 * comp4V_Z 3 j := by
  intro i j; cases i using fin4_rec <;> cases j using fin4_rec <;> rfl

private theorem comp4_h2_Z :
    ∀ i j : Fin 4, 6 * comp4M0_Z i j =
      comp4U_Z i 0 * (![1, 2, 3, 4] : Fin 4 → ℤ) 0 * comp4V_Z 0 j +
        comp4U_Z i 1 * (![1, 2, 3, 4] : Fin 4 → ℤ) 1 * comp4V_Z 1 j +
        comp4U_Z i 2 * (![1, 2, 3, 4] : Fin 4 → ℤ) 2 * comp4V_Z 2 j +
        comp4U_Z i 3 * (![1, 2, 3, 4] : Fin 4 → ℤ) 3 * comp4V_Z 3 j := by
  intro i j; cases i using fin4_rec <;> cases j using fin4_rec <;> rfl

private theorem mapMatrix_comp4I :
    (Int.castRingHom ℂ).mapMatrix comp4I_Z = (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j
  cases i using fin4_rec <;> cases j using fin4_rec <;>
    (change ((comp4I_Z _ _ : ℤ) : ℂ) = _
     dsimp only [comp4I_Z, Matrix.of_apply, fin4_0, fin4_1, fin4_2, fin4_3]
     simp only [Matrix.one_apply, Fin.reduceEq, ite_true, ite_false, Int.cast_zero, Int.cast_one])

/-- Changing the last column to the polynomial with roots `1,2,3,4` costs one term.
The inverse Vandermonde matrix below supplies exact diagonal factors. -/
theorem hasRankLe_companionFour_pencil (a : Fin 4 → ℂ) :
    HasRankLe (fun k : Fin 2 ↦ if k = 0 then 1 else companionFour a) 5 := by
  let a₀ : Fin 4 → ℂ := ![-24, 50, -35, 10]
  let U := (6 : ℂ)⁻¹ • (Int.castRingHom ℂ).mapMatrix comp4U_Z
  let V := (Int.castRingHom ℂ).mapMatrix comp4V_Z
  have h₁ : (1 : Matrix (Fin 4) (Fin 4) ℂ) =
      U * Matrix.diagonal (fun _ ↦ 1) * V := by
    have hq := int_mul_diag_mul_eq 6 (by norm_num) comp4I_Z comp4U_Z comp4V_Z (fun _ ↦ 1) comp4_h1_Z
    rw [mapMatrix_comp4I] at hq
    simpa only [Int.cast_ofNat, Int.cast_one] using hq
  have h₂ : companionFour a₀ = U * Matrix.diagonal ![1, 2, 3, 4] * V := by
    have hq := int_mul_diag_mul_eq 6 (by norm_num) comp4M0_Z comp4U_Z comp4V_Z ![1, 2, 3, 4] comp4_h2_Z
    have hd : (fun i : Fin 4 ↦ ((![1, 2, 3, 4] : Fin 4 → ℤ) i : ℂ)) = ![1, 2, 3, 4] := by
      funext i; cases i using fin4_rec <;> simp
    rw [hd] at hq
    simp only [Int.cast_ofNat] at hq
    rw [← hq]
    ext i j
    cases i using fin4_rec <;> cases j using fin4_rec <;>
      (change _ = ((comp4M0_Z _ _ : ℤ) : ℂ)
       dsimp only [companionFour, comp4M0_Z, a₀, Matrix.of_apply, fin4_0, fin4_1, fin4_2, fin4_3]
       simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat])
  have hd := hasRankLe_pencil_of_diagonal_factors 1 (companionFour a₀) U V
    (fun _ ↦ 1) ![1, 2, 3, 4] h₁ h₂
  have hr := hasRankLe_rankOne (fun i ↦ a i - a₀ i)
    (fun j : Fin 4 ↦ if j = 3 then 1 else 0) (fun k : Fin 2 ↦ if k = 0 then 0 else 1)
  convert hasRankLe_add hd hr using 1
  funext k
  cases k using fin2_rec
  · ext i j; simp [rankOne]
  · ext i j
    change companionFour a i j = companionFour a₀ i j + rankOne _ _ _ 1 i j
    cases i using fin4_rec <;> cases j using fin4_rec <;>
      dsimp only [companionFour, a₀, rankOne, Matrix.of_apply, fin4_0, fin4_1, fin4_2, fin4_3] <;>
      simp only [Fin.reduceEq, ite_true, ite_false, mul_zero, mul_one, add_zero, add_sub_cancel]

/-- Transport a normalized pencil through supplied left and right changes of basis. -/
theorem hasRankLe_identity_pencil_of_factors {n r : ℕ}
    (X Y S V : Matrix (Fin n) (Fin n) ℂ) (hSV : S * V = 1)
    (hX : X = S * Y * V)
    (hY : HasRankLe (fun k : Fin 2 ↦ if k = 0 then 1 else Y) r) :
    HasRankLe (fun k : Fin 2 ↦ if k = 0 then 1 else X) r := by
  have h := hasRankLe_mul_right V (hasRankLe_mul_left S hY)
  convert h using 1
  funext k
  by_cases hk : k = 0 <;> simp [hk, hSV, hX]

private theorem toMatrix_eq_companionFour
    (X : Matrix (Fin 4) (Fin 4) ℂ) (b : Module.Basis (Fin 4) ℂ (Fin 4 → ℂ))
    (hb : ∀ j : Fin 3, X.mulVec (b j.castSucc) = b j.succ) :
    LinearMap.toMatrix b b X.toLin' = companionFour (b.repr (X.mulVec (b 3))) := by
  have hb₀ : X.toLin' (b 0) = b 1 := hb 0
  have hb₁ : X.toLin' (b 1) = b 2 := hb 1
  have hb₂ : X.toLin' (b 2) = b 3 := hb 2
  ext i j
  cases j using fin4_rec <;>
    (simp only [LinearMap.toMatrix_apply, hb₀, hb₁, hb₂, Module.Basis.repr_self,
      Finsupp.single_apply, Matrix.toLin'_apply]
     cases i using fin4_rec <;>
       dsimp only [companionFour, Matrix.of_apply, fin4_0, fin4_1, fin4_2, fin4_3] <;>
       simp only [Fin.reduceEq, ite_true, ite_false])

/-- The cyclic regular-pencil branch: a cyclic basis gives five terms. -/
theorem hasRankLe_identity_pencil_of_cyclic_basis
    (X : Matrix (Fin 4) (Fin 4) ℂ) (b : Module.Basis (Fin 4) ℂ (Fin 4 → ℂ))
    (hb : ∀ j : Fin 3, X.mulVec (b j.castSucc) = b j.succ) :
    HasRankLe (fun k : Fin 2 ↦ if k = 0 then 1 else X) 5 := by
  classical
  let a := b.repr (X.mulVec (b 3))
  have hc : LinearMap.toMatrix b b X.toLin' = companionFour a :=
    toMatrix_eq_companionFour X b hb
  let b₀ := Pi.basisFun ℂ (Fin 4)
  have hSV : b₀.toMatrix b * b.toMatrix b₀ = 1 := b₀.toMatrix_mul_toMatrix_flip b
  have hX : X = b₀.toMatrix b * companionFour a * b.toMatrix b₀ := by
    rw [← hc, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
    exact (LinearMap.toMatrix'_toLin' X).symm
  exact hasRankLe_identity_pencil_of_factors X (companionFour a) _ _ hSV hX
    (hasRankLe_companionFour_pencil a)

/-- A regular pencil with a cyclic quotient costs five terms in the original coordinates. -/
theorem hasRankLe_regular_pencil_of_cyclic_basis
    (A B : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.det ≠ 0)
    (b : Module.Basis (Fin 4) ℂ (Fin 4 → ℂ))
    (hb : ∀ j : Fin 3, (A⁻¹ * B).mulVec (b j.castSucc) = b j.succ) :
    HasRankLe (fun k : Fin 2 ↦ if k = 0 then A else B) 5 := by
  have h := hasRankLe_mul_left A (hasRankLe_identity_pencil_of_cyclic_basis _ b hb)
  convert h using 1
  funext k
  by_cases hk : k = 0
  · simp [hk]
  · simp [hk, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA)]

/-- A cyclic three-dimensional block and its scalar remainder. -/
def companionThreeScalar (a : Fin 3 → ℂ) (lam : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, a 0, 0; 1, 0, a 1, 0; 0, 1, a 2, 0; 0, 0, 0, lam]

private def comp3U_Z : Matrix (Fin 4) (Fin 4) ℤ :=
  !![6, -6, 2, 0; -5, 8, -3, 0; 1, -2, 1, 0; 0, 0, 0, 2]

private def comp3V_Z : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 1, 1, 0; 1, 2, 4, 0; 1, 3, 9, 0; 0, 0, 0, 1]

private def comp3Ma_Z : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, 6, 0; 1, 0, -11, 0; 0, 1, 6, 0; 0, 0, 0, 0]

private def comp3Mb_Z : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]

private theorem comp3_h1_Z :
    ∀ i j : Fin 4, 2 * comp4I_Z i j =
      comp3U_Z i 0 * 1 * comp3V_Z 0 j + comp3U_Z i 1 * 1 * comp3V_Z 1 j +
        comp3U_Z i 2 * 1 * comp3V_Z 2 j + comp3U_Z i 3 * 1 * comp3V_Z 3 j := by
  intro i j; cases i using fin4_rec <;> cases j using fin4_rec <;> rfl

private theorem comp3_h2a_Z :
    ∀ i j : Fin 4, 2 * comp3Ma_Z i j =
      comp3U_Z i 0 * (![1, 2, 3, 0] : Fin 4 → ℤ) 0 * comp3V_Z 0 j +
        comp3U_Z i 1 * (![1, 2, 3, 0] : Fin 4 → ℤ) 1 * comp3V_Z 1 j +
        comp3U_Z i 2 * (![1, 2, 3, 0] : Fin 4 → ℤ) 2 * comp3V_Z 2 j +
        comp3U_Z i 3 * (![1, 2, 3, 0] : Fin 4 → ℤ) 3 * comp3V_Z 3 j := by
  intro i j; cases i using fin4_rec <;> cases j using fin4_rec <;> rfl

private theorem comp3_h2b_Z :
    ∀ i j : Fin 4, 2 * comp3Mb_Z i j =
      comp3U_Z i 0 * (![0, 0, 0, 1] : Fin 4 → ℤ) 0 * comp3V_Z 0 j +
        comp3U_Z i 1 * (![0, 0, 0, 1] : Fin 4 → ℤ) 1 * comp3V_Z 1 j +
        comp3U_Z i 2 * (![0, 0, 0, 1] : Fin 4 → ℤ) 2 * comp3V_Z 2 j +
        comp3U_Z i 3 * (![0, 0, 0, 1] : Fin 4 → ℤ) 3 * comp3V_Z 3 j := by
  intro i j; cases i using fin4_rec <;> cases j using fin4_rec <;> rfl

/-- Changing the last column of the cyclic block leaves a diagonalizable scalar remainder.
The scalar may coincide with any of the three prescribed roots. -/
theorem hasRankLe_companionThreeScalar_pencil (a : Fin 3 → ℂ) (lam : ℂ) :
    HasRankLe (fun k : Fin 2 ↦ if k = 0 then 1 else companionThreeScalar a lam) 5 := by
  let a₀ : Fin 3 → ℂ := ![6, -11, 6]
  let U := (2 : ℂ)⁻¹ • (Int.castRingHom ℂ).mapMatrix comp3U_Z
  let V := (Int.castRingHom ℂ).mapMatrix comp3V_Z
  have h₁ : (1 : Matrix (Fin 4) (Fin 4) ℂ) =
      U * Matrix.diagonal (fun _ ↦ 1) * V := by
    have hq := int_mul_diag_mul_eq 2 (by norm_num) comp4I_Z comp3U_Z comp3V_Z (fun _ ↦ 1) comp3_h1_Z
    rw [mapMatrix_comp4I] at hq
    simpa only [Int.cast_ofNat, Int.cast_one] using hq
  have h₂ : companionThreeScalar a₀ lam = U * Matrix.diagonal ![1, 2, 3, lam] * V := by
    have ha := int_mul_diag_mul_eq 2 (by norm_num) comp3Ma_Z comp3U_Z comp3V_Z ![1, 2, 3, 0] comp3_h2a_Z
    have hb := int_mul_diag_mul_eq 2 (by norm_num) comp3Mb_Z comp3U_Z comp3V_Z ![0, 0, 0, 1] comp3_h2b_Z
    simp only [Int.cast_ofNat] at ha hb
    have hdiag : Matrix.diagonal (![1, 2, 3, lam] : Fin 4 → ℂ) =
        Matrix.diagonal (fun i : Fin 4 ↦ ((![1, 2, 3, 0] : Fin 4 → ℤ) i : ℂ)) +
          lam • Matrix.diagonal (fun i : Fin 4 ↦ ((![0, 0, 0, 1] : Fin 4 → ℤ) i : ℂ)) := by
      rw [← Matrix.diagonal_smul, Matrix.diagonal_add]
      congr 1; funext i; cases i using fin4_rec <;> simp
    rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul U, Matrix.smul_mul lam,
      ← ha, ← hb]
    ext i j
    cases i using fin4_rec <;> cases j using fin4_rec <;>
      (change companionThreeScalar a₀ lam _ _ = (comp3Ma_Z _ _ : ℂ) + lam * (comp3Mb_Z _ _ : ℂ)
       dsimp only [companionThreeScalar, comp3Ma_Z, comp3Mb_Z, a₀, Matrix.of_apply,
         fin4_0, fin4_1, fin4_2, fin4_3, fin3_0, fin3_1, fin3_2]
       simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
         mul_zero, mul_one, add_zero, zero_add])
  have hd := hasRankLe_pencil_of_diagonal_factors 1 (companionThreeScalar a₀ lam) U V
    (fun _ ↦ 1) ![1, 2, 3, lam] h₁ h₂
  have hr := hasRankLe_rankOne ![a 0 - a₀ 0, a 1 - a₀ 1, a 2 - a₀ 2, 0]
    (fun j : Fin 4 ↦ if j = 2 then 1 else 0) (fun k : Fin 2 ↦ if k = 0 then 0 else 1)
  convert hasRankLe_add hd hr using 1
  funext k
  cases k using fin2_rec
  · ext i j; simp [rankOne]
  · ext i j
    change companionThreeScalar a lam i j = companionThreeScalar a₀ lam i j + rankOne _ _ _ 1 i j
    cases i using fin4_rec <;> cases j using fin4_rec <;>
      dsimp only [companionThreeScalar, a₀, rankOne, Matrix.of_apply,
        fin4_0, fin4_1, fin4_2, fin4_3, fin3_0, fin3_1, fin3_2] <;>
      simp only [Fin.reduceEq, ite_true, ite_false, mul_zero, mul_one, add_zero, add_sub_cancel]

/-- A cyclic two-dimensional block and two scalar remainders. -/
def companionTwoScalars (a : Fin 2 → ℂ) (lam mu : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, a 0, 0, 0; 1, a 1, 0, 0; 0, 0, lam, 0; 0, 0, 0, mu]

private def comp2U_Z : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2, -1, 0, 0; -1, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

private def comp2V_Z : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 1, 0, 0; 1, 2, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

private def comp2Ma_Z : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, -2, 0, 0; 1, 3, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

private def comp2Mb_Z : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0]

private def comp2Mc_Z : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]

private theorem comp2_h1_Z :
    ∀ i j : Fin 4, 1 * comp4I_Z i j =
      comp2U_Z i 0 * 1 * comp2V_Z 0 j + comp2U_Z i 1 * 1 * comp2V_Z 1 j +
        comp2U_Z i 2 * 1 * comp2V_Z 2 j + comp2U_Z i 3 * 1 * comp2V_Z 3 j := by
  intro i j; cases i using fin4_rec <;> cases j using fin4_rec <;> rfl

private theorem comp2_h2a_Z :
    ∀ i j : Fin 4, 1 * comp2Ma_Z i j =
      comp2U_Z i 0 * (![1, 2, 0, 0] : Fin 4 → ℤ) 0 * comp2V_Z 0 j +
        comp2U_Z i 1 * (![1, 2, 0, 0] : Fin 4 → ℤ) 1 * comp2V_Z 1 j +
        comp2U_Z i 2 * (![1, 2, 0, 0] : Fin 4 → ℤ) 2 * comp2V_Z 2 j +
        comp2U_Z i 3 * (![1, 2, 0, 0] : Fin 4 → ℤ) 3 * comp2V_Z 3 j := by
  intro i j; cases i using fin4_rec <;> cases j using fin4_rec <;> rfl

private theorem comp2_h2b_Z :
    ∀ i j : Fin 4, 1 * comp2Mb_Z i j =
      comp2U_Z i 0 * (![0, 0, 1, 0] : Fin 4 → ℤ) 0 * comp2V_Z 0 j +
        comp2U_Z i 1 * (![0, 0, 1, 0] : Fin 4 → ℤ) 1 * comp2V_Z 1 j +
        comp2U_Z i 2 * (![0, 0, 1, 0] : Fin 4 → ℤ) 2 * comp2V_Z 2 j +
        comp2U_Z i 3 * (![0, 0, 1, 0] : Fin 4 → ℤ) 3 * comp2V_Z 3 j := by
  intro i j; cases i using fin4_rec <;> cases j using fin4_rec <;> rfl

private theorem comp2_h2c_Z :
    ∀ i j : Fin 4, 1 * comp2Mc_Z i j =
      comp2U_Z i 0 * (![0, 0, 0, 1] : Fin 4 → ℤ) 0 * comp2V_Z 0 j +
        comp2U_Z i 1 * (![0, 0, 0, 1] : Fin 4 → ℤ) 1 * comp2V_Z 1 j +
        comp2U_Z i 2 * (![0, 0, 0, 1] : Fin 4 → ℤ) 2 * comp2V_Z 2 j +
        comp2U_Z i 3 * (![0, 0, 0, 1] : Fin 4 → ℤ) 3 * comp2V_Z 3 j := by
  intro i j; cases i using fin4_rec <;> cases j using fin4_rec <;> rfl

/-- A two-dimensional cyclic block with scalar remainders also costs only five terms. -/
theorem hasRankLe_companionTwoScalars_pencil (a : Fin 2 → ℂ) (lam mu : ℂ) :
    HasRankLe (fun k : Fin 2 ↦ if k = 0 then 1 else companionTwoScalars a lam mu) 5 := by
  let a₀ : Fin 2 → ℂ := ![-2, 3]
  let U := (1 : ℂ)⁻¹ • (Int.castRingHom ℂ).mapMatrix comp2U_Z
  let V := (Int.castRingHom ℂ).mapMatrix comp2V_Z
  have h₁ : (1 : Matrix (Fin 4) (Fin 4) ℂ) =
      U * Matrix.diagonal (fun _ ↦ 1) * V := by
    have hq := int_mul_diag_mul_eq 1 (by norm_num) comp4I_Z comp2U_Z comp2V_Z (fun _ ↦ 1) comp2_h1_Z
    rw [mapMatrix_comp4I] at hq
    simpa only [Int.cast_one] using hq
  have h₂ : companionTwoScalars a₀ lam mu =
      U * Matrix.diagonal ![1, 2, lam, mu] * V := by
    have ha := int_mul_diag_mul_eq 1 (by norm_num) comp2Ma_Z comp2U_Z comp2V_Z ![1, 2, 0, 0] comp2_h2a_Z
    have hb := int_mul_diag_mul_eq 1 (by norm_num) comp2Mb_Z comp2U_Z comp2V_Z ![0, 0, 1, 0] comp2_h2b_Z
    have hc := int_mul_diag_mul_eq 1 (by norm_num) comp2Mc_Z comp2U_Z comp2V_Z ![0, 0, 0, 1] comp2_h2c_Z
    simp only [Int.cast_one] at ha hb hc
    have hdiag : Matrix.diagonal (![1, 2, lam, mu] : Fin 4 → ℂ) =
        Matrix.diagonal (fun i : Fin 4 ↦ ((![1, 2, 0, 0] : Fin 4 → ℤ) i : ℂ)) +
          lam • Matrix.diagonal (fun i : Fin 4 ↦ ((![0, 0, 1, 0] : Fin 4 → ℤ) i : ℂ)) +
          mu • Matrix.diagonal (fun i : Fin 4 ↦ ((![0, 0, 0, 1] : Fin 4 → ℤ) i : ℂ)) := by
      rw [← Matrix.diagonal_smul, ← Matrix.diagonal_smul, Matrix.diagonal_add,
        Matrix.diagonal_add]
      congr 1; funext i; cases i using fin4_rec <;> simp
    rw [hdiag, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      Matrix.mul_smul U, Matrix.smul_mul lam, Matrix.mul_smul U, Matrix.smul_mul mu,
      ← ha, ← hb, ← hc]
    ext i j
    cases i using fin4_rec <;> cases j using fin4_rec <;>
      (change companionTwoScalars a₀ lam mu _ _ =
        (comp2Ma_Z _ _ : ℂ) + lam * (comp2Mb_Z _ _ : ℂ) + mu * (comp2Mc_Z _ _ : ℂ)
       dsimp only [companionTwoScalars, comp2Ma_Z, comp2Mb_Z, comp2Mc_Z, a₀, Matrix.of_apply,
         fin4_0, fin4_1, fin4_2, fin4_3, fin2_0, fin2_1]
       simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
         mul_zero, mul_one, add_zero, zero_add])
  have hd := hasRankLe_pencil_of_diagonal_factors 1 (companionTwoScalars a₀ lam mu) U V
    (fun _ ↦ 1) ![1, 2, lam, mu] h₁ h₂
  have hr := hasRankLe_rankOne ![a 0 - a₀ 0, a 1 - a₀ 1, 0, 0]
    (fun j : Fin 4 ↦ if j = 1 then 1 else 0) (fun k : Fin 2 ↦ if k = 0 then 0 else 1)
  convert hasRankLe_add hd hr using 1
  funext k
  cases k using fin2_rec
  · ext i j; simp [rankOne]
  · ext i j
    change companionTwoScalars a lam mu i j =
      companionTwoScalars a₀ lam mu i j + rankOne _ _ _ 1 i j
    cases i using fin4_rec <;> cases j using fin4_rec <;>
      dsimp only [companionTwoScalars, a₀, rankOne, Matrix.of_apply,
        fin4_0, fin4_1, fin4_2, fin4_3, fin2_0, fin2_1] <;>
      simp only [Fin.reduceEq, ite_true, ite_false, mul_zero, mul_one, add_zero, add_sub_cancel]

/-- Distinct characteristic roots give exact eigenvector factors for a normalized pencil. -/
theorem hasRankLe_pencil_of_separable_charpoly {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.charpoly.Separable) :
    HasRankLe (fun k : Fin 2 ↦ if k = 0 then A else 1) n := by
  classical
  have hc : Fintype.card (A.charpoly.rootSet ℂ) = Fintype.card (Fin n) := by
    rw [Polynomial.card_rootSet_eq_natDegree hA (IsAlgClosed.splits _)]
    simp
  let e : Fin n ≃ A.charpoly.rootSet ℂ := (Fintype.equivOfCardEq hc).symm
  let d : Fin n → ℂ := fun i ↦ (e i).val
  have hd : Function.Injective d := Subtype.val_injective.comp e.injective
  have he (i : Fin n) : Module.End.HasEigenvalue A.toLin' (d i) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    simpa [d, Polynomial.IsRoot, Polynomial.aeval_def] using
      Polynomial.aeval_eq_zero_of_mem_rootSet (e i).property
  choose v hv using fun i ↦ (he i).exists_hasEigenvector
  let b := basisOfPiSpaceOfLinearIndependent
    (Module.End.eigenvectors_linearIndependent' A.toLin' d hd v hv)
  have hb (i : Fin n) : A.toLin' (b i) = d i • b i := by
    simpa [b] using (hv i).apply_eq_smul
  let b₀ := Pi.basisFun ℂ (Fin n)
  let S := b₀.toMatrix b
  let V := b.toMatrix b₀
  have hSV : S * V = 1 := b₀.toMatrix_mul_toMatrix_flip b
  have hAS : A * S = S * Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal]
    have hij := congrFun (hb j) i
    simpa [S, b₀, Module.Basis.toMatrix_apply, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm] using hij
  have hdiag : A = S * Matrix.diagonal d * V := by
    calc
      A = A * (S * V) := by rw [hSV, Matrix.mul_one]
      _ = S * Matrix.diagonal d * V := by rw [← Matrix.mul_assoc, hAS]
  have h := hasRankLe_diagonal_factors S V
    (fun k : Fin 2 ↦ if k = 0 then d else fun _ ↦ 1)
  convert h using 1
  funext k
  by_cases hk : k = 0 <;> simp [hk, hdiag, Matrix.diagonal_one, hSV]

private theorem hasRankLe_slice_scaling {m n p r : ℕ}
    {T : Tensor3 ℂ m n p} (h : HasRankLe T r) (a : Fin p → ℂ) :
    HasRankLe (fun k ↦ a k • T k) r := by
  rcases h with ⟨u, v, w, hw⟩
  refine ⟨u, v, fun l k ↦ a k * w l k, ?_⟩
  intro k i j
  change a k * T k i j = _
  rw [hw, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- The adjugate criterion avoids denominators when testing a regular pencil. -/
theorem hasRankLe_pencil_of_separable_adjugate
    (B C : Matrix (Fin 4) (Fin 4) ℂ) (hC : C.det ≠ 0)
    (hBC : (C.adjugate * B).charpoly.Separable) :
    HasRankLe (fun k : Fin 2 ↦ if k = 0 then B else C) 4 := by
  have h := hasRankLe_mul_left C (hasRankLe_pencil_of_separable_charpoly _ hBC)
  have hs := hasRankLe_slice_scaling h
    (fun k : Fin 2 ↦ if k = 0 then C.det⁻¹ else 1)
  convert hs using 1
  funext k
  by_cases hk : k = 0
  · simp only [hk, ite_true, ← Matrix.mul_assoc, Matrix.mul_adjugate,
      Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hC, one_smul]
  · simp [hk]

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

/-- A regular simple-spectrum specialization at zero persists at some nonzero parameter.
The witness avoids the roots of one explicit product of determinant and resultant polynomials. -/
theorem exists_rank_four_pencil_specialization
    (M N : Matrix (Fin 4) (Fin 4) ℂ[X])
    (hN : ((Polynomial.evalRingHom (0 : ℂ)).mapMatrix N).det ≠ 0)
    (hA : (((Polynomial.evalRingHom (0 : ℂ)).mapMatrix N).adjugate *
      (Polynomial.evalRingHom (0 : ℂ)).mapMatrix M).charpoly.Separable) :
    ∃ t : ℂ, t ≠ 0 ∧ HasRankLe (fun k : Fin 2 ↦
      if k = 0 then (Polynomial.evalRingHom t).mapMatrix M
      else (Polynomial.evalRingHom t).mapMatrix N) 4 := by
  classical
  let A := N.adjugate * M
  have hmap (t : ℂ) : (Polynomial.evalRingHom t).mapMatrix A =
      ((Polynomial.evalRingHom t).mapMatrix N).adjugate *
        (Polynomial.evalRingHom t).mapMatrix M := by
    rw [show A = N.adjugate * M from rfl, map_mul,
      (Polynomial.evalRingHom t).map_adjugate]
  let R := A.charpoly.resultant A.charpoly.derivative
  have hR₀ : (Polynomial.evalRingHom (0 : ℂ)) R ≠ 0 := by
    rw [show R = A.charpoly.resultant A.charpoly.derivative from rfl,
      eval_charpoly_resultant, hmap]
    exact Polynomial.resultant_ne_zero _ _ hA
  have hR : R ≠ 0 := by
    intro h
    exact hR₀ (by rw [h, map_zero])
  have hdet : N.det ≠ 0 := by
    intro h
    apply hN
    rw [← (Polynomial.evalRingHom (0 : ℂ)).map_det N, h, map_zero]
  have hp : Polynomial.X * N.det * R ≠ 0 :=
    mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero hdet) hR
  obtain ⟨t, ht⟩ : ∃ t : ℂ, (Polynomial.X * N.det * R).eval t ≠ 0 := by
    by_contra! h
    exact hp (Polynomial.funext fun t ↦ by simpa using h t)
  have ht' : t ≠ 0 ∧ (Polynomial.evalRingHom t) N.det ≠ 0 ∧
      (Polynomial.evalRingHom t) R ≠ 0 := by
    simpa only [Polynomial.eval_mul, Polynomial.eval_X, ne_eq, mul_eq_zero,
      not_or, and_assoc, Polynomial.coe_evalRingHom] using ht
  refine ⟨t, ht'.1, hasRankLe_pencil_of_separable_adjugate _ _ ?_ ?_⟩
  · rw [← (Polynomial.evalRingHom t).map_det N]
    exact ht'.2.1
  · have hres := ht'.2.2
    rw [show R = A.charpoly.resultant A.charpoly.derivative from rfl,
      eval_charpoly_resultant, hmap] at hres
    exact (Polynomial.isUnit_resultant_iff_isCoprime (Matrix.charpoly_monic _)).mp
      (isUnit_iff_ne_zero.mpr hres)

private theorem lastCases_three (d : Fin 3 → ℂ) :
    Fin.lastCases (0 : ℂ) d = ![d 0, d 1, d 2, 0] := by
  ext i
  cases i using fin4_rec <;> rfl

private theorem neg_inv_mul_sub {t : ℂ} (ht : t ≠ 0) (x y : ℂ) :
    -(t⁻¹ * (x - t * y)) = y - t⁻¹ * x := by
  rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ ht, one_mul]; ring

private theorem inv_mul_add_sub {t : ℂ} (ht : t ≠ 0) (x y : ℂ) :
    t⁻¹ * (x + t * y) = y - (-t⁻¹ * x) := by
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ ht, one_mul]; ring

private theorem smul_diag_lastCases_add (a b : ℂ) (d e : Fin 3 → ℂ) :
    a • Matrix.diagonal (Fin.lastCases (0 : ℂ) d) +
      b • Matrix.diagonal (Fin.lastCases (0 : ℂ) e) =
      Matrix.diagonal (Fin.lastCases (0 : ℂ) (fun i ↦ a * d i + b * e i)) := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    simp [lastCases_three, Matrix.diagonal_apply]
  | cast i =>
    by_cases hij : i.castSucc = j
    · subst hij; simp
    · simp [hij]

/-- Supported Schur perturbation after normalizing the bottom-right pencil to `(0,1)`. -/
theorem exists_supported_diagonal_perturbation_of_bottom_right_normalized
    (B C : Matrix (Fin 4) (Fin 4) ℂ) (hB : B 3 3 = 0) (hC : C 3 3 = 1) :
    ∃ d e : Fin 3 → ℂ, HasRankLe (fun k : Fin 2 ↦
      if k = 0 then B - Matrix.diagonal (Fin.lastCases 0 d)
      else C - Matrix.diagonal (Fin.lastCases 0 e)) 4 := by
  classical
  let d : Fin 4 → ℂ := ![3, 2, 1, 0]
  let N : Matrix (Fin 4) (Fin 4) ℂ[X] := fun i j ↦
    if i = 3 then Polynomial.C (C i j)
    else Polynomial.C (if i = j then 1 else 0) + Polynomial.X * Polynomial.C (C i j)
  let M : Matrix (Fin 4) (Fin 4) ℂ[X] := fun i j ↦
    if i = 3 then -Polynomial.C (B i j)
    else Polynomial.C (Matrix.diagonal d i j) - Polynomial.X * Polynomial.C (B i j)
  let N₀ : Matrix (Fin 4) (Fin 4) ℂ := fun i j ↦
    if i = 3 then C 3 j else if i = j then 1 else 0
  let M₀ : Matrix (Fin 4) (Fin 4) ℂ := fun i j ↦
    if i = 3 then -B 3 j else Matrix.diagonal d i j
  let Q : Matrix (Fin 4) (Fin 4) ℂ := fun i j ↦
    if i = 3 then (if j = 3 then 0 else -B 3 j - d j * C 3 j) else Matrix.diagonal d i j
  have hN₀ : (Polynomial.evalRingHom (0 : ℂ)).mapMatrix N = N₀ := by
    ext i j
    change (N i j).eval 0 = N₀ i j
    by_cases hi : i = 3
    · subst hi; simp [N, N₀]
    · by_cases hij : i = j
      · subst hij; simp [N, N₀, hi]
      · simp [N, N₀, hi, hij]
  have hM₀ : (Polynomial.evalRingHom (0 : ℂ)).mapMatrix M = M₀ := by
    ext i j
    change (M i j).eval 0 = M₀ i j
    by_cases hi : i = 3
    · subst hi; simp [M, M₀]
    · simp [M, M₀, hi]
  have htriN : N₀.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    have hi : i ≠ 3 := by omega
    have hne : i ≠ j := ne_of_lt hij
    simp [N₀, hi, hne]
  have hdet : N₀.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular N₀ htriN, Fin.prod_univ_four]
    simp [N₀, hC]
  have hNQ : N₀ * Q = M₀ := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hi : i = 3
    · subst hi
      rw [Fin.sum_univ_four]
      cases j using fin4_rec <;>
        simp [N₀, Q, M₀, d, hB, hC] <;> ring
    · have hrow : ∀ k : Fin 4, N₀ i k * Q k j = if i = k then Q k j else 0 := by
        intro k
        by_cases hik : i = k
        · subst hik; simp [N₀, hi]
        · simp [N₀, hi, hik]
      simp only [hrow, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      simp [Q, M₀, hi]
  have htriQ : Q.transpose.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    have hj : j ≠ 3 := by omega
    have hne : j ≠ i := ne_of_lt hij
    change Q j i = 0
    simp [Q, hj, hne]
  have hQdiag (i : Fin 4) : Q.transpose i i = d i := by
    change Q i i = d i
    by_cases hi : i = 3
    · subst hi; simp [Q, d]
    · simp [Q, hi]
  have hd : Function.Injective d := by
    intro i j hij
    cases i using fin4_rec <;> cases j using fin4_rec <;>
      dsimp only [d, fin4_0, fin4_1, fin4_2, fin4_3] at hij <;>
      first | rfl | norm_num at hij
  have hsQ : Q.charpoly.Separable := by
    rw [← Matrix.charpoly_transpose Q, Matrix.charpoly_of_isUpperTriangular _ htriQ]
    simp_rw [hQdiag]
    exact Polynomial.separable_prod_X_sub_C_iff.mpr hd
  have hsep : (N₀.adjugate * M₀).charpoly.Separable := by
    rw [← hNQ, ← Matrix.mul_assoc, Matrix.adjugate_mul, hdet, one_smul, Matrix.one_mul]
    exact hsQ
  obtain ⟨t, ht, hp⟩ := exists_rank_four_pencil_specialization M N
    (by rw [hN₀, hdet]; exact one_ne_zero) (by simpa only [hN₀, hM₀] using hsep)
  let L : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal (fun i : Fin 4 ↦ if i = 3 then 1 else t⁻¹)
  have hresB : -(L * (Polynomial.evalRingHom t).mapMatrix M) =
      B - Matrix.diagonal (Fin.lastCases 0 (fun i : Fin 3 ↦ t⁻¹ * d i.castSucc)) := by
    ext i j
    simp only [Matrix.neg_apply, L, Matrix.diagonal_mul, Matrix.sub_apply]
    change -((if i = 3 then 1 else t⁻¹) * (M i j).eval t) = _
    induction i using Fin.lastCases with
    | last =>
      simp [M, lastCases_three, Matrix.diagonal_apply]
    | cast i =>
      have hi : i.castSucc ≠ 3 := Fin.castSucc_ne_last i
      simp only [M, hi, ite_false, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C, neg_inv_mul_sub ht]
      congr 1
      by_cases hij : i.castSucc = j
      · subst hij; simp
      · simp [Matrix.diagonal_apply_ne _ hij]
  have hresC : L * (Polynomial.evalRingHom t).mapMatrix N =
      C - Matrix.diagonal (Fin.lastCases 0 (fun _ : Fin 3 ↦ -t⁻¹)) := by
    ext i j
    simp only [L, Matrix.diagonal_mul, Matrix.sub_apply]
    change (if i = 3 then 1 else t⁻¹) * (N i j).eval t = _
    induction i using Fin.lastCases with
    | last =>
      simp [N, lastCases_three, Matrix.diagonal_apply]
    | cast i =>
      have hi : i.castSucc ≠ 3 := Fin.castSucc_ne_last i
      simp only [N, hi, ite_false, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C, inv_mul_add_sub ht]
      congr 1
      by_cases hij : i.castSucc = j
      · subst hij; simp
      · simp [hij]
  refine ⟨fun i ↦ t⁻¹ * d i.castSucc, fun _ ↦ -t⁻¹, ?_⟩
  have hs := hasRankLe_slice_scaling (hasRankLe_mul_left L hp)
    (fun k : Fin 2 ↦ if k = 0 then -1 else 1)
  convert hs using 1
  funext k
  by_cases hk : k = 0
  · simpa only [hk, ite_true, neg_one_smul] using hresB.symm
  · simpa only [hk, ite_false, one_smul] using hresC.symm

/-- Undo the slice normalization when the second bottom-right entry is nonzero. -/
theorem exists_supported_diagonal_perturbation_of_second_bottom_right_ne_zero
    (B C : Matrix (Fin 4) (Fin 4) ℂ) (hC : C 3 3 ≠ 0) :
    ∃ d e : Fin 3 → ℂ, HasRankLe (fun k : Fin 2 ↦
      if k = 0 then B - Matrix.diagonal (Fin.lastCases 0 d)
      else C - Matrix.diagonal (Fin.lastCases 0 e)) 4 := by
  let C' := (C 3 3)⁻¹ • C
  let B' := B - B 3 3 • C'
  have hC' : C' 3 3 = 1 := by simp [C', hC]
  have hB' : B' 3 3 = 0 := by
    change B 3 3 - B 3 3 * C' 3 3 = 0
    rw [hC', mul_one, sub_self]
  obtain ⟨d, e, hp⟩ :=
    exists_supported_diagonal_perturbation_of_bottom_right_normalized B' C' hB' hC'
  let R : Matrix (Fin 2) (Fin 2) ℂ := !![1, B 3 3; 0, C 3 3]
  refine ⟨fun i ↦ d i + B 3 3 * e i, fun i ↦ C 3 3 * e i, ?_⟩
  convert hasRankLe_slice_map R hp using 1
  funext k
  rw [Fin.sum_univ_two]
  cases k using fin2_rec
  · dsimp only [R, Matrix.of_apply, fin2_0, fin2_1]
    simp only [ite_true, ite_false, Fin.reduceEq, one_smul, smul_sub]
    rw [sub_add_sub_comm, sub_add_cancel]
    congr 1
    simpa only [one_smul, one_mul] using
      (smul_diag_lastCases_add 1 (B 3 3) d e).symm
  · dsimp only [R, Matrix.of_apply, fin2_0, fin2_1]
    simp only [ite_true, ite_false, Fin.reduceEq, zero_smul, zero_add]
    rw [smul_sub]
    have hCC : C 3 3 • C' = C := by simp [C', smul_smul, hC]
    rw [hCC]
    congr 1
    simpa only [zero_smul, zero_add, zero_mul] using
      (smul_diag_lastCases_add 0 (C 3 3) d e).symm

/-- A nonzero bottom-right linear form suffices for the supported Schur perturbation. -/
theorem exists_supported_diagonal_perturbation_of_bottom_right_ne_zero
    (B C : Matrix (Fin 4) (Fin 4) ℂ) (h : B 3 3 ≠ 0 ∨ C 3 3 ≠ 0) :
    ∃ d e : Fin 3 → ℂ, HasRankLe (fun k : Fin 2 ↦
      if k = 0 then B - Matrix.diagonal (Fin.lastCases 0 d)
      else C - Matrix.diagonal (Fin.lastCases 0 e)) 4 := by
  rcases h with hB | hC
  · obtain ⟨d, e, u, v, w, hw⟩ :=
      exists_supported_diagonal_perturbation_of_second_bottom_right_ne_zero C B hB
    refine ⟨e, d, u, v, fun l k ↦ if k = 0 then w l 1 else w l 0, ?_⟩
    intro k i j
    by_cases hk : k = 0
    · simpa [hk] using hw 1 i j
    · simpa [hk] using hw 0 i j
  · exact exists_supported_diagonal_perturbation_of_second_bottom_right_ne_zero B C hC

/-- The zero-bottom-right Schur construction with normalized independent crossing forms. -/
theorem exists_supported_diagonal_perturbation_of_crossing_normalized
    (B C : Matrix (Fin 4) (Fin 4) ℂ) (hB₃₃ : B 3 3 = 0) (hC₃₃ : C 3 3 = 0)
    (hB₂₃ : B 2 3 = 0) (hC₂₃ : C 2 3 = 1)
    (hB₃₂ : B 3 2 = -1) (hC₃₂ : C 3 2 = 1) :
    ∃ d e : Fin 3 → ℂ, HasRankLe (fun k : Fin 2 ↦
      if k = 0 then B - Matrix.diagonal (Fin.lastCases 0 d)
      else C - Matrix.diagonal (Fin.lastCases 0 e)) 4 := by
  classical
  let N : Matrix (Fin 4) (Fin 4) ℂ[X] := fun i j ↦
    if i = 0 ∨ i = 1 then
      Polynomial.C (if i = j then 1 else 0) + Polynomial.X * Polynomial.C (C i j)
    else if i = 2 ∧ j = 2 then 0 else Polynomial.C (C i j)
  let M : Matrix (Fin 4) (Fin 4) ℂ[X] := fun i j ↦
    if i = 0 ∨ i = 1 then
      Polynomial.C (Matrix.diagonal ![3, 2, 0, 0] i j) -
        Polynomial.X * Polynomial.C (B i j)
    else if i = 2 ∧ j = 2 then 0 else -Polynomial.C (B i j)
  let N₀ : Matrix (Fin 4) (Fin 4) ℂ := fun i j ↦
    if i = 0 ∨ i = 1 then (if i = j then 1 else 0)
    else if i = 2 ∧ j = 2 then 0 else C i j
  let M₀ : Matrix (Fin 4) (Fin 4) ℂ := fun i j ↦
    if i = 0 ∨ i = 1 then Matrix.diagonal ![3, 2, 0, 0] i j
    else if i = 2 ∧ j = 2 then 0 else -B i j
  let Q : Matrix (Fin 4) (Fin 4) ℂ :=
    !![3, 0, 0, 0; 0, 2, 0, 0;
      -B 3 0 - 3 * C 3 0, -B 3 1 - 2 * C 3 1, 1, 0;
      -B 2 0 - 3 * C 2 0, -B 2 1 - 2 * C 2 1, 0, 0]
  have hN₀ : (Polynomial.evalRingHom (0 : ℂ)).mapMatrix N = N₀ := by
    ext i j
    change (N i j).eval 0 = N₀ i j
    by_cases hi : i = 0 ∨ i = 1
    · by_cases hij : i = j
      · subst hij; simp [N, N₀, hi]
      · simp [N, N₀, hi, hij]
    · by_cases h22 : i = 2 ∧ j = 2 <;> simp [N, N₀, hi, h22]
  have hM₀ : (Polynomial.evalRingHom (0 : ℂ)).mapMatrix M = M₀ := by
    ext i j
    change (M i j).eval 0 = M₀ i j
    by_cases hi : i = 0 ∨ i = 1
    · simp [M, M₀, hi]
    · by_cases h22 : i = 2 ∧ j = 2 <;> simp [M, M₀, hi, h22]
  have hdet : N₀.det = -1 := by
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
    let N₁ := N₀.submatrix σ id
    have htri : N₁.IsLowerTriangular := by
      intro i j hij
      change i < j at hij
      change N₀ (σ i) j = 0
      cases i using fin4_rec <;> cases j using fin4_rec <;>
        first | omega | (simp [N₀, σ, Equiv.swap_apply_def, hC₃₃])
    have hd1 : N₁.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular N₁ htri, Fin.prod_univ_four]
      change N₀ (σ 0) 0 * N₀ (σ 1) 1 * N₀ (σ 2) 2 * N₀ (σ 3) 3 = 1
      simp [N₀, σ, Equiv.swap_apply_def, hC₂₃, hC₃₂]
    have hperm : N₁.det = (Equiv.Perm.sign σ : ℂ) * N₀.det := by
      simpa [N₁] using Matrix.det_permute σ N₀
    have hsign : Equiv.Perm.sign σ = -1 := Equiv.Perm.sign_swap (by decide)
    rw [hd1, hsign] at hperm
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hperm
    linear_combination hperm
  have hNQ : N₀ * Q = M₀ := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hi : i = 0 ∨ i = 1
    · have hrow : ∀ k : Fin 4, N₀ i k * Q k j = if i = k then Q k j else 0 := by
        intro k
        by_cases hik : i = k
        · subst hik; simp [N₀, hi]
        · simp [N₀, hi, hik]
      simp only [hrow, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rcases hi with rfl | rfl <;> cases j using fin4_rec <;>
        dsimp only [Q, M₀, Matrix.of_apply, fin4_0, fin4_1, fin4_2, fin4_3] <;>
        simp
    · rw [Fin.sum_univ_four]
      have h23 : i = 2 ∨ i = 3 := by omega
      rcases h23 with rfl | rfl <;>
        (simp only [N₀, M₀, Fin.reduceEq, or_false, and_self, and_false, false_and,
           ite_true, ite_false, hC₂₃, hC₃₂, hC₃₃, zero_mul, one_mul, add_zero]
         cases j using fin4_rec <;>
           dsimp only [Q, Matrix.of_apply, fin4_0, fin4_1, fin4_2, fin4_3] <;>
           (try simp only [Fin.reduceEq, and_self, and_false, ite_true, ite_false,
             hB₂₃, hB₃₂, hB₃₃]) <;> ring)
  have htriQ : (-Q).transpose.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    cases i using fin4_rec <;> cases j using fin4_rec <;>
      first | omega | (dsimp only [Matrix.transpose_apply, Matrix.neg_apply, Q, Matrix.of_apply,
        fin4_0, fin4_1, fin4_2, fin4_3]; exact neg_zero)
  let d : Fin 4 → ℂ := ![-3, -2, -1, 0]
  have hQdiag (i : Fin 4) : (-Q).transpose i i = d i := by
    cases i using fin4_rec <;>
      dsimp only [Matrix.transpose_apply, Matrix.neg_apply, Q, d, Matrix.of_apply,
        fin4_0, fin4_1, fin4_2, fin4_3]
    exact neg_zero
  have hd : Function.Injective d := by
    intro i j hij
    cases i using fin4_rec <;> cases j using fin4_rec <;>
      dsimp only [d, fin4_0, fin4_1, fin4_2, fin4_3] at hij <;>
      first | rfl | norm_num at hij
  have hsQ : (-Q).charpoly.Separable := by
    rw [← Matrix.charpoly_transpose (-Q), Matrix.charpoly_of_isUpperTriangular _ htriQ]
    simp_rw [hQdiag]
    exact Polynomial.separable_prod_X_sub_C_iff.mpr hd
  have hsep : (N₀.adjugate * M₀).charpoly.Separable := by
    rw [← hNQ, ← Matrix.mul_assoc, Matrix.adjugate_mul, hdet]
    simpa using hsQ
  obtain ⟨t, ht, hp⟩ := exists_rank_four_pencil_specialization M N
    (by rw [hN₀, hdet]; exact neg_ne_zero.mpr one_ne_zero)
    (by simpa only [hN₀, hM₀] using hsep)
  let L : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.diagonal (fun i : Fin 4 ↦ if i = 0 ∨ i = 1 then t⁻¹ else 1)
  let dB : Fin 3 → ℂ := ![3 * t⁻¹, 2 * t⁻¹, B 2 2]
  let dC : Fin 3 → ℂ := ![-t⁻¹, -t⁻¹, C 2 2]
  have hresB : -(L * (Polynomial.evalRingHom t).mapMatrix M) =
      B - Matrix.diagonal (Fin.lastCases 0 dB) := by
    ext i j
    simp only [Matrix.neg_apply, L, Matrix.diagonal_mul, Matrix.sub_apply]
    change -((if i = 0 ∨ i = 1 then t⁻¹ else 1) * (M i j).eval t) = _
    by_cases hi : i = 0 ∨ i = 1
    · simp only [M, hi, ite_true, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C, neg_inv_mul_sub ht]
      congr 1
      by_cases hij : i = j
      · subst hij
        rcases hi with rfl | rfl <;>
          simp [dB, lastCases_three, mul_comm]
      · simp [Matrix.diagonal_apply_ne _ hij]
    · by_cases h22 : i = 2 ∧ j = 2
      · rcases h22 with ⟨rfl, rfl⟩
        simp [M, dB, lastCases_three]
      · have hdiag : Matrix.diagonal (Fin.lastCases 0 dB) i j = 0 := by
          by_cases hij : i = j
          · subst hij
            cases i using fin4_rec <;> simp_all [lastCases_three]
          · exact Matrix.diagonal_apply_ne _ hij
        simp [M, hi, h22, hdiag]
  have hresC : L * (Polynomial.evalRingHom t).mapMatrix N =
      C - Matrix.diagonal (Fin.lastCases 0 dC) := by
    ext i j
    simp only [L, Matrix.diagonal_mul, Matrix.sub_apply]
    change (if i = 0 ∨ i = 1 then t⁻¹ else 1) * (N i j).eval t = _
    by_cases hi : i = 0 ∨ i = 1
    · simp only [N, hi, ite_true, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C, inv_mul_add_sub ht]
      congr 1
      by_cases hij : i = j
      · subst hij
        rcases hi with rfl | rfl <;> simp [dC, lastCases_three]
      · simp [hij]
    · by_cases h22 : i = 2 ∧ j = 2
      · rcases h22 with ⟨rfl, rfl⟩
        simp [N, dC, lastCases_three]
      · have hdiag : Matrix.diagonal (Fin.lastCases 0 dC) i j = 0 := by
          by_cases hij : i = j
          · subst hij
            cases i using fin4_rec <;> simp_all [lastCases_three]
          · exact Matrix.diagonal_apply_ne _ hij
        simp [N, hi, h22, hdiag]
  refine ⟨dB, dC, ?_⟩
  have hs := hasRankLe_slice_scaling (hasRankLe_mul_left L hp)
    (fun k : Fin 2 ↦ if k = 0 then -1 else 1)
  convert hs using 1
  funext k
  by_cases hk : k = 0
  · simpa only [hk, ite_true, neg_one_smul] using hresB.symm
  · simpa only [hk, ite_false, one_smul] using hresC.symm

/-- Independent crossing forms give supported corrections without a slice normalization. -/
theorem exists_supported_diagonal_perturbation_of_crossing_minor_ne_zero
    (B C : Matrix (Fin 4) (Fin 4) ℂ) (hB : B 3 3 = 0) (hC : C 3 3 = 0)
    (h : B 2 3 * C 3 2 - C 2 3 * B 3 2 ≠ 0) :
    ∃ d e : Fin 3 → ℂ, HasRankLe (fun k : Fin 2 ↦
      if k = 0 then B - Matrix.diagonal (Fin.lastCases 0 d)
      else C - Matrix.diagonal (Fin.lastCases 0 e)) 4 := by
  let Δ := B 2 3 * C 3 2 - C 2 3 * B 3 2
  have hΔ : Δ ≠ 0 := h
  let B' := (C 2 3 / Δ) • B - (B 2 3 / Δ) • C
  let C' := ((C 3 2 - C 2 3) / Δ) • B + ((B 2 3 - B 3 2) / Δ) • C
  have hB₃₃ : B' 3 3 = 0 := by simp [B', hB, hC]
  have hC₃₃ : C' 3 3 = 0 := by simp [C', hB, hC]
  have hB₂₃ : B' 2 3 = 0 := by
    change C 2 3 / Δ * B 2 3 - B 2 3 / Δ * C 2 3 = 0
    ring
  have hC₂₃ : C' 2 3 = 1 := by
    change (C 3 2 - C 2 3) / Δ * B 2 3 + (B 2 3 - B 3 2) / Δ * C 2 3 = 1
    rw [show (C 3 2 - C 2 3) / Δ * B 2 3 + (B 2 3 - B 3 2) / Δ * C 2 3 = Δ / Δ by
      dsimp only [Δ]; ring, div_self hΔ]
  have hB₃₂ : B' 3 2 = -1 := by
    change C 2 3 / Δ * B 3 2 - B 2 3 / Δ * C 3 2 = -1
    rw [show C 2 3 / Δ * B 3 2 - B 2 3 / Δ * C 3 2 = -(Δ / Δ) by
      dsimp only [Δ]; ring, div_self hΔ]
  have hC₃₂ : C' 3 2 = 1 := by
    change (C 3 2 - C 2 3) / Δ * B 3 2 + (B 2 3 - B 3 2) / Δ * C 3 2 = 1
    rw [show (C 3 2 - C 2 3) / Δ * B 3 2 + (B 2 3 - B 3 2) / Δ * C 3 2 = Δ / Δ by
      dsimp only [Δ]; ring, div_self hΔ]
  obtain ⟨d, e, hp⟩ := exists_supported_diagonal_perturbation_of_crossing_normalized B' C'
    hB₃₃ hC₃₃ hB₂₃ hC₂₃ hB₃₂ hC₃₂
  have hBrec : (B 2 3 - B 3 2) • B' + B 2 3 • C' = B := by
    ext i j
    simp only [B', C', Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [show (B 2 3 - B 3 2) * (C 2 3 / Δ * B i j - B 2 3 / Δ * C i j) +
        B 2 3 * ((C 3 2 - C 2 3) / Δ * B i j + (B 2 3 - B 3 2) / Δ * C i j) =
        (Δ / Δ) * B i j by dsimp only [Δ]; ring, div_self hΔ, one_mul]
  have hCrec : (C 2 3 - C 3 2) • B' + C 2 3 • C' = C := by
    ext i j
    simp only [B', C', Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [show (C 2 3 - C 3 2) * (C 2 3 / Δ * B i j - B 2 3 / Δ * C i j) +
        C 2 3 * ((C 3 2 - C 2 3) / Δ * B i j + (B 2 3 - B 3 2) / Δ * C i j) =
        (Δ / Δ) * C i j by dsimp only [Δ]; ring, div_self hΔ, one_mul]
  let R : Matrix (Fin 2) (Fin 2) ℂ :=
    !![B 2 3 - B 3 2, B 2 3; C 2 3 - C 3 2, C 2 3]
  refine ⟨fun i ↦ (B 2 3 - B 3 2) * d i + B 2 3 * e i,
    fun i ↦ (C 2 3 - C 3 2) * d i + C 2 3 * e i, ?_⟩
  convert hasRankLe_slice_map R hp using 1
  funext k
  rw [Fin.sum_univ_two]
  cases k using fin2_rec
  · dsimp only [R, Matrix.of_apply, fin2_0, fin2_1]
    simp only [ite_true, ite_false, Fin.reduceEq, smul_sub]
    rw [sub_add_sub_comm, hBrec, smul_diag_lastCases_add]
  · dsimp only [R, Matrix.of_apply, fin2_0, fin2_1]
    simp only [ite_true, ite_false, Fin.reduceEq, smul_sub]
    rw [sub_add_sub_comm, hCrec, smul_diag_lastCases_add]

/-- The normal-rank-at-most-two branch of the singular-pencil argument costs at most four. -/
theorem hasRankLe_pencil_four_of_matrix_ranks_le_two
    (A B : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.rank ≤ 2) (hB : B.rank ≤ 2) :
    HasRankLe (fun k : Fin 2 ↦ if k = 0 then A else B) 4 :=
  hasRankLe_mono (hasRankLe_pencil_le_sum_matrix_ranks A B) (Nat.add_le_add hA hB)

/-- A rank-two third slice and a five-term pencil give the required seven terms. -/
theorem hasRankLe_seven_of_rankTwo_slice_and_pencil
    (T : Tensor3 ℂ 4 4 3) (hT : (T 2).rank ≤ 2)
    (hp : HasRankLe (fun k : Fin 2 ↦ T k.castSucc) 5) : HasRankLe T 7 :=
  hasRankLe_mono (hasRankLe_of_last_slice T hp) (Nat.add_le_add_left hT 5)

/-- The rank-two-slice branch when the complementary regular pencil has a cyclic quotient. -/
theorem hasRankLe_seven_of_rankTwo_slice_and_cyclic_pencil
    (T : Tensor3 ℂ 4 4 3) (hT : (T 2).rank ≤ 2) (hA : (T 0).det ≠ 0)
    (b : Module.Basis (Fin 4) ℂ (Fin 4 → ℂ))
    (hb : ∀ j : Fin 3, ((T 0)⁻¹ * T 1).mulVec (b j.castSucc) = b j.succ) :
    HasRankLe T 7 := by
  apply hasRankLe_seven_of_rankTwo_slice_and_pencil T hT
  convert hasRankLe_regular_pencil_of_cyclic_basis (T 0) (T 1) hA b hb using 1
  funext k
  cases k using fin2_rec <;> rfl

/-- A rank-one third slice also allows the six-term exceptional pencil. -/
theorem hasRankLe_seven_of_rankOne_slice_and_pencil
    (T : Tensor3 ℂ 4 4 3) (hT : (T 2).rank ≤ 1)
    (hp : HasRankLe (fun k : Fin 2 ↦ T k.castSucc) 6) : HasRankLe T 7 :=
  hasRankLe_mono (hasRankLe_of_last_slice T hp) (Nat.add_le_add_left hT 6)

/-- The exceptional regular pencil `I, J₂(λ) ⊕ J₂(λ)` has an exact six-term decomposition. -/
theorem hasRankLe_jordan_two_two_pencil (lam : ℂ) :
    HasRankLe (fun k : Fin 2 ↦ if k = 0 then 1 else
      !![lam, 1, 0, 0; 0, lam, 0, 0; 0, 0, lam, 1; 0, 0, 0, lam]) 6 := by
  let e (l : Fin 4) : Fin 4 → ℂ := fun i ↦ if i = l then 1 else 0
  let w : Fin 2 → ℂ := fun k ↦ if k = 0 then 0 else 1
  have hd := hasRankLe_of_diag (fun k : Fin 2 ↦ fun _ : Fin 4 ↦ if k = 0 then 1 else lam)
  have h₁ := hasRankLe_rankOne (e 0) (e 1) w
  have h₂ := hasRankLe_rankOne (e 2) (e 3) w
  convert hasRankLe_add hd (hasRankLe_add h₁ h₂) using 1
  funext k
  cases k using fin2_rec
  · ext i j; simp [w, rankOne, Matrix.one_apply]
  · ext i j
    change !![lam, 1, 0, 0; 0, lam, 0, 0; 0, 0, lam, 1; 0, 0, 0, lam] i j =
      Matrix.diagonal (fun _ : Fin 4 ↦ lam) i j +
        (rankOne (e 0) (e 1) w 1 i j + rankOne (e 2) (e 3) w 1 i j)
    cases i using fin4_rec <;> cases j using fin4_rec <;>
      dsimp only [e, w, rankOne, Matrix.of_apply, fin4_0, fin4_1, fin4_2, fin4_3] <;>
      simp only [Matrix.diagonal_apply, Fin.reduceEq, ite_true, ite_false,
        mul_zero, mul_one, add_zero, zero_add]

/-- A rank-one map with image outside the kernel cannot anticommute with a square-zero map. -/
theorem squareZero_rankOne_anticommutator_ne_zero
    (C : Matrix (Fin 4) (Fin 4) ℂ) (u v : Fin 4 → ℂ) (hC : C * C = 0)
    (hu : C.mulVec u ≠ 0) (hv : v ≠ 0) :
    C * Matrix.vecMulVec u v + Matrix.vecMulVec u v * C ≠ 0 := by
  intro h
  have hCRC : C * Matrix.vecMulVec u v * C = 0 := by
    have hh := congrArg (fun M ↦ C * M) h
    simpa only [Matrix.mul_add, ← Matrix.mul_assoc, hC, Matrix.zero_mul, zero_add,
      Matrix.mul_zero] using hh
  have hvC : Matrix.vecMul v C = 0 := by
    apply (Matrix.vecMulVec_eq_zero.mp ?_).resolve_left hu
    simpa only [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul] using hCRC
  have hRC : Matrix.vecMulVec u v * C = 0 := by
    rw [Matrix.vecMulVec_mul, hvC]
    simp
  have hCR : C * Matrix.vecMulVec u v = 0 := by simpa only [hRC, add_zero] using h
  exact hv ((Matrix.vecMulVec_eq_zero.mp
    (by simpa only [Matrix.mul_vecMulVec] using hCR)).resolve_left hu)

/-- The rank-one correction in the exceptional branch has nonzero square and zero trace. -/
theorem squareZero_rankOne_correction
    (C : Matrix (Fin 4) (Fin 4) ℂ) (u v : Fin 4 → ℂ) (hC : C * C = 0)
    (hu : C.mulVec u ≠ 0) (hv : v ≠ 0) (hvu : v ⬝ᵥ u = 0) :
    (C + Matrix.vecMulVec u v) * (C + Matrix.vecMulVec u v) ≠ 0 ∧
      (C + Matrix.vecMulVec u v).trace = 0 := by
  have hR : Matrix.vecMulVec u v * Matrix.vecMulVec u v = 0 := by
    rw [Matrix.vecMulVec_mul_vecMulVec, hvu]
    simp
  constructor
  · simpa only [Matrix.add_mul, Matrix.mul_add, hC, hR, zero_add, add_zero, add_comm] using
      squareZero_rankOne_anticommutator_ne_zero C u v hC hu hv
  · have htr : C.trace = 0 :=
      (Matrix.isNilpotent_trace_of_isNilpotent ⟨2, by simpa only [pow_two] using hC⟩).eq_zero
    rw [Matrix.trace_add, htr, Matrix.trace_vecMulVec, dotProduct_comm, hvu, add_zero]

/-- A common zero final diagonal entry saves one term in a diagonal tensor decomposition. -/
theorem hasRankLe_diagonal_last_zero {K : Type*} [CommSemiring K] {m p : ℕ}
    (d : Fin p → Fin m → K) :
    HasRankLe (fun k ↦ Matrix.diagonal (Fin.lastCases 0 (d k))) m := by
  classical
  have hne (l : Fin m) : Fin.last m ≠ l.castSucc := (Fin.castSucc_ne_last l).symm
  refine ⟨fun l i ↦ if i = l.castSucc then 1 else 0,
    fun l j ↦ if j = l.castSucc then 1 else 0, fun l k ↦ d k l, ?_⟩
  intro k i j
  induction i using Fin.lastCases with
  | last => simp [Matrix.diagonal_apply, hne]
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp [hne]
    | cast j =>
      by_cases hij : i = j
      · subst j; simp
      · simp [hij]

/-- A common zero last row lets us project away the fourth diagonal correction. -/
theorem exists_supported_diagonal_perturbation_of_last_row_zero
    (B C : Matrix (Fin 4) (Fin 4) ℂ)
    (hB : ∀ j, B 3 j = 0) (hC : ∀ j, C 3 j = 0) :
    ∃ d e : Fin 3 → ℂ, HasRankLe (fun k : Fin 2 ↦
      if k = 0 then B - Matrix.diagonal (Fin.lastCases 0 d)
      else C - Matrix.diagonal (Fin.lastCases 0 e)) 4 := by
  obtain ⟨d, e, hp⟩ := exists_diagonal_perturbation_rank_le_four B C
  let P : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.diagonal (Fin.lastCases 0 (fun _ : Fin 3 ↦ 1))
  have hPB : P * B = B := by
    ext i j
    induction i using Fin.lastCases with
    | last => simp [P, Matrix.diagonal_mul, hB]
    | cast i => simp [P, Matrix.diagonal_mul]
  have hPC : P * C = C := by
    ext i j
    induction i using Fin.lastCases with
    | last => simp [P, Matrix.diagonal_mul, hC]
    | cast i => simp [P, Matrix.diagonal_mul]
  have hPD (d : Fin 4 → ℂ) : P * Matrix.diagonal d =
      Matrix.diagonal (Fin.lastCases 0 (fun i : Fin 3 ↦ d i.castSucc)) := by
    dsimp only [P]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    induction i using Fin.lastCases with
    | last =>
      change (0 : ℂ) * d 3 = 0
      exact zero_mul _
    | cast i => simp
  refine ⟨fun i ↦ d i.castSucc, fun i ↦ e i.castSucc, ?_⟩
  convert hasRankLe_mul_left P hp using 1
  funext k
  by_cases hk : k = 0 <;> simp [hk, Matrix.mul_sub, hPB, hPC, hPD]

/-- The transposed construction handles a common zero last column. -/
theorem exists_supported_diagonal_perturbation_of_last_column_zero
    (B C : Matrix (Fin 4) (Fin 4) ℂ)
    (hB : ∀ i, B i 3 = 0) (hC : ∀ i, C i 3 = 0) :
    ∃ d e : Fin 3 → ℂ, HasRankLe (fun k : Fin 2 ↦
      if k = 0 then B - Matrix.diagonal (Fin.lastCases 0 d)
      else C - Matrix.diagonal (Fin.lastCases 0 e)) 4 := by
  obtain ⟨d, e, hp⟩ :=
    exists_supported_diagonal_perturbation_of_last_row_zero B.transpose C.transpose hB hC
  refine ⟨d, e, ?_⟩
  simpa only [apply_ite, Matrix.transpose_sub, Matrix.transpose_transpose,
    Matrix.diagonal_transpose] using hasRankLe_transpose hp

/-- Once the three supported diagonal corrections are found, the Schur case costs `3 + 4`.
The existence of the corrections is an additional hypothesis here. -/
theorem hasRankLe_seven_of_rankThree_diagonal_perturbation
    (T : Tensor3 ℂ 4 4 3)
    (h₀ : T 0 = Matrix.diagonal (Fin.lastCases 0 (fun _ : Fin 3 ↦ 1)))
    (d : Fin 2 → Fin 3 → ℂ)
    (hp : HasRankLe (fun k : Fin 2 ↦
      if k = 0 then T 1 - Matrix.diagonal (Fin.lastCases 0 (d 0))
      else T 2 - Matrix.diagonal (Fin.lastCases 0 (d 1))) 4) : HasRankLe T 7 := by
  let D : Fin 3 → Fin 3 → ℂ := ![fun _ ↦ 1, d 0, d 1]
  let R : Tensor3 ℂ 4 4 3 := fun k ↦
    if k = 0 then 0 else if k = 1 then T 1 - Matrix.diagonal (Fin.lastCases 0 (d 0))
    else T 2 - Matrix.diagonal (Fin.lastCases 0 (d 1))
  have hR : HasRankLe R 4 := by
    rcases hp with ⟨a, b, c, hc⟩
    refine ⟨a, b, fun l k ↦ if k = 0 then 0 else if k = 1 then c l 0 else c l 1, ?_⟩
    intro k i j
    cases k using fin3_rec
    · simp [R]
    · simpa [R] using hc 0 i j
    · simpa [R] using hc 1 i j
  have hsplit : T = (fun k ↦ Matrix.diagonal (Fin.lastCases 0 (D k))) + R := by
    funext k
    cases k using fin3_rec <;> simp [D, R, h₀]
  rw [hsplit]
  exact hasRankLe_add (hasRankLe_diagonal_last_zero D) hR

/-- The nonzero-bottom-right-form branch of the normalized rank-three-slice construction. -/
theorem hasRankLe_seven_of_rankThree_slice_and_bottom_right_ne_zero
    (T : Tensor3 ℂ 4 4 3)
    (h₀ : T 0 = Matrix.diagonal (Fin.lastCases 0 (fun _ : Fin 3 ↦ 1)))
    (h : T 1 3 3 ≠ 0 ∨ T 2 3 3 ≠ 0) : HasRankLe T 7 := by
  obtain ⟨d, e, hp⟩ :=
    exists_supported_diagonal_perturbation_of_bottom_right_ne_zero (T 1) (T 2) h
  exact hasRankLe_seven_of_rankThree_diagonal_perturbation T h₀ ![d, e] hp

/-- Independent crossing entries give the seven-term Schur decomposition. -/
theorem hasRankLe_seven_of_rankThree_slice_and_crossing_minor_ne_zero
    (T : Tensor3 ℂ 4 4 3)
    (h₀ : T 0 = Matrix.diagonal (Fin.lastCases 0 (fun _ : Fin 3 ↦ 1)))
    (h₁ : T 1 3 3 = 0) (h₂ : T 2 3 3 = 0)
    (h : T 1 2 3 * T 2 3 2 - T 2 2 3 * T 1 3 2 ≠ 0) : HasRankLe T 7 := by
  obtain ⟨d, e, hp⟩ :=
    exists_supported_diagonal_perturbation_of_crossing_minor_ne_zero (T 1) (T 2) h₁ h₂ h
  exact hasRankLe_seven_of_rankThree_diagonal_perturbation T h₀ ![d, e] hp

/-- The common-zero-row branch of the normalized rank-three-slice construction. -/
theorem hasRankLe_seven_of_rankThree_slice_and_last_row_zero
    (T : Tensor3 ℂ 4 4 3)
    (h₀ : T 0 = Matrix.diagonal (Fin.lastCases 0 (fun _ : Fin 3 ↦ 1)))
    (h₁ : ∀ j, T 1 3 j = 0) (h₂ : ∀ j, T 2 3 j = 0) : HasRankLe T 7 := by
  obtain ⟨d, e, hp⟩ :=
    exists_supported_diagonal_perturbation_of_last_row_zero (T 1) (T 2) h₁ h₂
  exact hasRankLe_seven_of_rankThree_diagonal_perturbation T h₀ ![d, e] hp

/-- The common-zero-column branch of the normalized rank-three-slice construction. -/
theorem hasRankLe_seven_of_rankThree_slice_and_last_column_zero
    (T : Tensor3 ℂ 4 4 3)
    (h₀ : T 0 = Matrix.diagonal (Fin.lastCases 0 (fun _ : Fin 3 ↦ 1)))
    (h₁ : ∀ i, T 1 i 3 = 0) (h₂ : ∀ i, T 2 i 3 = 0) : HasRankLe T 7 := by
  obtain ⟨d, e, hp⟩ :=
    exists_supported_diagonal_perturbation_of_last_column_zero (T 1) (T 2) h₁ h₂
  exact hasRankLe_seven_of_rankThree_diagonal_perturbation T h₀ ![d, e] hp

/-- Selecting or repeating slices does not increase tensor rank. -/
theorem hasRankLe_slice_reindex {K : Type*} [CommSemiring K] {m n p q r : ℕ}
    {T : Tensor3 K m n p} (hT : HasRankLe T r) (f : Fin q → Fin p) :
    HasRankLe (fun k ↦ T (f k)) r := by
  rcases hT with ⟨a, b, c, hT⟩
  exact ⟨a, b, fun l k ↦ c l (f k), fun k i j ↦ hT (f k) i j⟩

/-- A decomposition of a pencil also decomposes every tuple in its linear span. -/
theorem hasRankLe_of_pencil_span {K : Type*} [CommSemiring K] {m n p r : ℕ}
    (A B : Matrix (Fin m) (Fin n) K) (a b : Fin p → K)
    (hp : HasRankLe (fun k : Fin 2 ↦ if k = 0 then A else B) r) :
    HasRankLe (fun k ↦ a k • A + b k • B) r := by
  convert hasRankLe_slice_map (fun k ↦ ![a k, b k]) hp using 1
  funext k
  simp [Fin.sum_univ_two]

/-- Dependent complex triples reduce to a pencil and hence cost at most seven terms. -/
theorem hasRankLe_seven_of_dependent_slices (T : Tensor3 ℂ 4 4 3)
    (hT : ¬ LinearIndependent ℂ T) : HasRankLe T 7 := by
  classical
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hT
  let e := Equiv.swap i (2 : Fin 3)
  let S : Tensor3 ℂ 4 4 3 := fun k ↦ T (e k)
  have h₂ : c (e 2) ≠ 0 := by simpa [e] using hi
  have hrel : ∑ k, c (e k) • S k = 0 := by
    simpa only [S] using (Equiv.sum_comp e (fun k ↦ c k • T k)).trans hc
  have hz : c (e 2) • S 2 = -(c (e 0) • S 0 + c (e 1) • S 1) := by
    apply eq_neg_of_add_eq_zero_right
    simpa [Fin.sum_univ_three] using hrel
  have hlast : S 2 = -((c (e 2))⁻¹ * c (e 0)) • S 0 +
      -((c (e 2))⁻¹ * c (e 1)) • S 1 := by
    calc
      S 2 = (c (e 2))⁻¹ • (c (e 2) • S 2) := (inv_smul_smul₀ h₂ _).symm
      _ = _ := by rw [hz]; simp [smul_add, smul_smul, add_comm]
  have hS : HasRankLe S 7 := by
    convert hasRankLe_of_pencil_span (S 0) (S 1)
      ![1, 0, -((c (e 2))⁻¹ * c (e 0))] ![0, 1, -((c (e 2))⁻¹ * c (e 1))]
      (hasRankLe_pencil_seven (S 0) (S 1)) using 1
    funext k
    cases k using fin3_rec <;> simp [hlast]
  simpa [S, e] using hasRankLe_slice_reindex hS e

/-- A bound for tensors with one fewer slice gives a bound for any outer-product slice. -/
theorem hasRankLe_of_rankOne_slice_of_maxRankLe {K : Type*} [CommSemiring K]
    {m n p r : ℕ} (hmax : MaxRankLe K m n p r) (T : Tensor3 K m n (p + 1))
    (k : Fin (p + 1)) (u : Fin m → K) (v : Fin n → K)
    (hT : T k = Matrix.of (fun i j ↦ u i * v j)) : HasRankLe T (r + 1) := by
  classical
  let e := Equiv.swap k (Fin.last p)
  have hlast : (fun l ↦ T (e l)) (Fin.last p) = Matrix.of (fun i j ↦ u i * v j) := by
    simpa [e] using hT
  have h := hasRankLe_of_rankOne_last_slice (fun l ↦ T (e l)) u v hlast
    (hmax (fun l : Fin p ↦ T (e l.castSucc)))
  simpa [e] using hasRankLe_slice_reindex h e

/-- Conditional `1 + 7` reduction for any frontal slice, including a zero slice. -/
theorem hasRankLe_eight_of_rankOne_slice (hmax : MaxRankLe ℂ 4 4 3 7)
    (T : Tensor3 ℂ 4 4 4) (k : Fin 4) (u v : Fin 4 → ℂ)
    (hT : T k = Matrix.of (fun i j ↦ u i * v j)) : HasRankLe T 8 :=
  hasRankLe_of_rankOne_slice_of_maxRankLe hmax T k u v hT

/-- The same conditional reduction applies to a mode-A slice. -/
theorem hasRankLe_eight_of_rankOne_modeA_slice (hmax : MaxRankLe ℂ 4 4 3 7)
    (T : Tensor3 ℂ 4 4 4) (k : Fin 4) (u v : Fin 4 → ℂ)
    (hT : modeA T k = Matrix.of (fun i j ↦ u i * v j)) : HasRankLe T 8 := by
  have h := hasRankLe_eight_of_rankOne_slice hmax (modeA T) k u v hT
  exact hasRankLe_modeA (hasRankLe_modeA h)

/-- The same conditional reduction applies to a mode-B slice. -/
theorem hasRankLe_eight_of_rankOne_modeB_slice (hmax : MaxRankLe ℂ 4 4 3 7)
    (T : Tensor3 ℂ 4 4 4) (k : Fin 4) (u v : Fin 4 → ℂ)
    (hT : modeB T k = Matrix.of (fun i j ↦ u i * v j)) : HasRankLe T 8 := by
  have h := hasRankLe_eight_of_rankOne_slice hmax (modeB T) k u v hT
  exact hasRankLe_modeB h

/-- The frontal-slice reduction stated directly using ordinary matrix rank. -/
theorem hasRankLe_eight_of_slice_rank_le_one (hmax : MaxRankLe ℂ 4 4 3 7)
    (T : Tensor3 ℂ 4 4 4) (k : Fin 4) (hT : (T k).rank ≤ 1) : HasRankLe T 8 := by
  obtain ⟨u, v, huv⟩ := exists_outerProduct_of_matrix_rank_le_one (T k) hT
  exact hasRankLe_eight_of_rankOne_slice hmax T k u v huv

/-- The mode-A reduction stated directly using ordinary matrix rank. -/
theorem hasRankLe_eight_of_modeA_slice_rank_le_one (hmax : MaxRankLe ℂ 4 4 3 7)
    (T : Tensor3 ℂ 4 4 4) (k : Fin 4) (hT : (modeA T k).rank ≤ 1) : HasRankLe T 8 := by
  obtain ⟨u, v, huv⟩ := exists_outerProduct_of_matrix_rank_le_one (modeA T k) hT
  exact hasRankLe_eight_of_rankOne_modeA_slice hmax T k u v huv

/-- The mode-B reduction stated directly using ordinary matrix rank. -/
theorem hasRankLe_eight_of_modeB_slice_rank_le_one (hmax : MaxRankLe ℂ 4 4 3 7)
    (T : Tensor3 ℂ 4 4 4) (k : Fin 4) (hT : (modeB T k).rank ≤ 1) : HasRankLe T 8 := by
  obtain ⟨u, v, huv⟩ := exists_outerProduct_of_matrix_rank_le_one (modeB T k) hT
  exact hasRankLe_eight_of_rankOne_modeB_slice hmax T k u v huv

/-- The only exceptional regular quotient, expressed without choosing a Jordan basis. -/
def IsExceptional443Quotient (X : Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  let N := X - (X.trace / 4) • 1
  N * N = 0 ∧ N.rank = 2

/-- The remaining structural classification: outside the exception there is one cyclic block
and a scalar remainder. This statement asks for matrix identities, not a tensor-rank bound. -/
def Regular443NormalFormGap : Prop :=
  ∀ X : Matrix (Fin 4) (Fin 4) ℂ, ¬ IsExceptional443Quotient X →
    ∃ S V Y : Matrix (Fin 4) (Fin 4) ℂ, S * V = 1 ∧ X = S * Y * V ∧
      ((∃ a, Y = companionFour a) ∨
       (∃ a lam, Y = companionThreeScalar a lam) ∨
       (∃ a lam mu, Y = companionTwoScalars a lam mu) ∨
       ∃ d, Y = Matrix.diagonal d)

/-- Degree four: produce a cyclic basis directly, without a Jordan normal form. -/
def Regular443DegreeFourCyclicGap : Prop :=
  ∀ X : Matrix (Fin 4) (Fin 4) ℂ, (minpoly ℂ X).natDegree = 4 →
    ∃ b : Module.Basis (Fin 4) ℂ (Fin 4 → ℂ),
      ∀ j : Fin 3, X.mulVec (b j.castSucc) = b j.succ

/-- Degree three: split off the one-dimensional invariant complement of a cyclic block. -/
def Regular443DegreeThreeBlockGap : Prop :=
  ∀ X : Matrix (Fin 4) (Fin 4) ℂ, (minpoly ℂ X).natDegree = 3 →
    ∃ (S V : Matrix (Fin 4) (Fin 4) ℂ) (a : Fin 3 → ℂ) (lam : ℂ),
      S * V = 1 ∧ X = S * companionThreeScalar a lam * V

/-- Degree two: outside the rank-two square-zero exception, only one cyclic block is needed. -/
def Regular443DegreeTwoBlockGap : Prop :=
  ∀ X : Matrix (Fin 4) (Fin 4) ℂ, (minpoly ℂ X).natDegree = 2 →
    ¬ IsExceptional443Quotient X →
    ∃ S V Y : Matrix (Fin 4) (Fin 4) ℂ, S * V = 1 ∧ X = S * Y * V ∧
      ((∃ a lam mu, Y = companionTwoScalars a lam mu) ∨ ∃ d, Y = Matrix.diagonal d)

/-- A full-degree minimal polynomial gives four independent successive iterates. -/
theorem gap_regular443DegreeFourCyclic : Regular443DegreeFourCyclicGap := by
  classical
  intro M hM
  let f := M.toLin'
  obtain ⟨v, hv⟩ := Module.exists_ker_toSpanSingleton_eq_annihilator
    (R := ℂ[X]) (M := Module.AEval' f)
  let w := (Module.AEval'.of f).symm v
  have hsep (p : ℂ[X]) (hp : (Polynomial.aeval f p) w = 0) :
      Polynomial.aeval f p = 0 := by
    have hpv : p ∈ LinearMap.ker (LinearMap.toSpanSingleton ℂ[X] _ v) := hp
    have hpall := Module.mem_annihilator.mp (hv ▸ hpv)
    apply LinearMap.ext
    intro z
    exact hpall ((Module.AEval'.of f) z)
  have hdeg : (minpoly ℂ f).natDegree = 4 := by simpa [f] using hM
  have hli : LinearIndependent ℂ (fun i : Fin 4 ↦ (f ^ i.val) w) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    let p : ℂ[X] := ∑ j : Fin 4, Polynomial.monomial j.val (c j)
    have hp : Polynomial.aeval f p = 0 := hsep p (by
      simpa [p, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one] using hc)
    have hpdeg : p.natDegree ≤ 3 :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j _ ↦
        (Polynomial.natDegree_monomial_le _).trans (by omega))
    have hpzero : p = 0 := Polynomial.eq_zero_of_dvd_of_natDegree_lt
      (minpoly.dvd ℂ f hp) (by rw [hdeg]; omega)
    have hi := congrArg (fun q : ℂ[X] ↦ q.coeff i.val) hpzero
    simpa [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
      Fin.val_inj] using hi
  refine ⟨basisOfPiSpaceOfLinearIndependent hli, ?_⟩
  intro j
  change f ((basisOfPiSpaceOfLinearIndependent hli) j.castSucc) =
    (basisOfPiSpaceOfLinearIndependent hli) j.succ
  simp only [coe_basisOfPiSpaceOfLinearIndependent, Fin.val_castSucc, Fin.val_succ, pow_succ']
  rfl

/-- Minimal-polynomial degree one is precisely the scalar case. -/
theorem exists_diagonal_of_minpoly_degree_one (X : Matrix (Fin 4) (Fin 4) ℂ)
    (hX : (minpoly ℂ X).natDegree = 1) : ∃ d, X = Matrix.diagonal d := by
  obtain ⟨lam, hlam⟩ := minpoly.natDegree_eq_one_iff.mp hX
  exact ⟨fun _ ↦ lam, hlam.symm⟩

/-- The regular classification reduces to the three non-scalar minimal-polynomial degrees. -/
theorem gap_regular443NormalForm_of_minpoly_subgaps
    (hfour : Regular443DegreeFourCyclicGap) (hthree : Regular443DegreeThreeBlockGap)
    (htwo : Regular443DegreeTwoBlockGap) : Regular443NormalFormGap := by
  intro X hX
  have hpos := minpoly.natDegree_pos (Matrix.isIntegral X)
  have hle : (minpoly ℂ X).natDegree ≤ 4 := by
    simpa using Polynomial.natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly X)
      (Matrix.charpoly_monic X).ne_zero
  have hcases : (minpoly ℂ X).natDegree = 1 ∨ (minpoly ℂ X).natDegree = 2 ∨
      (minpoly ℂ X).natDegree = 3 ∨ (minpoly ℂ X).natDegree = 4 := by omega
  rcases hcases with hone | htwo' | hthree' | hfour'
  · exact ⟨1, 1, X, by simp, by simp,
      Or.inr (Or.inr (Or.inr (exists_diagonal_of_minpoly_degree_one X hone)))⟩
  · obtain ⟨S, V, Y, hSV, hXY, hY⟩ := htwo X htwo' hX
    exact ⟨S, V, Y, hSV, hXY, Or.inr (Or.inr hY)⟩
  · obtain ⟨S, V, a, lam, hSV, hXY⟩ := hthree X hthree'
    exact ⟨S, V, companionThreeScalar a lam, hSV, hXY,
      Or.inr (Or.inl ⟨a, lam, rfl⟩)⟩
  · obtain ⟨b, hb⟩ := hfour X hfour'
    let a := b.repr (X.mulVec (b 3))
    have hc : LinearMap.toMatrix b b X.toLin' = companionFour a :=
      toMatrix_eq_companionFour X b hb
    let b₀ := Pi.basisFun ℂ (Fin 4)
    refine ⟨b₀.toMatrix b, b.toMatrix b₀, companionFour a,
      b₀.toMatrix_mul_toMatrix_flip b, ?_, Or.inl ⟨a, rfl⟩⟩
    rw [← hc, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
    exact (LinearMap.toMatrix'_toLin' X).symm

/-- Only the normal-rank-three singular-pencil construction remains in the singular case. -/
def Singular443RankThreeGap : Prop :=
  ∀ B C : Matrix (Fin 4) (Fin 4) ℂ,
    (∀ s t : ℂ, (s • B + t • C).det = 0) →
    (∃ s t : ℂ, (s • B + t • C).rank = 3) →
    HasRankLe (fun k : Fin 2 ↦ if k = 0 then B else C) 5

/-- A constant right or left null vector of both matrices of the pencil. -/
def HasCommonKernel443 (B C : Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  (∃ v : Fin 4 → ℂ, v ≠ 0 ∧ B.mulVec v = 0 ∧ C.mulVec v = 0) ∨
    ∃ u : Fin 4 → ℂ, u ≠ 0 ∧ Matrix.vecMul u B = 0 ∧ Matrix.vecMul u C = 0

/-- The constant-kernel branch: delete the zero row or column, then use a three-by-three
regular pencil and restore the remaining column or row. -/
def Singular443CommonKernelGap : Prop :=
  ∀ B C : Matrix (Fin 4) (Fin 4) ℂ,
    (∀ s t : ℂ, (s • B + t • C).det = 0) →
    (∃ s t : ℂ, (s • B + t • C).rank = 3) → HasCommonKernel443 B C →
    HasRankLe (fun k : Fin 2 ↦ if k = 0 then B else C) 5

/-- The moving-kernel branch requests exact factors for one rank-one perturbation.
It isolates the primitive-adjugate and square-free-contraction construction. -/
def Singular443MovingKernelPerturbationGap : Prop :=
  ∀ B C : Matrix (Fin 4) (Fin 4) ℂ,
    (∀ s t : ℂ, (s • B + t • C).det = 0) →
    (∃ s t : ℂ, (s • B + t • C).rank = 3) → ¬ HasCommonKernel443 B C →
    ∃ (u v : Fin 4 → ℂ) (ell : Fin 2 → ℂ)
      (S V : Matrix (Fin 4) (Fin 4) ℂ) (d : Fin 2 → Fin 4 → ℂ),
      ∀ k, (if k = 0 then B else C) + ell k • Matrix.vecMulVec u v =
        S * Matrix.diagonal (d k) * V

/-- Constant kernels and an exact moving-kernel perturbation exhaust normal rank three. -/
theorem gap_singular443RankThree_of_subgaps (hconstant : Singular443CommonKernelGap)
    (hmoving : Singular443MovingKernelPerturbationGap) : Singular443RankThreeGap := by
  classical
  intro B C hsing hrank
  by_cases hkernel : HasCommonKernel443 B C
  · exact hconstant B C hsing hrank hkernel
  · obtain ⟨u, v, ell, S, V, d, hpert⟩ := hmoving B C hsing hrank hkernel
    have hd := hasRankLe_diagonal_factors S V d
    have hc := hasRankLe_rankOne u v (fun k ↦ -ell k)
    convert hasRankLe_add hd hc using 1
    funext k i j
    change (if k = 0 then B else C) i j =
      (S * Matrix.diagonal (d k) * V) i j + rankOne u v (fun k ↦ -ell k) k i j
    rw [← hpert k]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      rankOne, Matrix.of_apply]
    ring

/-- The precise geometric remainder in the persistent exceptional rank-two family.
The anticommutator and trace calculations for the requested splitting are already proved. -/
def Exceptional443SplittingGap : Prop :=
  ∀ A C : Matrix (Fin 4) (Fin 4) ℂ, A.rank = 2 → C * C = 0 → C.rank = 2 →
    (∀ t : ℂ, IsExceptional443Quotient (C + t • A)) →
    ∃ u v x y : Fin 4 → ℂ,
      A = Matrix.vecMulVec u v + Matrix.vecMulVec x y ∧
      v ⬝ᵥ u = 0 ∧ C.mulVec u ≠ 0 ∧ v ≠ 0

/-- Persistence at parameters `1` and `-1` forces a singular rank-two slice to be square-zero.
The scalar part vanishes because a nonzero scalar plus a nilpotent matrix is a unit. -/
theorem squareZero_of_persistent_exceptional443
    (A C : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.rank = 2) (hC : C * C = 0)
    (hall : ∀ t : ℂ, IsExceptional443Quotient (C + t • A)) : A * A = 0 := by
  let a := A.trace / 4
  let D := A - a • 1
  have htrC : C.trace = 0 :=
    (Matrix.isNilpotent_trace_of_isNilpotent ⟨2, by simpa only [pow_two] using hC⟩).eq_zero
  have hcenter (t : ℂ) : C + t • A - ((C + t • A).trace / 4) • 1 = C + t • D := by
    ext i j
    simp only [Matrix.trace_add, Matrix.trace_smul, htrC, zero_add, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, D, a]
    ring
  have hp : (C + D) * (C + D) = 0 := by
    have hp' : (C + (1 : ℂ) • A - ((C + (1 : ℂ) • A).trace / 4) • 1) *
        (C + (1 : ℂ) • A - ((C + (1 : ℂ) • A).trace / 4) • 1) = 0 := (hall 1).1
    rw [hcenter] at hp'
    simpa only [one_smul] using hp'
  have hm : (C - D) * (C - D) = 0 := by
    have hm' : (C + (-1 : ℂ) • A - ((C + (-1 : ℂ) • A).trace / 4) • 1) *
        (C + (-1 : ℂ) • A - ((C + (-1 : ℂ) • A).trace / 4) • 1) = 0 := (hall (-1)).1
    rw [hcenter] at hm'
    simpa only [neg_one_smul, ← sub_eq_add_neg] using hm'
  have hD : D * D = 0 := by
    ext i j
    change (D * D) i j = 0
    have hp' := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦ M i j) hp
    have hm' := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦ M i j) hm
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, hC,
      Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at hp' hm'
    linear_combination (hp' + hm') / 2
  have ha : a = 0 := by
    by_contra ha
    have hn : IsNilpotent D := ⟨2, by simpa only [pow_two] using hD⟩
    have hu : IsUnit (a • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
      simpa only [Algebra.algebraMap_eq_smul_one] using
        (isUnit_iff_ne_zero.mpr ha).map (algebraMap ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    have hc : Commute D (a • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
      change D * (a • 1) = (a • 1) * D
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    have hunit : IsUnit A := by
      simpa [D] using hn.isUnit_add_left_of_commute hu hc
    have hr := Matrix.rank_of_isUnit A hunit
    norm_num [hA] at hr
  simpa only [D, ha, zero_smul, sub_zero] using hD

/-- An image basis splits a rank-two square-zero map into two rank-one maps.
If `C * A` is nonzero, one image vector can be chosen outside the kernel of `C`. -/
theorem exists_rankTwo_squareZero_splitting443
    (A C : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.rank = 2) (hAA : A * A = 0)
    (hCA : C * A ≠ 0) :
    ∃ u v x y : Fin 4 → ℂ,
      A = Matrix.vecMulVec u v + Matrix.vecMulVec x y ∧
      v ⬝ᵥ u = 0 ∧ C.mulVec u ≠ 0 ∧ v ≠ 0 := by
  classical
  let S := Submodule.span ℂ (Set.range A.col)
  have hdim : Module.finrank ℂ S = 2 := (Matrix.rank_eq_finrank_span_cols A).symm.trans hA
  let b := (Module.finBasis ℂ S).reindex (finCongr hdim)
  let x (j : Fin 4) : S := ⟨A.col j, Submodule.subset_span ⟨j, rfl⟩⟩
  let v (l : Fin 2) (j : Fin 4) := b.repr (x j) l
  have hsum (z : Fin 4 → ℂ) : (∑ j, z j • x j).val = A.mulVec z := by
    ext i
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    change (∑ j, z j * A i j) = ∑ j, A i j * z j
    exact Finset.sum_congr rfl (fun j _ ↦ mul_comm _ _)
  have hcoord (z : Fin 4 → ℂ) (l : Fin 2) :
      b.repr (∑ j, z j • x j) l = v l ⬝ᵥ z := by
    simp [v, dotProduct, mul_comm]
  have himage (l : Fin 2) : ∃ z, A.mulVec z = (b l).val := by
    have hb : (b l).val ∈ LinearMap.range A.mulVecLin := by
      rw [Matrix.range_mulVecLin]
      exact (b l).property
    exact hb
  have hv (l : Fin 2) : v l ≠ 0 := by
    obtain ⟨z, hz⟩ := himage l
    have hs : (∑ j, z j • x j) = b l := Subtype.ext ((hsum z).trans hz)
    have h := hcoord z l
    rw [hs] at h
    intro hzv
    simp [hzv] at h
  have hvu (l : Fin 2) : v l ⬝ᵥ (b l).val = 0 := by
    obtain ⟨z, hz⟩ := himage l
    have hz' : A.mulVec (b l).val = 0 := by
      rw [← hz, Matrix.mulVec_mulVec, hAA, Matrix.zero_mulVec]
    have hs : (∑ j, (b l).val j • x j) = 0 :=
      Subtype.ext ((hsum (b l).val).trans hz')
    rw [← hcoord, hs]
    simp
  have hsplit : A = Matrix.vecMulVec (b 0).val (v 0) +
      Matrix.vecMulVec (b 1).val (v 1) := by
    ext i j
    have h := congrArg (fun z : S ↦ z.val i) (b.sum_repr (x j))
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h
    change (∑ l : Fin 2, v l j * (b l).val i) = A i j at h
    change A i j = (b 0).val i * v 0 j + (b 1).val i * v 1 j
    simpa [Fin.sum_univ_two, mul_comm] using h.symm
  by_cases hzero : C.mulVec (b 0).val = 0
  · have hnot : C.mulVec (b 1).val ≠ 0 := by
      intro hz
      apply hCA
      rw [hsplit, Matrix.mul_add, Matrix.mul_vecMulVec, Matrix.mul_vecMulVec, hzero, hz]
      simp
    exact ⟨(b 1).val, v 1, (b 0).val, v 0, hsplit.trans (add_comm _ _),
      hvu 1, hnot, hv 1⟩
  · exact ⟨(b 0).val, v 0, (b 1).val, v 1, hsplit, hvu 0, hzero, hv 0⟩

/-- The remaining geometry: the two image planes in a persistent exceptional family
cannot coincide. For square-zero rank-two maps this is expressed by `C * A ≠ 0`. -/
def Exceptional443ImageTransversalityGap : Prop :=
  ∀ A C : Matrix (Fin 4) (Fin 4) ℂ, A.rank = 2 → A * A = 0 →
    C * C = 0 → C.rank = 2 →
    (∀ t : ℂ, IsExceptional443Quotient (C + t • A)) → C * A ≠ 0

/-- Equal image planes would give a two-dimensional invertible pencil with a singular member. -/
theorem gap_exceptional443ImageTransversality : Exceptional443ImageTransversalityGap := by
  classical
  intro A C hA hAA hCC hC hall hCA
  have hdim (B : Matrix (Fin 4) (Fin 4) ℂ) (hB : B.rank = 2) :
      Module.finrank ℂ (LinearMap.ker B.mulVecLin) = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    have hV : Module.finrank ℂ (Fin 4 → ℂ) = 4 := by simp
    rw [hV] at h
    change B.rank + Module.finrank ℂ (LinearMap.ker B.mulVecLin) = 4 at h
    omega
  have hle (B D : Matrix (Fin 4) (Fin 4) ℂ) (hDB : D * B = 0) :
      LinearMap.range B.mulVecLin ≤ LinearMap.ker D.mulVecLin := by
    rintro _ ⟨z, rfl⟩
    change D.mulVec (B.mulVec z) = 0
    rw [Matrix.mulVec_mulVec, hDB, Matrix.zero_mulVec]
  have hsq (B : Matrix (Fin 4) (Fin 4) ℂ) (hB : B.rank = 2) (hBB : B * B = 0) :
      LinearMap.range B.mulVecLin = LinearMap.ker B.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq (hle B B hBB) (hB.trans (hdim B hB).symm)
  have hAC : LinearMap.range A.mulVecLin = LinearMap.ker C.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq (hle A C hCA) (hA.trans (hdim C hC).symm)
  have hrange : LinearMap.range A.mulVecLin = LinearMap.range C.mulVecLin :=
    hAC.trans (hsq C hC hCC).symm
  have hker : LinearMap.ker A.mulVecLin = LinearMap.ker C.mulVecLin :=
    (hsq A hA hAA).symm.trans hAC
  let S := LinearMap.range C.mulVecLin
  let a : (Fin 4 → ℂ) →ₗ[ℂ] S := A.mulVecLin.codRestrict S (fun z ↦ by
    change A.mulVecLin z ∈ LinearMap.range C.mulVecLin
    rw [← hrange]
    exact ⟨z, rfl⟩)
  have hka : LinearMap.ker a = LinearMap.ker C.mulVecLin := by
    simpa only [a, LinearMap.ker_codRestrict] using hker
  let g := (LinearMap.ker C.mulVecLin).liftQ a hka.ge
  have hg : Function.Injective g :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ hka.le)
  let f : Module.End ℂ S := g.comp C.mulVecLin.quotKerEquivRange.symm.toLinearMap
  have hf : Function.Injective f := hg.comp C.mulVecLin.quotKerEquivRange.symm.injective
  have hfC (z : Fin 4 → ℂ) : f (C.mulVecLin.rangeRestrict z) = a z := by
    change g (C.mulVecLin.quotKerEquivRange.symm ⟨C.mulVecLin z, _⟩) = a z
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  have hdegree : f.charpoly.natDegree = 2 := (LinearMap.charpoly_natDegree f).trans hC
  obtain ⟨mu, hmu⟩ := IsAlgClosed.exists_root f.charpoly (by
    intro hz
    have hzero : f.charpoly.natDegree = 0 := Polynomial.natDegree_eq_of_degree_eq_some hz
    rw [hdegree] at hzero
    exact (by decide : (2 : ℕ) ≠ 0) hzero)
  have hmu' : f.HasEigenvalue mu :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly f mu).mpr hmu
  obtain ⟨y, hy⟩ := hmu'.exists_hasEigenvector
  have hmu0 : mu ≠ 0 := by
    intro hz
    apply hy.2
    apply hf
    rw [hy.apply_eq_smul, hz, zero_smul, map_zero]
  obtain ⟨z, hz⟩ := y.property
  have hzy : C.mulVecLin.rangeRestrict z = y := Subtype.ext hz
  have hAz : A.mulVec z = mu • y.val := by
    have h := congrArg (fun x : S ↦ x.val) (hfC z)
    rw [hzy, hy.apply_eq_smul] at h
    exact h.symm
  let t : ℂ := -(mu⁻¹)
  let D := C + t • A
  have htrA : A.trace = 0 :=
    (Matrix.isNilpotent_trace_of_isNilpotent ⟨2, by simpa only [pow_two] using hAA⟩).eq_zero
  have htrC : C.trace = 0 :=
    (Matrix.isNilpotent_trace_of_isNilpotent ⟨2, by simpa only [pow_two] using hCC⟩).eq_zero
  have hD : D.rank = 2 := by
    simpa [D, Matrix.trace_add, Matrix.trace_smul, htrA, htrC] using (hall t).2
  have hkD : LinearMap.ker C.mulVecLin = LinearMap.ker D.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq
    · intro x hx
      have hxC : C.mulVec x = 0 := hx
      have hxA : A.mulVec x = 0 := hker.ge hx
      change D.mulVec x = 0
      simp [D, Matrix.add_mulVec, Matrix.smul_mulVec, hxC, hxA]
    · exact (hdim C hC).trans (hdim D hD).symm
  have hzD : z ∈ LinearMap.ker D.mulVecLin := by
    change D.mulVec z = 0
    rw [show D = C + t • A from rfl, Matrix.add_mulVec, Matrix.smul_mulVec, hAz]
    change C.mulVecLin z + t • (mu • y.val) = 0
    rw [hz]
    simp [t, smul_smul, hmu0]
  have hzC : C.mulVecLin z = 0 := hkD.ge hzD
  exact hy.2 (Subtype.ext (hz.symm.trans hzC))

/-- The algebra and the image-basis factorization leave only image transversality. -/
theorem gap_exceptional443Splitting_of_image_transversality
    (himage : Exceptional443ImageTransversalityGap) : Exceptional443SplittingGap := by
  intro A C hA hC hCr hall
  have hAA := squareZero_of_persistent_exceptional443 A C hA hC hall
  exact exists_rankTwo_squareZero_splitting443 A C hA hAA (himage A C hA hAA hC hCr hall)

/-- Persistence supplies both square-zero structure and the required transverse image vector. -/
theorem gap_exceptional443Splitting : Exceptional443SplittingGap :=
  gap_exceptional443Splitting_of_image_transversality gap_exceptional443ImageTransversality

/-- Entry conditions for the four Schur constructions proved above. -/
def Schur443Conditions (T : Tensor3 ℂ 4 4 3) : Prop :=
  T 0 = Matrix.diagonal (Fin.lastCases 0 (fun _ : Fin 3 ↦ 1)) ∧
    ((T 1 3 3 ≠ 0 ∨ T 2 3 3 ≠ 0) ∨
     T 1 2 3 * T 2 3 2 - T 2 2 3 * T 1 3 2 ≠ 0 ∨
     ((∀ j, T 1 3 j = 0) ∧ ∀ j, T 2 3 j = 0) ∨
     ((∀ i, T 1 i 3 = 0) ∧ ∀ i, T 2 i 3 = 0))

/-- Coordinate selection only, in the branch with no nonzero rank-at-most-two member.
The last identity explicitly reconstructs the original slices from the selected coordinates. -/
def Schur443CoordinatesGap : Prop :=
  ∀ T : Tensor3 ℂ 4 4 3, LinearIndependent ℂ T →
    (∀ c : Fin 3 → ℂ, c ≠ 0 → 3 ≤ (∑ k, c k • T k).rank) →
    ∃ (U : Tensor3 ℂ 4 4 3) (P Q : Matrix (Fin 4) (Fin 4) ℂ)
      (R : Matrix (Fin 3) (Fin 3) ℂ), Schur443Conditions U ∧
      ∀ k, T k = ∑ l, R k l • (P * U l * Q)

/-- Normalize a specified rank-three combination and retain the minimum-rank condition.
This is a matrix-rank normal form and an invertible slice-coordinate change only. -/
def Schur443RankThreeFrameGap : Prop :=
  ∀ (T : Tensor3 ℂ 4 4 3) (c : Fin 3 → ℂ), c ≠ 0 →
    (∑ k, c k • T k).rank = 3 →
    (∀ a : Fin 3 → ℂ, a ≠ 0 → 3 ≤ (∑ k, a k • T k).rank) →
    ∃ (U : Tensor3 ℂ 4 4 3) (P Q : Matrix (Fin 4) (Fin 4) ℂ)
      (R : Matrix (Fin 3) (Fin 3) ℂ),
      U 0 = Matrix.diagonal (Fin.lastCases 0 (fun _ : Fin 3 ↦ 1)) ∧
      (∀ a : Fin 3 → ℂ, a ≠ 0 → 3 ≤ (∑ k, a k • U k).rank) ∧
      ∀ k, T k = ∑ l, R k l • (P * U l * Q)

/-- Once the rank-three slice is normalized, select crossing coordinates in its
three-dimensional support. No further slice-coordinate change is requested. -/
def Schur443CrossingFrameGap : Prop :=
  ∀ T : Tensor3 ℂ 4 4 3,
    T 0 = Matrix.diagonal (Fin.lastCases 0 (fun _ : Fin 3 ↦ 1)) →
    (∀ a : Fin 3 → ℂ, a ≠ 0 → 3 ≤ (∑ k, a k • T k).rank) →
    ∃ (U : Tensor3 ℂ 4 4 3) (P Q : Matrix (Fin 4) (Fin 4) ℂ),
      Schur443Conditions U ∧ ∀ k, T k = P * U k * Q

/-- The rank normal form with the three nonzero diagonal entries in their prescribed places. -/
theorem exists_rankThree_normal_form443 (M : Matrix (Fin 4) (Fin 4) ℂ)
    (hM : M.rank = 3) :
    ∃ L W : Matrix (Fin 4) (Fin 4) ℂ, IsUnit L ∧ IsUnit W ∧
      L * M * W = Matrix.diagonal (Fin.lastCases 0 (fun _ : Fin 3 ↦ 1)) := by
  classical
  have hn : ∃ (L W : Matrix (Fin 4) (Fin 4) ℂ) (e : Fin 4 ≃ Fin 3 ⊕ Fin 1),
      IsUnit L ∧ IsUnit W ∧
      L * M * W = (Matrix.fromBlocks 1 0 0 0).submatrix e e := by
    have hn := Matrix.exists_rank_normal_form M
    rw [hM] at hn
    obtain ⟨L, W, e, hL, hW, hn⟩ := hn
    exact ⟨L, W, e, hL, hW, hn⟩
  obtain ⟨L, W, e, hL, hW, hn⟩ := hn
  let f : Fin 3 ⊕ Fin 1 ≃ Fin 4 := finSumFinEquiv
  let s := e.trans f
  let E : Matrix (Fin 4) (Fin 4) ℂ := (1 : Matrix (Fin 4) (Fin 4) ℂ).submatrix s.symm id
  let F : Matrix (Fin 4) (Fin 4) ℂ := (1 : Matrix (Fin 4) (Fin 4) ℂ).submatrix id s.symm
  have hE : IsUnit E := (Matrix.isUnit_submatrix_equiv s.symm (Equiv.refl _)).mpr isUnit_one
  have hF : IsUnit F := (Matrix.isUnit_submatrix_equiv (Equiv.refl _) s.symm).mpr isUnit_one
  refine ⟨E * L, W * F, hE.mul hL, hW.mul hF, ?_⟩
  have he : e ∘ s.symm = f.symm := by
    funext i
    simp [s]
  calc
    (E * L) * M * (W * F) = E * (L * M * W) * F := by simp only [Matrix.mul_assoc]
    _ = ((Matrix.fromBlocks 1 0 0 0).submatrix e e).submatrix s.symm s.symm := by
      rw [hn]
      change (1 : Matrix (Fin 4) (Fin 4) ℂ).submatrix s.symm (Equiv.refl _) *
          (Matrix.fromBlocks 1 0 0 0).submatrix e e *
          (1 : Matrix (Fin 4) (Fin 4) ℂ).submatrix (Equiv.refl _) s.symm = _
      rw [Matrix.one_submatrix_mul s.symm (Equiv.refl _),
        Matrix.mul_submatrix_one (Equiv.refl _) s.symm]
      rfl
    _ = (Matrix.fromBlocks 1 0 0 0).submatrix f.symm f.symm := by
      rw [Matrix.submatrix_submatrix, he]
    _ = _ := by
      ext i j
      cases i using fin4_rec <;> cases j using fin4_rec <;> rfl

/-- Any nonzero slice coefficient vector can be the first vector of a coefficient basis. -/
theorem exists_basis_first443 (c : Fin 3 → ℂ) (hc : c ≠ 0) :
    ∃ b : Module.Basis (Fin 3) ℂ (Fin 3 → ℂ), b 0 = c := by
  classical
  have hs : LinearIndepOn ℂ id ({c} : Set (Fin 3 → ℂ)) :=
    (linearIndepOn_singleton_iff ℂ).mpr hc
  let b := Module.Basis.extend hs
  let e := b.indexEquiv (Pi.basisFun ℂ (Fin 3))
  let j : hs.extend (Set.subset_univ _) :=
    ⟨c, hs.subset_extend (Set.subset_univ _) (Set.mem_singleton c)⟩
  refine ⟨(b.reindex e).reindex (Equiv.swap (e j) 0), ?_⟩
  simp only [Module.Basis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_right,
    Equiv.symm_apply_apply]
  exact Module.Basis.extend_apply_self hs j

/-- Basis coordinates for the slices and the matrix rank normal form give the required frame. -/
theorem gap_schur443RankThreeFrame : Schur443RankThreeFrameGap := by
  classical
  intro T c hc hrank hmin
  obtain ⟨b, hb⟩ := exists_basis_first443 c hc
  let F := Fintype.linearCombination ℂ T
  let S : Tensor3 ℂ 4 4 3 := fun k ↦ F (b k)
  obtain ⟨L, W, hL, hW, hn⟩ := exists_rankThree_normal_form443 (∑ k, c k • T k) hrank
  have hLd := (Matrix.isUnit_iff_isUnit_det L).mp hL
  have hWd := (Matrix.isUnit_iff_isUnit_det W).mp hW
  let U : Tensor3 ℂ 4 4 3 := fun k ↦ L * S k * W
  have hcancel (k : Fin 3) : L⁻¹ * U k * W⁻¹ = S k := by
    calc
      L⁻¹ * U k * W⁻¹ = (L⁻¹ * L) * S k * (W * W⁻¹) := by
        simp only [U, Matrix.mul_assoc]
      _ = S k := by
        rw [Matrix.nonsing_inv_mul L hLd, Matrix.mul_nonsing_inv W hWd]
        simp
  refine ⟨U, L⁻¹, W⁻¹, fun k l ↦ b.repr (Pi.single k 1) l, ?_, ?_, ?_⟩
  · simpa only [U, S, hb, F, Fintype.linearCombination_apply] using hn
  · intro a ha
    let z := ∑ k, a k • b k
    have hz : z ≠ 0 := by
      intro hz
      apply ha
      funext k
      exact Fintype.linearIndependent_iff.mp b.linearIndependent a hz k
    have hsum : ∑ k, a k • U k = L * F z * W := by
      simp only [U, S, z, map_sum, map_smul, Matrix.mul_sum, Matrix.sum_mul,
        Matrix.mul_smul, Matrix.smul_mul]
    rw [hsum, Matrix.rank_mul_eq_left_of_isUnit_det W _ hWd,
      Matrix.rank_mul_eq_right_of_isUnit_det L _ hLd]
    exact hmin z hz
  · intro k
    simp only [hcancel]
    calc
      T k = F (Pi.single k 1) := by simp [F]
      _ = F (∑ l, b.repr (Pi.single k 1) l • b l) :=
        congrArg F (b.sum_repr (Pi.single k 1)).symm
      _ = ∑ l, b.repr (Pi.single k 1) l • S l := by simp only [map_sum, map_smul, S]

/-- A minimum-rank-three triple has an exactly rank-three linear combination.
An eigenvalue of an affine regular pencil supplies the singular combination when needed. -/
theorem exists_rankThree_combination443 (T : Tensor3 ℂ 4 4 3)
    (hall : ∀ c : Fin 3 → ℂ, c ≠ 0 → 3 ≤ (∑ k, c k • T k).rank) :
    ∃ c : Fin 3 → ℂ, c ≠ 0 ∧ (∑ k, c k • T k).rank = 3 := by
  classical
  have hsing : ∃ c : Fin 3 → ℂ, c ≠ 0 ∧ (∑ k, c k • T k).det = 0 := by
    by_cases hzero : (T 0).det = 0
    · refine ⟨![1, 0, 0], ?_, ?_⟩
      · intro hz
        have h := congrFun hz (0 : Fin 3)
        norm_num at h
      · simpa [Fin.sum_univ_three] using hzero
    · obtain ⟨lam, hlam⟩ := exists_singular_shift_of_regular_matrix (T 0) (T 1) hzero
      refine ⟨![lam, -1, 0], ?_, ?_⟩
      · intro hz
        have h := congrFun hz (1 : Fin 3)
        norm_num at h
      · simpa [Fin.sum_univ_three, sub_eq_add_neg] using hlam
  obtain ⟨c, hc, hdet⟩ := hsing
  exact ⟨c, hc, le_antisymm (matrix_rank_le_of_det_eq_zero _ hdet) (hall c hc)⟩

/-- Rank-three normalization and support-coordinate selection compose by matrix products.
The singular rank-three member itself is supplied unconditionally by the preceding lemma. -/
theorem gap_schur443Coordinates_of_subgaps (hframe : Schur443RankThreeFrameGap)
    (hcross : Schur443CrossingFrameGap) : Schur443CoordinatesGap := by
  intro T _hT hall
  obtain ⟨c, hc, hrank⟩ := exists_rankThree_combination443 T hall
  obtain ⟨U, P, Q, R, hU, hmin, hrec⟩ := hframe T c hc hrank hall
  obtain ⟨V, S, W, hV, hUV⟩ := hcross U hU hmin
  refine ⟨V, P * S, W * Q, R, hV, ?_⟩
  intro k
  rw [hrec k]
  apply Finset.sum_congr rfl
  intro l _
  rw [hUV l]
  simp only [Matrix.mul_assoc]

/-- The cyclic-block decompositions discharge every nonexceptional normal form. -/
theorem hasRankLe_identity_pencil_five_of_normalForm_gap (h : Regular443NormalFormGap)
    (X : Matrix (Fin 4) (Fin 4) ℂ) (hX : ¬ IsExceptional443Quotient X) :
    HasRankLe (fun k : Fin 2 ↦ if k = 0 then 1 else X) 5 := by
  obtain ⟨S, V, Y, hSV, hXY, hY⟩ := h X hX
  apply hasRankLe_identity_pencil_of_factors X Y S V hSV hXY
  rcases hY with ⟨a, rfl⟩ | ⟨a, lam, rfl⟩ | ⟨a, lam, mu, rfl⟩ | ⟨d, rfl⟩
  · exact hasRankLe_companionFour_pencil a
  · exact hasRankLe_companionThreeScalar_pencil a lam
  · exact hasRankLe_companionTwoScalars_pencil a lam mu
  · have hd := hasRankLe_of_diag
      (fun k : Fin 2 ↦ if k = 0 then (fun _ : Fin 4 ↦ (1 : ℂ)) else d)
    apply hasRankLe_mono (r₁ := 4) ?_ (by decide)
    convert hd using 1
    funext k
    by_cases hk : k = 0 <;> simp [hk, Matrix.diagonal_one]

/-- In the exceptional case the centered matrix itself costs two terms; all other
regular quotients use the five-term construction. -/
theorem hasRankLe_identity_pencil_six_of_normalForm_gap (h : Regular443NormalFormGap)
    (X : Matrix (Fin 4) (Fin 4) ℂ) :
    HasRankLe (fun k : Fin 2 ↦ if k = 0 then 1 else X) 6 := by
  classical
  by_cases hX : IsExceptional443Quotient X
  · let N := X - (X.trace / 4) • 1
    have hr : N.rank = 2 := hX.2
    have hp : HasRankLe (fun k : Fin 2 ↦ if k = 0 then 1 else N) 6 := by
      apply hasRankLe_mono (hasRankLe_pencil_le_sum_matrix_ranks 1 N)
      simp [Matrix.rank_one, hr]
    convert hasRankLe_of_pencil_span 1 N ![1, X.trace / 4] ![0, 1] hp using 1
    funext k
    cases k using fin2_rec <;> simp [N]
  · exact hasRankLe_mono (hasRankLe_identity_pencil_five_of_normalForm_gap h X hX)
      (by decide)

/-- Undo a regular member of a pencil, including when neither original slice is invertible. -/
theorem hasRankLe_pencil_of_regular_member {r : ℕ}
    (h : ∀ X : Matrix (Fin 4) (Fin 4) ℂ,
      HasRankLe (fun k : Fin 2 ↦ if k = 0 then 1 else X) r)
    (B C : Matrix (Fin 4) (Fin 4) ℂ) (s t : ℂ)
    (hdet : (s • B + t • C).det ≠ 0) :
    HasRankLe (fun k : Fin 2 ↦ if k = 0 then B else C) r := by
  let A := s • B + t • C
  have hp (D : Matrix (Fin 4) (Fin 4) ℂ) :
      HasRankLe (fun k : Fin 2 ↦ if k = 0 then A else D) r := by
    convert hasRankLe_mul_left A (h (A⁻¹ * D)) using 1
    funext k
    by_cases hk : k = 0
    · simp [hk]
    · simp [hk, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A
        (isUnit_iff_ne_zero.mpr hdet)]
  by_cases hs : s = 0
  · have ht : t ≠ 0 := by
      intro ht
      apply hdet
      simp [hs, ht]
    convert hasRankLe_of_pencil_span A B ![0, t⁻¹] ![1, 0] (hp B) using 1
    funext k
    cases k using fin2_rec <;> simp [A, hs, ht, smul_smul]
  · convert hasRankLe_of_pencil_span A C ![s⁻¹, 0] ![-(s⁻¹ * t), 1] (hp C) using 1
    funext k
    cases k using fin2_rec <;> simp [A, smul_add, smul_smul, hs]

/-- The low-normal-rank singular branch is closed independently of the rank-three gap. -/
theorem hasRankLe_singular_pencil_five_of_rankThree_gap (h : Singular443RankThreeGap)
    (B C : Matrix (Fin 4) (Fin 4) ℂ)
    (hs : ∀ s t : ℂ, (s • B + t • C).det = 0) :
    HasRankLe (fun k : Fin 2 ↦ if k = 0 then B else C) 5 := by
  classical
  by_cases hr : B.rank ≤ 2 ∧ C.rank ≤ 2
  · exact hasRankLe_mono (hasRankLe_pencil_four_of_matrix_ranks_le_two B C hr.1 hr.2)
      (by decide)
  have hB : B.rank ≤ 3 := matrix_rank_le_of_det_eq_zero B (by simpa using hs 1 0)
  have hC : C.rank ≤ 3 := matrix_rank_le_of_det_eq_zero C (by simpa using hs 0 1)
  apply h B C hs
  by_cases hB' : B.rank ≤ 2
  · have hC' : C.rank = 3 := le_antisymm hC
      (Nat.succ_le_of_lt (lt_of_not_ge (fun hC' ↦ hr ⟨hB', hC'⟩)))
    exact ⟨0, 1, by simpa using hC'⟩
  · have hB'' : B.rank = 3 :=
      le_antisymm hB (Nat.succ_le_of_lt (lt_of_not_ge hB'))
    exact ⟨1, 0, by simpa using hB''⟩

/-- The two pencil sub-gaps suffice for the universal six-term pencil bound. -/
theorem hasRankLe_pencil_six_of_gaps (hr : Regular443NormalFormGap)
    (hs : Singular443RankThreeGap) (B C : Matrix (Fin 4) (Fin 4) ℂ) :
    HasRankLe (fun k : Fin 2 ↦ if k = 0 then B else C) 6 := by
  classical
  by_cases hsing : ∀ s t : ℂ, (s • B + t • C).det = 0
  · exact hasRankLe_mono (hasRankLe_singular_pencil_five_of_rankThree_gap hs B C hsing)
      (by decide)
  · push Not at hsing
    obtain ⟨s, t, hdet⟩ := hsing
    exact hasRankLe_pencil_of_regular_member
      (hasRankLe_identity_pencil_six_of_normalForm_gap hr) B C s t hdet

/-- The exceptional rank-two argument, conditional only on the geometric splitting data. -/
theorem hasRankLe_squareZero_triple_seven_of_gaps (hr : Regular443NormalFormGap)
    (he : Exceptional443SplittingGap) (C A : Matrix (Fin 4) (Fin 4) ℂ)
    (hC : C * C = 0) (hCr : C.rank = 2) (hA : A.rank = 2) :
    HasRankLe ![1, C, A] 7 := by
  classical
  by_cases hall : ∀ t : ℂ, IsExceptional443Quotient (C + t • A)
  · obtain ⟨u, v, x, y, hsplit, hvu, hu, hv⟩ := he A C hA hC hCr hall
    obtain ⟨hsq, htr⟩ := squareZero_rankOne_correction C u v hC hu hv hvu
    have hnot : ¬ IsExceptional443Quotient (C + Matrix.vecMulVec u v) := by
      intro hx
      exact hsq (by simpa only [htr, zero_div, zero_smul, sub_zero] using hx.1)
    have hp := hasRankLe_of_pencil_span (1 : Matrix (Fin 4) (Fin 4) ℂ)
      (C + Matrix.vecMulVec u v) ![1, 0, 0] ![0, 1, 0]
      (hasRankLe_identity_pencil_five_of_normalForm_gap hr _ hnot)
    have h₁ := hasRankLe_rankOne u v ![0, -1, 1]
    have h₂ := hasRankLe_rankOne x y ![0, 0, 1]
    convert hasRankLe_add hp (hasRankLe_add h₁ h₂) using 1
    funext k i j
    cases k using fin3_rec <;> simp [hsplit, rankOne, Matrix.vecMulVec]
  · obtain ⟨t, ht⟩ := not_forall.mp hall
    have hp := hasRankLe_of_pencil_span (1 : Matrix (Fin 4) (Fin 4) ℂ)
      (C + t • A) ![1, 0, 0] ![0, 1, 0]
      (hasRankLe_identity_pencil_five_of_normalForm_gap hr _ ht)
    have hlast : HasRankLe (fun k : Fin 3 ↦ ![0, -t, 1] k • A) 2 := by
      simpa only [hA] using hasRankLe_matrix_smul A ![0, -t, 1]
    convert hasRankLe_add hp hlast using 1
    funext k
    cases k using fin3_rec <;> simp

/-- Every identity pencil with a rank-two third slice is now reduced to the two local gaps. -/
theorem hasRankLe_identity_triple_seven_of_gaps (hr : Regular443NormalFormGap)
    (he : Exceptional443SplittingGap) (X A : Matrix (Fin 4) (Fin 4) ℂ)
    (hA : A.rank = 2) : HasRankLe ![1, X, A] 7 := by
  classical
  by_cases hX : IsExceptional443Quotient X
  · let C := X - (X.trace / 4) • 1
    have hC : C * C = 0 := hX.1
    have hCr : C.rank = 2 := hX.2
    have hp := hasRankLe_squareZero_triple_seven_of_gaps hr he C A hC hCr hA
    let R : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; X.trace / 4, 1, 0; 0, 0, 1]
    convert hasRankLe_slice_map R hp using 1
    funext k
    rw [Fin.sum_univ_three]
    cases k using fin3_rec <;> simp [R, C]
  · refine hasRankLe_seven_of_rankTwo_slice_and_pencil ![1, X, A] hA.le ?_
    convert hasRankLe_identity_pencil_five_of_normalForm_gap hr X hX using 1
    funext k
    cases k using fin2_rec <;> rfl

/-- Left normalization preserves the rank-two slice and reduces a regular first slice to `I`. -/
theorem hasRankLe_regular_triple_seven_of_gaps (hr : Regular443NormalFormGap)
    (he : Exceptional443SplittingGap) (A B D : Matrix (Fin 4) (Fin 4) ℂ)
    (hA : A.det ≠ 0) (hD : D.rank = 2) : HasRankLe ![A, B, D] 7 := by
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hD' : (A⁻¹ * D).rank = 2 := by
    rw [Matrix.rank_mul_eq_right_of_isUnit_det A⁻¹ D
      (Matrix.isUnit_nonsing_inv_det A hunit), hD]
  have hp := hasRankLe_identity_triple_seven_of_gaps hr he (A⁻¹ * B) (A⁻¹ * D) hD'
  convert hasRankLe_mul_left A hp using 1
  funext k
  cases k using fin3_rec <;> simp [← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hunit]

/-- A regular member of the complementary pencil suffices in the rank-two-slice branch. -/
theorem hasRankLe_rankTwo_triple_of_regular_member_of_gaps (hr : Regular443NormalFormGap)
    (he : Exceptional443SplittingGap) (B C D : Matrix (Fin 4) (Fin 4) ℂ)
    (hD : D.rank = 2) (s t : ℂ) (hdet : (s • B + t • C).det ≠ 0) :
    HasRankLe ![B, C, D] 7 := by
  let A := s • B + t • C
  by_cases hs : s = 0
  · have ht : t ≠ 0 := by
      intro ht
      apply hdet
      simp [hs, ht]
    have hp := hasRankLe_regular_triple_seven_of_gaps hr he A B D hdet hD
    let R : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; t⁻¹, 0, 0; 0, 0, 1]
    convert hasRankLe_slice_map R hp using 1
    funext k
    rw [Fin.sum_univ_three]
    cases k using fin3_rec <;> simp [R, A, hs, ht, smul_smul]
  · have hp := hasRankLe_regular_triple_seven_of_gaps hr he A C D hdet hD
    let R : Matrix (Fin 3) (Fin 3) ℂ := !![s⁻¹, -(s⁻¹ * t), 0; 0, 1, 0; 0, 0, 1]
    convert hasRankLe_slice_map R hp using 1
    funext k
    rw [Fin.sum_univ_three]
    cases k using fin3_rec <;> simp [R, A, smul_add, smul_smul, hs]

/-- All rank-at-most-two last slices are reduced to the three local pencil and splitting gaps. -/
theorem hasRankLe_seven_of_lowRank_last_slice_of_gaps (hr : Regular443NormalFormGap)
    (hs : Singular443RankThreeGap) (he : Exceptional443SplittingGap)
    (T : Tensor3 ℂ 4 4 3) (hT : (T 2).rank ≤ 2) : HasRankLe T 7 := by
  classical
  by_cases hOne : (T 2).rank ≤ 1
  · apply hasRankLe_seven_of_rankOne_slice_and_pencil T hOne
    convert hasRankLe_pencil_six_of_gaps hr hs (T 0) (T 1) using 1
    funext k
    cases k using fin2_rec <;> rfl
  have hTwo : (T 2).rank = 2 :=
    le_antisymm hT (Nat.succ_le_of_lt (lt_of_not_ge hOne))
  by_cases hsing : ∀ s t : ℂ, (s • T 0 + t • T 1).det = 0
  · apply hasRankLe_seven_of_rankTwo_slice_and_pencil T hT
    convert hasRankLe_singular_pencil_five_of_rankThree_gap hs (T 0) (T 1) hsing using 1
    funext k
    cases k using fin2_rec <;> rfl
  · push Not at hsing
    obtain ⟨s, t, hdet⟩ := hsing
    convert hasRankLe_rankTwo_triple_of_regular_member_of_gaps hr he
      (T 0) (T 1) (T 2) hTwo s t hdet using 1
    funext k
    cases k using fin3_rec <;> rfl

/-- Making a nonzero linear combination the last slice suffices for every low-rank member.
Solving for one original slice gives an explicit inverse slice change. -/
theorem hasRankLe_of_lowRank_linearCombination
    (h : ∀ U : Tensor3 ℂ 4 4 3, (U 2).rank ≤ 2 → HasRankLe U 7)
    (T : Tensor3 ℂ 4 4 3) (c : Fin 3 → ℂ) (hc : c ≠ 0)
    (hsmall : (∑ k, c k • T k).rank ≤ 2) : HasRankLe T 7 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! hz
    exact hc (funext hz)
  let e := Equiv.swap i (2 : Fin 3)
  let S : Tensor3 ℂ 4 4 3 := fun k ↦ T (e k)
  let D := ∑ k, c k • T k
  have h₂ : c (e 2) ≠ 0 := by simpa [e] using hi
  have hD : D = c (e 0) • S 0 + c (e 1) • S 1 + c (e 2) • S 2 := by
    have hh : ∑ k, c (e k) • S k = D := Equiv.sum_comp e (fun k ↦ c k • T k)
    simpa [Fin.sum_univ_three] using hh.symm
  have hz : c (e 2) • S 2 = D - (c (e 0) • S 0 + c (e 1) • S 1) := by
    rw [hD, add_sub_cancel_left]
  have hlast : S 2 = -((c (e 2))⁻¹ * c (e 0)) • S 0 +
      -((c (e 2))⁻¹ * c (e 1)) • S 1 + (c (e 2))⁻¹ • D := by
    calc
      S 2 = (c (e 2))⁻¹ • (c (e 2) • S 2) := (inv_smul_smul₀ h₂ _).symm
      _ = _ := by
        rw [hz]
        ext i j
        simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
        ring
  let U : Tensor3 ℂ 4 4 3 := ![S 0, S 1, D]
  have hU : HasRankLe U 7 := h U hsmall
  let R : Matrix (Fin 3) (Fin 3) ℂ :=
    !![1, 0, 0; 0, 1, 0;
      -((c (e 2))⁻¹ * c (e 0)), -((c (e 2))⁻¹ * c (e 1)), (c (e 2))⁻¹]
  have hS : HasRankLe S 7 := by
    convert hasRankLe_slice_map R hU using 1
    funext k
    rw [Fin.sum_univ_three]
    cases k using fin3_rec
    · simp [R, U]
    · simp [R, U]
    · simpa [R, U] using hlast
  simpa [S, e] using hasRankLe_slice_reindex hS e

/-- The four already proved Schur constructions exhaust the supplied entry conditions. -/
theorem hasRankLe_seven_of_schur_conditions (T : Tensor3 ℂ 4 4 3)
    (h : Schur443Conditions T) : HasRankLe T 7 := by
  classical
  rcases h with ⟨h₀, hbr | hcross | hrow | hcol⟩
  · exact hasRankLe_seven_of_rankThree_slice_and_bottom_right_ne_zero T h₀ hbr
  · by_cases hbr : T 1 3 3 ≠ 0 ∨ T 2 3 3 ≠ 0
    · exact hasRankLe_seven_of_rankThree_slice_and_bottom_right_ne_zero T h₀ hbr
    · have h₁ : T 1 3 3 = 0 := by
        by_contra hn
        exact hbr (Or.inl hn)
      have h₂ : T 2 3 3 = 0 := by
        by_contra hn
        exact hbr (Or.inr hn)
      exact hasRankLe_seven_of_rankThree_slice_and_crossing_minor_ne_zero T h₀ h₁ h₂ hcross
  · exact hasRankLe_seven_of_rankThree_slice_and_last_row_zero T h₀ hrow.1 hrow.2
  · exact hasRankLe_seven_of_rankThree_slice_and_last_column_zero T h₀ hcol.1 hcol.2

/-- Exact reconstruction through matrix and slice coordinates transports a decomposition. -/
theorem hasRankLe_of_slice_reconstruction {r : ℕ} (T U : Tensor3 ℂ 4 4 3)
    (P Q : Matrix (Fin 4) (Fin 4) ℂ) (R : Matrix (Fin 3) (Fin 3) ℂ)
    (hT : ∀ k, T k = ∑ l, R k l • (P * U l * Q)) (hU : HasRankLe U r) :
    HasRankLe T r := by
  convert hasRankLe_slice_map R (hasRankLe_mul_right Q (hasRankLe_mul_left P hU)) using 1
  funext k
  exact hT k

/-- The four precise local remainders of Step 1 §1.1, rather than the desired rank bound. -/
def MaxRank443Gap : Prop :=
  Regular443NormalFormGap ∧ Singular443RankThreeGap ∧
    Exceptional443SplittingGap ∧ Schur443CoordinatesGap

/-- The seven-term bound, conditional on the four explicitly recorded local remainders. -/
theorem maxRankLe_complex_443_seven_of_gap (h : MaxRank443Gap) :
    MaxRankLe ℂ 4 4 3 7 := by
  classical
  rcases h with ⟨hr, hs, he, hcoords⟩
  intro T
  by_cases hT : LinearIndependent ℂ T
  · by_cases hall : ∀ c : Fin 3 → ℂ, c ≠ 0 → 3 ≤ (∑ k, c k • T k).rank
    · obtain ⟨U, P, Q, R, hU, hrec⟩ := hcoords T hT hall
      exact hasRankLe_of_slice_reconstruction T U P Q R hrec
        (hasRankLe_seven_of_schur_conditions U hU)
    · obtain ⟨c, hc⟩ := not_forall.mp hall
      have hc₀ : c ≠ 0 := by
        intro hz
        exact hc (fun hn ↦ (hn hz).elim)
      have hn : ¬ 3 ≤ (∑ k, c k • T k).rank := fun hh ↦ hc (fun _ ↦ hh)
      exact hasRankLe_of_lowRank_linearCombination
        (hasRankLe_seven_of_lowRank_last_slice_of_gaps hr hs he) T c hc₀
        (Nat.le_of_lt_succ (lt_of_not_ge hn))
  · exact hasRankLe_seven_of_dependent_slices T hT

/-!
The unconditional bound is not proved. The four tagged local gaps above specify exactly
what is still needed: regular normal forms, the normal-rank-three singular pencil bound,
the geometric rank-one splitting in the persistent exceptional family, and Schur coordinate
coverage. Dependent slices, coordinate reconstruction, and the exhaustive assembly are proved.
The rank-one-slice reductions to eight terms remain conditional on the seven-term bound.
-/

end Maxrank444
