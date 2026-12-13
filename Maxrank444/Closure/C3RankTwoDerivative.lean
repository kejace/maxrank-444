module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Module

/-!
# The rank-two determinant derivative in Step 2, §6

The calculation takes place on the full four-dimensional space. The moving
root assumption is an exact polynomial identity, obtained from its values on
an infinite field. See `docs/research/step2_c2c3_proof.md`, §6, and the rank-two
paragraph of `docs/research/step2_audit.md`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3RankTwoDerivative

open scoped BigOperators
open Polynomial

variable {K : Type*} [CommRing K]

/-- The quadratic relation of the two-dimensional Jordan compression. -/
theorem jordan_square (τ ν : K) :
    (!![τ, ν; 0, τ] : Matrix (Fin 2) (Fin 2) K) ^ 2 =
      (2 * τ) • !![τ, ν; 0, τ] - τ ^ 2 • 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The rectangular factorization determines the full characteristic polynomial. -/
theorem factor_charpoly
    (U : Matrix (Fin 4) (Fin 2) K) (V : Matrix (Fin 2) (Fin 4) K)
    (τ ν : K) (hVU : V * U = !![τ, ν; 0, τ]) :
    (U * V).charpoly = X ^ 2 * (X - C τ) ^ 2 := by
  rw [Matrix.charpoly_mul_comm_of_le U V (by decide), hVU]
  simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two,
    Matrix.scalar_apply, pow_two]

/-- The cubic relation needed to calculate the adjugate without an inverse. -/
theorem factor_cube
    (U : Matrix (Fin 4) (Fin 2) K) (V : Matrix (Fin 2) (Fin 4) K)
    (τ ν : K) (hVU : V * U = !![τ, ν; 0, τ]) :
    (U * V) ^ 3 = (2 * τ) • (U * V) ^ 2 - τ ^ 2 • (U * V) := by
  have hsq : (U * V) ^ 2 = U * (V * U) * V := by
    simp only [pow_two, Matrix.mul_assoc]
  have hcube : (U * V) ^ 3 = U * (V * U) ^ 2 * V := by
    simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]
  rw [hcube, hVU, jordan_square]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, ← hVU, ← hsq]

/-- An elementary polynomial resolvent identity for the rank-two cubic relation. -/
theorem resolvent_product {n : Type*} [Fintype n] [DecidableEq n]
    (L : Matrix n n K) (τ z : K)
    (hcube : L ^ 3 = (2 * τ) • L ^ 2 - τ ^ 2 • L) :
    (z • 1 - L) *
        (z • L ^ 2 + (z * (z - 2 * τ)) • L + (z * (z - τ) ^ 2) • 1) =
      (z ^ 2 * (z - τ) ^ 2) • 1 := by
  have hL3 : L * L ^ 2 = (2 * τ) • L ^ 2 - τ ^ 2 • L := by
    simpa only [← pow_succ'] using hcube
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_one, smul_smul, hL3, ← pow_two L, smul_sub]
  module

/-- The adjugate polynomial, before specializing the spectral variable. -/
theorem factor_adjugate_polynomial [IsDomain K]
    (U : Matrix (Fin 4) (Fin 2) K) (V : Matrix (Fin 2) (Fin 4) K)
    (τ ν : K) (hVU : V * U = !![τ, ν; 0, τ]) :
    (U * V).charmatrix.adjugate =
      (X : K[X]) • ((U * V).map C) ^ 2 + (X * (X - 2 * C τ)) • (U * V).map C +
        (X * (X - C τ) ^ 2) • 1 := by
  have hVU' : V.map C * U.map C = !![C τ, C ν; 0, C τ] := by
    rw [← Matrix.map_mul, hVU]
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  have hc : ((U * V).map C) ^ 3 =
      (2 * C τ) • ((U * V).map C) ^ 2 - C τ ^ 2 • (U * V).map C := by
    simpa only [← Matrix.map_mul] using factor_cube (U.map C) (V.map C) _ _ hVU'
  have hp := resolvent_product ((U * V).map C) (C τ) X hc
  have hchar := factor_charpoly U V τ ν hVU
  have hd : (U * V).charmatrix.det ≠ 0 := by
    change (U * V).charpoly ≠ 0
    rw [hchar]
    exact mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (X_sub_C_ne_zero τ))
  apply (Matrix.isRegular_of_isLeftRegular_det (isRegular_iff_ne_zero.mpr hd).left).left
  dsimp only
  rw [Matrix.mul_adjugate]
  change (U * V).charpoly • 1 = _
  rw [hchar]
  simpa only [Matrix.charmatrix, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
    RingHom.mapMatrix_apply] using hp.symm

/-- The nilpotent part of the compressed Jordan block is a prescribed outer product. -/
theorem factor_square_sub
    (U : Matrix (Fin 4) (Fin 2) K) (V : Matrix (Fin 2) (Fin 4) K)
    (τ ν : K) (hVU : V * U = !![τ, ν; 0, τ]) :
    (U * V) ^ 2 - τ • (U * V) =
      ν • Matrix.vecMulVec (fun a ↦ U a 0) (V 1) := by
  have hsq : (U * V) ^ 2 = U * (V * U) * V := by
    simp only [pow_two, Matrix.mul_assoc]
  rw [hsq, hVU]
  ext a b
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMulVec_apply]
  ring

/-- At the defective nonzero eigenvalue the adjugate has an explicit normalization.
This identity itself also holds when either parameter is zero. -/
theorem factor_adjugate [IsDomain K]
    (U : Matrix (Fin 4) (Fin 2) K) (V : Matrix (Fin 2) (Fin 4) K)
    (τ ν : K) (hVU : V * U = !![τ, ν; 0, τ]) :
    (τ • 1 - U * V).adjugate =
      (τ * ν) • Matrix.vecMulVec (fun a ↦ U a 0) (V 1) := by
  let f : Matrix (Fin 4) (Fin 4) K[X] →+* Matrix (Fin 4) (Fin 4) K :=
    (evalRingHom τ).mapMatrix
  have he := congrArg f (factor_adjugate_polynomial U V τ ν hVU)
  have hscalar (a : K[X]) (M : Matrix (Fin 4) (Fin 4) K[X]) :
      f (a • M) = a.eval τ • f M :=
    Matrix.map_smul' _ _ _ (map_mul (evalRingHom τ))
  have hconst : f ((U * V).map C) = U * V := by
    ext a b
    exact eval_C
  have hch : f (U * V).charmatrix = τ • 1 - U * V := by
    simp only [Matrix.charmatrix, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
      RingHom.mapMatrix_apply, map_sub, hscalar, hconst, map_one, eval_X]
  change (evalRingHom τ).mapMatrix (U * V).charmatrix.adjugate = _ at he
  rw [(evalRingHom τ).map_adjugate] at he
  change (f (U * V).charmatrix).adjugate = _ at he
  rw [hch] at he
  have he' : (τ • 1 - U * V).adjugate =
      τ • (U * V) ^ 2 + (τ * (τ - 2 * τ)) • (U * V) := by
    simpa only [map_add, hscalar, map_pow, hconst, map_one, eval_mul, eval_sub,
      eval_pow, eval_X, eval_C, eval_ofNat, sub_self,
      zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_smul, add_zero] using he
  calc
    _ = τ • (U * V) ^ 2 + (τ * (τ - 2 * τ)) • (U * V) := he'
    _ = τ • ((U * V) ^ 2 - τ • (U * V)) := by module
    _ = _ := by rw [factor_square_sub U V τ ν hVU, smul_smul]

/-- An affine matrix pencil with a formal parameter. -/
def pencil (B A : Matrix (Fin 4) (Fin 4) K) : Matrix (Fin 4) (Fin 4) K[X] :=
  fun a b ↦ C (B a b) + X * C (A a b)

private lemma det_updateRow_eq_sum_adjugate {n : Type*} [Fintype n] [DecidableEq n]
    (B A : Matrix n n K) (k : n) :
    (B.updateRow k (A k)).det = ∑ j, A k j * B.adjugate j k := by
  have hsum : ∀ s : Finset n,
      (B.updateRow k (∑ j ∈ s, A k j • Pi.single j (1 : K))).det =
        ∑ j ∈ s, A k j * B.adjugate j k := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Matrix.det_eq_zero_of_row_eq_zero k (fun j ↦ by rw [Matrix.updateRow_self]; rfl)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
        ← Matrix.adjugate_apply, ih, Finset.sum_insert ha]
  have hrow : A k = ∑ j, A k j • Pi.single j (1 : K) := by
    ext j; simp [Pi.single_apply]
  conv_lhs => rw [hrow]
  exact hsum Finset.univ

/-- Jacobi's formula as a linear coefficient, valid at singular matrices.
The expansion follows the same elementary cofactor calculation as
`MovingTangent.first_coefficient`, without importing its geometric dependencies. -/
theorem pencil_first_coefficient (B A : Matrix (Fin 4) (Fin 4) K) :
    (pencil B A).det.coeff 1 = ∑ a, ∑ b, A a b * B.adjugate b a := by
  let M (k : ℕ) : Matrix (Fin 4) (Fin 4) K[X] :=
    fun i j ↦ if i.val < k then C (B i j) + X * C (A i j) else C (B i j)
  have hstep (k : Fin 4) :
      (M (k.val + 1)).det.coeff 1 = (M k.val).det.coeff 1 + ∑ j, A k j * B.adjugate j k := by
    have hupd : M (k.val + 1) =
        (M k.val).updateRow k ((fun j ↦ C (B k j)) + (X : K[X]) • (fun j ↦ C (A k j))) := by
      funext i
      by_cases hik : i = k
      · subst hik; rw [Matrix.updateRow_self]; funext j; simp [M]
      · rw [Matrix.updateRow_ne hik]; funext j
        have : (i.val < k.val + 1) ↔ (i.val < k.val) := by
          have : i.val ≠ k.val := fun h ↦ hik (Fin.ext h)
          omega
        simp [M, this]
    have hbase : (M k.val).updateRow k (fun j ↦ C (B k j)) = M k.val := by
      funext i
      by_cases hik : i = k
      · subst hik; rw [Matrix.updateRow_self]; funext j; simp [M]
      · rw [Matrix.updateRow_ne hik]
    have heval0 : (evalRingHom (0 : K)).mapMatrix
        ((M k.val).updateRow k (fun j ↦ C (A k j))) = B.updateRow k (A k) := by
      funext i
      by_cases hik : i = k
      · subst hik
        funext j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
        rw [Matrix.updateRow_self, Matrix.updateRow_self]
        simp
      · funext j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
        rw [Matrix.updateRow_ne hik, Matrix.updateRow_ne hik]
        dsimp only [M]
        split_ifs <;> simp
    rw [hupd, Matrix.det_updateRow_add, hbase, Matrix.det_updateRow_smul,
      Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero]
    congr 1
    change (evalRingHom (0 : K))
      ((M k.val).updateRow k (fun j ↦ C (A k j))).det = _
    rw [RingHom.map_det, heval0, det_updateRow_eq_sum_adjugate]
  have h0 : (M 0).det.coeff 1 = 0 := by
    have hM0 : M 0 = C.mapMatrix B := by funext i j; simp [M]
    rw [hM0, ← RingHom.map_det, Polynomial.coeff_C]; simp
  have h4 : M 4 = pencil B A := by funext i j; simp [M, pencil, i.isLt]
  have h43 : (M 4).det.coeff 1 = (M 3).det.coeff 1 + ∑ j, A 3 j * B.adjugate j 3 := hstep 3
  have h32 : (M 3).det.coeff 1 = (M 2).det.coeff 1 + ∑ j, A 2 j * B.adjugate j 2 := hstep 2
  have h21 : (M 2).det.coeff 1 = (M 1).det.coeff 1 + ∑ j, A 1 j * B.adjugate j 1 := hstep 1
  have h10 : (M 1).det.coeff 1 = (M 0).det.coeff 1 + ∑ j, A 0 j * B.adjugate j 0 := hstep 0
  rw [← h4, Fin.sum_univ_four, h43, h32, h21, h10, h0, zero_add]

/-- Evaluation of the formal pencil recovers the actual affine line. -/
theorem pencil_eval (B A : Matrix (Fin 4) (Fin 4) K) (t : K) :
    (evalRingHom t).mapMatrix (pencil B A) = B + t • A := by
  ext a b
  change (C (B a b) + X * C (A a b)).eval t = B a b + t * A a b
  simp only [eval_add, eval_mul, eval_C, eval_X]

/-- Vanishing at every parameter is an exact polynomial identity. -/
theorem pencil_zero [IsDomain K] [Infinite K]
    (B A : Matrix (Fin 4) (Fin 4) K)
    (hz : ∀ t : K, (B + t • A).det = 0) : (pencil B A).det = 0 := by
  apply Polynomial.funext
  intro t
  rw [eval_zero, ← coe_evalRingHom, RingHom.map_det, pencil_eval]
  exact hz t

/-- Contracting an outer product in the determinant derivative gives the pairing. -/
theorem outer_contraction (A : Matrix (Fin 4) (Fin 4) K)
    (i d : Fin 4 → K) (c : K) :
    (∑ a, ∑ b, A a b * (c • Matrix.vecMulVec i d) b a) =
      c * (d ⬝ᵥ A.mulVec i) := by
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- The lower-left zero in the compression says that the prescribed eigenvectors
are orthogonal for the bilinear row-column pairing. -/
theorem factor_pairing_zero
    (U : Matrix (Fin 4) (Fin 2) K) (V : Matrix (Fin 2) (Fin 4) K)
    (τ ν : K) (hVU : V * U = !![τ, ν; 0, τ]) :
    V 1 ⬝ᵥ (fun a ↦ U a 0) = 0 := by
  simpa [Matrix.mul_apply, dotProduct] using congrArg (fun M ↦ M 1 0) hVU

/-- The determinant form of the rank-two derivative statement. The affine root
may have any slope: its contribution disappears because the left and right
Jordan eigenvectors pair to zero. -/
theorem determinant_root_pairing_zero [IsDomain K] [Infinite K]
    (U : Matrix (Fin 4) (Fin 2) K) (V : Matrix (Fin 2) (Fin 4) K)
    (T : Matrix (Fin 4) (Fin 4) K) (τ ν ρ : K)
    (hVU : V * U = !![τ, ν; 0, τ]) (hτν : τ * ν ≠ 0)
    (hroot : ∀ ε : K, ((τ + ε * ρ) • 1 - (U * V + ε • T)).det = 0) :
    V 1 ⬝ᵥ T.mulVec (fun a ↦ U a 0) = 0 := by
  have hp : (pencil (τ • 1 - U * V) (ρ • 1 - T)).det = 0 := by
    apply pencil_zero
    intro ε
    have hm : (τ • 1 - U * V) + ε • (ρ • 1 - T) =
        (τ + ε * ρ) • 1 - (U * V + ε • T) := by module
    rw [hm]
    exact hroot ε
  have hlinear := congrArg (fun p : K[X] ↦ p.coeff 1) hp
  rw [pencil_first_coefficient, factor_adjugate U V τ ν hVU,
    outer_contraction, coeff_zero] at hlinear
  have hpair := (mul_eq_zero.mp hlinear).resolve_left hτν
  simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, factor_pairing_zero U V τ ν hVU,
    smul_eq_mul, mul_zero, zero_sub, neg_eq_zero] using hpair

/-- Step 2, §6, on the full four-dimensional operator `L = U V`.
If `τ + ε ρ` is a root of `L + ε T` for every parameter, then the second row
of `V` annihilates `T` applied to the first column of `U`.

The theorem works over any infinite integral domain, in particular over `ℂ`.
No extra rank, eigenvector, or nonvanishing-adjugate hypothesis is needed. -/
theorem persistent_root_pairing_zero [IsDomain K] [Infinite K]
    (L T : Matrix (Fin 4) (Fin 4) K)
    (U : Matrix (Fin 4) (Fin 2) K) (V : Matrix (Fin 2) (Fin 4) K)
    (τ ν ρ : K) (hL : L = U * V)
    (hVU : V * U = !![τ, ν; 0, τ]) (hτν : τ * ν ≠ 0)
    (hroot : ∀ ε : K, (L + ε • T).charpoly.IsRoot (τ + ε * ρ)) :
    V 1 ⬝ᵥ T.mulVec (fun a ↦ U a 0) = 0 := by
  subst L
  apply determinant_root_pairing_zero U V T τ ν ρ hVU hτν
  intro ε
  have h := hroot ε
  rw [Polynomial.IsRoot, Matrix.eval_charpoly] at h
  simpa only [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] using h

/-- The complex specialization, with the nonzero Jordan parameters stated separately. -/
theorem complex_persistent_root_pairing_zero
    (L T : Matrix (Fin 4) (Fin 4) ℂ)
    (U : Matrix (Fin 4) (Fin 2) ℂ) (V : Matrix (Fin 2) (Fin 4) ℂ)
    (τ ν ρ : ℂ) (hL : L = U * V)
    (hVU : V * U = !![τ, ν; 0, τ]) (hτ : τ ≠ 0) (hν : ν ≠ 0)
    (hroot : ∀ ε : ℂ, (L + ε • T).charpoly.IsRoot (τ + ε * ρ)) :
    V 1 ⬝ᵥ T.mulVec (fun a ↦ U a 0) = 0 :=
  persistent_root_pairing_zero L T U V τ ν ρ hL hVU (mul_ne_zero hτ hν) hroot

end Maxrank444.C3RankTwoDerivative
