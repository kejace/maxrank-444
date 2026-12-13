module

public import Maxrank444.Closure.Step2Simultaneous

/-!
# Rank-one collisions in Step 2

The converse in the last paragraph of §7 of `docs/research/step2_c2c3_proof.md`.
The interpolation operators are the actual Krylov operators of Step 2.
-/

@[expose] public section

noncomputable section

namespace Maxrank444

open scoped BigOperators
open Step2Closure

namespace Step2Closure

/-- Krylov matrices depend linearly on their initial vector. -/
theorem krylov_linear_combination (F : AssemblyMatrix) (v : Fin 4 → AssemblyVector)
    (c : AssemblyVector) :
    krylov F (∑ i, c i • v i) = ∑ i, c i • krylov F (v i) := by
  ext r j
  simp [krylov, Matrix.mulVec_sum, Matrix.mulVec_smul]

/-- Moving along an orbit multiplies its Krylov matrix by the same power. -/
theorem krylov_power (F : AssemblyMatrix) (u : AssemblyVector) (n : ℕ) :
    krylov F ((F ^ n).mulVec u) = F ^ n * krylov F u := by
  ext r j
  change ((F ^ j.val).mulVec ((F ^ n).mulVec u)) r =
    ((F ^ n).mulVec ((F ^ j.val).mulVec u)) r
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_add, ← pow_add, Nat.add_comm]

/-- Multiplication by a Krylov matrix is the corresponding orbit combination. -/
theorem krylov_mulVec (F : AssemblyMatrix) (u c : AssemblyVector) :
    (krylov F u).mulVec c = ∑ i, c i • (F ^ i.val).mulVec u := by
  ext r
  simp [Matrix.mulVec, dotProduct, krylov, mul_comm]

/-- Explicit interpolation polynomial, without choosing or ordering roots. -/
theorem interpolator_polynomial (M ω : AssemblyMatrix) (u y : AssemblyVector)
    (hu : (krylov (secularMatrix M ω u) u).det ≠ 0) :
    interpolator M ω u y =
      ∑ i : Fin 4, ((krylov (secularMatrix M ω u) u)⁻¹.mulVec y) i •
        secularMatrix M ω u ^ i.val := by
  let F := secularMatrix M ω u
  let K := krylov F u
  let c := K⁻¹.mulVec y
  have hy : y = ∑ i, c i • (F ^ i.val).mulVec u := by
    rw [← krylov_mulVec]
    change y = K.mulVec (K⁻¹.mulVec y)
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv K (isUnit_iff_ne_zero.mpr hu),
      Matrix.one_mulVec]
  change krylov F y * K⁻¹ = ∑ i, c i • F ^ i.val
  rw [hy, krylov_linear_combination]
  simp only [krylov_power, Finset.sum_mul, smul_mul_assoc, Matrix.mul_assoc,
    show krylov F u = K from rfl, Matrix.mul_nonsing_inv K (isUnit_iff_ne_zero.mpr hu), Matrix.mul_one]

/-- Interpolation commutes with the secular matrix. -/
theorem interpolator_commutes (M ω : AssemblyMatrix) (u y : AssemblyVector)
    (hu : (krylov (secularMatrix M ω u) u).det ≠ 0) :
    interpolator M ω u y * secularMatrix M ω u =
      secularMatrix M ω u * interpolator M ω u y := by
  rw [interpolator_polynomial M ω u y hu]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← pow_succ, ← pow_succ']

/-- Interpolation sends the base cyclic vector to the requested vector. -/
theorem interpolator_apply (M ω : AssemblyMatrix) (u y : AssemblyVector)
    (hu : (krylov (secularMatrix M ω u) u).det ≠ 0) :
    (interpolator M ω u y).mulVec u = y := by
  have he : interpolator M ω u y * krylov (secularMatrix M ω u) u =
      krylov (secularMatrix M ω u) y := by
    unfold interpolator
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hu),
      Matrix.mul_one]
  have hcol (z : AssemblyVector) (r : Fin 4) :
      krylov (secularMatrix M ω u) z r 0 = z r := by
    simp only [krylov, Fin.val_zero, pow_zero, Matrix.one_mulVec]
  generalize interpolator M ω u y = J at he ⊢
  ext r
  change (∑ j, J r j * u j) = y r
  simpa only [Matrix.mul_apply, hcol] using congrFun (congrFun he r) (0 : Fin 4)

/-- Linearity of interpolation in the requested vector. -/
theorem interpolator_add_smul (M ω : AssemblyMatrix) (u y z : AssemblyVector) (c : ℂ) :
    interpolator M ω u (y + c • z) =
      interpolator M ω u y + c • interpolator M ω u z := by
  have hk : krylov (secularMatrix M ω u) (y + c • z) =
      krylov (secularMatrix M ω u) y + c • krylov (secularMatrix M ω u) z := by
    ext r j
    simp only [krylov, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply]
  unfold interpolator
  rw [hk, Matrix.add_mul, smul_mul_assoc]

theorem interpolator_zero (M ω : AssemblyMatrix) (u : AssemblyVector) :
    interpolator M ω u 0 = 0 := by
  have hk : krylov (secularMatrix M ω u) 0 = 0 := by
    ext r j
    simp only [krylov, Matrix.mulVec_zero, Pi.zero_apply, Matrix.zero_apply]
  unfold interpolator
  rw [hk, Matrix.zero_mul]

theorem interpolator_smul (M ω : AssemblyMatrix) (u y : AssemblyVector) (c : ℂ) :
    interpolator M ω u (c • y) = c • interpolator M ω u y := by
  simpa only [zero_add, interpolator_zero] using interpolator_add_smul M ω u 0 y c

theorem interpolator_base (M ω : AssemblyMatrix) (u : AssemblyVector)
    (hu : (krylov (secularMatrix M ω u) u).det ≠ 0) :
    interpolator M ω u u = 1 := by
  exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hu)

/-- Advancing the requested vector advances its interpolation polynomial. -/
theorem interpolator_secular (M ω : AssemblyMatrix) (u y : AssemblyVector) :
    interpolator M ω u ((secularMatrix M ω u).mulVec y) =
      secularMatrix M ω u * interpolator M ω u y := by
  have hk : krylov (secularMatrix M ω u) ((secularMatrix M ω u).mulVec y) =
      secularMatrix M ω u * krylov (secularMatrix M ω u) y := by
    simpa only [pow_one] using krylov_power (secularMatrix M ω u) y 1
  unfold interpolator
  rw [hk, Matrix.mul_assoc]

/-- The affine generator has an explicit interpolation formula. -/
theorem interpolator_mulVec (M ω : AssemblyMatrix) (u x : AssemblyVector)
    (hu : (krylov (secularMatrix M ω u) u).det ≠ 0) :
    interpolator M ω u (M.mulVec x) =
      secularMatrix M ω u * interpolator M ω u x +
        ((ω.mulVec u) ⬝ᵥ x) • (1 : AssemblyMatrix) := by
  have hx : M.mulVec x = (secularMatrix M ω u).mulVec x +
      ((ω.mulVec u) ⬝ᵥ x) • u := by
    simp only [secularMatrix, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec]
    simp only [op_smul_eq_smul]
    abel
  rw [hx, interpolator_add_smul, interpolator_secular, interpolator_base M ω u hu]

/-- The exact scalar-plus-two-outer-products formula before taking the quotient. -/
theorem quotientOperator_affine (M ω B : AssemblyMatrix) (u x : AssemblyVector)
    (α β : ℂ) (hu : (krylov (secularMatrix M ω u) u).det ≠ 0)
    (hBx : B.mulVec x = 0) :
    quotientOperator M ω (α • (1 : AssemblyMatrix) + β • M + B) u x =
      β • Matrix.vecMulVec x (ω.mulVec u) + interpolator M ω u x * B -
        (β * ((ω.mulVec u) ⬝ᵥ x)) • (1 : AssemblyMatrix) := by
  let J := interpolator M ω u x
  let F := secularMatrix M ω u
  let σ := (ω.mulVec u) ⬝ᵥ x
  have hx : (α • (1 : AssemblyMatrix) + β • M + B).mulVec x =
      β • M.mulVec x + α • x := by
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hBx, add_zero]
    exact add_comm _ _
  have hJ : interpolator M ω u
      ((α • (1 : AssemblyMatrix) + β • M + B).mulVec x) =
      β • (F * J + σ • (1 : AssemblyMatrix)) + α • J := by
    rw [hx, interpolator_add_smul, interpolator_smul, interpolator_mulVec M ω u x hu]
  have hM : M = F + Matrix.vecMulVec u (ω.mulVec u) := by
    dsimp [F, secularMatrix]
    abel
  have hJM : J * M = F * J + Matrix.vecMulVec x (ω.mulVec u) := by
    rw [hM, Matrix.mul_add, Matrix.mul_vecMulVec, interpolator_apply M ω u x hu,
      interpolator_commutes M ω u x hu]
  change J * (α • (1 : AssemblyMatrix) + β • M + B) -
    interpolator M ω u ((α • (1 : AssemblyMatrix) + β • M + B).mulVec x) = _
  rw [hJ, Matrix.mul_add, Matrix.mul_add, mul_smul_comm, mul_smul_comm,
    Matrix.mul_one, hJM]
  simp only [smul_add, smul_smul]
  abel

/-- Exact outer-product factorization of a matrix of rank one. -/
theorem rank_one_factor (B : AssemblyMatrix) (hB : B.rank = 1) :
    ∃ a d : AssemblyVector, B = Matrix.vecMulVec a d := by
  classical
  have hne : B ≠ 0 := by
    intro hz
    rw [hz, Matrix.rank_zero] at hB
    contradiction
  obtain ⟨j, hj⟩ : ∃ j, B.col j ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    ext r j
    exact congrFun (h j) r
  let W := Submodule.span ℂ (Set.range B.col)
  have hmem (i : Fin 4) : B.col i ∈ W := Submodule.subset_span ⟨i, rfl⟩
  have hdim : Module.finrank ℂ W = 1 := by
    rw [← Matrix.rank_eq_finrank_span_cols]
    exact hB
  have hspan : W = Submodule.span ℂ {B.col j} :=
    eq_span_singleton_of_mem_of_finrank_eq_one hdim (hmem j) hj
  have hscalar (i : Fin 4) : ∃ c : ℂ, c • B.col j = B.col i := by
    apply Submodule.mem_span_singleton.mp
    rw [← hspan]
    exact hmem i
  choose d hd using hscalar
  refine ⟨B.col j, d, ?_⟩
  ext r i
  have hi := congrFun (hd i) r
  change d i * B r j = B r i at hi
  simpa only [Matrix.vecMulVec_apply, Matrix.col_apply, mul_comm] using hi.symm

/-- Rank two of an alternating outer-product difference forces both kernel
pairings to vanish; this is the pairing with the rank-one row. -/
theorem skew_outer_kernel (p d x : AssemblyVector)
    (hrank : (Matrix.vecMulVec p d - Matrix.vecMulVec d p).rank = 2)
    (hker : (Matrix.vecMulVec p d - Matrix.vecMulVec d p).mulVec x = 0) :
    d ⬝ᵥ x = 0 := by
  by_contra hd
  have he : (d ⬝ᵥ x) • p = (p ⬝ᵥ x) • d := by
    simp only [Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul] at hker
    exact sub_eq_zero.mp hker
  have hz : Matrix.vecMulVec p d - Matrix.vecMulVec d p = 0 := by
    ext i j
    change p i * d j - d i * p j = 0
    apply mul_left_cancel₀ hd
    have hi := congrFun he i
    have hj := congrFun he j
    simp only [Pi.smul_apply, smul_eq_mul] at hi hj
    linear_combination d j * hi - d i * hj
  rw [hz, Matrix.rank_zero] at hrank
  contradiction

/-- The self-adjoint affine part cancels from the skew form. -/
theorem skew_affine_outer (M ω : AssemblyMatrix) (a d : AssemblyVector) (α β : ℂ)
    (hsym : ω.transpose = ω) (hself : ω * M = M.transpose * ω) :
    assemblySkewFor ω (α • (1 : AssemblyMatrix) + β • M + Matrix.vecMulVec a d) =
      Matrix.vecMulVec (ω.mulVec a) d - Matrix.vecMulVec d (ω.mulVec a) := by
  have hv : Matrix.vecMul a ω = ω.mulVec a := by
    rw [← Matrix.mulVec_transpose, hsym]
  simp only [assemblySkewFor, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_add,
    Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_vecMulVec,
    mul_smul_comm, smul_mul_assoc, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hv, hself]
  abel

/-- A two-dimensional factorization computes the characteristic polynomial
without expanding a four-by-four determinant. -/
theorem two_outer_charpoly (x r v d : AssemblyVector) (β : ℂ) (hd : d ⬝ᵥ x = 0) :
    (β • Matrix.vecMulVec x r + Matrix.vecMulVec v d).charpoly =
      Polynomial.X ^ 2 *
        ((Polynomial.X - Polynomial.C (β * (r ⬝ᵥ x))) *
          (Polynomial.X - Polynomial.C (d ⬝ᵥ v))) := by
  let U : Matrix (Fin 4) (Fin 2) ℂ := fun i j ↦ ![β * x i, v i] j
  let V : Matrix (Fin 2) (Fin 4) ℂ := ![r, d]
  have hUV : U * V = β • Matrix.vecMulVec x r + Matrix.vecMulVec v d := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    change β * x i * r j + v i * d j = β * (x i * r j) + v i * d j
    ring
  have hVU : V * U = !![β * (r ⬝ᵥ x), r ⬝ᵥ v; 0, d ⬝ᵥ v] := by
    ext i j
    fin_cases i <;> fin_cases j
    · change r ⬝ᵥ (β • x) = β * (r ⬝ᵥ x)
      rw [dotProduct_smul, smul_eq_mul]
    · rfl
    · change d ⬝ᵥ (β • x) = 0
      rw [dotProduct_smul, hd, smul_zero]
    · rfl
  have hsmall : (V * U).charpoly =
      (Polynomial.X - Polynomial.C (β * (r ⬝ᵥ x))) *
        (Polynomial.X - Polynomial.C (d ⬝ᵥ v)) := by
    rw [hVU, Matrix.charpoly, Matrix.det_fin_two]
    simp
  rw [← hUV, Matrix.charpoly_mul_comm_of_le U V (by decide), hsmall]
  rfl

/-- The scalar shift exhibits the forced zero and the repeated quotient root. -/
theorem two_outer_shift_charpoly (x r v d : AssemblyVector) (β : ℂ)
    (hd : d ⬝ᵥ x = 0) :
    (β • Matrix.vecMulVec x r + Matrix.vecMulVec v d -
        (β * (r ⬝ᵥ x)) • (1 : AssemblyMatrix)).charpoly =
      Polynomial.X *
        ((Polynomial.X - Polynomial.C (-(β * (r ⬝ᵥ x)))) ^ 2 *
          (Polynomial.X - Polynomial.C (d ⬝ᵥ v - β * (r ⬝ᵥ x)))) := by
  have hscalar : (β * (r ⬝ᵥ x)) • (1 : AssemblyMatrix) =
      Matrix.scalar (Fin 4) (β * (r ⬝ᵥ x)) := by
    rw [Matrix.smul_one_eq_diagonal, Matrix.scalar_apply]
  rw [hscalar, Matrix.charpoly_sub_scalar, two_outer_charpoly x r v d β hd]
  simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
    Polynomial.X_comp, Polynomial.C_comp, Polynomial.C_neg, Polynomial.C_sub]
  ring

/-- Removing the forced zero leaves a squared linear factor, even when the
repeated root itself is zero. -/
theorem two_outer_collision (x r v d : AssemblyVector) (β : ℂ) (hd : d ⬝ᵥ x = 0) :
    ¬ (β • Matrix.vecMulVec x r + Matrix.vecMulVec v d -
      (β * (r ⬝ᵥ x)) • (1 : AssemblyMatrix)).charpoly.divX.Separable := by
  have hdiv : (β • Matrix.vecMulVec x r + Matrix.vecMulVec v d -
        (β * (r ⬝ᵥ x)) • (1 : AssemblyMatrix)).charpoly.divX =
      (Polynomial.X - Polynomial.C (-(β * (r ⬝ᵥ x)))) ^ 2 *
        (Polynomial.X - Polynomial.C (d ⬝ᵥ v - β * (r ⬝ᵥ x))) := by
    rw [two_outer_shift_charpoly x r v d β hd]
    ext n
    rw [Polynomial.coeff_divX, Polynomial.coeff_X_mul]
  rw [hdiv]
  intro hsep
  apply Polynomial.not_isUnit_X_sub_C (-(β * (r ⬝ᵥ x)))
  apply Polynomial.isUnit_of_self_mul_dvd_separable hsep
  refine ⟨Polynomial.X - Polynomial.C (d ⬝ᵥ v - β * (r ⬝ᵥ x)), ?_⟩
  rw [pow_two]

end Step2Closure

/-- The rank-one exceptional family always has a collision on the quotient
three-space. This closes the converse of the Step 2 cubic classification. -/
theorem gap_step2C3RankOneCollision : Gap_Step2C3RankOneCollision := by
  intro M ω A hsym _hdet hself hrank hex x hkernel u hspec
  obtain ⟨α, β, hB⟩ := hex
  obtain ⟨a, d, houter⟩ := rank_one_factor
    (A - α • (1 : AssemblyMatrix) - β • M) hB
  have hA : A = α • (1 : AssemblyMatrix) + β • M + Matrix.vecMulVec a d := by
    rw [← houter]
    abel
  have hS : assemblySkewFor ω A =
      Matrix.vecMulVec (ω.mulVec a) d - Matrix.vecMulVec d (ω.mulVec a) := by
    rw [hA]
    exact skew_affine_outer M ω a d α β hsym hself
  have hd : d ⬝ᵥ x = 0 := skew_outer_kernel (ω.mulVec a) d x
    (by rwa [← hS]) (by rwa [← hS])
  have hBx : (Matrix.vecMulVec a d).mulVec x = 0 := by
    simp only [Matrix.vecMulVec_mulVec, op_smul_eq_smul, hd, zero_smul]
  change ¬ (quotientOperator M ω A u x).charpoly.divX.Separable
  rw [hA, quotientOperator_affine M ω (Matrix.vecMulVec a d) u x α β
    hspec.2.2.1 hBx, Matrix.mul_vecMulVec]
  exact two_outer_collision x (ω.mulVec u) ((interpolator M ω u x).mulVec a) d β hd

end Maxrank444
