module

public import Maxrank444.Closure.MovingTangent

/-!
# A moving simple root is a linear eigenvalue

The coefficient argument for §2.3 of `docs/research/step3_final_closure.md`.
The input is the vanishing of the first three determinant coefficients in
each direction corrected by a normalized linear functional. The residual
quadratic is treated over the original coefficient field; no roots are chosen.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.MovingSimpleLinear

open scoped BigOperators Polynomial

/-- Multiplication by a polynomial with nonzero constant term cannot hide
the first three coefficients of a polynomial of degree at most two. -/
theorem quadratic_zero_of_product_coefficients {K : Type*} [Field K]
    (p q : K[X]) (hp : p.coeff 0 ≠ 0) (hq : q.natDegree ≤ 2)
    (h : ∀ n ≤ 2, (p * q).coeff n = 0) : q = 0 := by
  have h₀ : q.coeff 0 = 0 :=
    (mul_eq_zero.mp (by simpa using h 0 (by omega))).resolve_left hp
  have h₁ : q.coeff 1 = 0 :=
    (mul_eq_zero.mp (by
      simpa [Polynomial.mul_coeff_one, h₀] using h 1 (by omega))).resolve_left hp
  have h₂ : q.coeff 2 = 0 :=
    (mul_eq_zero.mp (by
      have h₂ := h 2 (by omega)
      rw [Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ p.coeff i * q.coeff j) 2] at h₂
      simpa [Finset.sum_range_succ, h₀, h₁] using h₂)).resolve_left hp
  exact (Polynomial.ext_iff_natDegree_le hq (by simp)).mpr
    (fun n hn ↦ by interval_cases n <;> simp_all)

/-- The residual quadratic restricted to an affine coefficient line. -/
def quadraticAlong (Q : AssemblyMatrix) (b v : AssemblyVector) : ℂ[X] :=
  Polynomial.C (b ⬝ᵥ Q.mulVec b) +
    Polynomial.C (b ⬝ᵥ Q.mulVec v + v ⬝ᵥ Q.mulVec b) * Polynomial.X +
    Polynomial.C (v ⬝ᵥ Q.mulVec v) * Polynomial.X ^ 2

theorem quadraticAlong_eval (Q : AssemblyMatrix) (b v : AssemblyVector) (t : ℂ) :
    (quadraticAlong Q b v).eval t = (b + t • v) ⬝ᵥ Q.mulVec (b + t • v) := by
  simpa only [quadraticAlong, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
    using (MovingTangent.quadratic_line Q b v t).symm

theorem quadraticAlong_degree (Q : AssemblyMatrix) (b v : AssemblyVector) :
    (quadraticAlong Q b v).natDegree ≤ 2 := by
  exact Polynomial.natDegree_add_le_of_degree_le
    (Polynomial.natDegree_add_le_of_degree_le (by simp)
      (by simpa using (Polynomial.natDegree_C_mul_X_pow_le
        (b ⬝ᵥ Q.mulVec v + v ⬝ᵥ Q.mulVec b) 1).trans (by omega)))
    (Polynomial.natDegree_C_mul_X_pow_le _ 2)

theorem quadraticAlong_coeff_two (Q : AssemblyMatrix) (b v : AssemblyVector) :
    (quadraticAlong Q b v).coeff 2 = v ⬝ᵥ Q.mulVec v := by
  simp [quadraticAlong, Polynomial.coeff_C_mul]

/-- The existing pointwise pencil is also the usual matrix polynomial
`C(B) + X • C(A)`, so the coefficient hypotheses accept either spelling. -/
theorem pencil_eq_matrix_polynomial (B A : AssemblyMatrix) :
    MovingTangent.pencil B A = B.map Polynomial.C +
      (Polynomial.X : ℂ[X]) • A.map Polynomial.C := rfl

theorem determinant_pencil_eval (T : Tensor3 ℂ 4 4 4)
    (b v : AssemblyVector) (t : ℂ) :
    (MovingTangent.pencil (assemblyCombination T b)
      (assemblyCombination T v)).det.eval t =
        (assemblyCombination T (b + t • v)).det := by
  exact ((Polynomial.evalRingHom t).map_det _).trans
    ((congrArg Matrix.det (MovingTangent.eval_pencil _ _ t)).trans
      (by simpa only [one_smul] using
        (congrArg Matrix.det (MovingTangent.combination_add_smul T b v 1 t)).symm))

/-- Restriction of the repeated-linear factorization to an affine pencil.
The quadratic matrix need not be symmetric. -/
theorem determinant_pencil_factorization (T : Tensor3 ℂ 4 4 4)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (Q : AssemblyMatrix)
    (hfactor : ∀ x, (assemblyCombination T x).det =
      (ell x) ^ 2 * (x ⬝ᵥ Q.mulVec x)) (b v : AssemblyVector) :
    (MovingTangent.pencil (assemblyCombination T b) (assemblyCombination T v)).det =
      (Polynomial.C (ell b) + Polynomial.C (ell v) * Polynomial.X) ^ 2 *
        quadraticAlong Q b v := by
  exact Polynomial.funext fun t ↦ (determinant_pencil_eval T b v t).trans
    (by simpa only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, quadraticAlong_eval, map_add, map_smul,
      smul_eq_mul, mul_comm] using hfactor (b + t • v))

/-- Three zero determinant coefficients annihilate the entire residual
quadratic along the line, since the repeated factor is nonzero at its base. -/
theorem quadraticAlong_zero (T : Tensor3 ℂ 4 4 4)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (Q : AssemblyMatrix)
    (hfactor : ∀ x, (assemblyCombination T x).det =
      (ell x) ^ 2 * (x ⬝ᵥ Q.mulVec x)) (b v : AssemblyVector) (hb : ell b ≠ 0)
    (hcoeff : ∀ n ≤ 2, (MovingTangent.pencil (assemblyCombination T b)
      (assemblyCombination T v)).det.coeff n = 0) :
    quadraticAlong Q b v = 0 := by
  exact quadratic_zero_of_product_coefficients
    ((Polynomial.C (ell b) + Polynomial.C (ell v) * Polynomial.X) ^ 2)
    (quadraticAlong Q b v) (by simpa [pow_two] using mul_ne_zero hb hb)
    (quadraticAlong_degree Q b v) (fun n hn ↦
      (congrArg (fun p : ℂ[X] ↦ p.coeff n)
        (determinant_pencil_factorization T ell Q hfactor b v).symm).trans (hcoeff n hn))

/-- In particular, the leading coefficient is the quadratic evaluated at
the direction, even if the determinant polynomial has degree four. -/
theorem quadratic_direction_zero (T : Tensor3 ℂ 4 4 4)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (Q : AssemblyMatrix)
    (hfactor : ∀ x, (assemblyCombination T x).det =
      (ell x) ^ 2 * (x ⬝ᵥ Q.mulVec x)) (b v : AssemblyVector) (hb : ell b ≠ 0)
    (hcoeff : ∀ n ≤ 2, (MovingTangent.pencil (assemblyCombination T b)
      (assemblyCombination T v)).det.coeff n = 0) : v ⬝ᵥ Q.mulVec v = 0 := by
  exact (quadraticAlong_coeff_two Q b v).symm.trans
    ((congrArg (fun p : ℂ[X] ↦ p.coeff 2)
      (quadraticAlong_zero T ell Q hfactor b v hb hcoeff)).trans (by simp))

/-- The normalized correction lies in the kernel of the proposed eigenvalue. -/
theorem corrected_direction_mem_kernel (lam : AssemblyVector →ₗ[ℂ] ℂ)
    (hlam : lam (Pi.single 0 1) = 1) (d : AssemblyVector) :
    d - lam d • Pi.single 0 1 ∈ lam.ker := by
  simp only [LinearMap.mem_ker, map_sub, map_smul, hlam, smul_eq_mul, mul_one, sub_self]

/-- The residual quadratic vanishes identically on all corrected directions.
This is an identity for every `d`, without a genericity restriction. -/
theorem quadratic_on_corrected_directions (T : Tensor3 ℂ 4 4 4)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (Q : AssemblyMatrix)
    (hfactor : ∀ x, (assemblyCombination T x).det =
      (ell x) ^ 2 * (x ⬝ᵥ Q.mulVec x))
    (lam : AssemblyVector →ₗ[ℂ] ℂ) (b : AssemblyVector) (hb : ell b ≠ 0)
    (hcoeff : ∀ d n, n ≤ 2 →
      (MovingTangent.pencil (assemblyCombination T b)
        (assemblyCombination T (d - lam d • Pi.single 0 1))).det.coeff n = 0) :
    ∀ d, (d - lam d • Pi.single 0 1) ⬝ᵥ
      Q.mulVec (d - lam d • Pi.single 0 1) = 0 :=
  fun d ↦ quadratic_direction_zero T ell Q hfactor b
    (d - lam d • Pi.single 0 1) hb (hcoeff d)

/-- Vanishing on corrected directions implies vanishing everywhere on the
linear kernel. This implication does not require a normalization of `lam`. -/
theorem quadratic_on_kernel (Q : AssemblyMatrix) (lam : AssemblyVector →ₗ[ℂ] ℂ)
    (h : ∀ d, (d - lam d • Pi.single 0 1) ⬝ᵥ
      Q.mulVec (d - lam d • Pi.single 0 1) = 0) :
    ∀ d ∈ lam.ker, d ⬝ᵥ Q.mulVec d = 0 := by
  exact fun d hd ↦ by
    simpa only [show lam d = 0 from hd, zero_smul, sub_zero] using h d

/-- A residual quadratic witness extracted from `Step3RepeatedFactor`, with
the asserted polynomial identity on all corrected directions. -/
theorem repeated_factor_residual_zero (T : Tensor3 ℂ 4 4 4)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (lam : AssemblyVector →ₗ[ℂ] ℂ) (b : AssemblyVector) (hb : ell b ≠ 0)
    (hcoeff : ∀ d n, n ≤ 2 →
      (MovingTangent.pencil (assemblyCombination T b)
        (assemblyCombination T (d - lam d • Pi.single 0 1))).det.coeff n = 0) :
    ∃ Q : AssemblyMatrix,
      (∀ x, (assemblyCombination T x).det = (ell x) ^ 2 * (x ⬝ᵥ Q.mulVec x)) ∧
      ∀ d, (d - lam d • Pi.single 0 1) ⬝ᵥ
        Q.mulVec (d - lam d • Pi.single 0 1) = 0 := by
  exact hf.2.imp fun Q hQ ↦ ⟨hQ,
    quadratic_on_corrected_directions T ell Q hQ lam b hb hcoeff⟩

/-- The determinant vanishes on the entire kernel of the linear functional.
Only the repeated-factor and the three coefficient hypotheses are needed. -/
theorem determinant_on_kernel (T : Tensor3 ℂ 4 4 4)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (lam : AssemblyVector →ₗ[ℂ] ℂ) (b : AssemblyVector) (hb : ell b ≠ 0)
    (hcoeff : ∀ d n, n ≤ 2 →
      (MovingTangent.pencil (assemblyCombination T b)
        (assemblyCombination T (d - lam d • Pi.single 0 1))).det.coeff n = 0) :
    ∀ d ∈ lam.ker, (assemblyCombination T d).det = 0 := by
  exact (repeated_factor_residual_zero T ell hf lam b hb hcoeff).elim
    fun Q ⟨hQ, hzero⟩ d hd ↦ (hQ d).trans
      (by rw [quadratic_on_kernel Q lam hzero d hd, mul_zero])

/-- Correction of slice coefficients subtracts the proposed eigenvalue times
the identity, when slice zero is the identity. -/
theorem combination_corrected (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (d : AssemblyVector) (s : ℂ) :
    assemblyCombination T (d - s • Pi.single 0 1) =
      assemblyCombination T d - s • (1 : AssemblyMatrix) := by
  simp [assemblyCombination, sub_smul, Finset.sum_sub_distrib, Pi.single_apply, hT]

/-- Kernel vanishing for a normalized functional is the eigenvalue identity
for every matrix in the slice space. -/
theorem eigenvalue_of_kernel_vanishing (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (lam : AssemblyVector →ₗ[ℂ] ℂ) (hlam : lam (Pi.single 0 1) = 1)
    (hker : ∀ d ∈ lam.ker, (assemblyCombination T d).det = 0) :
    ∀ d, (assemblyCombination T d - lam d • (1 : AssemblyMatrix)).det = 0 := by
  exact fun d ↦ (congrArg Matrix.det (combination_corrected T hT d (lam d))).symm.trans
    (hker _ (corrected_direction_mem_kernel lam hlam d))

/-- The shifted-base version used for a moving simple root in §2.3.
The hypotheses are finite determinant-coefficient tests at `b = c - ν e₀`;
the conclusion is a global linear eigenvalue, over the original field. -/
theorem global_linear_eigenvalue (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (lam : AssemblyVector →ₗ[ℂ] ℂ) (hlam : lam (Pi.single 0 1) = 1)
    (c : AssemblyVector) (ν : ℂ) (hb : ell (c - ν • Pi.single 0 1) ≠ 0)
    (hcoeff : ∀ d n, n ≤ 2 →
      (MovingTangent.pencil (assemblyCombination T (c - ν • Pi.single 0 1))
        (assemblyCombination T (d - lam d • Pi.single 0 1))).det.coeff n = 0) :
    (∀ d ∈ lam.ker, (assemblyCombination T d).det = 0) ∧
      ∀ d, (assemblyCombination T d - lam d • (1 : AssemblyMatrix)).det = 0 := by
  have hker := determinant_on_kernel T ell hf lam (c - ν • Pi.single 0 1) hb hcoeff
  exact ⟨hker, eigenvalue_of_kernel_vanishing T hT lam hlam hker⟩

end Maxrank444.MovingSimpleLinear
