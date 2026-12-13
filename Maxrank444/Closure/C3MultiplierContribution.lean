module

public import Maxrank444.Closure.C3RigidityMoments

/-!
# The polynomial multiplier contribution to rank-one rigidity

Equation (9) of `docs/research/step2_c2c3_proof.md`, §5, with the
full-space outer-product remainder retained before restricting to `uᗮ`.
All interpolators are the actual Krylov interpolators; no spectral
eigenbasis or choice of quotient coordinates is required.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3MultiplierContribution

open scoped BigOperators
open Step2Closure

/-- The one-step telescoping identity `J_y M - J_{My}`. -/
theorem telescoping_step (M ω : AssemblyMatrix) (u y : AssemblyVector)
    (hu : (krylov (secularMatrix M ω u) u).det ≠ 0) :
    quotientOperator M ω M u y =
      Matrix.vecMulVec y (ω.mulVec u) -
        ((ω.mulVec u) ⬝ᵥ y) • (1 : AssemblyMatrix) := by
  simpa using quotientOperator_affine M ω 0 u y 0 1 hu (Matrix.zero_mulVec y)

/-- Telescoping at successive powers, before any restriction. -/
theorem telescoping_power (M ω : AssemblyMatrix) (u x : AssemblyVector) (n : ℕ) :
    quotientOperator M ω (M ^ (n + 1)) u x =
      quotientOperator M ω (M ^ n) u x * M +
        quotientOperator M ω M u ((M ^ n).mulVec x) := by
  have hp : (M ^ (n + 1)).mulVec x = M.mulVec ((M ^ n).mulVec x) := by
    rw [Matrix.mulVec_mulVec, pow_succ']
  unfold quotientOperator
  rw [hp]
  simp only [pow_succ, Matrix.sub_mul, Matrix.mul_assoc]
  abel

/-- The quadratic telescope, including the term ending in `u*`. -/
theorem telescoping_square (M ω : AssemblyMatrix) (u x : AssemblyVector)
    (hu : (krylov (secularMatrix M ω u) u).det ≠ 0) :
    quotientOperator M ω (M ^ 2) u x =
      Matrix.vecMulVec x (ω.mulVec u) * M -
        ((ω.mulVec u) ⬝ᵥ x) • M + Matrix.vecMulVec (M.mulVec x) (ω.mulVec u) -
        ((ω.mulVec u) ⬝ᵥ M.mulVec x) • (1 : AssemblyMatrix) := by
  simpa only [pow_one, telescoping_step M ω u x hu,
    telescoping_step M ω u (M.mulVec x) hu, Matrix.sub_mul,
    smul_mul_assoc, Matrix.one_mul, add_sub_assoc] using telescoping_power M ω u x 1

/-- The cubic telescope, still on the full four-space. -/
theorem telescoping_cube (M ω : AssemblyMatrix) (u x : AssemblyVector)
    (hu : (krylov (secularMatrix M ω u) u).det ≠ 0) :
    quotientOperator M ω (M ^ 3) u x =
      Matrix.vecMulVec x (ω.mulVec u) * M ^ 2 -
        ((ω.mulVec u) ⬝ᵥ x) • M ^ 2 +
        Matrix.vecMulVec (M.mulVec x) (ω.mulVec u) * M -
        ((ω.mulVec u) ⬝ᵥ M.mulVec x) • M +
        Matrix.vecMulVec ((M ^ 2).mulVec x) (ω.mulVec u) -
        ((ω.mulVec u) ⬝ᵥ (M ^ 2).mulVec x) • (1 : AssemblyMatrix) := by
  simpa only [telescoping_square M ω u x hu,
    telescoping_step M ω u ((M ^ 2).mulVec x) hu,
    Matrix.add_mul, Matrix.sub_mul, smul_mul_assoc, Matrix.one_mul,
    Matrix.mul_assoc, ← pow_two, add_sub_assoc] using telescoping_power M ω u x 2

/-- Matrix evaluation of `b₀ + b₁z + βz² + γz³`. -/
def cubicMultiplier (M : AssemblyMatrix) (b₀ b₁ β γ : ℂ) : AssemblyMatrix :=
  b₀ • (1 : AssemblyMatrix) + b₁ • M + β • M ^ 2 + γ • M ^ 3

/-- The scalar shift `κ` in equation (9). -/
def kappa (M : AssemblyMatrix) (x v : AssemblyVector) (b₁ β γ : ℂ) : ℂ :=
  b₁ * (v ⬝ᵥ x) + β * (v ⬝ᵥ M.mulVec x) + γ * (v ⬝ᵥ (M ^ 2).mulVec x)

/-- Linearity of the actual quotient operator in its matrix argument. -/
theorem quotient_add_smul (M ω A B : AssemblyMatrix) (u x : AssemblyVector) (c : ℂ) :
    quotientOperator M ω (A + c • B) u x =
      quotientOperator M ω A u x + c • quotientOperator M ω B u x := by
  simp only [quotientOperator, Matrix.add_mulVec, Matrix.smul_mulVec,
    interpolator_add_smul, Matrix.mul_add, Matrix.mul_smul, smul_sub]
  abel

/-- Scalar linearity, including the constant term of a polynomial. -/
theorem quotient_smul (M ω A : AssemblyMatrix) (u x : AssemblyVector) (c : ℂ) :
    quotientOperator M ω (c • A) u x = c • quotientOperator M ω A u x := by
  simp only [quotientOperator, Matrix.smul_mulVec, interpolator_smul,
    Matrix.mul_smul, smul_sub]

/-- A constant multiplier contributes zero on the full space. -/
theorem quotient_one (M ω : AssemblyMatrix) (u x : AssemblyVector) :
    quotientOperator M ω (1 : AssemblyMatrix) u x = 0 := by
  simp [quotientOperator]

/-- Equation (9) before restriction. The final outer product is precisely
the remainder discarded on `uᗮ`. This holds on the entire Krylov chart. -/
theorem cubic_contribution (M ω : AssemblyMatrix) (u x : AssemblyVector)
    (b₀ b₁ β γ : ℂ) (hu : (krylov (secularMatrix M ω u) u).det ≠ 0) :
    quotientOperator M ω (cubicMultiplier M b₀ b₁ β γ) u x =
      C3RigidityMoments.db M x (ω.mulVec u) β γ -
        kappa M x (ω.mulVec u) b₁ β γ • (1 : AssemblyMatrix) +
        Matrix.vecMulVec (b₁ • x + β • M.mulVec x + γ • (M ^ 2).mulVec x)
          (ω.mulVec u) := by
  simp only [cubicMultiplier, quotient_add_smul, quotient_smul, quotient_one,
    smul_zero, zero_add, telescoping_step M ω u x hu,
    telescoping_square M ω u x hu, telescoping_cube M ω u x hu,
    C3RigidityMoments.db, kappa, Matrix.mul_add, Matrix.mul_smul,
    Matrix.add_vecMulVec, Matrix.smul_vecMulVec, Matrix.vecMulVec_mul,
    add_smul, smul_add, smul_sub, smul_smul, mul_neg, neg_smul, mul_comm]
  abel

section Hyperplane

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- The displayed `D_b` has image in `ker v` on the entire ambient space. -/
theorem db_left_kernel (M : Matrix ι ι K) (x v : ι → K) (β γ : K) :
    Matrix.vecMul v (C3RigidityMoments.db M x v β γ) = 0 := by
  simp only [C3RigidityMoments.db, Matrix.vecMul_add, Matrix.vecMul_sub,
    Matrix.vecMul_smul, ← Matrix.vecMul_vecMul, Matrix.vecMul_vecMulVec,
    Matrix.smul_vecMul, Matrix.vecMul_neg, smul_add, smul_smul,
    mul_neg, neg_smul, mul_comm]
  abel

/-- Vector form of the image assertion in §5. There is no condition on `y`. -/
theorem db_image (M : Matrix ι ι K) (x v y : ι → K) (β γ : K) :
    v ⬝ᵥ (C3RigidityMoments.db M x v β γ).mulVec y = 0 := by
  rw [Matrix.dotProduct_mulVec, db_left_kernel, zero_dotProduct]

end Hyperplane

/-- Equation (9) on the hyperplane, using exactly the `db` of the moment lemmas. -/
theorem equation_nine (M ω : AssemblyMatrix) (u x y : AssemblyVector)
    (b₀ b₁ β γ : ℂ) (hu : (krylov (secularMatrix M ω u) u).det ≠ 0)
    (hy : (ω.mulVec u) ⬝ᵥ y = 0) :
    (quotientOperator M ω (cubicMultiplier M b₀ b₁ β γ) u x).mulVec y =
      (C3RigidityMoments.db M x (ω.mulVec u) β γ).mulVec y -
        kappa M x (ω.mulVec u) b₁ β γ • y := by
  rw [cubic_contribution M ω u x b₀ b₁ β γ hu, Matrix.add_mulVec,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    C3RigidityMoments.outer_apply, hy, zero_smul, add_zero]

/-- The same restriction in any supplied hyperplane coordinates. The columns
of `E` need only lie in the hyperplane; no complementary line is chosen. -/
theorem equation_nine_matrix {n : ℕ} (M ω : AssemblyMatrix) (u x : AssemblyVector)
    (b₀ b₁ β γ : ℂ) (hu : (krylov (secularMatrix M ω u) u).det ≠ 0)
    (E : Matrix (Fin 4) (Fin n) ℂ) (hE : Matrix.vecMul (ω.mulVec u) E = 0) :
    quotientOperator M ω (cubicMultiplier M b₀ b₁ β γ) u x * E =
      (C3RigidityMoments.db M x (ω.mulVec u) β γ -
        kappa M x (ω.mulVec u) b₁ β γ • (1 : AssemblyMatrix)) * E := by
  simp only [cubic_contribution M ω u x b₀ b₁ β γ hu,
    Matrix.add_mul, Matrix.vecMulVec_mul, hE, Matrix.vecMulVec_zero, add_zero]

/-- Every polynomial of degree at most three has the displayed multiplier
form, including the zero polynomial and all lower-degree cases. -/
theorem polynomial_evaluation (M : AssemblyMatrix) (b : Polynomial ℂ)
    (hb : b.natDegree ≤ 3) :
    Polynomial.aeval M b = cubicMultiplier M (b.coeff 0) (b.coeff 1) (b.coeff 2)
      (b.coeff 3) := by
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    pow_zero, pow_one, cubicMultiplier] using
    (Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hb) M)

/-- Full matrix identity for an arbitrary polynomial `b` of degree at most three. -/
theorem polynomial_contribution (M ω : AssemblyMatrix) (u x : AssemblyVector)
    (b : Polynomial ℂ) (hb : b.natDegree ≤ 3)
    (hu : (krylov (secularMatrix M ω u) u).det ≠ 0) :
    quotientOperator M ω (Polynomial.aeval M b) u x =
      C3RigidityMoments.db M x (ω.mulVec u) (b.coeff 2) (b.coeff 3) -
        kappa M x (ω.mulVec u) (b.coeff 1) (b.coeff 2) (b.coeff 3) •
          (1 : AssemblyMatrix) +
        Matrix.vecMulVec
          (b.coeff 1 • x + b.coeff 2 • M.mulVec x + b.coeff 3 • (M ^ 2).mulVec x)
          (ω.mulVec u) := by
  simpa only [polynomial_evaluation M b hb] using
    cubic_contribution M ω u x (b.coeff 0) (b.coeff 1) (b.coeff 2) (b.coeff 3) hu

/-- Equation (9) for a polynomial of degree at most three, restricted to `uᗮ`. -/
theorem equation_nine_polynomial (M ω : AssemblyMatrix) (u x y : AssemblyVector)
    (b : Polynomial ℂ) (hb : b.natDegree ≤ 3)
    (hu : (krylov (secularMatrix M ω u) u).det ≠ 0)
    (hy : (ω.mulVec u) ⬝ᵥ y = 0) :
    (quotientOperator M ω (Polynomial.aeval M b) u x).mulVec y =
      (C3RigidityMoments.db M x (ω.mulVec u) (b.coeff 2) (b.coeff 3)).mulVec y -
        kappa M x (ω.mulVec u) (b.coeff 1) (b.coeff 2) (b.coeff 3) • y := by
  simpa only [polynomial_evaluation M b hb] using
    equation_nine M ω u x y (b.coeff 0) (b.coeff 1) (b.coeff 2) (b.coeff 3) hu hy

/-- A rank-one difference killing `x` contributes exactly `(Jₓ a)d*`. -/
theorem quotient_rank_one_add (M ω A : AssemblyMatrix) (u x a d : AssemblyVector)
    (hdx : d ⬝ᵥ x = 0) :
    quotientOperator M ω (A + Matrix.vecMulVec a d) u x =
      quotientOperator M ω A u x +
        Matrix.vecMulVec ((interpolator M ω u x).mulVec a) d := by
  simp only [quotientOperator, Matrix.add_mulVec, C3RigidityMoments.outer_apply,
    hdx, zero_smul, add_zero, Matrix.mul_add, Matrix.mul_vecMulVec]
  abel

/-- The shifted operator of (11), before choosing coordinates for `Jₓa`. -/
theorem rank_one_contribution_matrix {n : ℕ} (M ω : AssemblyMatrix)
    (u x a d : AssemblyVector) (b₀ b₁ β γ : ℂ)
    (hu : (krylov (secularMatrix M ω u) u).det ≠ 0) (hdx : d ⬝ᵥ x = 0)
    (E : Matrix (Fin 4) (Fin n) ℂ) (hE : Matrix.vecMul (ω.mulVec u) E = 0) :
    (quotientOperator M ω (cubicMultiplier M b₀ b₁ β γ + Matrix.vecMulVec a d) u x +
        kappa M x (ω.mulVec u) b₁ β γ • (1 : AssemblyMatrix)) * E =
      C3RigidityMoments.db M x (ω.mulVec u) β γ * E +
        Matrix.vecMulVec ((interpolator M ω u x).mulVec a) (Matrix.vecMul d E) := by
  simp only [quotient_rank_one_add M ω (cubicMultiplier M b₀ b₁ β γ) u x a d hdx,
    Matrix.add_mul, equation_nine_matrix M ω u x b₀ b₁ β γ hu E hE,
    Matrix.sub_mul, Matrix.vecMulVec_mul]
  abel

/-- Equation (11) as an intertwining identity on the quotient three-space.
`hD` is the restriction matrix required by `C3RigidityMoments`; `hJ` supplies
the coordinates `j + c i` of the actual interpolated rank-one vector. -/
theorem equation_eleven (M ω : AssemblyMatrix) (u x a d : AssemblyVector)
    (b₀ b₁ β γ : ℂ) (hu : (krylov (secularMatrix M ω u) u).det ≠ 0)
    (hdx : d ⬝ᵥ x = 0) (E : Matrix (Fin 4) (Fin 3) ℂ)
    (hE : Matrix.vecMul (ω.mulVec u) E = 0) (Q : Matrix (Fin 3) (Fin 3) ℂ)
    (hD : C3RigidityMoments.db M x (ω.mulVec u) β γ * E = E * Q)
    (j i : Fin 3 → ℂ) (c : ℂ)
    (hJ : (interpolator M ω u x).mulVec a = E.mulVec (j + c • i)) :
    (quotientOperator M ω (cubicMultiplier M b₀ b₁ β γ + Matrix.vecMulVec a d) u x +
        kappa M x (ω.mulVec u) b₁ β γ • (1 : AssemblyMatrix)) * E =
      E * (Q + Matrix.vecMulVec (j + c • i) (Matrix.vecMul d E)) := by
  rw [rank_one_contribution_matrix M ω u x a d b₀ b₁ β γ hu hdx E hE,
    hD, Matrix.mul_add, Matrix.mul_vecMulVec, hJ]

/-- The canonical Krylov multiplier uses exactly these four coefficients. -/
theorem canonical_multiplier (M A : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) :
    krylov M (A.mulVec x) * (krylov M x)⁻¹ =
      cubicMultiplier M (((krylov M x)⁻¹.mulVec (A.mulVec x)) 0)
        (((krylov M x)⁻¹.mulVec (A.mulVec x)) 1)
        (((krylov M x)⁻¹.mulVec (A.mulVec x)) 2)
        (((krylov M x)⁻¹.mulVec (A.mulVec x)) 3) := by
  simpa [Fin.sum_univ_succ, cubicMultiplier, add_assoc] using
    C3RankOneRigidity.multiplier_polynomial M A x hx

/-- A factorization of the canonical difference puts the original `A`
in exactly the multiplier-plus-rank-one form used in (11). -/
theorem canonical_rank_one_decomposition (M A : AssemblyMatrix) (x a d : AssemblyVector)
    (hx : AssemblyCyclicVector M x)
    (hG : cyclicDifference M A x = Matrix.vecMulVec a d) :
    A = cubicMultiplier M (((krylov M x)⁻¹.mulVec (A.mulVec x)) 0)
        (((krylov M x)⁻¹.mulVec (A.mulVec x)) 1)
        (((krylov M x)⁻¹.mulVec (A.mulVec x)) 2)
        (((krylov M x)⁻¹.mulVec (A.mulVec x)) 3) + Matrix.vecMulVec a d := by
  rw [← canonical_multiplier M A x hx, ← hG, cyclicDifference]
  abel

end Maxrank444.C3MultiplierContribution
