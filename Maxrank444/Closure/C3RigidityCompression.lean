module

public import Maxrank444.Closure.C3RankOneRigidity

/-!
# Compression in the rank-one rigidity calculation

Equations (12)--(13) of `docs/research/step2_c2c3_proof.md`, with audit P5,
and the repeated-eigenvalue comparison on `σ = 0` in §7.3.
All rows are bilinear covectors. No simplicity of the original spectrum is used.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3RigidityCompression

open scoped BigOperators
open Polynomial C3RankOneRigidity

section Compression

variable {K : Type*} [Field K]

/-- The projection onto `ker d` along `i`, when `τ = d i` is nonzero. -/
def projection (i d : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  1 - (d ⬝ᵥ i)⁻¹ • Matrix.vecMulVec i d

/-- The distinguished line is killed by the projection. -/
theorem projection_kills (i d : Fin 3 → K) (hτ : d ⬝ᵥ i ≠ 0) :
    (projection i d).mulVec i = 0 := by
  simp [projection, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, op_smul_eq_smul, smul_smul, hτ]

/-- The projection fixes the complementary plane pointwise. -/
theorem projection_fixes (i d y : Fin 3 → K) (hy : d ⬝ᵥ y = 0) :
    (projection i d).mulVec y = y := by
  simp [projection, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, hy]

/-- Every projected vector is in the required plane. -/
theorem projection_image (i d y : Fin 3 → K) (hτ : d ⬝ᵥ i ≠ 0) :
    d ⬝ᵥ (projection i d).mulVec y = 0 := by
  simp [projection, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_sub,
    dotProduct_smul, hτ, mul_comm]

/-- Its trace is the trace in (13), before identifying quotient coordinates. -/
theorem projection_trace (D : Matrix (Fin 3) (Fin 3) K) (i d : Fin 3 → K) :
    (projection i d * D).trace = D.trace - (d ⬝ᵥ D.mulVec i) / (d ⬝ᵥ i) := by
  simp [projection, Matrix.sub_mul, Matrix.vecMulVec_mul,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_vecMulVec,
    dotProduct_comm, Matrix.dotProduct_mulVec, div_eq_mul_inv, mul_comm]

/-- In adapted coordinates, the lower block is the compression to `ker d`. -/
def lowerBlock (D : Matrix (Fin 3) (Fin 3) K) : Matrix (Fin 2) (Fin 2) K :=
  D.submatrix Fin.succ Fin.succ

/-- The lower block really is the restriction of the projected operator:
projection only changes the first row in adapted coordinates. -/
theorem lowerBlock_projection (D : Matrix (Fin 3) (Fin 3) K) (τ : K) :
    lowerBlock (projection ![1, 0, 0] ![τ, 0, 0] * D) = lowerBlock D := by
  ext r s
  fin_cases r <;>
    simp [lowerBlock, projection, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.one_apply]

/-- The first cofactor is the characteristic polynomial of the compressed block.
This is (12) in a basis beginning with `i`, with row `d = (τ,0,0)`. -/
theorem adjugatePolynomial_adapted (D : Matrix (Fin 3) (Fin 3) K) (τ : K) :
    adjugatePolynomial D ![1, 0, 0] ![τ, 0, 0] = C τ * (lowerBlock D).charpoly := by
  simp [adjugatePolynomial, lowerBlock, Matrix.charpoly, Matrix.det_fin_two,
    Matrix.adjugate_fin_three, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- A simultaneous change of coordinates on the operator, column and row
preserves (12). -/
theorem adjugatePolynomial_transport (S : (Matrix (Fin 3) (Fin 3) K)ˣ)
    (D : Matrix (Fin 3) (Fin 3) K) (i d : Fin 3 → K) :
    adjugatePolynomial (S.inv * D * S.val) (S.inv.mulVec i) (Matrix.vecMul d S.val) =
      adjugatePolynomial D i d := by
  have hout : S.inv * (D + Matrix.vecMulVec i d) * S.val =
      S.inv * D * S.val +
        Matrix.vecMulVec (S.inv.mulVec i) (Matrix.vecMul d S.val) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_vecMulVec,
      Matrix.vecMulVec_mul]
  have hinv : S.val⁻¹ = S.inv := Matrix.inv_eq_left_inv S.inv_val
  have hchar := Matrix.charpoly_units_conj' S (D + Matrix.vecMulVec i d)
  rw [hinv] at hchar
  rw [hout] at hchar
  have ha := charpoly_outer_parameter D i 0 d (1 : K)
  have hb := charpoly_outer_parameter (S.inv * D * S.val) (S.inv.mulVec i) 0
    (Matrix.vecMul d S.val) (1 : K)
  simp only [zero_add, one_smul, Matrix.zero_vecMulVec, add_zero, map_one, one_mul]
    at ha hb
  rw [hb, ha] at hchar
  have hbase : (S.inv * D * S.val).charpoly = D.charpoly := by
    simpa only [hinv] using Matrix.charpoly_units_conj' S D
  rw [hbase] at hchar
  exact sub_right_inj.mp hchar

/-- Equation (12) equals `τ` times the compression characteristic polynomial in
any supplied adapted frame. The frame conditions are exact coordinate equalities. -/
theorem adjugatePolynomial_compression (S : (Matrix (Fin 3) (Fin 3) K)ˣ)
    (D : Matrix (Fin 3) (Fin 3) K) (i d : Fin 3 → K) (τ : K)
    (hi : S.inv.mulVec i = ![1, 0, 0])
    (hd : Matrix.vecMul d S.val = ![τ, 0, 0]) :
    adjugatePolynomial D i d = C τ * (lowerBlock (S.inv * D * S.val)).charpoly := by
  rw [← adjugatePolynomial_transport S D i d, hi, hd, adjugatePolynomial_adapted]

/-- Coefficient comparison proves (13), without choosing a basis on the plane. -/
theorem repeated_root_trace (D : Matrix (Fin 3) (Fin 3) K)
    (i d : Fin 3 → K) (ρ : K) (hτ : d ⬝ᵥ i ≠ 0)
    (hsquare : adjugatePolynomial D i d = C (d ⬝ᵥ i) * (X - C ρ) ^ 2) :
    2 * ρ = D.trace - (d ⬝ᵥ D.mulVec i) / (d ⬝ᵥ i) := by
  have hc := congrArg (fun p : K[X] ↦ p.coeff 1) hsquare
  simp [adjugatePolynomial_coeff_one, pow_two, sub_mul, mul_sub] at hc
  field_simp [hτ]
  linear_combination hc

/-- The cofactor polynomial is quadratic for every matrix, including singular ones. -/
theorem adjugatePolynomial_degree (D : Matrix (Fin 3) (Fin 3) K) (i d : Fin 3 → K) :
    (adjugatePolynomial D i d).natDegree ≤ 2 := by
  rw [adjugatePolynomial_eq]
  exact natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le (natDegree_C_mul_X_pow_le _ 2)
      (by simpa using (natDegree_C_mul_X_pow_le
        (d ⬝ᵥ D.mulVec i - D.trace * (d ⬝ᵥ i)) 1).trans (by omega)))
    (by simp)

/-- A squared linear divisor fills the cofactor polynomial; its scalar is `d i`.
The statement also covers the zero polynomial and characteristic two. -/
theorem adjugatePolynomial_square (D : Matrix (Fin 3) (Fin 3) K)
    (i d : Fin 3 → K) (ρ : K)
    (hdiv : (X - C ρ) ^ 2 ∣ adjugatePolynomial D i d) :
    adjugatePolynomial D i d = C (d ⬝ᵥ i) * (X - C ρ) ^ 2 := by
  have he := eq_mul_leadingCoeff_of_monic_of_dvd_of_natDegree_le
    ((monic_X_sub_C ρ).pow 2) hdiv
    (by simpa using adjugatePolynomial_degree D i d)
  have hc := congrArg (fun p : K[X] ↦ p.coeff 2) he
  simp [adjugatePolynomial_coeff_two, pow_two, sub_mul, mul_sub] at hc
  simpa only [← hc, mul_comm] using he

/-- Equations (12)--(13) from two members sharing a repeated root.
The fixed update `j d` disappears by audit P5 in the imported module. -/
theorem trace_of_common_square (D : Matrix (Fin 3) (Fin 3) K)
    (i j d : Fin 3 → K) (ρ : K) (hτ : d ⬝ᵥ i ≠ 0)
    (h₀ : (X - C ρ) ^ 2 ∣ (D + Matrix.vecMulVec j d).charpoly)
    (h₁ : (X - C ρ) ^ 2 ∣ (D + Matrix.vecMulVec (j + (1 : K) • i) d).charpoly) :
    2 * ρ = D.trace - (d ⬝ᵥ D.mulVec i) / (d ⬝ᵥ i) := by
  exact repeated_root_trace D i d ρ hτ
    (adjugatePolynomial_square D i d ρ
      (common_factor_dvd_adjugatePolynomial D i j d _ h₀ h₁))

private theorem charpoly_eval_of_eigenvector (D : Matrix (Fin 3) (Fin 3) K)
    (y : Fin 3 → K) (k : K) (hy : y ≠ 0) (heigen : D.mulVec y = k • y) :
    D.charpoly.eval k = 0 := by
  have hker : (Matrix.scalar (Fin 3) k - D).mulVec y = 0 := by
    ext r
    simp [Matrix.sub_mulVec, Matrix.scalar, Matrix.mulVec_diagonal, heigen]
  obtain ⟨r, hr⟩ : ∃ r, y r ≠ 0 := Function.ne_iff.mp hy
  rw [Matrix.eval_charpoly]
  exact Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hker
    (mem_nonZeroDivisors_iff_ne_zero.mpr hr)

/-- An eigenvector in `ker d` is an eigenvector of the compression. Its
eigenvalue is a root of (12), without any quotient-basis choices. -/
theorem adjugatePolynomial_eval_of_eigenvector (D : Matrix (Fin 3) (Fin 3) K)
    (i d y : Fin 3 → K) (k : K) (hy : y ≠ 0) (hdy : d ⬝ᵥ y = 0)
    (heigen : D.mulVec y = k • y) :
    (adjugatePolynomial D i d).eval k = 0 := by
  have hupdate : (D + Matrix.vecMulVec i d).mulVec y = k • y := by
    simp [Matrix.add_mulVec, Matrix.vecMulVec_mulVec, hdy, heigen]
  have hchar := charpoly_outer_parameter D i 0 d (1 : K)
  simp only [zero_add, one_smul, Matrix.zero_vecMulVec, add_zero, map_one, one_mul]
    at hchar
  have heval := congrArg (fun p : K[X] ↦ p.eval k) hchar
  simpa only [eval_sub, charpoly_eval_of_eigenvector _ y k hy hupdate,
    charpoly_eval_of_eigenvector _ y k hy heigen, zero_sub, neg_eq_zero] using heval.symm

/-- A double root of the quadratic compression is its only eigenvalue.
This justifies equating (13) to twice the eigenvalue of `x` on `σ = 0`. -/
theorem compression_eigenvalue_eq (D : Matrix (Fin 3) (Fin 3) K)
    (i d y : Fin 3 → K) (ρ k : K) (hτ : d ⬝ᵥ i ≠ 0)
    (hdiv : (X - C ρ) ^ 2 ∣ adjugatePolynomial D i d)
    (hy : y ≠ 0) (hdy : d ⬝ᵥ y = 0) (heigen : D.mulVec y = k • y) : k = ρ := by
  have heval := adjugatePolynomial_eval_of_eigenvector D i d y k hy hdy heigen
  rw [adjugatePolynomial_square D i d ρ hdiv] at heval
  simpa [hτ, sub_eq_zero] using heval

end Compression

section SigmaZero

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem trace_outer_pairing (a d : ι → K) :
    (Matrix.vecMulVec a d).trace = d ⬝ᵥ a := by
  rw [Matrix.trace_vecMulVec, dotProduct_comm]

omit [DecidableEq ι] in
private theorem trace_outer_mul (a d : ι → K) (M : Matrix ι ι K) :
    (Matrix.vecMulVec a d * M).trace = d ⬝ᵥ M.mulVec a := by
  rw [Matrix.trace_mul_comm, Matrix.mul_vecMulVec, trace_outer_pairing]

/-- Formula (9) on `σ = 0`: `x` is an eigenvector with the eigenvalue in §7.3.
`D` is supplied by its exact formula so this lemma needs no new operator definition. -/
theorem sigma_zero_eigenvector (M D : Matrix ι ι K) (x v : ι → K) (β γ : K)
    (hD : D = -(v ⬝ᵥ x) • (β • M + γ • M ^ 2) -
      (γ * (v ⬝ᵥ M.mulVec x)) • M +
      Matrix.vecMulVec x v * (β • M + γ • M ^ 2) +
      γ • Matrix.vecMulVec (M.mulVec x) (Matrix.vecMul v M))
    (hσ : v ⬝ᵥ x = 0) :
    D.mulVec x = (β * (v ⬝ᵥ M.mulVec x) + γ * (v ⬝ᵥ (M ^ 2).mulVec x)) • x := by
  ext r
  simp [hD, hσ, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul,
    dotProduct_add, dotProduct_smul, Matrix.dotProduct_mulVec]
  ring

/-- The full trace on `σ = 0`, with no assumption on the Jordan type of `M`. -/
theorem sigma_zero_trace (M D : Matrix ι ι K) (x v : ι → K) (β γ : K)
    (hD : D = -(v ⬝ᵥ x) • (β • M + γ • M ^ 2) -
      (γ * (v ⬝ᵥ M.mulVec x)) • M +
      Matrix.vecMulVec x v * (β • M + γ • M ^ 2) +
      γ • Matrix.vecMulVec (M.mulVec x) (Matrix.vecMul v M))
    (hσ : v ⬝ᵥ x = 0) :
    D.trace = -(γ * M.trace * (v ⬝ᵥ M.mulVec x)) +
      β * (v ⬝ᵥ M.mulVec x) + 2 * γ * (v ⬝ᵥ (M ^ 2).mulVec x) := by
  have hpair : M.mulVec x ⬝ᵥ Matrix.vecMul v M = v ⬝ᵥ (M ^ 2).mulVec x := by
    rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← pow_two]
  simp [hD, hσ, Matrix.trace_add, Matrix.trace_smul, trace_outer_mul,
    Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, hpair]
  ring

/-- The moment on `σ = 0` when `zg = 0` kills the `d M i` term.
The other orthogonality, `d x = 0`, is supplied by the rank-one kernel. -/
theorem sigma_zero_moment (M D : Matrix ι ι K) (x v i d : ι → K) (β γ : K)
    (hD : D = -(v ⬝ᵥ x) • (β • M + γ • M ^ 2) -
      (γ * (v ⬝ᵥ M.mulVec x)) • M +
      Matrix.vecMulVec x v * (β • M + γ • M ^ 2) +
      γ • Matrix.vecMulVec (M.mulVec x) (Matrix.vecMul v M))
    (hσ : v ⬝ᵥ x = 0) (hdx : d ⬝ᵥ x = 0) (hdMi : d ⬝ᵥ M.mulVec i = 0) :
    d ⬝ᵥ D.mulVec i = γ * (v ⬝ᵥ M.mulVec i) * (d ⬝ᵥ M.mulVec x) := by
  simp [hD, hσ, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul,
    dotProduct_add, dotProduct_smul, hdx, hdMi,
    Matrix.dotProduct_mulVec, mul_comm, mul_assoc]

/-- Equating twice the eigenvalue of `x` with (13) gives the first displayed
comparison in §7.3. No division by `σ` occurs. -/
theorem sigma_zero_comparison (β γ t σ₁ σ₂ α δ τ tr moment ρ : K)
    (htr : tr = -(γ * t * σ₁) + β * σ₁ + 2 * γ * σ₂)
    (hmoment : moment = γ * α * δ)
    (hcompression : 2 * ρ = tr - moment / τ)
    (heigen : ρ = β * σ₁ + γ * σ₂) :
    (β + γ * t) * σ₁ + γ * α * δ / τ = 0 := by
  rw [htr, hmoment, heigen] at hcompression
  linear_combination hcompression

end SigmaZero

section Comparison

variable {K : Type*} [Field K]

/-- The §7.3 comparison from the actual cofactor divisor and an eigenvector
on the compression plane. The repeated-root/eigenvalue equality is proved,
not assumed as a separate spectral assertion. -/
theorem sigma_zero_comparison_of_common_square
    (D : Matrix (Fin 3) (Fin 3) K) (i j d y : Fin 3 → K)
    (β γ t σ₁ σ₂ α δ ρ : K) (hτ : d ⬝ᵥ i ≠ 0)
    (h₀ : (X - C ρ) ^ 2 ∣ (D + Matrix.vecMulVec j d).charpoly)
    (h₁ : (X - C ρ) ^ 2 ∣ (D + Matrix.vecMulVec (j + (1 : K) • i) d).charpoly)
    (hy : y ≠ 0) (hdy : d ⬝ᵥ y = 0)
    (heigen : D.mulVec y = (β * σ₁ + γ * σ₂) • y)
    (htr : D.trace = -(γ * t * σ₁) + β * σ₁ + 2 * γ * σ₂)
    (hmoment : d ⬝ᵥ D.mulVec i = γ * α * δ) :
    (β + γ * t) * σ₁ + γ * α * δ / (d ⬝ᵥ i) = 0 := by
  exact sigma_zero_comparison β γ t σ₁ σ₂ α δ _ _ _ ρ htr hmoment
    (trace_of_common_square D i j d ρ hτ h₀ h₁)
    (compression_eigenvalue_eq D i d y ρ _ hτ
      (common_factor_dvd_adjugatePolynomial D i j d _ h₀ h₁) hy hdy heigen).symm

/-- After substituting `τ = k/u(0)` and extending the cleared identity to the
hyperplane, independence of the restricted forms `σ₁` and `u(0)` yields the
two coefficient conclusions of §7.3. The domain may be `ker σ` itself. -/
theorem sigma_zero_coefficients {U : Type*} [AddCommGroup U] [Module K U]
    (σ₁ ε : U →ₗ[K] K) (hli : LinearIndependent K ![σ₁, ε])
    (β γ t α δ k : K) (hk : k ≠ 0)
    (h : ∀ u, (β + γ * t) * σ₁ u + (γ * α * δ / k) * ε u = 0) :
    β = -(γ * t) ∧ γ * α * δ = 0 := by
  have hz : (β + γ * t) • σ₁ + (γ * α * δ / k) • ε = 0 := by
    ext u
    exact h u
  have hc := Fintype.linearIndependent_iff.mp hli ![β + γ * t, γ * α * δ / k]
    (by simpa [Fin.sum_univ_succ] using hz)
  constructor
  · have h₀ : β + γ * t = 0 := hc 0
    linear_combination h₀
  · have h₁ : γ * α * δ / k = 0 := hc 1
    exact (div_eq_zero_iff.mp h₁).resolve_right hk

end Comparison

end Maxrank444.C3RigidityCompression
