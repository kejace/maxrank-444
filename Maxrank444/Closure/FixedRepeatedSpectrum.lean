module

public import Maxrank444.Closure.Step3Geometry
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Monic

/-!
# Generic spectral classification in the repeated-plane case

The residual quadratic in §2.2 of `docs/research/step3_final_closure.md`
is monic because the identity is a slice. Its discriminant either defines
a nonempty coefficient open, or vanishes identically. In the latter case
the quadratic is the square of a global linear form. All statements here
concern characteristic polynomials; no Jordan coordinates are required.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.FixedRepeatedSpectrum

open scoped BigOperators
open Polynomial

/-- The negative of the linear coefficient of the residual monic quadratic.
The determinant witness need not be a symmetric matrix. -/
def polarForm (Q : AssemblyMatrix) : AssemblyVector →ₗ[ℂ] ℂ :=
  ∑ i, (Q 0 i + Q i 0) • LinearMap.proj i

theorem polarForm_apply (Q : AssemblyMatrix) (c : AssemblyVector) :
    polarForm Q c = Q.mulVec c 0 + c ⬝ᵥ Q.mulVec (Pi.single 0 1) := by
  rw [Matrix.mulVec_single_one]
  simp [polarForm, Matrix.mulVec, dotProduct, mul_add,
    Finset.sum_add_distrib, mul_comm, Matrix.col_apply]

theorem polarForm_identity (Q : AssemblyMatrix) :
    polarForm Q (Pi.single 0 1) = 2 * Q 0 0 := by
  rw [polarForm_apply, Matrix.mulVec_single_one, single_dotProduct]
  simp [Matrix.col_apply, two_mul]

/-- The quadratic remaining after removal of the specified repeated root. -/
def residualQuadratic (Q : AssemblyMatrix) (c : AssemblyVector) : Polynomial ℂ :=
  X ^ 2 - C (polarForm Q c) * X + C (c ⬝ᵥ Q.mulVec c)

/-- Its discriminant, as an actual polynomial in the slice coefficients. -/
def discriminantPolynomial (Q : AssemblyMatrix) : MvPolynomial (Fin 4) ℂ :=
  step3LinearPolynomial (polarForm Q) ^ 2 -
    MvPolynomial.C 4 *
      ∑ i, ∑ j, MvPolynomial.C (Q i j) * MvPolynomial.X i * MvPolynomial.X j

theorem eval_discriminant (Q : AssemblyMatrix) (c : AssemblyVector) :
    MvPolynomial.eval c (discriminantPolynomial Q) =
      (polarForm Q c) ^ 2 - 4 * (c ⬝ᵥ Q.mulVec c) := by
  simp [discriminantPolynomial, step3_linear_polynomial_eval,
    dotProduct, Matrix.mulVec, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

theorem shifted_quadratic (Q : AssemblyMatrix) (c : AssemblyVector) (t : ℂ) :
    (t • Pi.single 0 1 - c) ⬝ᵥ Q.mulVec (t • Pi.single 0 1 - c) =
      Q 0 0 * t ^ 2 - polarForm Q c * t + c ⬝ᵥ Q.mulVec c := by
  rw [polarForm_apply]
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, single_dotProduct, one_mul,
    Matrix.mulVec_single_one, Matrix.col_apply]
  ring

/-- Normalization at the identity fixes the leading coefficient exactly. -/
theorem witness_identity (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hell : ell (Pi.single 0 1) = 1)
    (Q : AssemblyMatrix)
    (hQ : ∀ c, (assemblyCombination T c).det = ell c ^ 2 * (c ⬝ᵥ Q.mulVec c)) :
    Q 0 0 = 1 := by
  have h := hQ (Pi.single 0 1)
  simpa [assemblyCombination, Pi.single_apply, hT, hell,
    Matrix.mulVec_single_one, single_dotProduct, Matrix.col_apply] using h.symm

/-- An explicit monic residual factor, valid at every specialization. -/
theorem charpoly_factor (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hell : ell (Pi.single 0 1) = 1)
    (Q : AssemblyMatrix)
    (hQ : ∀ c, (assemblyCombination T c).det = ell c ^ 2 * (c ⬝ᵥ Q.mulVec c))
    (c : AssemblyVector) :
    (assemblyCombination T c).charpoly = (X - C (ell c)) ^ 2 * residualQuadratic Q c := by
  have h00 := witness_identity T hT ell hell Q hQ
  apply Polynomial.funext
  intro t
  have he : assemblyCombination T (t • Pi.single 0 1 - c) =
      Matrix.scalar (Fin 4) t - assemblyCombination T c := by
    simp [assemblyCombination, sub_smul, Finset.sum_sub_distrib,
      Pi.single_apply, hT, Matrix.scalar, Algebra.algebraMap_eq_smul_one]
  rw [Matrix.eval_charpoly, ← he, hQ, shifted_quadratic, h00]
  simp [residualQuadratic, hell]

theorem residual_monic (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hell : ell (Pi.single 0 1) = 1)
    (Q : AssemblyMatrix)
    (hQ : ∀ c, (assemblyCombination T c).det = ell c ^ 2 * (c ⬝ᵥ Q.mulVec c))
    (c : AssemblyVector) : (residualQuadratic Q c).Monic := by
  apply ((monic_X_sub_C (ell c)).pow 2).of_mul_monic_left
  rw [← charpoly_factor T hT ell hell Q hQ c]
  exact Matrix.charpoly_monic _

/-- The root of a residual quadratic with zero discriminant is linear in
the original coefficient vector. -/
def residualForm (Q : AssemblyMatrix) : AssemblyVector →ₗ[ℂ] ℂ :=
  (1 / 2 : ℂ) • polarForm Q

theorem quadratic_square_of_discriminant_zero (Q : AssemblyMatrix)
    (hz : discriminantPolynomial Q = 0) (c : AssemblyVector) :
    c ⬝ᵥ Q.mulVec c = residualForm Q c ^ 2 := by
  have h : polarForm Q c ^ 2 - 4 * (c ⬝ᵥ Q.mulVec c) = 0 := by
    rw [← eval_discriminant, hz, map_zero]
  change c ⬝ᵥ Q.mulVec c = ((1 / 2 : ℂ) * polarForm Q c) ^ 2
  linear_combination -h / 4

theorem residual_square_of_discriminant_zero (Q : AssemblyMatrix)
    (hz : discriminantPolynomial Q = 0) (c : AssemblyVector) :
    residualQuadratic Q c = (X - C (residualForm Q c)) ^ 2 := by
  apply Polynomial.funext
  intro t
  simp only [residualQuadratic, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  rw [quadratic_square_of_discriminant_zero Q hz c]
  change t ^ 2 - polarForm Q c * t + ((1 / 2 : ℂ) * polarForm Q c) ^ 2 =
    (t - (1 / 2 : ℂ) * polarForm Q c) ^ 2
  ring

/-- Identical discriminant vanishing produces a global repeated determinant
factor, including its normalization and a quadratic matrix witness. -/
theorem repeatedFactor_of_discriminant_zero (T : Tensor3 ℂ 4 4 4)
    (hT : T 0 = 1) (ell : AssemblyVector →ₗ[ℂ] ℂ)
    (hell : ell (Pi.single 0 1) = 1) (Q : AssemblyMatrix)
    (hQ : ∀ c, (assemblyCombination T c).det = ell c ^ 2 * (c ⬝ᵥ Q.mulVec c))
    (hz : discriminantPolynomial Q = 0) : Step3RepeatedFactor T (residualForm Q) := by
  constructor
  · change (1 / 2 : ℂ) * polarForm Q (Pi.single 0 1) = 1
    rw [polarForm_identity, witness_identity T hT ell hell Q hQ]
    norm_num
  · let a : AssemblyVector := fun i ↦ ell (Pi.single i 1)
    refine ⟨Matrix.vecMulVec a a, ?_⟩
    intro c
    have ha : c ⬝ᵥ a = ell c := by
      simpa [a, step3LinearPolynomial, dotProduct, mul_comm] using
        step3_linear_polynomial_eval ell c
    have hs : c ⬝ᵥ (Matrix.vecMulVec a a).mulVec c = ell c ^ 2 := by
      rw [Matrix.vecMulVec_mulVec, dotProduct_smul, op_smul_eq_mul,
        dotProduct_comm a c, ha, pow_two]
    rw [hQ, quadratic_square_of_discriminant_zero Q hz c, hs, mul_comm]

/-- A square linear divisor forces simultaneous vanishing of the polynomial
and its derivative. -/
theorem root_and_derivative_of_square_dvd (p : Polynomial ℂ) (θ : ℂ)
    (h : (X - C θ) ^ 2 ∣ p) : p.eval θ = 0 ∧ p.derivative.eval θ = 0 := by
  obtain ⟨r, rfl⟩ := h
  simp [Polynomial.derivative_mul, Polynomial.derivative_pow]

/-- On the discriminant open, a repeated root of the full characteristic
polynomial must be the specified global linear root. -/
theorem simple_of_discriminant_ne_zero (a b d θ : ℂ)
    (hn : b ^ 2 - 4 * d ≠ 0) (hne : θ ≠ a) :
    ¬ (X - C θ) ^ 2 ∣ (X - C a) ^ 2 * (X ^ 2 - C b * X + C d) := by
  intro h
  obtain ⟨hr, hd⟩ := root_and_derivative_of_square_dvd _ θ h
  have hθ : (θ - a) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hne)
  have hq : θ ^ 2 - b * θ + d = 0 := by
    simpa only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      mul_eq_zero, hθ, false_or] using hr
  have hder : 2 * θ - b = 0 := by
    simp only [Polynomial.derivative_mul, Polynomial.derivative_pow,
      Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_C, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X] at hd
    norm_num at hd
    have hh : (θ - a) ^ 2 * (2 * θ - b) = 0 := by
      linear_combination hd - 2 * (θ - a) * hq
    exact (mul_eq_zero.mp hh).resolve_left hθ
  apply hn
  linear_combination (2 * θ - b) * hder - 4 * hq

/-- On a nonempty polynomial open, every eigenvalue is the value of a global
repeated factor or is simple. The test is simultaneous for all eigenvalues. -/
theorem general_spectral_classification (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell) :
    Step3GeneralOn Set.univ (fun c ↦ ∀ θ : ℂ,
      (assemblyCombination T c).charpoly.IsRoot θ →
        (∃ ell' : AssemblyVector →ₗ[ℂ] ℂ, Step3RepeatedFactor T ell' ∧ θ = ell' c) ∨
          ¬ (X - C θ) ^ 2 ∣ (assemblyCombination T c).charpoly) := by
  classical
  obtain ⟨hell, Q, hQ⟩ := hf
  by_cases hz : discriminantPolynomial Q = 0
  · refine ⟨1, ⟨0, Set.mem_univ _, by simp⟩, ?_⟩
    intro c _ _ θ hθ
    have hr : (θ - ell c) ^ 2 * (θ - residualForm Q c) ^ 2 = 0 := by
      simpa only [Polynomial.IsRoot, charpoly_factor T hT ell hell Q hQ c,
        residual_square_of_discriminant_zero Q hz c, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] using hθ
    left
    rcases mul_eq_zero.mp hr with h | h
    · exact ⟨ell, ⟨hell, Q, hQ⟩, sub_eq_zero.mp (sq_eq_zero_iff.mp h)⟩
    · exact ⟨residualForm Q,
        repeatedFactor_of_discriminant_zero T hT ell hell Q hQ hz,
        sub_eq_zero.mp (sq_eq_zero_iff.mp h)⟩
  · have hne : ∃ c : AssemblyVector,
        MvPolynomial.eval c (discriminantPolynomial Q) ≠ 0 := by
      by_contra! h
      exact hz (MvPolynomial.funext (by simpa only [map_zero] using h))
    obtain ⟨c₀, hc₀⟩ := hne
    refine ⟨discriminantPolynomial Q, ⟨c₀, Set.mem_univ _, hc₀⟩, ?_⟩
    intro c _ hn θ _
    by_cases heq : θ = ell c
    · exact Or.inl ⟨ell, ⟨hell, Q, hQ⟩, heq⟩
    · right
      rw [charpoly_factor T hT ell hell Q hQ c]
      exact simple_of_discriminant_ne_zero (ell c) (polarForm Q c)
        (c ⬝ᵥ Q.mulVec c) θ (by rwa [← eval_discriminant]) heq

end Maxrank444.FixedRepeatedSpectrum
