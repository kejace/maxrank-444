module

public import Maxrank444.Closure.FixedQuadraticJordan
public import Maxrank444.Closure.FixedQuadraticTransport

/-!
# A coefficient open with two distinct double eigenvalues

The quadratic-square case of §2.2 of `docs/research/step3_final_closure.md`
and §2 of `docs/research/step3_audit.md`. The test is independent of the
selected eigenvalue. Its nonvanishing, cyclicity, and a recorded fixed
member give the shifted shared-null-line conclusion in the original frame.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.FixedQuadraticDistinct

open scoped BigOperators

/-- The polar functional against the identity coefficient. -/
def polarPolynomial (Q : AssemblyMatrix) : MvPolynomial (Fin 4) ℂ :=
  ∑ i, MvPolynomial.C (Q 0 i) * MvPolynomial.X i

/-- The determinant quadratic in coefficient variables. -/
def quadraticPolynomial (Q : AssemblyMatrix) : MvPolynomial (Fin 4) ℂ :=
  ∑ i, ∑ j, MvPolynomial.C (Q i j) * MvPolynomial.X i * MvPolynomial.X j

/-- One quarter of the discriminant of `Q(t e₀ - c)`. -/
def distinctPolynomial (Q : AssemblyMatrix) : MvPolynomial (Fin 4) ℂ :=
  polarPolynomial Q ^ 2 - MvPolynomial.C (Q 0 0) * quadraticPolynomial Q

theorem eval_distinctPolynomial (Q : AssemblyMatrix) (c : AssemblyVector) :
    MvPolynomial.eval c (distinctPolynomial Q) =
      (Q.mulVec c 0) ^ 2 - Q 0 0 * (c ⬝ᵥ Q.mulVec c) := by
  simp [distinctPolynomial, polarPolynomial, quadraticPolynomial,
    Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

theorem identity_square (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : T 0 = 1) (hQ : Step3Quadratic T Q) : (Q 0 0) ^ 2 = 1 := by
  simpa [assemblyCombination, hT, Matrix.mulVec, dotProduct, Pi.single_apply]
    using (hQ.2.2 (Pi.single 0 1)).symm

/-- A quadratic whose identity-direction discriminant vanishes everywhere
has rank at most one. This is an exact polarization argument. -/
theorem rank_le_one_of_discriminant_zero (Q : AssemblyMatrix)
    (hQ : Q.transpose = Q) (h00 : Q 0 0 ≠ 0)
    (hz : ∀ c : AssemblyVector,
      (Q.mulVec c 0) ^ 2 - Q 0 0 * (c ⬝ᵥ Q.mulVec c) = 0) : Q.rank ≤ 1 := by
  have hp (c d : AssemblyVector) :
      Q 0 0 * (c ⬝ᵥ Q.mulVec d + d ⬝ᵥ Q.mulVec c) =
        2 * Q.mulVec c 0 * Q.mulVec d 0 := by
    have h := hz (c + d)
    simp only [Matrix.mulVec_add, Pi.add_apply, dotProduct_add, add_dotProduct] at h
    linear_combination hz c + hz d - h
  have hfactor : Q 0 0 • Q = Matrix.vecMulVec (Q 0) (Q 0) := by
    ext i j
    have h := hp (Pi.single i 1) (Pi.single j 1)
    have hs : Q j i = Q i j := congrArg (fun A : AssemblyMatrix ↦ A i j) hQ
    simp only [single_dotProduct, one_mul, Matrix.mulVec_single_one,
      Matrix.col_apply, hs] at h
    change Q 0 0 * Q i j = Q 0 i * Q 0 j
    linear_combination h / 2
  calc
    Q.rank = (Q 0 0 • Q).rank :=
      (Matrix.rank_smul_of_mem_nonZeroDivisors Q
        (mem_nonZeroDivisors_of_ne_zero h00)).symm
    _ = (Matrix.vecMulVec (Q 0) (Q 0)).rank := congrArg Matrix.rank hfactor
    _ ≤ 1 := Matrix.rank_vecMulVec_le _ _

theorem identity_ne_zero (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : T 0 = 1) (hQ : Step3Quadratic T Q) : Q 0 0 ≠ 0 := by
  intro hz
  have h := identity_square T Q hT hQ
  simp [hz] at h

/-- Rank three or four prevents the discriminant test from vanishing
identically. The open therefore depends only on the original coefficients. -/
theorem distinctPolynomial_ne_zero (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : T 0 = 1) (hQ : Step3Quadratic T Q) : distinctPolynomial Q ≠ 0 := by
  intro hz
  have hr := rank_le_one_of_discriminant_zero Q hQ.1
    (identity_ne_zero T Q hT hQ) (fun c ↦ by
      rw [← eval_distinctPolynomial, hz, map_zero])
  rcases hQ.2.1 with h | h <;> omega

/-- The quadratic square root of the characteristic polynomial, retaining
the sign of the original determinant quadratic. -/
def spectralQuadratic (Q : AssemblyMatrix) (c : AssemblyVector) : Polynomial ℂ :=
  Polynomial.C (Q 0 0) * Polynomial.X ^ 2 -
    Polynomial.C (2 * Q.mulVec c 0) * Polynomial.X +
      Polynomial.C (c ⬝ᵥ Q.mulVec c)

theorem shifted_quadratic (Q : AssemblyMatrix) (hQ : Q.transpose = Q)
    (c : AssemblyVector) (t : ℂ) :
    (t • Pi.single 0 1 - c) ⬝ᵥ Q.mulVec (t • Pi.single 0 1 - c) =
      Q 0 0 * t ^ 2 - 2 * Q.mulVec c 0 * t + c ⬝ᵥ Q.mulVec c := by
  have hs : c ⬝ᵥ Q.mulVec (Pi.single 0 1) =
      (Pi.single 0 1 : AssemblyVector) ⬝ᵥ Q.mulVec c := by
    simpa only [hQ] using Matrix.dotProduct_transpose_mulVec Q c (Pi.single 0 1)
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [hs]
  simp only [single_dotProduct, one_mul, Matrix.mulVec_single_one, Matrix.col_apply]
  ring

/-- The identity slice turns the determinant-square identity into an
explicit characteristic-polynomial square. -/
theorem charpoly_square (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : T 0 = 1) (hQ : Step3Quadratic T Q) (c : AssemblyVector) :
    (assemblyCombination T c).charpoly = spectralQuadratic Q c ^ 2 := by
  have hline (t : ℂ) : assemblyCombination T (t • Pi.single 0 1 - c) =
      t • 1 - assemblyCombination T c := by
    simpa [assemblyCombination, hT, sub_eq_add_neg] using
      FixedQuadratic.combination_add_smul T (Pi.single 0 1) c t (-1)
  apply Polynomial.funext
  intro t
  rw [Matrix.eval_charpoly,
    show Matrix.scalar (Fin 4) t = t • (1 : AssemblyMatrix) by
      simp [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal],
    ← hline, hQ.2.2, shifted_quadratic Q hQ.1]
  simp [spectralQuadratic]

/-- The other root is explicit once a root has been selected. -/
def otherRoot (Q : AssemblyMatrix) (c : AssemblyVector) (θ : ℂ) : ℂ :=
  2 * Q.mulVec c 0 / Q 0 0 - θ

theorem otherRoot_sum (Q : AssemblyMatrix) (c : AssemblyVector) (θ : ℂ)
    (h00 : Q 0 0 ≠ 0) :
    Q 0 0 * otherRoot Q c θ = 2 * Q.mulVec c 0 - Q 0 0 * θ := by
  dsimp only [otherRoot]
  field_simp [h00]

/-- Factor the spectral quadratic at any specified root, without making
a square-root choice or ordering the two eigenvalues. -/
theorem spectral_factor_at_root (Q : AssemblyMatrix) (c : AssemblyVector) (θ : ℂ)
    (h00 : Q 0 0 ≠ 0) (hθ : (spectralQuadratic Q c).IsRoot θ) :
    spectralQuadratic Q c = Polynomial.C (Q 0 0) *
      ((Polynomial.X - Polynomial.C θ) *
        (Polynomial.X - Polynomial.C (otherRoot Q c θ))) := by
  have hr : Q 0 0 * θ ^ 2 - 2 * Q.mulVec c 0 * θ + c ⬝ᵥ Q.mulVec c = 0 := by
    simpa [Polynomial.IsRoot, spectralQuadratic] using hθ
  have hs := otherRoot_sum Q c θ h00
  have hp : Q 0 0 * θ * otherRoot Q c θ = c ⬝ᵥ Q.mulVec c := by
    linear_combination θ * hs - hr
  apply Polynomial.funext
  intro t
  simp only [spectralQuadratic, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  linear_combination t * hs - hp

/-- Nonvanishing of the same coefficient test separates the two roots for
every possible choice of the selected root. -/
theorem otherRoot_ne (Q : AssemblyMatrix) (c : AssemblyVector) (θ : ℂ)
    (h00 : Q 0 0 ≠ 0) (hθ : (spectralQuadratic Q c).IsRoot θ)
    (hn : MvPolynomial.eval c (distinctPolynomial Q) ≠ 0) :
    θ ≠ otherRoot Q c θ := by
  intro heq
  apply hn
  rw [eval_distinctPolynomial]
  have hr : Q 0 0 * θ ^ 2 - 2 * Q.mulVec c 0 * θ + c ⬝ᵥ Q.mulVec c = 0 := by
    simpa [Polynomial.IsRoot, spectralQuadratic] using hθ
  have hs := otherRoot_sum Q c θ h00
  rw [← heq] at hs
  have hl : Q 0 0 * θ - Q.mulVec c 0 = 0 := by
    linear_combination hs / 2
  linear_combination -Q 0 0 * hr + (Q 0 0 * θ - Q.mulVec c 0) * hl

/-- The nonzero coefficient test gives the two distinct double roots at
any selected eigenvalue. Cyclicity is not needed for this factorization. -/
theorem distinct_double_roots (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : T 0 = 1) (hQ : Step3Quadratic T Q) (c : AssemblyVector)
    (hn : MvPolynomial.eval c (distinctPolynomial Q) ≠ 0)
    (θ : ℂ) (hθ : (assemblyCombination T c).charpoly.IsRoot θ) :
    ∃ ν : ℂ, θ ≠ ν ∧ (assemblyCombination T c).charpoly =
      (Polynomial.X - Polynomial.C θ) ^ 2 * (Polynomial.X - Polynomial.C ν) ^ 2 := by
  have hroot : (spectralQuadratic Q c).IsRoot θ := by
    simpa only [Polynomial.IsRoot, charpoly_square T Q hT hQ c,
      Polynomial.eval_pow, sq_eq_zero_iff] using hθ
  refine ⟨otherRoot Q c θ,
    otherRoot_ne Q c θ (identity_ne_zero T Q hT hQ) hroot hn, ?_⟩
  rw [charpoly_square T Q hT hQ c,
    spectral_factor_at_root Q c θ (identity_ne_zero T Q hT hQ) hroot,
    mul_pow, mul_pow, ← map_pow, identity_square T Q hT hQ, map_one, one_mul]

theorem distinct_open_nonempty (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : T 0 = 1) (hQ : Step3Quadratic T Q) :
    ∃ c : AssemblyVector, MvPolynomial.eval c (distinctPolynomial Q) ≠ 0 := by
  by_contra! hz
  exact distinctPolynomial_ne_zero T Q hT hQ
    (MvPolynomial.funext (by simpa only [map_zero] using hz))

/-- A nonzero polynomial and a witness for its open, valid simultaneously
for every selected eigenvalue of every matrix on that open. -/
theorem exists_distinct_test (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : T 0 = 1) (hQ : Step3Quadratic T Q) :
    ∃ p : MvPolynomial (Fin 4) ℂ, p ≠ 0 ∧
      (∃ c : AssemblyVector, MvPolynomial.eval c p ≠ 0) ∧
      ∀ c : AssemblyVector, MvPolynomial.eval c p ≠ 0 →
        ∀ θ : ℂ, (assemblyCombination T c).charpoly.IsRoot θ →
          ∃ ν : ℂ, θ ≠ ν ∧ (assemblyCombination T c).charpoly =
            (Polynomial.X - Polynomial.C θ) ^ 2 *
              (Polynomial.X - Polynomial.C ν) ^ 2 :=
  ⟨distinctPolynomial Q, distinctPolynomial_ne_zero T Q hT hQ,
    distinct_open_nonempty T Q hT hQ, distinct_double_roots T Q hT hQ⟩

/-- A nonzero left eigenrow certifies the selected characteristic root. -/
theorem charpoly_root_of_eigenrow (M : AssemblyMatrix) (θ : ℂ)
    (ρ : AssemblyVector) (hρ : ρ ≠ 0) (he : Matrix.vecMul ρ M = θ • ρ) :
    M.charpoly.IsRoot θ := by
  have hz : Matrix.vecMul ρ (θ • 1 - M) = 0 := by
    rw [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one, he, sub_self]
  have hd : (θ • 1 - M).det = 0 := Matrix.exists_vecMul_eq_zero_iff.mp ⟨ρ, hρ, hz⟩
  simpa only [Polynomial.IsRoot, Matrix.eval_charpoly, Matrix.scalar_apply,
    Matrix.smul_one_eq_diagonal] using hd

/-- Every recorded fixed member on the coefficient open gives the complete
shifted point conclusion. Cyclicity supplies the Jordan coordinates; no
normalization or special choice of the recorded eigenvalue is assumed. -/
theorem fixed_member_shifted_point {T c ω} (D : Step3RestrictedData T c ω)
    (hfixed : Step3FixedMember D) (hT : T 0 = 1) (Q : AssemblyMatrix)
    (hQ : Step3Quadratic T Q)
    (hn : MvPolynomial.eval c (distinctPolynomial Q) ≠ 0)
    (hcyc : AssemblyCyclic (assemblyCombination T c)) :
    (assemblyCombination T (c - D.θ • Pi.single 0 1)).rank = 3 ∧
      ∃ d e l : AssemblyVector,
        LinearIndependent ℂ ![c - D.θ • Pi.single 0 1, d] ∧ e ≠ 0 ∧ l ≠ 0 ∧
          (assemblyCombination T (c - D.θ • Pi.single 0 1)).mulVec e = 0 ∧
          Matrix.vecMul l (assemblyCombination T (c - D.θ • Pi.single 0 1)) = 0 ∧
          (assemblyCombination T d).mulVec e = 0 ∧
          Matrix.vecMul l (assemblyCombination T d) = 0 := by
  obtain ⟨ν, hne, hchar⟩ := distinct_double_roots T Q hT hQ c hn D.θ
    (charpoly_root_of_eigenrow _ D.θ D.ρ D.rho_ne D.eigenrow)
  obtain ⟨S, hJ, hkernel, _⟩ :=
    FixedQuadraticJordan.restricted_data_normalization D hcyc ν hne hchar
  apply FixedQuadraticTransport.fixed_member_shifted_point D hfixed hT Q hQ
    (ν - D.θ) (sub_ne_zero.mpr hne.symm) S hJ
  intro x
  rw [← hkernel]
  simpa only [← Matrix.mulVec_mulVec,
    (Matrix.mulVec_injective_iff_isUnit.mpr S.isUnit).eq_iff] using
    FixedQuadraticJordan.hyperplane_range x

end Maxrank444.FixedQuadraticDistinct
