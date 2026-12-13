module

public import Maxrank444.Closure.DeterminantForms
public import Maxrank444.Closure.MovingLinearSelection
public import Maxrank444.Closure.FixedRepeatedSpectrum

/-!
# Splitting the residual determinant quadratic

Symmetrization preserves the residual quadratic values. If its symmetric
matrix has rank at most two, its linear factors can be normalized at the
identity. Every simple characteristic root then comes from one of these
global normalized linear eigenvalues.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.ResidualQuadraticSplit

open Polynomial

/-- Symmetrization also preserves the normalization forced by the identity slice. -/
theorem symmetric_residual (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hell : ell (Pi.single 0 1) = 1)
    (Q : AssemblyMatrix)
    (hF : ∀ c, (assemblyCombination T c).det = ell c ^ 2 * (c ⬝ᵥ Q.mulVec c)) :
    ∃ S : AssemblyMatrix, S.transpose = S ∧ S 0 0 = 1 ∧
      ∀ c, c ⬝ᵥ S.mulVec c = c ⬝ᵥ Q.mulVec c := by
  obtain ⟨S, hS, hval⟩ := DeterminantFactors.symmetric_quadratic Q
  exact ⟨S, hS, FixedRepeatedSpectrum.witness_identity T hT ell hell S
    (fun c ↦ (hF c).trans (congrArg (ell c ^ 2 * ·) (hval c).symm)), hval⟩

/-- Both factors of a normalized low-rank quadric can be normalized without
changing their product. -/
theorem normalized_factors (Q : AssemblyMatrix) (hQ : Q.transpose = Q)
    (h00 : Q 0 0 = 1) (hr : Q.rank ≤ 2) :
    ∃ a b : AssemblyVector →ₗ[ℂ] ℂ,
      a (Pi.single 0 1) = 1 ∧ b (Pi.single 0 1) = 1 ∧
        ∀ c, c ⬝ᵥ Q.mulVec c = a c * b c := by
  obtain ⟨x, y, hxy⟩ := DeterminantForms.low_rank_quadratic_factors Q hQ hr
    (h00 ▸ one_ne_zero)
  have hid : x 0 * y 0 = 1 := by simpa [h00] using (hxy (Pi.single 0 1)).symm
  exact ⟨(x 0)⁻¹ • dotProductBilin ℂ ℂ x, x 0 • dotProductBilin ℂ ℂ y,
    by simpa [dotProductBilin] using
      inv_mul_cancel₀ (left_ne_zero_of_mul (hid ▸ one_ne_zero)),
    by simpa [dotProductBilin] using hid,
    fun c ↦ (hxy c).trans (by
      change (x ⬝ᵥ c) * (y ⬝ᵥ c) =
        ((x 0)⁻¹ * (x ⬝ᵥ c)) * (x 0 * (y ⬝ᵥ c))
      rw [mul_mul_mul_comm, inv_mul_cancel₀
        (left_ne_zero_of_mul (hid ▸ one_ne_zero)), one_mul])⟩

/-- A normalized coefficient hyperplane of singular members defines a global
normalized linear eigenvalue, by translation in the identity direction. -/
theorem eigenvalue_of_vanishing (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (lam : AssemblyVector →ₗ[ℂ] ℂ) (hlam : lam (Pi.single 0 1) = 1)
    (hvanish : ∀ d, lam d = 0 → (assemblyCombination T d).det = 0) :
    MovingLinearSelection.NormalizedLinearEigenvalue T lam := by
  exact ⟨hlam, fun d ↦ calc
    (assemblyCombination T d - lam d • (1 : AssemblyMatrix)).det =
        (DeterminantFactors.combinationLinear T
          (d - lam d • Pi.single 0 1)).det := by
      rw [map_sub, map_smul, show
        DeterminantFactors.combinationLinear T (Pi.single 0 1) = 1 from
          DeterminantFactors.combination_identity T hT]
      rfl
    _ = 0 := hvanish (d - lam d • Pi.single 0 1) (by simp [hlam])⟩

/-- A split residual determinant quadratic splits every characteristic
polynomial, including singular and nongeneral members. -/
theorem charpoly_of_split (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (ell a b : AssemblyVector →ₗ[ℂ] ℂ)
    (hell : ell (Pi.single 0 1) = 1)
    (ha : a (Pi.single 0 1) = 1) (hb : b (Pi.single 0 1) = 1)
    (hF : ∀ c, (assemblyCombination T c).det = ell c ^ 2 * a c * b c)
    (c : AssemblyVector) :
    (assemblyCombination T c).charpoly =
      (X - C (ell c)) ^ 2 * (X - C (a c)) * (X - C (b c)) := by
  exact Polynomial.funext fun z ↦ calc
    (assemblyCombination T c).charpoly.eval z =
        (Matrix.scalar (Fin 4) z - assemblyCombination T c).det :=
      Matrix.eval_charpoly _ _
    _ = (assemblyCombination T (z • Pi.single 0 1 - c)).det :=
      congrArg Matrix.det (by
        simp [assemblyCombination, sub_smul, Finset.sum_sub_distrib,
          Pi.single_apply, hT, Matrix.scalar, Algebra.algebraMap_eq_smul_one])
    _ = ell (z • Pi.single 0 1 - c) ^ 2 *
        a (z • Pi.single 0 1 - c) * b (z • Pi.single 0 1 - c) := hF _
    _ = ((X - C (ell c)) ^ 2 * (X - C (a c)) * (X - C (b c))).eval z := by
      simp [hell, ha, hb]

/-- In the split case every characteristic root, without a simplicity
assumption, is a value of a normalized global linear eigenvalue. -/
theorem root_of_split (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (ell a b : AssemblyVector →ₗ[ℂ] ℂ)
    (hell : ell (Pi.single 0 1) = 1)
    (ha : a (Pi.single 0 1) = 1) (hb : b (Pi.single 0 1) = 1)
    (hF : ∀ c, (assemblyCombination T c).det = ell c ^ 2 * a c * b c)
    (c : AssemblyVector) (ν : ℂ)
    (hroot : (assemblyCombination T c).charpoly.IsRoot ν) :
    ∃ lam : AssemblyVector →ₗ[ℂ] ℂ,
      MovingLinearSelection.NormalizedLinearEigenvalue T lam ∧ ν = lam c := by
  exact (show ν = ell c ∨ ν = a c ∨ ν = b c from by
    simpa only [IsRoot, charpoly_of_split T hT ell a b hell ha hb hF c,
      eval_mul, eval_pow, eval_sub, eval_X, eval_C, mul_eq_zero,
      sq_eq_zero_iff, sub_eq_zero, or_assoc] using hroot).elim
    (fun he ↦ ⟨ell, eigenvalue_of_vanishing T hT ell hell
      (fun d hd ↦ by simp [hF, hd]), he⟩)
    (fun h ↦ h.elim
      (fun he ↦ ⟨a, eigenvalue_of_vanishing T hT a ha
        (fun d hd ↦ by simp [hF, hd]), he⟩)
      (fun he ↦ ⟨b, eigenvalue_of_vanishing T hT b hb
        (fun d hd ↦ by simp [hF, hd]), he⟩))

/-- The residual quadratic either has a normalized symmetric representative
of rank greater than two, or every simple characteristic root belongs to a
normalized global linear eigenvalue. No symmetry assumption on `Q` is needed. -/
theorem dichotomy (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hell : ell (Pi.single 0 1) = 1)
    (Q : AssemblyMatrix)
    (hF : ∀ c, (assemblyCombination T c).det = ell c ^ 2 * (c ⬝ᵥ Q.mulVec c)) :
    (∃ Q' : AssemblyMatrix, Q'.transpose = Q' ∧ Q' 0 0 = 1 ∧
      2 < Q'.rank ∧ ∀ c, c ⬝ᵥ Q'.mulVec c = c ⬝ᵥ Q.mulVec c) ∨
    (∀ (c : AssemblyVector) (ν : ℂ),
      (assemblyCombination T c).charpoly.IsRoot ν →
      (assemblyCombination T c).charpoly.derivative.eval ν ≠ 0 →
      ∃ lam : AssemblyVector →ₗ[ℂ] ℂ,
        MovingLinearSelection.NormalizedLinearEigenvalue T lam ∧ ν = lam c) := by
  exact match symmetric_residual T hT ell hell Q hF with
  | ⟨S, hS, h00, hval⟩ => Classical.byCases
      (fun hr : S.rank ≤ 2 ↦
        match normalized_factors S hS h00 hr with
        | ⟨a, b, ha, hb, hab⟩ => Or.inr (fun c ν hroot _ ↦
            root_of_split T hT ell a b hell ha hb
              (fun d ↦ by rw [hF, ← hval, hab, mul_assoc]) c ν hroot))
      (fun hr ↦ Or.inl ⟨S, hS, h00, lt_of_not_ge hr, hval⟩)

end Maxrank444.ResidualQuadraticSplit
