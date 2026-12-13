module

public import Maxrank444.Closure.C3MomentDenominator
public import Maxrank444.Closure.C3MomentIntegrality
public import Maxrank444.Closure.C3LeadingSquare

/-!
# A polynomial matrix for the trace-adjusted moment identity

The constant affine pencil has one norm denominator. Subtracting the trace
of `db` after doubling the pencil preserves this denominator and produces
the determinant hypothesis used by `C3MomentIntegrality.linear_ratio`
(in `C3ReducedMoment`), with exponent one.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3MomentMatrix

open Polynomial Step2Closure UpperBound.Step2Cyclic C3RankThree
open C3Persistence.CyclicAlgebra C3ZeroProductPairings

abbrev R := MvPolynomial (Fin 4) ℂ
abbrev Mat := Matrix (Fin 4) (Fin 4) R

variable (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)

/-- The numerator of twice the constant pencil minus the trace of `db`.
It depends only on the pencil data, not on the polynomials `T` and `B`. -/
def adjustedNumerator (x : (D m)ˣ) (a d : D m) (β γ : ℂ) : Mat :=
  (2 : R) • C3MomentDenominator.pencilNumerator m hm x a
      (frobeniusRow m hm d) β γ -
    ((universalMultiplier m).det *
      (C3MomentDenominator.dbPolynomial m (coordinates m hm x.val) β γ).trace) •
        (1 : Mat)

include hd in
/-- Evaluation clears precisely one norm factor from the adjusted pencil. -/
theorem eval_adjustedNumerator (u x : (D m)ˣ) (a d : D m) (β γ : ℂ) :
    (MvPolynomial.eval (coordinates m hm u.val)).mapMatrix
      (adjustedNumerator m hm x a d β γ) =
    MvPolynomial.eval (coordinates m hm u.val) (universalMultiplier m).det •
      ((2 : ℂ) • C3AffineRankOne.pencil m hm u x a (frobeniusRow m hm d) β γ 0 -
        (C3RigidityMoments.db (companion m) (coordinates m hm x.val)
          (frobeniusRow m hm u.val) β γ).trace • (1 : AssemblyMatrix)) := by
  ext i j
  have hP := congrArg (fun A : AssemblyMatrix ↦ A i j)
    (C3MomentDenominator.pencil_zero_denominator m hm hd u x a
      (frobeniusRow m hm d) β γ)
  have ht := (AddMonoidHom.map_trace (MvPolynomial.eval (coordinates m hm u.val))
    (C3MomentDenominator.dbPolynomial m (coordinates m hm x.val) β γ)).trans
      (congrArg Matrix.trace
        (C3MomentDenominator.eval_dbPolynomial m (coordinates m hm u.val)
          (coordinates m hm x.val) β γ))
  simp only [adjustedNumerator, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_mul, map_ofNat,
    C2SpectralOpen.CyclicWitness.frobeniusMatrix_mulVec,
    Matrix.one_apply, apply_ite (MvPolynomial.eval (coordinates m hm u.val)),
    map_one, map_zero] at hP ht ⊢
  rw [hP, ht]
  ring

include hd in
/-- At an actual unit the repeated root and moment identity annihilate the
determinant, including when either evaluated polynomial vanishes. -/
theorem unit_moment_det (u x : (D m)ˣ) (a d : D m) (β γ : ℂ)
    (hxa : pairing m hm x.val a = 0) (T B : R) (ρ : ℂ)
    (hr : (Polynomial.X - Polynomial.C ρ) ^ 2 ∣
      (C3AffineRankOne.pencil m hm u x a (frobeniusRow m hm d) β γ 0).charpoly.divX)
    (hμ : MvPolynomial.eval (coordinates m hm u.val) B =
      MvPolynomial.eval (coordinates m hm u.val) T *
        ((C3RigidityMoments.db (companion m) (coordinates m hm x.val)
          (frobeniusRow m hm u.val) β γ).trace - 2 * ρ)) :
    (MvPolynomial.eval (coordinates m hm u.val) T •
        (MvPolynomial.eval (coordinates m hm u.val)).mapMatrix
          (adjustedNumerator m hm x a d β γ) +
      (MvPolynomial.eval (coordinates m hm u.val) (universalMultiplier m).det ^ 1 *
        MvPolynomial.eval (coordinates m hm u.val) B) • (1 : AssemblyMatrix)).det = 0 := by
  have hz := C3MomentIntegrality.moment_det
    (C3AffineRankOne.pencil m hm u x a (frobeniusRow m hm d) β γ 0)
    ((C2SpectralOpen.CyclicWitness.frobeniusMatrix m).mulVec (coordinates m hm u.val))
    (by simpa only [C2SpectralOpen.CyclicWitness.frobeniusMatrix_mulVec] using
      C3RankOneCollision.unit_row_ne_zero m hm hd u)
    (C3AffineRankOne.pencil_left_kernel m hm hd u x a (frobeniusRow m hm d)
      (by simpa only [one_smul] using
        C3RescaledKrylov.rescaled_krylov_det m hm hd u 1 one_ne_zero)
      hxa β γ 0)
    ρ (MvPolynomial.eval (coordinates m hm u.val) T)
    (MvPolynomial.eval (coordinates m hm u.val) B)
    (C3RigidityMoments.db (companion m) (coordinates m hm x.val)
      (frobeniusRow m hm u.val) β γ).trace hr hμ
  rw [eval_adjustedNumerator m hm hd, pow_one,
    smul_comm (MvPolynomial.eval (coordinates m hm u.val) T)
      (MvPolynomial.eval (coordinates m hm u.val) (universalMultiplier m).det),
    mul_smul, ← smul_add, Matrix.det_smul, hz, mul_zero]

include hd in
/-- The actual determinant hypothesis of `C3MomentIntegrality.linear_ratio`,
with `N = (universalMultiplier m).det` and `k = 1`. Pointwise choices of the
repeated root suffice; `T` and `B` are arbitrary coordinate polynomials. -/
theorem exists_matrix (x : (D m)ˣ) (a d : D m) (β γ : ℂ)
    (hxa : pairing m hm x.val a = 0) (T B : R)
    (h : ∀ u : (D m)ˣ, ∃ ρ : ℂ,
      (Polynomial.X - Polynomial.C ρ) ^ 2 ∣
        (C3AffineRankOne.pencil m hm u x a (frobeniusRow m hm d) β γ 0).charpoly.divX ∧
      MvPolynomial.eval (coordinates m hm u.val) B =
        MvPolynomial.eval (coordinates m hm u.val) T *
          ((C3RigidityMoments.db (companion m) (coordinates m hm x.val)
            (frobeniusRow m hm u.val) β γ).trace - 2 * ρ)) :
    ∃ P : Mat, ∀ s : Fin 4 → ℂ,
      MvPolynomial.eval s (universalMultiplier m).det ≠ 0 →
        (MvPolynomial.eval s T • (MvPolynomial.eval s).mapMatrix P +
          (MvPolynomial.eval s (universalMultiplier m).det ^ 1 *
            MvPolynomial.eval s B) • (1 : AssemblyMatrix)).det = 0 := by
  exact ⟨adjustedNumerator m hm x a d β γ, fun s hs ↦
    (C3LeadingSquare.unit_of_multiplier_det_ne_zero m hm hd s
      (by simpa only [RingHom.map_det, eval_universalMultiplier] using hs)).elim
      (fun u hu ↦ (h u).elim (fun ρ hρ ↦ by
        simpa only [hu, coordinates_encode m hm hd] using
          unit_moment_det m hm hd u x a d β γ hxa T B ρ hρ.1 hρ.2))⟩

end Maxrank444.C3MomentMatrix
