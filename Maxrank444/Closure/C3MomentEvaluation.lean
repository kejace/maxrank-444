module

public import Maxrank444.Closure.C3MomentExpansion
public import Maxrank444.Closure.C3MomentNormSymmetry
public import Maxrank444.Closure.C3RankTwoTerminal

/-!
# Evaluation of the concrete cubic moment numerators

The Frobenius functional paired with `x * a * d` and its two root translates
give the three numerators required by `C3MomentExpansion`. Their unit
evaluations clear the norm denominator without dividing by the zeroth moment.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3MomentEvaluation

open Polynomial UpperBound.Step2Cyclic C3RankThree
open C3Persistence.CyclicAlgebra C3ZeroProductPairings
open C3MomentNormSymmetry C3RankTwoTerminal

/-- The zeroth inverse-moment numerator. -/
def T0 (m : ℂ[X]) (hm : m.Monic) (x a d : D m) : C3MomentExpansion.R :=
  scalarNumerator m (frobeniusPair m hm (x * a * d))

/-- The first inverse-moment numerator. -/
def T1 (m : ℂ[X]) (hm : m.Monic) (x a d : D m) : C3MomentExpansion.R :=
  scalarNumerator m (translateFunctional m
    (frobeniusPair m hm (x * a * d)) (AdjoinRoot.root m))

/-- The second inverse-moment numerator. -/
def T2 (m : ℂ[X]) (hm : m.Monic) (x a d : D m) : C3MomentExpansion.R :=
  scalarNumerator m (translateFunctional m
    (frobeniusPair m hm (x * a * d)) (AdjoinRoot.root m ^ 2))

/-- The quartic norm evaluated in power coordinates. -/
theorem eval_N (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4) (w : D m) :
    MvPolynomial.eval (coordinates m hm w) (C3MomentExpansion.N m) =
      (multiplicationMatrix m hm w).det := by
  simpa only [C3MomentExpansion.N, encode_coordinates m hm hd] using
    eval_norm m hm hd (coordinates m hm w)

/-- Unit coordinates always have nonzero quartic norm. -/
theorem eval_N_ne_zero (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (u : (D m)ˣ) :
    MvPolynomial.eval (coordinates m hm u.val) (C3MomentExpansion.N m) ≠ 0 := by
  simpa only [eval_N m hm hd] using unit_norm_ne_zero m hm hd u

/-- The concrete zeroth numerator has exactly the evaluation required by
`C3MomentExpansion.eval_B_of_moment_value`. -/
theorem eval_T0 (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (x a d : D m) (u : (D m)ˣ) :
    MvPolynomial.eval (coordinates m hm u.val) (T0 m hm x a d) =
      MvPolynomial.eval (coordinates m hm u.val) (C3MomentExpansion.N m) *
        φ m hm ((x * a * d) * u.inv) := by
  simpa only [T0, eval_N m hm hd, frobeniusPair_apply] using
    eval_scalarNumerator_unit m hm hd (frobeniusPair m hm (x * a * d)) u

/-- The first root translate supplies the first inverse moment. -/
theorem eval_T1 (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (x a d : D m) (u : (D m)ˣ) :
    MvPolynomial.eval (coordinates m hm u.val) (T1 m hm x a d) =
      MvPolynomial.eval (coordinates m hm u.val) (C3MomentExpansion.N m) *
        φ m hm ((x * a * d) * u.inv * AdjoinRoot.root m) := by
  simpa only [T1, eval_N m hm hd, translateFunctional_apply,
    frobeniusPair_apply, mul_comm, mul_left_comm, mul_assoc] using
    eval_scalarNumerator_unit m hm hd
      (translateFunctional m (frobeniusPair m hm (x * a * d)) (AdjoinRoot.root m)) u

/-- The second root translate supplies the second inverse moment. -/
theorem eval_T2 (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (x a d : D m) (u : (D m)ˣ) :
    MvPolynomial.eval (coordinates m hm u.val) (T2 m hm x a d) =
      MvPolynomial.eval (coordinates m hm u.val) (C3MomentExpansion.N m) *
        φ m hm ((x * a * d) * u.inv * AdjoinRoot.root m ^ 2) := by
  simpa only [T2, eval_N m hm hd, translateFunctional_apply,
    frobeniusPair_apply, mul_comm, mul_left_comm, mul_assoc] using
    eval_scalarNumerator_unit m hm hd
      (translateFunctional m (frobeniusPair m hm (x * a * d)) (AdjoinRoot.root m ^ 2)) u

/-- The zeroth numerator is the norm times the actual row pairing at
`i = coordinates m hm ((↑u⁻¹ : D m) * x * a)`. -/
theorem eval_T0_row (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (x a d : D m) (u : (D m)ˣ) :
    MvPolynomial.eval (coordinates m hm u.val) (T0 m hm x a d) =
      MvPolynomial.eval (coordinates m hm u.val) (C3MomentExpansion.N m) *
        (frobeniusRow m hm d ⬝ᵥ
          coordinates m hm ((↑u⁻¹ : D m) * x * a)) := by
  simpa only [row_coordinates_pairing m hm hd, pairing, ← Units.inv_eq_val_inv,
    mul_comm, mul_left_comm, mul_assoc] using eval_T0 m hm hd x a d u

/-- Equation (14) evaluated with the concrete moment numerators. Only the
first-moment identity is assumed; all three numerator evaluations are proved
above, including at units where the zeroth moment vanishes. -/
theorem eval_B_of_moment_value (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (x : (D m)ˣ) (a d : D m) (u : (D m)ˣ) (t β γ : ℂ)
    (hxd : φ m hm (x.val * d) = 0)
    (hmu : frobeniusRow m hm d ⬝ᵥ
      (C3RigidityMoments.db (companion m) (coordinates m hm x.val)
        (frobeniusRow m hm u.val) β γ).mulVec
        (coordinates m hm ((↑u⁻¹ : D m) * x.val * a)) =
      (frobeniusRow m hm d ⬝ᵥ
        coordinates m hm ((↑u⁻¹ : D m) * x.val * a)) * t) :
    MvPolynomial.eval (coordinates m hm u.val)
      (C3MomentExpansion.B m hm x.val a d β γ
        (T1 m hm x.val a d) (T2 m hm x.val a d)) =
      MvPolynomial.eval (coordinates m hm u.val) (T0 m hm x.val a d) * t :=
  C3MomentExpansion.eval_B_of_moment_value m hm hd x a d u t β γ
    (T0 m hm x.val a d) (T1 m hm x.val a d) (T2 m hm x.val a d)
    (eval_T0 m hm hd x.val a d u) (eval_T1 m hm hd x.val a d u)
    (eval_T2 m hm hd x.val a d u) hxd hmu

end Maxrank444.C3MomentEvaluation
