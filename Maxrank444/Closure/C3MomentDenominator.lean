module

public import Maxrank444.Closure.C3AffineRankOne
public import Maxrank444.Closure.C3RescaledKrylov
public import Maxrank444.Closure.C3Inversion
public import Maxrank444.Closure.C3CompanionTransport

/-!
# Norm denominators for the constant affine rank-one pencil

All numerators live in the four coordinates of the original unit. The
denominator is the determinant of its universal multiplication matrix.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3MomentDenominator

open Polynomial Step2Closure UpperBound.Step2Cyclic C3RankThree
open C3Persistence.CyclicAlgebra
open scoped BigOperators Classical

/-- The triangular change of Krylov columns induced by rank-one feedback. -/
def feedbackChange (A : AssemblyMatrix) (v r : AssemblyVector) : AssemblyMatrix :=
  let q := r ⬝ᵥ v
  let t := r ⬝ᵥ A.mulVec v
  let s := r ⬝ᵥ (A ^ 2).mulVec v
  !![1, -q, q ^ 2 - t, -s + 2 * q * t - q ^ 3;
     0, 1, -q, q ^ 2 - t;
     0, 0, 1, -q;
     0, 0, 0, 1]

theorem feedbackChange_det (A : AssemblyMatrix) (v r : AssemblyVector) :
    (feedbackChange A v r).det = 1 := by
  have ht : (feedbackChange A v r).IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [feedbackChange]
  rw [Matrix.det_of_isUpperTriangular ht]
  simp [feedbackChange, Fin.prod_univ_succ]

theorem feedback_krylov (A : AssemblyMatrix) (v r : AssemblyVector) :
    krylov (A - Matrix.vecMulVec v r) v = krylov A v * feedbackChange A v r := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_succ]
  fin_cases j <;>
    simp [krylov, feedbackChange,
      pow_succ', ← Matrix.mulVec_mulVec, Matrix.sub_mulVec,
      Matrix.vecMulVec_mulVec, op_smul_eq_smul, Matrix.mulVec_sub,
      Matrix.mulVec_smul] <;> ring

theorem feedback_krylov_det (A : AssemblyMatrix) (v r : AssemblyVector) :
    (krylov (A - Matrix.vecMulVec v r) v).det = (krylov A v).det := by
  rw [feedback_krylov, Matrix.det_mul, feedbackChange_det, mul_one]

/-- The companion Krylov matrix is the multiplication matrix, at every
coordinate vector, with no invertibility assumption. -/
theorem eval_multiplier_krylov (m : ℂ[X]) (s : AssemblyVector) :
    (MvPolynomial.eval s).mapMatrix (universalMultiplier m) = krylov (companion m) s := by
  let H := C3Inversion.multiplier m (RingHom.id ℂ) s
  have hc : H * companion m = companion m * H :=
    (C3Inversion.multiplier_commutes m (RingHom.id ℂ) s).eq
  have hv : H.mulVec (Pi.single 0 1) = s := by
    ext i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using
      C3Inversion.multiplier_first_column m (RingHom.id ℂ) s i
  have hk := C2SpectralOpen.krylov_of_intertwine (companion m) (companion m) H hc
    (Pi.single 0 1)
  rw [hv, C2SpectralOpen.CyclicWitness.companion_krylov, Matrix.mul_one] at hk
  rw [eval_universalMultiplier, hk]
  rfl

variable (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)

/-- The exact denominator of the feedback Krylov inverse is the quartic norm. -/
theorem matrixF_krylov_det (w : D m) :
    (krylov (matrixF m hm w) (coordinates m hm w)).det =
      MvPolynomial.eval (coordinates m hm w) (universalMultiplier m).det := by
  rw [matrixF, feedback_krylov_det, RingHom.map_det, eval_multiplier_krylov]

include hd in
/-- On units the norm denominator is nonzero, even for nonreduced algebras. -/
theorem norm_ne_zero (u : (D m)ˣ) :
    MvPolynomial.eval (coordinates m hm u.val) (universalMultiplier m).det ≠ 0 := by
  rw [← matrixF_krylov_det m hm]
  simpa only [one_smul] using
    C3RescaledKrylov.rescaled_krylov_det m hm hd u 1 one_ne_zero

/-- The polynomial secular matrix in the four unit coordinates. -/
def universalF : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) ℂ) :=
  (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 4) ℂ).mapMatrix (companion m) -
    Matrix.vecMulVec MvPolynomial.X
      (((MvPolynomial.C : ℂ →+* MvPolynomial (Fin 4) ℂ).mapMatrix
        (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)).mulVec MvPolynomial.X)

theorem eval_universalF (s : AssemblyVector) :
    (MvPolynomial.eval s).mapMatrix (universalF m) =
      secularMatrix (companion m) (C2SpectralOpen.CyclicWitness.frobeniusMatrix m) s := by
  ext i j
  simp [universalF, secularMatrix, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.vecMulVec, Matrix.mulVec, dotProduct]

/-- The adjugate numerator of the normalized interpolator. -/
def interpolatorNumerator (x : AssemblyVector) :
    Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) ℂ) :=
  C3CubicRegularity.krylovOver (universalF m) (fun i ↦ MvPolynomial.C (x i)) *
    (C3CubicRegularity.krylovOver (universalF m) MvPolynomial.X).adjugate

theorem eval_interpolatorNumerator (s x : AssemblyVector) :
    (MvPolynomial.eval s).mapMatrix (interpolatorNumerator m x) =
      krylov (secularMatrix (companion m)
        (C2SpectralOpen.CyclicWitness.frobeniusMatrix m) s) x *
      (krylov (secularMatrix (companion m)
        (C2SpectralOpen.CyclicWitness.frobeniusMatrix m) s) s).adjugate := by
  change (interpolatorNumerator m x).map (MvPolynomial.eval s) = _
  have hadj (B : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) ℂ)) :
      B.adjugate.map (MvPolynomial.eval s) = (B.map (MvPolynomial.eval s)).adjugate :=
    (MvPolynomial.eval s).map_adjugate B
  simp only [interpolatorNumerator, Matrix.map_mul,
    hadj, C3CubicRegularity.map_krylovOver]
  simp only [show (universalF m).map (MvPolynomial.eval s) = _ from eval_universalF m s,
    Function.comp_def, MvPolynomial.eval_C, MvPolynomial.eval_X]
  rfl

theorem det_smul_inverse (B : AssemblyMatrix) (hB : B.det ≠ 0) :
    B.det • B⁻¹ = B.adjugate := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, smul_smul, mul_inv_cancel₀ hB, one_smul]

include hd in
/-- Multiplying the actual normalized interpolator by `N` gives its
polynomial adjugate numerator. -/
theorem interpolator_denominator (u : (D m)ˣ) (x : AssemblyVector) :
    (MvPolynomial.eval (coordinates m hm u.val)).mapMatrix (interpolatorNumerator m x) =
      MvPolynomial.eval (coordinates m hm u.val) (universalMultiplier m).det •
        interpolator (companion m) (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
          (coordinates m hm u.val) x := by
  rw [eval_interpolatorNumerator, interpolator,
    C2SpectralOpen.CyclicWitness.secularMatrix_companion m hm hd,
    ← matrixF_krylov_det m hm, ← Matrix.mul_smul,
    det_smul_inverse _ (by
      rw [matrixF_krylov_det]
      exact norm_ne_zero m hm hd u)]

/-- The adjugate multiplication numerator for `xa/u`. -/
def slopeNumerator (x a : D m) : Fin 4 → MvPolynomial (Fin 4) ℂ :=
  (universalMultiplier m).adjugate.mulVec
    (fun i ↦ MvPolynomial.C (coordinates m hm (x * a) i))

include hd in
/-- Multiplication by the unit clears the denominator in the slope vector. -/
theorem multiplier_slope (u x : (D m)ˣ) (a : D m) :
    ((MvPolynomial.eval (coordinates m hm u.val)).mapMatrix
      (universalMultiplier m)).mulVec (C3AffineRankOne.slope m hm u x a) =
        coordinates m hm (x.val * a) := by
  rw [eval_multiplier_krylov,
    ← C3CompanionTransport.multiplication_matrix_eq_krylov m hm hd,
    encode_coordinates m hm hd, C3AffineRankOne.slope, matrix_apply,
    encode_coordinates m hm hd]
  change coordinates m hm (u.val * (x.val * u.inv * a)) = _
  congr 1
  calc
    u.val * (x.val * u.inv * a) = (u.val * u.inv) * (x.val * a) := by ring
    _ = x.val * a := by rw [u.val_inv, one_mul]

include hd in
theorem slope_denominator (u x : (D m)ˣ) (a : D m) :
    (fun i ↦ MvPolynomial.eval (coordinates m hm u.val) (slopeNumerator m hm x.val a i)) =
      MvPolynomial.eval (coordinates m hm u.val) (universalMultiplier m).det •
        C3AffineRankOne.slope m hm u x a := by
  have he : (fun i ↦ MvPolynomial.eval (coordinates m hm u.val)
      (slopeNumerator m hm x.val a i)) =
      ((MvPolynomial.eval (coordinates m hm u.val)).mapMatrix
        (universalMultiplier m)).adjugate.mulVec (coordinates m hm (x.val * a)) := by
    ext i
    simp only [slopeNumerator, RingHom.map_mulVec, Function.comp_def,
      MvPolynomial.eval_C]
    exact congrArg (fun B : AssemblyMatrix ↦
      B.mulVec (coordinates m hm (x.val * a)) i)
        ((MvPolynomial.eval (coordinates m hm u.val)).map_adjugate (universalMultiplier m))
  rw [he, ← multiplier_slope m hm hd u x a, Matrix.mulVec_mulVec,
    Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, RingHom.map_det]

/-- Equation (9) as a polynomial matrix in the coordinates of `u`. All
companion powers here have fixed complex coefficients. -/
def dbPolynomial (x : AssemblyVector) (β γ : ℂ) :
    Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) ℂ) :=
  let f : ℂ →+* MvPolynomial (Fin 4) ℂ := MvPolynomial.C
  let M := companion m
  let v := (f.mapMatrix (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)).mulVec
    MvPolynomial.X
  let y := fun i ↦ f (x i)
  let z := fun i ↦ f (M.mulVec x i)
  let B := f.mapMatrix (β • M + γ • M ^ 2);
  -(v ⬝ᵥ y) • B - (f γ * (v ⬝ᵥ z)) • f.mapMatrix M +
    Matrix.vecMulVec y v * B +
    f γ • Matrix.vecMulVec z (Matrix.vecMul v (f.mapMatrix M))

theorem eval_dbPolynomial (s x : AssemblyVector) (β γ : ℂ) :
    (MvPolynomial.eval s).mapMatrix (dbPolynomial m x β γ) =
      C3RigidityMoments.db (companion m) x
        ((C2SpectralOpen.CyclicWitness.frobeniusMatrix m).mulVec s) β γ := by
  ext i j
  simp [dbPolynomial, C3RigidityMoments.db, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.mul_apply, Matrix.vecMulVec, Matrix.vecMul, Matrix.mulVec, dotProduct]
  ring

/-- Polynomial numerator of the adjusted vector `Jₓa - xa/u` at `c = 0`. -/
def offsetNumerator (x : (D m)ˣ) (a : D m) : Fin 4 → MvPolynomial (Fin 4) ℂ :=
  (interpolatorNumerator m (coordinates m hm x.val)).mulVec
      (fun i ↦ MvPolynomial.C (coordinates m hm a i)) -
    slopeNumerator m hm x.val a

include hd in
theorem offset_denominator (u x : (D m)ˣ) (a : D m) :
    (fun i ↦ MvPolynomial.eval (coordinates m hm u.val) (offsetNumerator m hm x a i)) =
      MvPolynomial.eval (coordinates m hm u.val) (universalMultiplier m).det •
        C3AffineRankOne.offset m hm u x a := by
  have hJ := interpolator_denominator m hm hd u (coordinates m hm x.val)
  have hS := slope_denominator m hm hd u x a
  ext i
  simp only [offsetNumerator, Pi.sub_apply, map_sub, RingHom.map_mulVec,
    Function.comp_def, MvPolynomial.eval_C]
  change ((MvPolynomial.eval (coordinates m hm u.val)).mapMatrix
    (interpolatorNumerator m (coordinates m hm x.val))).mulVec (coordinates m hm a) i -
      MvPolynomial.eval (coordinates m hm u.val) (slopeNumerator m hm x.val a i) = _
  rw [hJ, congrFun hS i, Matrix.smul_mulVec]
  simp only [C3AffineRankOne.offset, smul_sub, Pi.sub_apply]

/-- One common norm denominator suffices for every entry of the actual
constant fiber of the affine rank-one pencil. -/
def pencilNumerator (x : (D m)ˣ) (a : D m) (d : AssemblyVector) (β γ : ℂ) :
    Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) ℂ) :=
  fun i j ↦ (universalMultiplier m).det *
      dbPolynomial m (coordinates m hm x.val) β γ i j +
    offsetNumerator m hm x a i * MvPolynomial.C (d j)

include hd in
theorem pencil_zero_denominator (u x : (D m)ˣ) (a : D m) (d : AssemblyVector)
    (β γ : ℂ) :
    (MvPolynomial.eval (coordinates m hm u.val)).mapMatrix
      (pencilNumerator m hm x a d β γ) =
        MvPolynomial.eval (coordinates m hm u.val) (universalMultiplier m).det •
          C3AffineRankOne.pencil m hm u x a d β γ 0 := by
  ext i j
  change MvPolynomial.eval (coordinates m hm u.val)
    ((universalMultiplier m).det * dbPolynomial m (coordinates m hm x.val) β γ i j +
      offsetNumerator m hm x a i * MvPolynomial.C (d j)) = _
  rw [map_add, map_mul, map_mul, MvPolynomial.eval_C]
  have hB := congrArg (fun B : AssemblyMatrix ↦ B i j)
    (eval_dbPolynomial m (coordinates m hm u.val) (coordinates m hm x.val) β γ)
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at hB
  have ho := congrFun (offset_denominator m hm hd u x a) i
  rw [hB, ho]
  simp only [C3AffineRankOne.pencil, zero_smul, add_zero, Matrix.add_apply,
    Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

include hd in
/-- Every entry is the evaluation of a fixed polynomial divided by the norm. -/
theorem pencil_zero_entry (u x : (D m)ˣ) (a : D m) (d : AssemblyVector)
    (β γ : ℂ) (i j : Fin 4) :
    C3AffineRankOne.pencil m hm u x a d β γ 0 i j =
      MvPolynomial.eval (coordinates m hm u.val) (pencilNumerator m hm x a d β γ i j) /
        MvPolynomial.eval (coordinates m hm u.val) (universalMultiplier m).det := by
  apply (eq_div_iff (norm_ne_zero m hm hd u)).mpr
  have h := congrArg (fun B : AssemblyMatrix ↦ B i j)
    (pencil_zero_denominator m hm hd u x a d β γ)
  simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
    smul_eq_mul, mul_comm] using h.symm

include hd in
/-- A single matrix numerator and common power work simultaneously for all
units. In fact the power can be chosen to be one. -/
theorem exists_pencil_zero_numerator (x : (D m)ˣ) (a : D m) (d : AssemblyVector)
    (β γ : ℂ) :
    ∃ (k : ℕ) (P : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) ℂ)),
      ∀ (u : (D m)ˣ) (i j : Fin 4),
        MvPolynomial.eval (coordinates m hm u.val) (P i j) =
          MvPolynomial.eval (coordinates m hm u.val) (universalMultiplier m).det ^ k *
            C3AffineRankOne.pencil m hm u x a d β γ 0 i j := by
  refine ⟨1, pencilNumerator m hm x a d β γ, ?_⟩
  intro u i j
  simpa only [pow_one, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
    smul_eq_mul] using congrArg (fun B : AssemblyMatrix ↦ B i j)
      (pencil_zero_denominator m hm hd u x a d β γ)

end Maxrank444.C3MomentDenominator
