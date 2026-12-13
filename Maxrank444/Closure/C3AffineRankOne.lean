module

public import Maxrank444.Closure.C3Persistence
public import Maxrank444.Closure.C3MultiplierContribution

/-!
# The affine rank-one pencil of §7

The normalized interpolator is the fiber `c = 1`, not `c = 0`.
Thus the constant rank-one vector is `Jₓa - i`, where `i = xa/u`.
All rows below are bilinear covectors. No spectral conclusions are used.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3AffineRankOne

open scoped BigOperators
open Step2Closure UpperBound.Step2Cyclic
open C3Persistence.CyclicAlgebra

variable (m : Polynomial ℂ) (hm : m.Monic) (hd : m.natDegree = 4)

/-- The coefficient of the auxiliary parameter, in the power basis. -/
def slope (u x : (D m)ˣ) (a : D m) : AssemblyVector :=
  coordinates m hm (x.val * u.inv * a)

/-- Rebase the normalized interpolator at parameter zero. -/
def offset (u x : (D m)ˣ) (a : D m) : AssemblyVector :=
  (interpolator (companion m) (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
    (coordinates m hm u.val) (coordinates m hm x.val)).mulVec (coordinates m hm a) -
      slope m hm u x a

/-- Equation (11), as an ambient matrix preserving the hyperplane `uᗮ`. -/
def pencil (u x : (D m)ˣ) (a : D m) (d : AssemblyVector) (β γ c : ℂ) :
    AssemblyMatrix :=
  C3RigidityMoments.db (companion m) (coordinates m hm x.val)
    ((C2SpectralOpen.CyclicWitness.frobeniusMatrix m).mulVec (coordinates m hm u.val)) β γ +
      Matrix.vecMulVec (offset m hm u x a + c • slope m hm u x a) d

/-- The auxiliary normalization agrees with the original normalized `f` at one. -/
theorem auxiliaryF_one_eq (u : (D m)ˣ) (f : D m)
    (hf : u.val * f + Q m hm u.val u.val = 1) :
    auxiliaryF m hm u 1 = f := by
  apply u.isUnit.mul_left_cancel
  linear_combination (norm := (simp only [one_smul]; ring))
    (auxiliary_normalization m hm u 1) - hf

include hd in
/-- Convert the Frobenius covector to the algebra pairing. -/
theorem row_pairing (u w : D m) :
    ((C2SpectralOpen.CyclicWitness.frobeniusMatrix m).mulVec (coordinates m hm u)) ⬝ᵥ
      coordinates m hm w = pairing m hm u w := by
  rw [dotProduct_comm, C2SpectralOpen.CyclicWitness.pairing_coordinates_matrix m hm hd,
    encode_coordinates m hm hd, encode_coordinates m hm hd, pairing_symm m hm]

/-- The leading matrix in (7) is the outer product with `i = xa/u`. -/
theorem leading_matrix (u x : (D m)ˣ) (A : D m →ₗ[ℂ] D m)
    (a : D m) (d : AssemblyVector)
    (hx : AssemblyCyclicVector (companion m) (coordinates m hm x.val))
    (hG : cyclicDifference (companion m) (matrix m hm hd A)
      (coordinates m hm x.val) = Matrix.vecMulVec (coordinates m hm a) d) :
    matrix m hm hd ((LinearMap.mul ℂ (D m) (x.val * u.inv)).comp
      (difference m A x)) = Matrix.vecMulVec (slope m hm u x a) d := by
  simp only [matrix_comp, matrix_difference m hm hd A x hx, hG,
    Matrix.mul_vecMulVec, matrix_apply, encode_coordinates m hm hd,
    slope]
  rfl

/-- Rank-one specialization of the whole auxiliary matrix family. -/
theorem auxiliary_rank_one (u x : (D m)ˣ) (A : D m →ₗ[ℂ] D m)
    (a : D m) (d : AssemblyVector)
    (hx : AssemblyCyclicVector (companion m) (coordinates m hm x.val))
    (hG : cyclicDifference (companion m) (matrix m hm hd A)
      (coordinates m hm x.val) = Matrix.vecMulVec (coordinates m hm a) d) (c : ℂ) :
    matrix m hm hd (T m hm hd u.val (auxiliaryF m hm u c) A x.val) =
      c • Matrix.vecMulVec (slope m hm u x a) d +
        matrix m hm hd (T m hm hd u.val (auxiliaryF m hm u 0) A x.val) := by
  rw [auxiliary_matrix_affine, leading_matrix m hm hd u x A a d hx hG]

include hd in
/-- Cancellation of `u` makes the slope pairing independent of `u`. -/
theorem slope_pairing (u x : (D m)ˣ) (a : D m) :
    ((C2SpectralOpen.CyclicWitness.frobeniusMatrix m).mulVec
      (coordinates m hm u.val)) ⬝ᵥ slope m hm u x a = pairing m hm x.val a := by
  simp only [slope, row_pairing m hm hd, pairing]
  congr 1
  calc
    u.val * (x.val * u.inv * a) = (u.val * u.inv) * (x.val * a) := by ring
    _ = x.val * a := by rw [u.val_inv, one_mul]

include hd in
/-- The normalized interpolator has exactly the required pairing with `u`. -/
theorem interpolator_pairing (u x : (D m)ˣ) (a : D m)
    (hu : (krylov (matrixF m hm u.val) (coordinates m hm u.val)).det ≠ 0) :
    ((C2SpectralOpen.CyclicWitness.frobeniusMatrix m).mulVec
      (coordinates m hm u.val)) ⬝ᵥ
      (interpolator (companion m) (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
        (coordinates m hm u.val) (coordinates m hm x.val)).mulVec
          (coordinates m hm a) = pairing m hm x.val a := by
  rw [← Jmatrix_interpolator m hm hd u.val (auxiliaryF m hm u 1) x.val
    (by simpa only [one_smul] using auxiliary_normalization m hm u 1) hu,
    matrix_apply, encode_coordinates m hm hd, row_pairing m hm hd]
  change pairing m hm u.val (J m hm u.val (auxiliaryF m hm u 1) x.val a) = _
  rw [← J_selfAdjoint m hm hd, J_apply_u, auxiliary_normalization, one_smul, one_mul]

include hd in
/-- The adjusted constant vector `j` always belongs to `uᗮ`. -/
theorem offset_kernel (u x : (D m)ˣ) (a : D m)
    (hu : (krylov (matrixF m hm u.val) (coordinates m hm u.val)).det ≠ 0) :
    ((C2SpectralOpen.CyclicWitness.frobeniusMatrix m).mulVec
      (coordinates m hm u.val)) ⬝ᵥ offset m hm u x a = 0 := by
  simp only [offset, dotProduct_sub, interpolator_pairing m hm hd u x a hu,
    slope_pairing m hm hd, sub_self]

include hd in
/-- Orthogonality of the rank-one column puts `i` in the same hyperplane. -/
theorem slope_kernel (u x : (D m)ˣ) (a : D m) (hxa : pairing m hm x.val a = 0) :
    ((C2SpectralOpen.CyclicWitness.frobeniusMatrix m).mulVec
      (coordinates m hm u.val)) ⬝ᵥ slope m hm u x a = 0 := by
  rw [slope_pairing m hm hd, hxa]

include hd in
/-- Every member of (11) has the common left kernel `u*`. -/
theorem pencil_left_kernel (u x : (D m)ˣ) (a : D m) (d : AssemblyVector)
    (hu : (krylov (matrixF m hm u.val) (coordinates m hm u.val)).det ≠ 0)
    (hxa : pairing m hm x.val a = 0) (β γ c : ℂ) :
    Matrix.vecMul ((C2SpectralOpen.CyclicWitness.frobeniusMatrix m).mulVec
      (coordinates m hm u.val)) (pencil m hm u x a d β γ c) = 0 := by
  simp only [pencil, Matrix.vecMul_add, C3MultiplierContribution.db_left_kernel,
    Matrix.vecMul_vecMulVec, dotProduct_add, dotProduct_smul,
    offset_kernel m hm hd u x a hu, slope_kernel m hm hd u x a hxa,
    smul_eq_mul, mul_zero, add_zero, zero_smul]

/-- Equality up to the fixed scalar shift on any matrix of hyperplane columns.
The normalization is used only at the fiber one; the affine identity supplies
all other fibers, including zero. -/
theorem rank_one_pencil_matrix {n : ℕ} (u x : (D m)ˣ) (A : D m →ₗ[ℂ] D m)
    (a : D m) (d : AssemblyVector) (b₀ b₁ β γ : ℂ)
    (hx : AssemblyCyclicVector (companion m) (coordinates m hm x.val))
    (hG : cyclicDifference (companion m) (matrix m hm hd A)
      (coordinates m hm x.val) = Matrix.vecMulVec (coordinates m hm a) d)
    (hA : matrix m hm hd A = C3MultiplierContribution.cubicMultiplier
      (companion m) b₀ b₁ β γ + Matrix.vecMulVec (coordinates m hm a) d)
    (hu : (krylov (matrixF m hm u.val) (coordinates m hm u.val)).det ≠ 0)
    (hdx : d ⬝ᵥ coordinates m hm x.val = 0)
    (E : Matrix (Fin 4) (Fin n) ℂ)
    (hE : Matrix.vecMul ((C2SpectralOpen.CyclicWitness.frobeniusMatrix m).mulVec
      (coordinates m hm u.val)) E = 0) (c : ℂ) :
    (matrix m hm hd (T m hm hd u.val (auxiliaryF m hm u c) A x.val) +
      C3MultiplierContribution.kappa (companion m) (coordinates m hm x.val)
        ((C2SpectralOpen.CyclicWitness.frobeniusMatrix m).mulVec
          (coordinates m hm u.val)) b₁ β γ • (1 : AssemblyMatrix)) * E =
      pencil m hm u x a d β γ c * E := by
  have hbase := C3MultiplierContribution.rank_one_contribution_matrix
    (companion m) (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
    (coordinates m hm u.val) (coordinates m hm x.val) (coordinates m hm a) d
    b₀ b₁ β γ (by
      rwa [C2SpectralOpen.CyclicWitness.secularMatrix_companion m hm hd]) hdx E hE
  rw [← hA, ← Tmatrix_quotientOperator m hm hd u.val (auxiliaryF m hm u 1) A x.val
    (by simpa only [one_smul] using auxiliary_normalization m hm u 1) hu] at hbase
  rw [auxiliary_rank_one m hm hd u x A a d hx hG 1, one_smul] at hbase
  rw [auxiliary_rank_one m hm hd u x A a d hx hG c]
  simp only [pencil, offset, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.vecMulVec_mul, Matrix.add_vecMulVec, Matrix.sub_vecMulVec,
    Matrix.smul_vecMulVec] at hbase ⊢
  convert congrArg (fun B : Matrix (Fin 4) (Fin n) ℂ ↦
    B - Matrix.vecMulVec (slope m hm u x a) (Matrix.vecMul d E) +
      c • Matrix.vecMulVec (slope m hm u x a) (Matrix.vecMul d E)) hbase using 1 <;> abel

/-- The four canonical coefficients of the cyclic multiplier. -/
def coefficients (A : D m →ₗ[ℂ] D m) (x : D m) : Fin 4 → ℂ :=
  (krylov (companion m) (coordinates m hm x))⁻¹.mulVec
    ((matrix m hm hd A).mulVec (coordinates m hm x))

/-- The scalar added to `T` is independent of the auxiliary parameter. -/
def scalarShift (u x : (D m)ˣ) (A : D m →ₗ[ℂ] D m) : ℂ :=
  C3MultiplierContribution.kappa (companion m) (coordinates m hm x.val)
    ((C2SpectralOpen.CyclicWitness.frobeniusMatrix m).mulVec (coordinates m hm u.val))
    (coefficients m hm hd A x.val 1) (coefficients m hm hd A x.val 2)
    (coefficients m hm hd A x.val 3)

/-- The canonical rank-one difference gives equation (11) directly, without
an additional choice or hypothesis for its polynomial multiplier. -/
theorem canonical_rank_one_pencil {n : ℕ} (u x : (D m)ˣ) (A : D m →ₗ[ℂ] D m)
    (a : D m) (d : AssemblyVector)
    (hx : AssemblyCyclicVector (companion m) (coordinates m hm x.val))
    (hG : cyclicDifference (companion m) (matrix m hm hd A)
      (coordinates m hm x.val) = Matrix.vecMulVec (coordinates m hm a) d)
    (hu : (krylov (matrixF m hm u.val) (coordinates m hm u.val)).det ≠ 0)
    (hdx : d ⬝ᵥ coordinates m hm x.val = 0)
    (E : Matrix (Fin 4) (Fin n) ℂ)
    (hE : Matrix.vecMul ((C2SpectralOpen.CyclicWitness.frobeniusMatrix m).mulVec
      (coordinates m hm u.val)) E = 0) (c : ℂ) :
    (matrix m hm hd (T m hm hd u.val (auxiliaryF m hm u c) A x.val) +
      scalarShift m hm hd u x A • (1 : AssemblyMatrix)) * E =
      pencil m hm u x a d (coefficients m hm hd A x.val 2)
        (coefficients m hm hd A x.val 3) c * E := by
  exact rank_one_pencil_matrix m hm hd u x A a d
    (coefficients m hm hd A x.val 0) (coefficients m hm hd A x.val 1)
    (coefficients m hm hd A x.val 2) (coefficients m hm hd A x.val 3) hx hG
    (C3MultiplierContribution.canonical_rank_one_decomposition (companion m)
      (matrix m hm hd A) (coordinates m hm x.val) (coordinates m hm a) d hx hG)
    hu hdx E hE c

/-- The original auxiliary family has the common left kernel too, expressed
as an action identity in the same coordinates as the pencil. -/
theorem auxiliary_common_left_kernel (u x : (D m)ˣ) (A : D m →ₗ[ℂ] D m)
    (hx : ∀ w, pairing m hm x.val (A w) = pairing m hm (A x.val) w)
    (c : ℂ) (w : AssemblyVector) :
    ((C2SpectralOpen.CyclicWitness.frobeniusMatrix m).mulVec
      (coordinates m hm u.val)) ⬝ᵥ
        (matrix m hm hd (T m hm hd u.val (auxiliaryF m hm u c) A x.val)).mulVec w = 0 := by
  rw [matrix_apply, row_pairing m hm hd]
  exact auxiliary_left_kernel m hm hd u c A x.val hx (encode m w)

/-- Row form of the common left kernel, for scalar-shift transport. -/
theorem auxiliary_left_row (u x : (D m)ˣ) (A : D m →ₗ[ℂ] D m)
    (hx : ∀ w, pairing m hm x.val (A w) = pairing m hm (A x.val) w) (c : ℂ) :
    Matrix.vecMul ((C2SpectralOpen.CyclicWitness.frobeniusMatrix m).mulVec
      (coordinates m hm u.val))
        (matrix m hm hd (T m hm hd u.val (auxiliaryF m hm u c) A x.val)) = 0 := by
  ext r
  simpa only [Matrix.dotProduct_mulVec, dotProduct_single, mul_one, Pi.zero_apply] using
    auxiliary_common_left_kernel m hm hd u x A hx c (Pi.single r 1)

/-- Vector form of the canonical identity, in the direction required by
`C3ShiftCollision`: the displayed pencil is `T + κ` on `ker(u*)`. -/
theorem canonical_rank_one_on_kernel (u x : (D m)ˣ) (A : D m →ₗ[ℂ] D m)
    (a : D m) (d : AssemblyVector)
    (hx : AssemblyCyclicVector (companion m) (coordinates m hm x.val))
    (hG : cyclicDifference (companion m) (matrix m hm hd A)
      (coordinates m hm x.val) = Matrix.vecMulVec (coordinates m hm a) d)
    (hu : (krylov (matrixF m hm u.val) (coordinates m hm u.val)).det ≠ 0)
    (hdx : d ⬝ᵥ coordinates m hm x.val = 0) (c : ℂ)
    (y : AssemblyVector)
    (hy : ((C2SpectralOpen.CyclicWitness.frobeniusMatrix m).mulVec
      (coordinates m hm u.val)) ⬝ᵥ y = 0) :
    (pencil m hm u x a d (coefficients m hm hd A x.val 2)
      (coefficients m hm hd A x.val 3) c).mulVec y =
        (matrix m hm hd (T m hm hd u.val (auxiliaryF m hm u c) A x.val)).mulVec y +
          scalarShift m hm hd u x A • y := by
  let E : Matrix (Fin 4) (Fin 1) ℂ := fun r _ ↦ y r
  have hE : Matrix.vecMul ((C2SpectralOpen.CyclicWitness.frobeniusMatrix m).mulVec
      (coordinates m hm u.val)) E = 0 := funext (fun _ ↦ hy)
  have h := canonical_rank_one_pencil m hm hd u x A a d hx hG hu hdx E hE c
  have h' :
      (matrix m hm hd (T m hm hd u.val (auxiliaryF m hm u c) A x.val) +
        scalarShift m hm hd u x A • (1 : AssemblyMatrix)).mulVec y =
      (pencil m hm u x a d (coefficients m hm hd A x.val 2)
        (coefficients m hm hd A x.val 3) c).mulVec y := by
    exact funext (fun r ↦ congrArg (fun B : Matrix (Fin 4) (Fin 1) ℂ ↦ B r 0) h)
  simpa only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using h'.symm

end Maxrank444.C3AffineRankOne
