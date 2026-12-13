module

public import Maxrank444.Closure.C3KernelChart

/-!
# Transport of the persistent collision to a companion frame

Simultaneous similarity of the operators and congruence of the bilinear form
preserve the intrinsic quotient cubic. This supplies the coordinate change
needed before applying the auxiliary-family results of `C3Persistence`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3CompanionTransport

open Step2Closure

/-- The secular perturbation intertwines under the simultaneous change of basis. -/
theorem secular_intertwine (M ω N η : AssemblyMatrix) (P : AssemblyMatrixˣ)
    (hM : P.val * M = N * P.val) (hω : ω = P.val.transpose * η * P.val)
    (u : AssemblyVector) :
    P.val * secularMatrix M ω u = secularMatrix N η (P.val.mulVec u) * P.val := by
  have hrow : Matrix.vecMul (η.mulVec (P.val.mulVec u)) P.val = ω.mulVec u := by
    rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hω]
  simp only [secularMatrix, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hM, hrow]

/-- Interpolation is covariant, including outside the invertible Krylov chart. -/
theorem interpolator_intertwine (M ω N η : AssemblyMatrix) (P : AssemblyMatrixˣ)
    (hM : P.val * M = N * P.val) (hω : ω = P.val.transpose * η * P.val)
    (u y : AssemblyVector) :
    P.val * interpolator M ω u y =
      interpolator N η (P.val.mulVec u) (P.val.mulVec y) * P.val := by
  have hF := secular_intertwine M ω N η P hM hω u
  simp only [interpolator,
    C2SpectralOpen.krylov_of_intertwine _ _ P.val hF,
    Matrix.mul_inv_rev, Matrix.inv_eq_left_inv P.inv_val,
    Matrix.mul_assoc, P.inv_val, Matrix.mul_one]

/-- Equation (3) intertwines when `A` is changed in the same basis as `M`. -/
theorem quotientOperator_intertwine (M ω A N η B : AssemblyMatrix)
    (P : AssemblyMatrixˣ) (hM : P.val * M = N * P.val)
    (hω : ω = P.val.transpose * η * P.val) (hA : P.val * A = B * P.val)
    (u x : AssemblyVector) :
    P.val * quotientOperator M ω A u x =
      quotientOperator N η B (P.val.mulVec u) (P.val.mulVec x) * P.val := by
  have hAx : P.val.mulVec (A.mulVec x) = B.mulVec (P.val.mulVec x) := by
    rw [Matrix.mulVec_mulVec, hA, ← Matrix.mulVec_mulVec]
  simp only [quotientOperator, Matrix.mul_sub, Matrix.sub_mul]
  rw [← Matrix.mul_assoc, interpolator_intertwine M ω N η P hM hω,
    Matrix.mul_assoc, hA, ← Matrix.mul_assoc,
    interpolator_intertwine M ω N η P hM hω, hAx]

/-- Similarity preserves the full characteristic polynomial, before removing
exactly one forced zero. -/
theorem quotientOperator_charpoly (M ω A N η B : AssemblyMatrix)
    (P : AssemblyMatrixˣ) (hM : P.val * M = N * P.val)
    (hω : ω = P.val.transpose * η * P.val) (hA : P.val * A = B * P.val)
    (u x : AssemblyVector) :
    (quotientOperator N η B (P.val.mulVec u) (P.val.mulVec x)).charpoly =
      (quotientOperator M ω A u x).charpoly :=
  C2SpectralOpen.charpoly_of_intertwine _ _ P
    (quotientOperator_intertwine M ω A N η B P hM hω hA u x)

/-- The quotient cubic is simple in either coordinate system simultaneously. -/
theorem cubicSimple_transport (M ω A N η B : AssemblyMatrix)
    (P : AssemblyMatrixˣ) (hM : P.val * M = N * P.val)
    (hω : ω = P.val.transpose * η * P.val) (hA : P.val * A = B * P.val)
    (u x : AssemblyVector) :
    CubicSimple N η B (P.val.mulVec u) (P.val.mulVec x) ↔
      CubicSimple M ω A u x := by
  unfold CubicSimple
  rw [quotientOperator_charpoly M ω A N η B P hM hω hA]

/-- Persistence is invariant under simultaneous similarity and congruence.
The quantifier ranges over all perturbing vectors in either basis. -/
theorem persistentCollision_transport (M ω A N η B : AssemblyMatrix)
    (P : AssemblyMatrixˣ) (hM : P.val * M = N * P.val)
    (hω : ω = P.val.transpose * η * P.val) (hA : P.val * A = B * P.val)
    (x : AssemblyVector) :
    PersistentCollision N η B (P.val.mulVec x) ↔ PersistentCollision M ω A x := by
  constructor
  · intro H u hu hs
    exact H (P.val.mulVec u)
      ((C2SpectralOpen.spectralAt_transport M ω N η P hM hω u x).mpr hu)
      ((cubicSimple_transport M ω A N η B P hM hω hA u x).mpr hs)
  · intro H v hv hs
    obtain ⟨u, rfl⟩ : ∃ u, P.val.mulVec u = v :=
      ⟨P.inv.mulVec v, by rw [Matrix.mulVec_mulVec, P.val_inv, Matrix.one_mulVec]⟩
    exact H u ((C2SpectralOpen.spectralAt_transport M ω N η P hM hω u x).mp hv)
      ((cubicSimple_transport M ω A N η B P hM hω hA u x).mp hs)

open UpperBound.Step2Cyclic
open C3Persistence.CyclicAlgebra

/-- A cyclic vector remains cyclic under an invertible intertwiner. -/
theorem cyclicVector_transport (M N : AssemblyMatrix) (P : AssemblyMatrixˣ)
    (hM : P.val * M = N * P.val) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) : AssemblyCyclicVector N (P.val.mulVec x) := by
  change LinearIndependent ℂ (krylov N (P.val.mulVec x)).col
  rw [C2SpectralOpen.krylov_of_intertwine M N P.val hM x]
  exact Matrix.linearIndependent_col_iff_isUnit.mpr
    (P.isUnit.mul (Matrix.linearIndependent_col_iff_isUnit.mp hx))

/-- Multiplication by a vector in the power basis is its companion Krylov
matrix. This identifies cyclic vectors with generators of the regular module. -/
theorem multiplication_matrix_eq_krylov (m : Polynomial ℂ) (hm : m.Monic)
    (hd : m.natDegree = 4) (x : AssemblyVector) :
    matrix m hm hd (LinearMap.mul ℂ (D m) (encode m x)) = krylov (companion m) x := by
  let H := matrix m hm hd (LinearMap.mul ℂ (D m) (encode m x))
  have hH : H * companion m = companion m * H := by
    apply Matrix.ext_iff_mulVec.mpr
    intro w
    apply encode_injective m hm hd
    simp only [← Matrix.mulVec_mulVec, H, encode_matrix, companion_represents_Lz m hm hd]
    change encode m x * (AdjoinRoot.root m * encode m w) =
      AdjoinRoot.root m * (encode m x * encode m w)
    ring
  have he : encode m (Pi.single 0 1) = 1 := by
    convert encode_one m using 1
    congr 1
    ext i
    fin_cases i <;> simp
  have hHe : H.mulVec (Pi.single 0 1) = x := by
    apply encode_injective m hm hd
    rw [encode_matrix]
    change encode m x * encode m (Pi.single 0 1) = encode m x
    rw [he, mul_one]
  have hK := C2SpectralOpen.krylov_of_intertwine (companion m) (companion m) H hH
    (Pi.single 0 1)
  rw [hHe, C2SpectralOpen.CyclicWitness.companion_krylov, Matrix.mul_one] at hK
  exact hK.symm

/-- Cyclicity of a companion vector provides the unit required by (5). -/
theorem isUnit_encode_of_cyclic (m : Polynomial ℂ) (hm : m.Monic)
    (hd : m.natDegree = 4) (x : AssemblyVector)
    (hx : AssemblyCyclicVector (companion m) x) : IsUnit (encode m x) := by
  let H := matrix m hm hd (LinearMap.mul ℂ (D m) (encode m x))
  have hH : IsUnit H := by
    change IsUnit (matrix m hm hd (LinearMap.mul ℂ (D m) (encode m x)))
    rw [multiplication_matrix_eq_krylov]
    exact Matrix.linearIndependent_col_iff_isUnit.mp hx
  obtain ⟨w, hw⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hH) (coordinates m hm 1)
  apply isUnit_iff_exists_inv.mpr
  refine ⟨encode m w, ?_⟩
  calc
    encode m x * encode m w = encode m (H.mulVec w) :=
      (encode_matrix m hm hd (LinearMap.mul ℂ (D m) (encode m x)) w).symm
    _ = 1 := by rw [hw, encode_coordinates m hm hd]

/-- Interpret an arbitrary matrix as an endomorphism of the quartic algebra. -/
def algebraOperator (m : Polynomial ℂ) (hm : m.Monic) (hd : m.natDegree = 4)
    (B : AssemblyMatrix) : D m →ₗ[ℂ] D m :=
  (coordinatesEquiv m hm hd).symm.conj (Matrix.toLin' B)

theorem matrix_algebraOperator (m : Polynomial ℂ) (hm : m.Monic)
    (hd : m.natDegree = 4) (B : AssemblyMatrix) :
    matrix m hm hd (algebraOperator m hm hd B) = B := by
  change LinearMap.toMatrix' ((coordinatesEquiv m hm hd).conj
    ((coordinatesEquiv m hm hd).symm.conj (Matrix.toLin' B))) = B
  rw [LinearEquiv.conj_conj_symm, LinearMap.toMatrix'_toLin']

/-- C2 normalizes any cyclic self-adjoint input, transporting persistence for
an entirely arbitrary second operator and fixed vector. -/
theorem exists_companion_persistence (M ω A : AssemblyMatrix)
    (hcyc : AssemblyCyclic M) (hdet : ω.det ≠ 0)
    (hself : ω * M = M.transpose * ω) (x : AssemblyVector)
    (hpersist : PersistentCollision M ω A x) :
    ∃ (P : AssemblyMatrixˣ) (B : D M.charpoly →ₗ[ℂ] D M.charpoly),
      P.val * M = companion M.charpoly * P.val ∧
      ω = P.val.transpose * C2SpectralOpen.CyclicWitness.frobeniusMatrix M.charpoly * P.val ∧
      P.val * A = matrix M.charpoly M.charpoly_monic (by simp) B * P.val ∧
      PersistentCollision (companion M.charpoly)
        (C2SpectralOpen.CyclicWitness.frobeniusMatrix M.charpoly)
        (matrix M.charpoly M.charpoly_monic (by simp) B) (P.val.mulVec x) := by
  obtain ⟨P, hM, hω⟩ := C2SpectralOpen.exists_frobenius_frame M ω hcyc hdet hself
  let B := algebraOperator M.charpoly M.charpoly_monic (by simp) (P.val * A * P.inv)
  have hA : P.val * A = matrix M.charpoly M.charpoly_monic (by simp) B * P.val := by
    rw [matrix_algebraOperator, Matrix.mul_assoc, P.inv_val, Matrix.mul_one]
  exact ⟨P, B, hM, hω, hA,
    (persistentCollision_transport M ω A _ _ _ P hM hω hA x).mpr hpersist⟩

/-- For a cyclic fixed vector the normalized vector is a unit, so the output
has exactly the algebraic type required by `auxiliary_collision`. The modulus
is the original characteristic polynomial, including all repeated factors. -/
theorem exists_unit_companion_persistence (M ω A : AssemblyMatrix)
    (hdet : ω.det ≠ 0) (hself : ω * M = M.transpose * ω)
    (x : AssemblyVector) (hx : AssemblyCyclicVector M x)
    (hpersist : PersistentCollision M ω A x) :
    ∃ (P : AssemblyMatrixˣ) (B : D M.charpoly →ₗ[ℂ] D M.charpoly)
      (y : (D M.charpoly)ˣ),
      P.val * M = companion M.charpoly * P.val ∧
      ω = P.val.transpose * C2SpectralOpen.CyclicWitness.frobeniusMatrix M.charpoly * P.val ∧
      P.val * A = matrix M.charpoly M.charpoly_monic (by simp) B * P.val ∧
      coordinates M.charpoly M.charpoly_monic y.val = P.val.mulVec x ∧
      PersistentCollision (companion M.charpoly)
        (C2SpectralOpen.CyclicWitness.frobeniusMatrix M.charpoly)
        (matrix M.charpoly M.charpoly_monic (by simp) B)
        (coordinates M.charpoly M.charpoly_monic y.val) := by
  obtain ⟨P, B, hM, hω, hA, hp⟩ :=
    exists_companion_persistence M ω A ⟨x, hx⟩ hdet hself x hpersist
  obtain ⟨y, hy⟩ := isUnit_encode_of_cyclic M.charpoly M.charpoly_monic (by simp)
    (P.val.mulVec x) (cyclicVector_transport M _ P hM x hx)
  have hcoords : coordinates M.charpoly M.charpoly_monic y.val = P.val.mulVec x := by
    rw [hy, coordinates_encode M.charpoly M.charpoly_monic (by simp)]
  refine ⟨P, B, y, hM, hω, hA, hcoords, ?_⟩
  rwa [hcoords]

/-- A supplied companion frame identifies persistence with the actual algebra
endomorphism, rather than merely with an unnamed similar matrix. -/
theorem companion_persistence_of_frame (M ω A : AssemblyMatrix)
    (m : Polynomial ℂ) (hm : m.Monic) (hd : m.natDegree = 4)
    (P : AssemblyMatrixˣ) (hM : P.val * M = companion m * P.val)
    (hω : ω = P.val.transpose * C2SpectralOpen.CyclicWitness.frobeniusMatrix m * P.val)
    (B : D m →ₗ[ℂ] D m) (hA : P.val * A = matrix m hm hd B * P.val)
    (x : AssemblyVector) (y : D m) (hy : coordinates m hm y = P.val.mulVec x) :
    PersistentCollision (companion m) (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
      (matrix m hm hd B) (coordinates m hm y) ↔ PersistentCollision M ω A x := by
  rw [hy]
  exact persistentCollision_transport M ω A _ _ _ P hM hω hA x

/-- A unit has nonzero coordinates in the quartic power basis. -/
theorem unit_coordinates_ne_zero (m : Polynomial ℂ) (hm : m.Monic)
    (hd : m.natDegree = 4) (x : (D m)ˣ) : coordinates m hm x.val ≠ 0 := by
  let : Nontrivial (D m) := (AdjoinRoot.nontrivial_iff_of_monic hm).mpr (by
    rw [Polynomial.degree_eq_natDegree hm.ne_zero, hd]
    norm_num)
  intro hz
  apply Units.ne_zero x
  have he := congrArg (encode m) hz
  simpa only [encode_coordinates m hm hd, encode_zero] using he

/-- Direct bridge from original coordinates to every auxiliary fiber. The
fixed quotient chart is supplied by `kernel_chart`; only the rescaled Krylov
denominator condition remains for the separate invertibility argument. -/
theorem auxiliary_collision_of_frame (M ω A : AssemblyMatrix)
    (m : Polynomial ℂ) (hm : m.Monic) (hd : m.natDegree = 4)
    (P : AssemblyMatrixˣ) (hM : P.val * M = companion m * P.val)
    (hω : ω = P.val.transpose * C2SpectralOpen.CyclicWitness.frobeniusMatrix m * P.val)
    (B : D m →ₗ[ℂ] D m) (hA : P.val * A = matrix m hm hd B * P.val)
    (x : AssemblyVector) (y u : (D m)ˣ)
    (hy : coordinates m hm y.val = P.val.mulVec x)
    (hpersist : PersistentCollision M ω A x)
    (hK : ∀ a : ℂ, a ≠ 0 →
      (krylov (matrixF m hm (a • u.val)) (coordinates m hm (a • u.val))).det ≠ 0) :
    ∀ c : ℂ,
      ¬ (matrix m hm hd (T m hm hd u.val (auxiliaryF m hm u c) B y.val)).charpoly.divX.Separable := by
  have hp := (companion_persistence_of_frame M ω A m hm hd P hM hω B hA
    x y.val hy).mpr hpersist
  obtain ⟨E, hE⟩ := C3Persistence.kernel_chart (coordinates m hm y.val)
    (unit_coordinates_ne_zero m hm hd y)
  exact auxiliary_collision m hm hd B y u hp E hE hK

/-- The leading operator in equation (7) also inherits collision directly
from persistence in the original basis. -/
theorem auxiliary_leading_collision_of_frame (M ω A : AssemblyMatrix)
    (m : Polynomial ℂ) (hm : m.Monic) (hd : m.natDegree = 4)
    (P : AssemblyMatrixˣ) (hM : P.val * M = companion m * P.val)
    (hω : ω = P.val.transpose * C2SpectralOpen.CyclicWitness.frobeniusMatrix m * P.val)
    (B : D m →ₗ[ℂ] D m) (hA : P.val * A = matrix m hm hd B * P.val)
    (x : AssemblyVector) (y u : (D m)ˣ)
    (hy : coordinates m hm y.val = P.val.mulVec x)
    (hpersist : PersistentCollision M ω A x)
    (hK : ∀ a : ℂ, a ≠ 0 →
      (krylov (matrixF m hm (a • u.val)) (coordinates m hm (a • u.val))).det ≠ 0) :
    ¬ (matrix m hm hd
      ((LinearMap.mul ℂ (D m) (y.val * u.inv)).comp (difference m B y))).charpoly.divX.Separable := by
  have hp := (companion_persistence_of_frame M ω A m hm hd P hM hω B hA
    x y.val hy).mpr hpersist
  obtain ⟨E, hE⟩ := C3Persistence.kernel_chart (coordinates m hm y.val)
    (unit_coordinates_ne_zero m hm hd y)
  exact auxiliary_leading_collision m hm hd B y u hp E hE hK

end Maxrank444.C3CompanionTransport
