module

public import Maxrank444.Closure.C3RankReduction
public import Maxrank444.Closure.C2SpectralOpen
public import Maxrank444.Closure.C3CubicRegularity

/-!
# Polynomial continuation for the Step 2 collision

Helpers for §§3–6 of `docs/research/step2_c2c3_proof.md` and audit P3.
The continuation statements specify their polynomial lifts explicitly. The
cyclic-algebra statements use the actual quartic quotient, including repeated
roots of its modulus. The final two lemmas expose the quotient-chart and
rescaled-Krylov obligations.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3Persistence

open scoped BigOperators
open Step2Closure

/-- A polynomial identity on a principal open holds on all of affine space. -/
theorem polynomial_zero_on_open {σ : Type*} {P : (σ → ℂ) → Prop}
    (hP : PolynomialOpen P) (q : MvPolynomial σ ℂ)
    (hq : ∀ t, P t → MvPolynomial.eval t q = 0) : q = 0 := by
  obtain ⟨p, hp, hP⟩ := hP
  have hprod : p * q = 0 := MvPolynomial.funext (fun t ↦ by
    simp only [map_mul, map_zero]
    by_cases ht : MvPolynomial.eval t p = 0
    · exact mul_eq_zero_of_left ht _
    · exact mul_eq_zero_of_right _ (hq t (hP t ht)))
  exact (mul_eq_zero.mp hprod).resolve_left hp

/-- C2 supplies an admissible perturbation for each fixed nonzero vector. -/
theorem exists_spectral_fixed (M ω : AssemblyMatrix)
    (hcyc : AssemblyCyclic M) (hdet : ω.det ≠ 0)
    (hself : ω * M = M.transpose * ω) (x : AssemblyVector) (hx : x ≠ 0) :
    ∃ u, SpectralAt M ω u x := by
  obtain ⟨P, hPM, hωP⟩ := C2SpectralOpen.exists_frobenius_frame M ω hcyc hdet hself
  have hPx : P.val.mulVec x ≠ 0 := fun hz ↦ hx (by
    have he := congrArg P.inv.mulVec hz
    simpa only [Matrix.mulVec_mulVec, P.inv_val, Matrix.one_mulVec,
      Matrix.mulVec_zero] using he)
  obtain ⟨v, hv⟩ := C2SpectralOpen.CyclicWitness.exists_spectralAt_companion
    M.charpoly M.charpoly_monic (by simp) (P.val.mulVec x) hPx
  refine ⟨P.inv.mulVec v, ?_⟩
  apply (C2SpectralOpen.spectralAt_transport M ω _ _ P hPM hωP _ x).mp
  simpa only [Matrix.mulVec_mulVec, P.val_inv, Matrix.one_mulVec] using hv

/-- Restrict the explicit C2 polynomial to the slice where `x` is fixed. -/
theorem spectral_open_fixed (M ω : AssemblyMatrix)
    (hcyc : AssemblyCyclic M) (hdet : ω.det ≠ 0)
    (hself : ω * M = M.transpose * ω) (x : AssemblyVector) (hx : x ≠ 0) :
    PolynomialOpen (fun u ↦ SpectralAt M ω u x) := by
  let b : Fin 1 → AssemblyVector := fun _ ↦ x
  let ι : Fin 4 ⊕ Fin 1 → MvPolynomial (Fin 4) ℂ :=
    Sum.elim MvPolynomial.X (fun _ ↦ 1)
  let q := MvPolynomial.eval₂Hom MvPolynomial.C ι
    (C2SpectralOpen.spectralPolynomial M ω b)
  have he (u : AssemblyVector) :
      MvPolynomial.eval u q ≠ 0 ↔ SpectralAt M ω u x := by
    have hcomp : (MvPolynomial.eval u).comp (MvPolynomial.eval₂Hom MvPolynomial.C ι) =
        MvPolynomial.eval (Sum.elim u (fun _ : Fin 1 ↦ 1)) := by
      ext i <;> cases i <;> simp [ι]
    change ((MvPolynomial.eval u).comp
      (MvPolynomial.eval₂Hom MvPolynomial.C ι)) _ ≠ 0 ↔ _
    rw [hcomp, C2SpectralOpen.eval_spectralPolynomial_ne_zero_iff]
    simp [parameterU, parameterX, vector, b]
  obtain ⟨u, hu⟩ := exists_spectral_fixed M ω hcyc hdet hself x hx
  exact ⟨q, fun hz ↦ (he u).mpr hu (by simp [hz]), fun u hu ↦ (he u).mp hu⟩

/-- All polynomial consequences of persistence extend off the spectral chart.
`htest` is an explicit algebraic encoding of collision, rather than an extra
assumption about the spectral locus being dense. -/
theorem persistent_polynomial_identity (M ω A : AssemblyMatrix)
    (hcyc : AssemblyCyclic M) (hdet : ω.det ≠ 0)
    (hself : ω * M = M.transpose * ω) (x : AssemblyVector) (hx : x ≠ 0)
    (hpersist : PersistentCollision M ω A x) (q : MvPolynomial (Fin 4) ℂ)
    (htest : ∀ u, SpectralAt M ω u x →
      ¬ CubicSimple M ω A u x → MvPolynomial.eval u q = 0) : q = 0 :=
  polynomial_zero_on_open (spectral_open_fixed M ω hcyc hdet hself x hx) q
    (fun u hu ↦ htest u hu (hpersist u hu))

/-- A fixed-size resultant detects collision after removing exactly one zero. -/
def collisionTest {R : Type*} [CommRing R] (B : Matrix (Fin 4) (Fin 4) R) : R :=
  C3CubicRegularity.separabilityTest B.charpoly.divX 2

theorem collisionTest_eq_zero_iff (B : AssemblyMatrix) :
    collisionTest B = 0 ↔ ¬ B.charpoly.divX.Separable := by
  simpa only [collisionTest, not_not] using
    not_congr (C3CubicRegularity.separabilityTest_iff B.charpoly.divX 2
      (by simp [Polynomial.natDegree_divX_eq_natDegree_tsub_one]))

theorem map_collisionTest {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (B : Matrix (Fin 4) (Fin 4) R) :
    f (collisionTest B) = collisionTest (B.map f) := by
  rw [collisionTest, C3CubicRegularity.map_separabilityTest,
    C3CubicRegularity.map_divX, ← Matrix.charpoly_map]
  rfl

/-- Polynomial families with a collision on an open have a collision everywhere. -/
theorem polynomial_collision {σ : Type*} {P : (σ → ℂ) → Prop}
    (hP : PolynomialOpen P) (B : Matrix (Fin 4) (Fin 4) (MvPolynomial σ ℂ))
    (hB : ∀ t, P t → ¬ (B.map (MvPolynomial.eval t)).charpoly.divX.Separable) :
    ∀ t, ¬ (B.map (MvPolynomial.eval t)).charpoly.divX.Separable := by
  have hz : collisionTest B = 0 := polynomial_zero_on_open hP _ (fun t ht ↦ by
    rw [map_collisionTest]
    exact (collisionTest_eq_zero_iff _).mpr (hB t ht))
  intro t
  apply (collisionTest_eq_zero_iff _).mp
  rw [← map_collisionTest, hz, map_zero]

/-- A regular matrix agreeing with the intrinsic operator on the C2 chart
inherits persistence at its base point. The regular expression records every
inverse denominator; no assertion about an unspecified rational limit is used. -/
theorem persistent_regular_collision (M ω A : AssemblyMatrix)
    (hcyc : AssemblyCyclic M) (hdet : ω.det ≠ 0)
    (hself : ω * M = M.transpose * ω) (x : AssemblyVector) (hx : x ≠ 0)
    (hpersist : PersistentCollision M ω A x) (a : AssemblyVector)
    (B : Matrix (Fin 4) (Fin 4) (C3CubicRegularity.regularRing a))
    (hmatch : ∀ u, SpectralAt M ω u x →
      B.map (C3CubicRegularity.evaluation a u) = quotientOperator M ω A u x) :
    ¬ (B.map (C3CubicRegularity.evaluation a a)).charpoly.divX.Separable := by
  intro hsimple
  have ha : C3CubicRegularity.evaluation a a (collisionTest B) ≠ 0 := by
    rw [map_collisionTest]
    exact fun hz ↦ (collisionTest_eq_zero_iff _).mp hz hsimple
  obtain ⟨u, hspec, hu⟩ := step2_polynomialOpen_common
    (spectral_open_fixed M ω hcyc hdet hself x hx)
    (C3CubicRegularity.nonvanishing (collisionTest B).property ha)
  have he : C3CubicRegularity.evaluation a u (collisionTest B) =
      collisionTest (quotientOperator M ω A u x) := by
    rw [map_collisionTest, hmatch u hspec]
  exact hu (he.trans ((collisionTest_eq_zero_iff _).mpr (hpersist u hspec)))

/-- Persistence extends to the whole Krylov chart, allowing multiple secular
eigenvalues, vanishing normalization pairing, and noncyclic `x` for `F`. -/
theorem persistent_on_krylov_chart (M ω A : AssemblyMatrix)
    (hcyc : AssemblyCyclic M) (hdet : ω.det ≠ 0)
    (hself : ω * M = M.transpose * ω) (x : AssemblyVector) (hx : x ≠ 0)
    (hpersist : PersistentCollision M ω A x) (a : AssemblyVector)
    (ha : (krylov (secularMatrix M ω a) a).det ≠ 0) :
    ¬ CubicSimple M ω A a x := by
  open C3CubicRegularity in
    let U : Fin 4 → regularRing a := coordinate a
    let X : Fin 4 → regularRing a := fun i ↦ constant a (x i)
    let F := secularOver (constantMatrix a M) (constantMatrix a ω) U
    let K := krylovOver F U
    have hF (u : AssemblyVector) : F.map (evaluation a u) = secularMatrix M ω u := by
      rw [map_secularOver, map_constantMatrix, map_constantMatrix]
      rfl
    have hK (u : AssemblyVector) : K.map (evaluation a u) =
        krylov (secularMatrix M ω u) u := by
      rw [map_krylovOver, hF]
      rfl
    have hdetK : evaluation a a K.det ≠ 0 := by
      rw [evaluation_det, hK]
      exact ha
    let B := krylovOver F X * inverseMatrix a K hdetK * constantMatrix a A -
      krylovOver F ((constantMatrix a A).mulVec X) * inverseMatrix a K hdetK
    have hB (u : AssemblyVector) : B.map (evaluation a u) =
        quotientOperator M ω A u x := by
      dsimp only [B]
      rw [map_matrix_sub, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul,
        map_krylovOver, map_krylovOver, map_inverseMatrix, hF, hK,
        map_vectorProduct, map_constantMatrix]
      rfl
    have hc := persistent_regular_collision M ω A hcyc hdet hself x hx hpersist a B
      (fun u _ ↦ hB u)
    rw [hB] at hc
    exact hc

/-- Nonzero specializations of a polynomial suffice to determine its value at zero. -/
theorem polynomial_zero_of_nonzero_specializations (p : Polynomial ℂ)
    (hp : ∀ c : ℂ, c ≠ 0 → p.eval c = 0) : p = 0 := by
  have hprod : p * Polynomial.X = 0 := Polynomial.funext (fun c ↦ by
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_zero]
    by_cases hc : c = 0
    · simp [hc]
    · simp [hp c hc])
  exact (mul_eq_zero.mp hprod).resolve_right Polynomial.X_ne_zero

set_option maxRecDepth 2048 in
/-- Collision on a punctured polynomial family extends to its special fiber.
Here the matrices are the actual three-dimensional quotient operators. -/
theorem quotient_collision_at_zero
    (B : Matrix (Fin 3) (Fin 3) (Polynomial ℂ))
    (hB : ∀ c : ℂ, c ≠ 0 → ¬ (B.map (Polynomial.evalRingHom c)).charpoly.Separable) :
    ¬ (B.map (Polynomial.evalRingHom 0)).charpoly.Separable := by
  let p := C3CubicRegularity.separabilityTest B.charpoly 2
  have he (c : ℂ) : p.eval c = 0 ↔
      ¬ (B.map (Polynomial.evalRingHom c)).charpoly.Separable := by
    have hmap := C3CubicRegularity.map_separabilityTest
      (Polynomial.evalRingHom c) B.charpoly 2
    rw [← Matrix.charpoly_map] at hmap
    have hmap' : p.eval c = C3CubicRegularity.separabilityTest
        (B.map (Polynomial.evalRingHom c)).charpoly 2 := hmap
    rw [hmap']
    simpa only [not_not] using not_congr
      (C3CubicRegularity.separabilityTest_iff
        (B.map (Polynomial.evalRingHom c)).charpoly 2 (by simp))
  have hp : p = 0 := polynomial_zero_of_nonzero_specializations p
    (fun c hc ↦ (he c).mpr (hB c hc))
  exact (he 0).mp (by simp [hp])

/-- Taking the leading term in (7) is algebraic: reverse the affine pencil,
use nonzero scalar invariance, and specialize the resultant at zero. -/
theorem leading_quotient_collision (L T₀ : Matrix (Fin 3) (Fin 3) ℂ)
    (hcollision : ∀ c : ℂ, ¬ (c • L + T₀).charpoly.Separable) :
    ¬ L.charpoly.Separable := by
  let B : Matrix (Fin 3) (Fin 3) (Polynomial ℂ) :=
    fun i j ↦ Polynomial.C (L i j) + Polynomial.X * Polynomial.C (T₀ i j)
  have he (c : ℂ) : B.map (Polynomial.evalRingHom c) = L + c • T₀ := by
    ext i j
    change (Polynomial.C (L i j) + Polynomial.X * Polynomial.C (T₀ i j)).eval c =
      L i j + c * T₀ i j
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
  have hc : ¬ (B.map (Polynomial.evalRingHom 0)).charpoly.Separable :=
    quotient_collision_at_zero B (fun c hc ↦ by
      rw [he]
      have hs : L + c • T₀ = c • (c⁻¹ • L + T₀) := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ hc, one_smul]
      rw [hs, C3QuotientTransport.separable_smul_iff _ c hc]
      exact hcollision c⁻¹)
  simpa only [he, zero_smul, add_zero] using hc

/-- Coordinate-independent interface for (7). A quotient chart must remove
exactly one forced zero; it need not exclude a second simple zero. -/
theorem leading_collision_of_quotient_chart
    (T : ℂ → AssemblyMatrix) (L T₀ : Matrix (Fin 3) (Fin 3) ℂ)
    (hchart : ∀ c, (T c).charpoly.divX = (c • L + T₀).charpoly)
    (hcollision : ∀ c, ¬ (T c).charpoly.divX.Separable) :
    ¬ L.charpoly.Separable :=
  leading_quotient_collision L T₀ (fun c ↦ by
    rw [← hchart c]
    exact hcollision c)

/-- For an affine quotient pencil, the nonzero fibers determine the zero fiber. -/
theorem affine_quotient_collision (L T₀ : Matrix (Fin 3) (Fin 3) ℂ)
    (hcollision : ∀ c : ℂ, c ≠ 0 → ¬ (c • L + T₀).charpoly.Separable) :
    ∀ c : ℂ, ¬ (c • L + T₀).charpoly.Separable := by
  let B : Matrix (Fin 3) (Fin 3) (Polynomial ℂ) :=
    fun i j ↦ Polynomial.X * Polynomial.C (L i j) + Polynomial.C (T₀ i j)
  have he (c : ℂ) : B.map (Polynomial.evalRingHom c) = c • L + T₀ := by
    ext i j
    change (Polynomial.X * Polynomial.C (L i j) + Polynomial.C (T₀ i j)).eval c =
      c * L i j + T₀ i j
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
  have hzero := quotient_collision_at_zero B (fun c hc ↦ by
    rw [he]
    exact hcollision c hc)
  intro c
  by_cases hc : c = 0
  · subst c
    simpa only [he] using hzero
  · exact hcollision c hc

namespace CyclicAlgebra

open UpperBound.Step2Cyclic

variable (m : Polynomial ℂ) (hm : m.Monic) (hd : m.natDegree = 4)

/-- Matrices in the standard power basis of the actual quartic algebra. -/
def matrix : (D m →ₗ[ℂ] D m) →ₗ[ℂ] AssemblyMatrix :=
  LinearMap.toMatrix'.toLinearMap.comp (coordinatesEquiv m hm hd).conj.toLinearMap

theorem matrix_apply (A : D m →ₗ[ℂ] D m) (w : AssemblyVector) :
    (matrix m hm hd A).mulVec w = coordinates m hm (A (encode m w)) := by
  change (LinearMap.toMatrix' ((coordinatesEquiv m hm hd).conj A)).mulVec w = _
  rw [LinearMap.toMatrix'_mulVec]
  rfl

theorem encode_matrix (A : D m →ₗ[ℂ] D m) (w : AssemblyVector) :
    encode m ((matrix m hm hd A).mulVec w) = A (encode m w) := by
  rw [matrix_apply, encode_coordinates m hm hd]

theorem matrix_comp (A B : D m →ₗ[ℂ] D m) :
    matrix m hm hd (A.comp B) = matrix m hm hd A * matrix m hm hd B := by
  apply Matrix.ext_iff_mulVec.mpr
  intro w
  apply encode_injective m hm hd
  simp only [← Matrix.mulVec_mulVec, encode_matrix, LinearMap.comp_apply]

/-- Formula (4) commutes with the actual secular matrix when normalized. -/
theorem Jmatrix_commutes (u f y : D m)
    (hn : u * f + Q m hm u u = 1) :
    matrix m hm hd (Jmap m hm hd u f y) * matrixF m hm u =
      matrixF m hm u * matrix m hm hd (Jmap m hm hd u f y) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro w
  apply encode_injective m hm hd
  simp only [← Matrix.mulVec_mulVec, encode_matrix, matrixF_represents_F m hm hd]
  exact (F_J_commute m hm hd u f y (encode m w) hn).symm

theorem Jmatrix_apply_u (u f y : D m)
    (hn : u * f + Q m hm u u = 1) :
    (matrix m hm hd (Jmap m hm hd u f y)).mulVec (coordinates m hm u) =
      coordinates m hm y := by
  apply encode_injective m hm hd
  rw [encode_matrix, encode_coordinates m hm hd, encode_coordinates m hm hd]
  exact J_normalized_apply_u m hm u f y hn

/-- Formula (4) equals the Krylov interpolator on its invertibility chart.
This identifies the auxiliary and intrinsic constructions without eigenvectors. -/
theorem Jmatrix_interpolator (u f y : D m)
    (hn : u * f + Q m hm u u = 1)
    (hu : (krylov (matrixF m hm u) (coordinates m hm u)).det ≠ 0) :
    matrix m hm hd (Jmap m hm hd u f y) =
      interpolator (companion m) (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
        (coordinates m hm u) (coordinates m hm y) := by
  have hk : krylov (matrixF m hm u) (coordinates m hm y) =
      matrix m hm hd (Jmap m hm hd u f y) *
        krylov (matrixF m hm u) (coordinates m hm u) := by
    rw [← Jmatrix_apply_u m hm hd u f y hn]
    exact C2SpectralOpen.krylov_of_intertwine _ _ _
      (Jmatrix_commutes m hm hd u f y hn) _
  rw [interpolator, C2SpectralOpen.CyclicWitness.secularMatrix_companion m hm hd,
    hk, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hu),
    Matrix.mul_one]

/-- Equation (3) for normalized auxiliary data in the power basis. -/
theorem Tmatrix_quotientOperator (u f : D m) (A : D m →ₗ[ℂ] D m) (x : D m)
    (hn : u * f + Q m hm u u = 1)
    (hu : (krylov (matrixF m hm u) (coordinates m hm u)).det ≠ 0) :
    matrix m hm hd (T m hm hd u f A x) =
      quotientOperator (companion m) (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
        (matrix m hm hd A) (coordinates m hm u) (coordinates m hm x) := by
  have hAx : (matrix m hm hd A).mulVec (coordinates m hm x) =
      coordinates m hm (A x) := by
    rw [matrix_apply, encode_coordinates m hm hd]
  rw [T, map_sub, matrix_comp, Jmatrix_interpolator m hm hd u f x hn hu,
    Jmatrix_interpolator m hm hd u f (A x) hn hu, quotientOperator, hAx]

theorem Tmatrix_kernel (u f : D m) (A : D m →ₗ[ℂ] D m) (x : D m) :
    (matrix m hm hd (T m hm hd u f A x)).mulVec (coordinates m hm x) = 0 := by
  rw [matrix_apply, encode_coordinates m hm hd, T_apply_x m hm hd]
  exact (coordinatesEquiv m hm hd).map_zero

/-- The power-basis companion has its evident cyclic generator. -/
theorem companion_cyclic : AssemblyCyclic (companion m) := by
  refine ⟨Pi.single 0 1, ?_⟩
  change LinearIndependent ℂ (krylov (companion m) (Pi.single 0 1)).col
  apply Matrix.linearIndependent_col_iff_isUnit.mpr
  rw [C2SpectralOpen.CyclicWitness.companion_krylov]
  exact isUnit_one

/-- The normalized auxiliary operator inherits persistence throughout its
Krylov chart; no simple-spectrum or nonzero pairing assumptions remain. -/
theorem normalized_auxiliary_collision (A : D m →ₗ[ℂ] D m) (x : D m) (hx : x ≠ 0)
    (hpersist : PersistentCollision (companion m)
      (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
      (matrix m hm hd A) (coordinates m hm x))
    (u f : D m) (hn : u * f + Q m hm u u = 1)
    (hu : (krylov (matrixF m hm u) (coordinates m hm u)).det ≠ 0) :
    ¬ (matrix m hm hd (T m hm hd u f A x)).charpoly.divX.Separable := by
  have hx' : coordinates m hm x ≠ 0 := fun hz ↦ hx (by
    have he := congrArg (encode m) hz
    simpa only [encode_coordinates m hm hd, encode_zero] using he)
  have hdet : (C2SpectralOpen.CyclicWitness.frobeniusMatrix m).det ≠ 0 := by
    rw [C2SpectralOpen.CyclicWitness.frobeniusMatrix_det]
    exact one_ne_zero
  have hu' : (krylov
      (secularMatrix (companion m) (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
        (coordinates m hm u)) (coordinates m hm u)).det ≠ 0 := by
    rw [C2SpectralOpen.CyclicWitness.secularMatrix_companion m hm hd]
    exact hu
  have hc := persistent_on_krylov_chart (companion m)
    (C2SpectralOpen.CyclicWitness.frobeniusMatrix m) (matrix m hm hd A)
    (companion_cyclic m) hdet (C2SpectralOpen.CyclicWitness.frobeniusMatrix_selfAdjoint m)
    (coordinates m hm x) hx' hpersist (coordinates m hm u) hu'
  rw [Tmatrix_quotientOperator m hm hd u f A x hn hu]
  exact hc

/-- The actual locus (5), with the inverse supplied by a unit of the quartic algebra. -/
def auxiliaryF (u : (D m)ˣ) (c : ℂ) : D m :=
  u.inv * (c • (1 : D m) - Q m hm u.val u.val)

theorem auxiliary_normalization (u : (D m)ˣ) (c : ℂ) :
    u.val * auxiliaryF m hm u c + Q m hm u.val u.val = c • (1 : D m) := by
  simp [auxiliaryF, ← mul_assoc]

/-- Subtract the cyclic multiplier `(Ax)/x` from the supplied endomorphism. -/
def difference (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ) : D m →ₗ[ℂ] D m :=
  A - LinearMap.mul ℂ (D m) (A x.val * x.inv)

theorem difference_apply_x (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ) :
    difference m A x x.val = 0 := by
  simp [difference, mul_assoc]

/-- The algebraic difference is the shared canonical `cyclicDifference`
whenever the original vector is cyclic. -/
theorem matrix_difference (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ)
    (hx : AssemblyCyclicVector (companion m) (coordinates m hm x.val)) :
    matrix m hm hd (difference m A x) =
      cyclicDifference (companion m) (matrix m hm hd A) (coordinates m hm x.val) := by
  let B := LinearMap.mul ℂ (D m) (A x.val * x.inv)
  have hcomm : matrix m hm hd B * companion m = companion m * matrix m hm hd B := by
    apply Matrix.ext_iff_mulVec.mpr
    intro w
    apply encode_injective m hm hd
    simp only [← Matrix.mulVec_mulVec, encode_matrix, companion_represents_Lz m hm hd]
    change (A x.val * x.inv) * (AdjoinRoot.root m * encode m w) =
      AdjoinRoot.root m * ((A x.val * x.inv) * encode m w)
    ring
  have hBx : (matrix m hm hd B).mulVec (coordinates m hm x.val) =
      coordinates m hm (A x.val) := by
    rw [matrix_apply, encode_coordinates m hm hd]
    change coordinates m hm ((A x.val * x.inv) * x.val) = _
    rw [mul_assoc, x.inv_val, mul_one]
  have hk := C2SpectralOpen.krylov_of_intertwine (companion m) (companion m)
    (matrix m hm hd B) hcomm (coordinates m hm x.val)
  rw [hBx] at hk
  have hmult : krylov (companion m) (coordinates m hm (A x.val)) *
      (krylov (companion m) (coordinates m hm x.val))⁻¹ = matrix m hm hd B := by
    rw [hk, Matrix.mul_assoc, Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (C3RankReduction.krylov_det _ _ hx)), Matrix.mul_one]
  have hAx : (matrix m hm hd A).mulVec (coordinates m hm x.val) =
      coordinates m hm (A x.val) := by
    rw [matrix_apply, encode_coordinates m hm hd]
  rw [difference, map_sub, cyclicDifference, hAx, hmult]

/-- Exact equation (7) in the quartic algebra, before selecting a quotient chart. -/
theorem auxiliary_affine (u : (D m)ˣ) (c : ℂ)
    (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ) (w : D m) :
    T m hm hd u.val (auxiliaryF m hm u c) A x.val w =
      c • (x.val * u.inv * difference m A x w) +
        T m hm hd u.val (auxiliaryF m hm u 0) A x.val w := by
  change J m hm u.val (auxiliaryF m hm u c) x.val (A w) -
    J m hm u.val (auxiliaryF m hm u c) (A x.val) w =
      c • (x.val * u.inv * (A w - (A x.val * x.inv) * w)) +
        (J m hm u.val (auxiliaryF m hm u 0) x.val (A w) -
          J m hm u.val (auxiliaryF m hm u 0) (A x.val) w)
  simp only [J, auxiliaryF, Algebra.smul_def, map_zero]
  have hx := x.val_inv
  linear_combination (algebraMap ℂ (D m) c) * u.inv * A x.val * w * hx

/-- Matrix version of (7), with the leading multiplier `L_(x/u)` explicit. -/
theorem auxiliary_matrix_affine (u : (D m)ˣ) (c : ℂ)
    (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ) :
    matrix m hm hd (T m hm hd u.val (auxiliaryF m hm u c) A x.val) =
      c • matrix m hm hd
        ((LinearMap.mul ℂ (D m) (x.val * u.inv)).comp (difference m A x)) +
      matrix m hm hd (T m hm hd u.val (auxiliaryF m hm u 0) A x.val) := by
  rw [← map_smul, ← map_add]
  congr 1
  ext w
  exact auxiliary_affine m hm hd u c A x w

/-- The auxiliary family has the same right kernel even at `c = 0`. -/
theorem auxiliary_right_kernel (u : (D m)ˣ) (c : ℂ)
    (A : D m →ₗ[ℂ] D m) (x : D m) :
    T m hm hd u.val (auxiliaryF m hm u c) A x x = 0 :=
  T_apply_x m hm hd _ _ A x

/-- The supplied skew-kernel equation gives the left kernel on all of (5). -/
theorem auxiliary_left_kernel (u : (D m)ˣ) (c : ℂ)
    (A : D m →ₗ[ℂ] D m) (x : D m)
    (hx : ∀ w, pairing m hm x (A w) = pairing m hm (A x) w) (w : D m) :
    pairing m hm u.val (T m hm hd u.val (auxiliaryF m hm u c) A x w) = 0 :=
  T_left_kernel m hm hd _ _ A x c (auxiliary_normalization m hm u c) hx w

include hd in
/-- Homogeneity used to normalize the nonzero fibers of (5). -/
theorem J_rescale (u f y w : D m) (a : ℂ) :
    J m hm (a • u) (a • f) y w = a • J m hm u f y w := by
  simp only [J, Q_smul_left m hm hd]
  simp only [Algebra.smul_def]
  ring

theorem T_rescale (u f : D m) (A : D m →ₗ[ℂ] D m) (x : D m) (a : ℂ) :
    T m hm hd (a • u) (a • f) A x = a • T m hm hd u f A x := by
  ext w
  change J m hm (a • u) (a • f) x (A w) -
    J m hm (a • u) (a • f) (A x) w =
      a • (J m hm u f x (A w) - J m hm u f (A x) w)
  rw [J_rescale m hm hd, J_rescale m hm hd, smul_sub]

include hd in
/-- Both auxiliary parameters scale together, so the scalar in (5) scales
quadratically. This includes the normalization of every nonzero `c` fiber. -/
theorem normalization_rescale (u f : D m) (a c : ℂ)
    (hn : u * f + Q m hm u u = c • (1 : D m)) :
    (a • u) * (a • f) + Q m hm (a • u) (a • u) =
      (a ^ 2 * c) • (1 : D m) := by
  simp only [Q_smul_left m hm hd, Q_smul_right m hm hd]
  calc
    _ = (a ^ 2) • (u * f + Q m hm u u) := by
      simp only [Algebra.smul_def, map_pow]
      ring
    _ = _ := by rw [hn, smul_smul]

include hd in
theorem exists_normalized_rescaling (u f : D m) (c : ℂ) (hc : c ≠ 0)
    (hn : u * f + Q m hm u u = c • (1 : D m)) :
    ∃ a : ℂ, a ≠ 0 ∧ (a • u) * (a • f) + Q m hm (a • u) (a • u) = 1 := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ (n := 2) (by decide)
  have hane : a ≠ 0 := fun hz ↦ (inv_ne_zero hc) (by simpa [hz] using ha.symm)
  refine ⟨a, hane, ?_⟩
  rw [normalization_rescale m hm hd u f a c hn, ha, inv_mul_cancel₀ hc, one_smul]

/-- Persistence on every fiber of (5), with the two matrix-chart obligations
stated explicitly. `E` is any fixed linear quotient chart removing the line
spanned by `x`. `hK` records the Krylov denominators at nonzero rescalings of
`u`, rather than assuming generic admissibility along this particular line. -/
theorem auxiliary_collision (A : D m →ₗ[ℂ] D m) (x u : (D m)ˣ)
    (hpersist : PersistentCollision (companion m)
      (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
      (matrix m hm hd A) (coordinates m hm x.val))
    (E : AssemblyMatrix →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ)
    (hchart : ∀ B : AssemblyMatrix, B.mulVec (coordinates m hm x.val) = 0 →
      B.charpoly.divX = (E B).charpoly)
    (hK : ∀ a : ℂ, a ≠ 0 →
      (krylov (matrixF m hm (a • u.val)) (coordinates m hm (a • u.val))).det ≠ 0) :
    ∀ c : ℂ,
      ¬ (matrix m hm hd (T m hm hd u.val (auxiliaryF m hm u c) A x.val)).charpoly.divX.Separable := by
  let : Nontrivial (D m) := (AdjoinRoot.nontrivial_iff_of_monic hm).mpr (by
    rw [Polynomial.degree_eq_natDegree hm.ne_zero, hd]
    norm_num)
  let L := matrix m hm hd
    ((LinearMap.mul ℂ (D m) (x.val * u.inv)).comp (difference m A x))
  let T₀ := matrix m hm hd (T m hm hd u.val (auxiliaryF m hm u 0) A x.val)
  have hquot (c : ℂ) :
      (matrix m hm hd (T m hm hd u.val (auxiliaryF m hm u c) A x.val)).charpoly.divX =
        (c • E L + E T₀).charpoly := by
    rw [hchart _ (Tmatrix_kernel m hm hd _ _ A x.val),
      auxiliary_matrix_affine m hm hd u c A x, map_add, map_smul]
  have hnonzero (c : ℂ) (hc : c ≠ 0) : ¬ (c • E L + E T₀).charpoly.Separable := by
    let f := auxiliaryF m hm u c
    have hn : u.val * f + Q m hm u.val u.val = c • (1 : D m) :=
      auxiliary_normalization m hm u c
    obtain ⟨a, ha, hnormal⟩ := exists_normalized_rescaling m hm hd u.val f c hc hn
    have hcollision := normalized_auxiliary_collision m hm hd A x.val
      (Units.ne_zero x) hpersist (a • u.val) (a • f) hnormal (hK a ha)
    have hscaled : matrix m hm hd (T m hm hd (a • u.val) (a • f) A x.val) =
        a • matrix m hm hd (T m hm hd u.val f A x.val) := by
      rw [T_rescale m hm hd, map_smul]
    rw [hchart _ (Tmatrix_kernel m hm hd _ _ A x.val), hscaled, map_smul,
      C3QuotientTransport.separable_smul_iff _ a ha] at hcollision
    have hE : E (matrix m hm hd (T m hm hd u.val f A x.val)) =
        c • E L + E T₀ := by
      rw [auxiliary_matrix_affine m hm hd u c A x, map_add, map_smul]
    rwa [hE] at hcollision
  intro c
  rw [hquot]
  exact affine_quotient_collision (E L) (E T₀) hnonzero c

/-- The leading operator in (7), `L_(x/u) G`, has a colliding quotient cubic.
The chart and denominator hypotheses are the same as in `auxiliary_collision`. -/
theorem auxiliary_leading_collision (A : D m →ₗ[ℂ] D m) (x u : (D m)ˣ)
    (hpersist : PersistentCollision (companion m)
      (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
      (matrix m hm hd A) (coordinates m hm x.val))
    (E : AssemblyMatrix →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ)
    (hchart : ∀ B : AssemblyMatrix, B.mulVec (coordinates m hm x.val) = 0 →
      B.charpoly.divX = (E B).charpoly)
    (hK : ∀ a : ℂ, a ≠ 0 →
      (krylov (matrixF m hm (a • u.val)) (coordinates m hm (a • u.val))).det ≠ 0) :
    ¬ (matrix m hm hd
      ((LinearMap.mul ℂ (D m) (x.val * u.inv)).comp (difference m A x))).charpoly.divX.Separable := by
  let L := matrix m hm hd
    ((LinearMap.mul ℂ (D m) (x.val * u.inv)).comp (difference m A x))
  let T₀ := matrix m hm hd (T m hm hd u.val (auxiliaryF m hm u 0) A x.val)
  have hL : L.mulVec (coordinates m hm x.val) = 0 := by
    rw [matrix_apply, encode_coordinates m hm hd]
    change coordinates m hm ((x.val * u.inv) * difference m A x x.val) = 0
    rw [difference_apply_x, mul_zero]
    exact (coordinatesEquiv m hm hd).map_zero
  rw [hchart L hL]
  apply leading_quotient_collision (E L) (E T₀)
  intro c
  have hc := auxiliary_collision m hm hd A x u hpersist E hchart hK c
  rw [hchart _ (Tmatrix_kernel m hm hd _ _ A x.val),
    auxiliary_matrix_affine m hm hd u c A x, map_add, map_smul] at hc
  exact hc

end CyclicAlgebra

end Maxrank444.C3Persistence
