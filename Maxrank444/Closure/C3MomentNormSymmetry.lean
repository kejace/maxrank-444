module

public import Maxrank444.Closure.C3Inversion
public import Maxrank444.Closure.C3RestrictedIndependence

/-!
# Unit symmetry of scalar inverse numerators

The adjugate defines the scalar inverse numerator on all power coordinates,
including nonunits. Multiplication by a unit preserves each power of a root
hyperplane as a divisor. Linearity then extends this symmetry to arbitrary
multipliers in the quartic algebra, including nonreduced algebras.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3MomentNormSymmetry

open Polynomial UpperBound.Step2Cyclic C3RankThree
open scoped BigOperators Classical

variable {K : Type*} [Field K]

/-- Multiplication in power coordinates. -/
def multiplicationMatrix (m : K[X]) (hm : m.Monic) (y : D m) :
    Matrix (Fin 4) (Fin 4) K :=
  ∑ i : Fin 4, coordinates m hm y i • companion m ^ i.val

/-- The polynomial `det(L_u) l(u⁻¹)`, defined by the adjugate at every `u`. -/
def scalarNumerator (m : K[X]) (l : D m →ₗ[K] K) : MvPolynomial (Fin 4) K :=
  ∑ i : Fin 4, (universalMultiplier m).adjugate i 0 *
    MvPolynomial.C (l (AdjoinRoot.root m ^ i.val))

/-- Precomposition of a scalar functional by multiplication by `y`. -/
def translateFunctional (m : K[X]) (l : D m →ₗ[K] K) (y : D m) :
    D m →ₗ[K] K :=
  l.comp (LinearMap.mul K (D m) y)

@[simp] theorem translateFunctional_apply (m : K[X]) (l : D m →ₗ[K] K)
    (y u : D m) : translateFunctional m l y u = l (y * u) := rfl

/-- Polynomial substitution induced by multiplication by `y`. -/
def multiplicationSubstitution (m : K[X]) (hm : m.Monic) (y : D m) :
    MvPolynomial (Fin 4) K →+* MvPolynomial (Fin 4) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i ↦
    ∑ k : Fin 4, MvPolynomial.C (multiplicationMatrix m hm y i k) * MvPolynomial.X k)

/-- Applying a functional to an encoded vector is its power-basis expansion. -/
theorem linear_encode (m : K[X]) (l : D m →ₗ[K] K) (s : Fin 4 → K) :
    l (encode m s) = ∑ i : Fin 4, s i * l (AdjoinRoot.root m ^ i.val) := by
  simp [encode, ofFn_eq_sum_monomial, ← C_mul_X_pow_eq_monomial,
    AdjoinRoot.mk_X, ← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def]

theorem encode_sum {ι : Type*} (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (s : Finset ι) (v : ι → Fin 4 → K) :
    encode m (∑ i ∈ s, v i) = ∑ i ∈ s, encode m (v i) :=
  map_sum (coordinatesEquiv m hm hd).symm.toLinearMap v s

theorem encode_eq_sum (m : K[X]) (s : Fin 4 → K) :
    encode m s = ∑ i : Fin 4, s i • AdjoinRoot.root m ^ i.val := by
  simp [encode, ofFn_eq_sum_monomial, ← C_mul_X_pow_eq_monomial,
    AdjoinRoot.mk_X, ← AdjoinRoot.algebraMap_eq, Algebra.smul_def]

/-- The coordinate matrix really acts by multiplication in `D m`. -/
theorem encode_multiplicationMatrix (m : K[X]) (hm : m.Monic)
    (hd : m.natDegree = 4) (y : D m) (s : Fin 4 → K) :
    encode m ((multiplicationMatrix m hm y).mulVec s) = y * encode m s := by
  simp only [multiplicationMatrix, Matrix.sum_mulVec, Matrix.smul_mulVec,
    encode_sum m hm hd, encode_smul, C3Inversion.encode_power_action m hm hd]
  simp only [← smul_mul_assoc, ← Finset.sum_mul, ← encode_eq_sum,
    encode_coordinates m hm hd]

theorem multiplicationMatrix_encode (m : K[X]) (hm : m.Monic)
    (hd : m.natDegree = 4) (s : Fin 4 → K) :
    multiplicationMatrix m hm (encode m s) = ∑ i : Fin 4, s i • companion m ^ i.val := by
  simp only [multiplicationMatrix, coordinates_encode m hm hd]

theorem multiplicationMatrix_mul (m : K[X]) (hm : m.Monic)
    (hd : m.natDegree = 4) (y z : D m) :
    multiplicationMatrix m hm (y * z) =
      multiplicationMatrix m hm y * multiplicationMatrix m hm z := by
  exact Matrix.ext_iff_mulVec.mpr (fun s ↦ encode_injective m hm hd (by
    simp only [← Matrix.mulVec_mulVec, encode_multiplicationMatrix m hm hd, mul_assoc]))

theorem multiplicationMatrix_one (m : K[X]) (hm : m.Monic)
    (hd : m.natDegree = 4) : multiplicationMatrix m hm (1 : D m) = 1 := by
  exact Matrix.ext_iff_mulVec.mpr (fun s ↦ encode_injective m hm hd (by
    simp only [encode_multiplicationMatrix m hm hd, Matrix.one_mulVec, one_mul]))

/-- The norm of a unit multiplier is nonzero. -/
theorem unit_norm_ne_zero (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (v : (D m)ˣ) : (multiplicationMatrix m hm v.val).det ≠ 0 := by
  exact left_ne_zero_of_mul_eq_one (by
    rw [← Matrix.det_mul, ← multiplicationMatrix_mul m hm hd,
      v.val_inv, multiplicationMatrix_one m hm hd, Matrix.det_one])

theorem eval_universal_adjugate (m : K[X]) (s : Fin 4 → K) (i j : Fin 4) :
    MvPolynomial.eval s ((universalMultiplier m).adjugate i j) =
      (∑ k : Fin 4, s k • companion m ^ k.val).adjugate i j := by
  exact (congrFun (congrFun
    ((MvPolynomial.eval s).map_adjugate (universalMultiplier m)) i) j).trans
      (congrArg (fun A ↦ A.adjugate i j) (eval_universalMultiplier m s))

theorem eval_scalarNumerator (m : K[X]) (l : D m →ₗ[K] K) (s : Fin 4 → K) :
    MvPolynomial.eval s (scalarNumerator m l) =
      l (encode m (fun i ↦ (∑ k : Fin 4, s k • companion m ^ k.val).adjugate i 0)) := by
  simp only [scalarNumerator, map_sum, map_mul, MvPolynomial.eval_C,
    eval_universal_adjugate, linear_encode]

theorem eval_multiplicationSubstitution (m : K[X]) (hm : m.Monic) (y : D m)
    (f : MvPolynomial (Fin 4) K) (s : Fin 4 → K) :
    MvPolynomial.eval s (multiplicationSubstitution m hm y f) =
      MvPolynomial.eval ((multiplicationMatrix m hm y).mulVec s) f := by
  exact DFunLike.congr_fun (show (MvPolynomial.eval s).comp
    (multiplicationSubstitution m hm y) =
      MvPolynomial.eval ((multiplicationMatrix m hm y).mulVec s) from by
        ext i <;> simp [multiplicationSubstitution, Matrix.mulVec, dotProduct]) f

theorem multiplicationMatrix_first_column (m : K[X]) (hm : m.Monic)
    (y : D m) (i : Fin 4) : multiplicationMatrix m hm y i 0 = coordinates m hm y i := by
  simpa [multiplicationMatrix, C3Inversion.multiplier] using
    C3Inversion.multiplier_first_column m (RingHom.id K) (coordinates m hm y) i

/-- The adjugate of a unit multiplier is its norm times the inverse multiplier. -/
theorem adjugate_unit (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (v : (D m)ˣ) :
    (multiplicationMatrix m hm v.val).adjugate =
      (multiplicationMatrix m hm v.val).det • multiplicationMatrix m hm v.inv := by
  exact ((Matrix.isUnit_iff_isUnit_det (multiplicationMatrix m hm v.val)).mpr
    (isUnit_iff_ne_zero.mpr (unit_norm_ne_zero m hm hd v))).mul_right_cancel (by
      rw [Matrix.adjugate_mul, Matrix.smul_mul,
        ← multiplicationMatrix_mul m hm hd, v.inv_val, multiplicationMatrix_one m hm hd])

theorem multiplicationMatrix_action (m : K[X]) (hm : m.Monic)
    (hd : m.natDegree = 4) (y : D m) (s : Fin 4 → K) :
    multiplicationMatrix m hm (encode m ((multiplicationMatrix m hm y).mulVec s)) =
      multiplicationMatrix m hm (encode m s) * multiplicationMatrix m hm y := by
  rw [encode_multiplicationMatrix m hm hd, mul_comm y, multiplicationMatrix_mul m hm hd]

theorem column_product {R : Type*} [CommRing R]
    (A B : Matrix (Fin 4) (Fin 4) R) :
    (fun i ↦ (A * B) i 0) = A.mulVec (fun i ↦ B i 0) := rfl

theorem column_smul {R : Type*} [CommRing R] (c : R)
    (A : Matrix (Fin 4) (Fin 4) R) :
    (fun i ↦ (c • A) i 0) = c • (fun i ↦ A i 0) := rfl

/-- Covariance of the adjugate column, valid even when `S` is singular. -/
theorem scalar_adjugate_product (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (l : D m →ₗ[K] K) (v : (D m)ˣ) (S : Matrix (Fin 4) (Fin 4) K) :
    l (encode m (fun i ↦ (S * multiplicationMatrix m hm v.val).adjugate i 0)) =
      (multiplicationMatrix m hm v.val).det *
        translateFunctional m l v.inv (encode m (fun i ↦ S.adjugate i 0)) := by
  simp only [Matrix.adjugate_mul_distrib, adjugate_unit m hm hd, Matrix.smul_mul,
    column_smul, encode_smul, map_smul, column_product,
    encode_multiplicationMatrix m hm hd, translateFunctional_apply, smul_eq_mul]

/-- Multiplication by a unit scales the scalar inverse numerator by its norm
and translates the functional by the inverse unit. -/
theorem scalarNumerator_unit_symmetry [Infinite K]
    (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (l : D m →ₗ[K] K) (v : (D m)ˣ) :
    multiplicationSubstitution m hm v.val (scalarNumerator m l) =
      MvPolynomial.C (multiplicationMatrix m hm v.val).det *
        scalarNumerator m (translateFunctional m l v.inv) := by
  exact MvPolynomial.funext (fun s ↦ by
    simpa only [eval_multiplicationSubstitution, map_mul, MvPolynomial.eval_C,
      eval_scalarNumerator, ← multiplicationMatrix_encode m hm hd,
      multiplicationMatrix_action m hm hd] using
        scalar_adjugate_product m hm hd l v (multiplicationMatrix m hm (encode m s)))

/-- On unit coordinates the polynomial is exactly `N(u) l(u⁻¹)`. -/
theorem eval_scalarNumerator_unit (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (l : D m →ₗ[K] K) (u : (D m)ˣ) :
    MvPolynomial.eval (coordinates m hm u.val) (scalarNumerator m l) =
      (multiplicationMatrix m hm u.val).det * l u.inv := by
  simp only [eval_scalarNumerator, ← multiplicationMatrix_encode m hm hd,
    encode_coordinates m hm hd, adjugate_unit m hm hd, column_smul, encode_smul,
    map_smul, smul_eq_mul, multiplicationMatrix_first_column]

/-- Evaluation of the universal norm in power coordinates. -/
theorem eval_norm (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (s : Fin 4 → K) :
    MvPolynomial.eval s (universalMultiplier m).det =
      (multiplicationMatrix m hm (encode m s)).det := by
  exact ((MvPolynomial.eval s).map_det (universalMultiplier m)).trans
    (congrArg Matrix.det ((eval_universalMultiplier m s).trans
      (multiplicationMatrix_encode m hm hd s).symm))

/-- The universal norm scales under every multiplication substitution. -/
theorem norm_symmetry [Infinite K] (m : K[X]) (hm : m.Monic)
    (hd : m.natDegree = 4) (y : D m) :
    multiplicationSubstitution m hm y (universalMultiplier m).det =
      MvPolynomial.C (multiplicationMatrix m hm y).det * (universalMultiplier m).det := by
  exact MvPolynomial.funext (fun s ↦ by
    simp only [eval_multiplicationSubstitution, map_mul, MvPolynomial.eval_C,
      eval_norm m hm hd, encode_multiplicationMatrix m hm hd,
      multiplicationMatrix_mul m hm hd, Matrix.det_mul])

/-- Evaluation at a root descends to the actual quotient algebra. -/
def rootEvaluation (m : K[X]) (θ : K) (hθ : m.eval θ = 0) : D m →+* K :=
  AdjoinRoot.lift (RingHom.id K) θ (by simpa only [eval₂_id] using hθ)

theorem eval_determinantHyperplane (m : K[X]) (θ : K) (hθ : m.eval θ = 0)
    (s : Fin 4 → K) :
    MvPolynomial.eval s (determinantHyperplane θ) = rootEvaluation m θ hθ (encode m s) := by
  simp [rootEvaluation, encode, AdjoinRoot.lift_mk,
    determinantHyperplane, ofFn_eq_sum_monomial, mul_comm]

/-- Every root hyperplane is an eigenvector of multiplication substitution. -/
theorem determinantHyperplane_symmetry [Infinite K]
    (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (θ : K) (hθ : m.eval θ = 0) (y : D m) :
    multiplicationSubstitution m hm y (determinantHyperplane θ) =
      MvPolynomial.C (rootEvaluation m θ hθ y) * determinantHyperplane θ := by
  exact MvPolynomial.funext (fun s ↦ by
    simp only [eval_multiplicationSubstitution, map_mul, MvPolynomial.eval_C,
      eval_determinantHyperplane m θ hθ, encode_multiplicationMatrix m hm hd, map_mul])

/-- Root evaluation takes every algebra unit to a nonzero scalar. -/
theorem unit_rootEvaluation_ne_zero (m : K[X]) (θ : K) (hθ : m.eval θ = 0)
    (v : (D m)ˣ) : rootEvaluation m θ hθ v.val ≠ 0 :=
  (v.isUnit.map (rootEvaluation m θ hθ)).ne_zero

/-- Every power of the root hyperplane divides its image under substitution. -/
theorem hyperplane_pow_dvd_substitution [Infinite K]
    (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (θ : K) (hθ : m.eval θ = 0) (j : ℕ) (y : D m) :
    determinantHyperplane θ ^ j ∣
      multiplicationSubstitution m hm y (determinantHyperplane θ ^ j) := by
  simpa only [map_pow, determinantHyperplane_symmetry m hm hd θ hθ y, mul_pow] using
    (dvd_mul_left (determinantHyperplane θ ^ j)
      (MvPolynomial.C (rootEvaluation m θ hθ y) ^ j))

/-- Unit symmetry transfers every root-factor multiplicity to the functional
translated by the inverse unit. The nonzero norm is cancelled exactly. -/
theorem hyperplane_pow_dvd_translate_inverse_unit [Infinite K]
    (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (θ : K) (hθ : m.eval θ = 0) (j : ℕ) (l : D m →ₗ[K] K)
    (v : (D m)ˣ) (h : determinantHyperplane θ ^ j ∣ scalarNumerator m l) :
    determinantHyperplane θ ^ j ∣ scalarNumerator m (translateFunctional m l v.inv) := by
  apply ((associated_unit_mul_left
    (scalarNumerator m (translateFunctional m l v.inv))
    (MvPolynomial.C (multiplicationMatrix m hm v.val).det)
    ((isUnit_iff_ne_zero.mpr (unit_norm_ne_zero m hm hd v)).map MvPolynomial.C)
      ).dvd_iff_dvd_right).mp
  simpa only [scalarNumerator_unit_symmetry m hm hd l v] using
    (hyperplane_pow_dvd_substitution m hm hd θ hθ j v.val).trans
      (map_dvd (multiplicationSubstitution m hm v.val) h)

/-- The same transfer, stated with multiplication by the given unit. -/
theorem hyperplane_pow_dvd_translate_unit [Infinite K]
    (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (θ : K) (hθ : m.eval θ = 0) (j : ℕ) (l : D m →ₗ[K] K)
    (v : (D m)ˣ) (h : determinantHyperplane θ ^ j ∣ scalarNumerator m l) :
    determinantHyperplane θ ^ j ∣ scalarNumerator m (translateFunctional m l v.val) :=
  hyperplane_pow_dvd_translate_inverse_unit m hm hd θ hθ j l v⁻¹ h

theorem scalarNumerator_add (m : K[X]) (l k : D m →ₗ[K] K) :
    scalarNumerator m (l + k) = scalarNumerator m l + scalarNumerator m k := by
  simp [scalarNumerator, mul_add, Finset.sum_add_distrib]

theorem translateFunctional_add (m : K[X]) (l : D m →ₗ[K] K) (y z : D m) :
    translateFunctional m l (y + z) = translateFunctional m l y + translateFunctional m l z := by
  ext u; simp [translateFunctional]

/-- In the quartic algebra every element is a sum of two actual units.
Root multiplicities impose no restriction. -/
theorem exists_sum_units [Infinite K] [IsAlgClosed K]
    (m : K[X]) (hm : m.Monic) (y : D m) :
    ∃ v w : (D m)ˣ, y = v.val + w.val := by
  exact ((C3RestrictedIndependence.eventually_unit_inverse_line m hm (1 : (D m)ˣ) y).and
    (Filter.eventually_cofinite_ne (0 : K))).exists.elim fun t ht ↦
      let hu : IsUnit (y + t • (1 : D m)) := by simpa only [inv_one, Units.val_one] using ht.1
      let hw : IsUnit (-t • (1 : D m)) := by
        simpa only [Algebra.algebraMap_eq_smul_one] using
          (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr ht.2)).map (algebraMap K (D m))
      ⟨hu.unit, hw.unit,
        ((congrArg₂ (fun a b : D m ↦ a + b) hu.unit_spec hw.unit_spec).trans
          (by simp only [neg_smul, add_neg_cancel_right])).symm⟩

/-- Cancellation of every norm-hyperplane multiplicity is preserved by
precomposition with multiplication by an arbitrary algebra element. -/
theorem hyperplane_pow_dvd_translate [Infinite K] [IsAlgClosed K]
    (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (θ : K) (hθ : m.eval θ = 0) (j : ℕ) (l : D m →ₗ[K] K)
    (y : D m) (h : determinantHyperplane θ ^ j ∣ scalarNumerator m l) :
    determinantHyperplane θ ^ j ∣ scalarNumerator m (translateFunctional m l y) := by
  exact (exists_sum_units m hm y).elim fun v hv ↦ hv.elim fun w hy ↦ by
    simpa only [hy, translateFunctional_add, scalarNumerator_add] using
      dvd_add (hyperplane_pow_dvd_translate_unit m hm hd θ hθ j l v h)
        (hyperplane_pow_dvd_translate_unit m hm hd θ hθ j l w h)

end Maxrank444.C3MomentNormSymmetry
