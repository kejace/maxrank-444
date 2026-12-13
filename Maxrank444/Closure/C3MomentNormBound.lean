module

public import Maxrank444.Closure.C3Inversion
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The common divisor of translated inverse numerators divides the norm

The definitions below agree with `C3MomentNormSymmetry`, which is developed
independently. No reducedness assumption on the quartic algebra is needed.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3MomentNormBound

open Polynomial UpperBound.Step2Cyclic C3RankThree
open scoped BigOperators Classical

variable {K : Type*} [Field K]

/-- The scalar inverse numerator, defined even at nonunits. -/
def scalarNumerator (m : K[X]) (l : D m →ₗ[K] K) : MvPolynomial (Fin 4) K :=
  ∑ i : Fin 4, (universalMultiplier m).adjugate i 0 *
    MvPolynomial.C (l (AdjoinRoot.root m ^ i.val))

/-- Precomposition by multiplication in the quartic algebra. -/
def translateFunctional (m : K[X]) (l : D m →ₗ[K] K) (y : D m) :
    D m →ₗ[K] K :=
  l.comp (LinearMap.mul K (D m) y)

@[simp] theorem translateFunctional_apply (m : K[X]) (l : D m →ₗ[K] K)
    (y u : D m) : translateFunctional m l y u = l (y * u) := rfl

/-- A functional evaluated on the power-coordinate encoding. -/
theorem linear_encode (m : K[X]) (l : D m →ₗ[K] K) (s : Fin 4 → K) :
    l (encode m s) = ∑ i : Fin 4, s i * l (AdjoinRoot.root m ^ i.val) := by
  simp [encode, ofFn_eq_sum_monomial, ← C_mul_X_pow_eq_monomial,
    AdjoinRoot.mk_X, ← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def]

/-- Encoding commutes with finite sums in the power coordinates. -/
theorem encode_sum {ι : Type*} (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (s : Finset ι) (v : ι → Fin 4 → K) :
    encode m (∑ i ∈ s, v i) = ∑ i ∈ s, encode m (v i) :=
  map_sum (coordinatesEquiv m hm hd).symm.toLinearMap v s

/-- The multiplier action written as a sum of powers in the quotient algebra. -/
theorem encode_multiplier_sum (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (s w : Fin 4 → K) :
    encode m ((∑ i : Fin 4, s i • companion m ^ i.val).mulVec w) =
      ∑ i : Fin 4, s i • (AdjoinRoot.root m ^ i.val * encode m w) := by
  simp only [Matrix.sum_mulVec, encode_sum m hm hd, Matrix.smul_mulVec,
    encode_smul, C3Inversion.encode_power_action m hm hd]

/-- Specialization of a numerator is the functional on the adjugate column. -/
theorem eval_scalarNumerator (m : K[X]) (l : D m →ₗ[K] K) (s : Fin 4 → K) :
    MvPolynomial.eval s (scalarNumerator m l) =
      l (encode m (fun i ↦
        ((MvPolynomial.eval s).mapMatrix (universalMultiplier m)).adjugate i 0)) := by
  rw [← RingHom.map_adjugate]
  simp [scalarNumerator, linear_encode, RingHom.mapMatrix_apply, Matrix.map_apply]

/-- The first adjugate column solves multiplication by the determinant. -/
theorem mul_adjugate_column {R : Type*} [CommRing R]
    (A : Matrix (Fin 4) (Fin 4) R) :
    A.mulVec (fun i ↦ A.adjugate i 0) = A.det • (Pi.single 0 1 : Fin 4 → R) := by
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply,
    funext_iff]
    using congrArg (fun B : Matrix (Fin 4) (Fin 4) R ↦ fun i ↦ B i 0)
      (Matrix.mul_adjugate A)

/-- The adjugate equation in the quartic algebra, in power coordinates. -/
theorem encoded_adjugate_identity (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (s : Fin 4 → K) :
    (∑ i : Fin 4, s i • (AdjoinRoot.root m ^ i.val *
      encode m (fun j ↦ (∑ k : Fin 4, s k • companion m ^ k.val).adjugate j 0))) =
      (∑ k : Fin 4, s k • companion m ^ k.val).det • (1 : D m) := by
  simpa only [encode_multiplier_sum m hm hd, encode_smul,
    C3Inversion.encode_single_power, Fin.val_zero, pow_zero]
    using congrArg (encode m)
      (mul_adjugate_column (∑ k : Fin 4, s k • companion m ^ k.val))

/-- Applying a translated functional to the adjugate equation. -/
theorem scalar_adjugate_identity (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (l : D m →ₗ[K] K) (y : D m) (s : Fin 4 → K) :
    (∑ i : Fin 4, s i * l ((y * AdjoinRoot.root m ^ i.val) *
      encode m (fun j ↦ (∑ k : Fin 4, s k • companion m ^ k.val).adjugate j 0))) =
      (∑ k : Fin 4, s k • companion m ^ k.val).det * l y := by
  simpa only [map_sum, map_smul, translateFunctional_apply, smul_eq_mul,
    mul_one, mul_assoc] using congrArg (translateFunctional m l y)
      (encoded_adjugate_identity m hm hd s)

/-- The weighted translated numerators recover the norm times `l y`. -/
theorem weighted_translated_numerators [Infinite K] (m : K[X]) (hm : m.Monic)
    (hd : m.natDegree = 4) (l : D m →ₗ[K] K) (y : D m) :
    (∑ i : Fin 4, MvPolynomial.X i *
      scalarNumerator m (translateFunctional m l (y * AdjoinRoot.root m ^ i.val))) =
      (universalMultiplier m).det * MvPolynomial.C (l y) := by
  refine MvPolynomial.funext (fun s ↦ ?_)
  simpa only [map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
    eval_scalarNumerator, translateFunctional_apply, RingHom.map_det,
    eval_universalMultiplier] using scalar_adjugate_identity m hm hd l y s

/-- Every common divisor of all translates of a nonzero functional's
inverse numerator divides the norm. In particular this applies over `ℂ`. -/
theorem common_divisor_dvd_norm [Infinite K] (m : K[X]) (hm : m.Monic)
    (hd : m.natDegree = 4) (l : D m →ₗ[K] K) (hl : l ≠ 0)
    (P : MvPolynomial (Fin 4) K)
    (hdiv : ∀ y : D m, P ∣ scalarNumerator m (translateFunctional m l y)) :
    P ∣ (universalMultiplier m).det := by
  exact Exists.elim
    (show ∃ y : D m, l y ≠ 0 from
      not_forall.mp (fun hz : ∀ y : D m, l y = 0 ↦ hl (LinearMap.ext hz)))
    (fun y hy ↦
      (IsUnit.dvd_mul_right ((isUnit_iff_ne_zero.mpr hy).map
        (MvPolynomial.C : K →+* MvPolynomial (Fin 4) K))).mp
        ((weighted_translated_numerators m hm hd l y) ▸
          Finset.dvd_sum (fun i _ ↦ dvd_mul_of_dvd_right
            (hdiv (y * AdjoinRoot.root m ^ i.val)) (MvPolynomial.X i))))

/-- Every entry of the universal multiplier is homogeneous linear. -/
theorem universalMultiplier_entry_homogeneous (m : K[X]) (i j : Fin 4) :
    (universalMultiplier m i j).IsHomogeneous 1 := by
  simpa only [universalMultiplier, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, RingHom.mapMatrix_apply, Matrix.map_apply] using
    MvPolynomial.IsHomogeneous.sum Finset.univ
      (fun t : Fin 4 ↦ MvPolynomial.X t *
        MvPolynomial.C ((companion m ^ t.val) i j)) 1
      (fun t _ ↦ (MvPolynomial.isHomogeneous_X K t).mul
        (MvPolynomial.isHomogeneous_C (Fin 4) ((companion m ^ t.val) i j)))

private theorem det_homogeneous_of_entries {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin 4) K))
    (hA : ∀ i j, (A i j).IsHomogeneous 1) : A.det.IsHomogeneous n := by
  simpa [Matrix.det_apply'] using
    MvPolynomial.IsHomogeneous.sum Finset.univ
      (fun σ : Equiv.Perm (Fin n) ↦
        MvPolynomial.C (((Equiv.Perm.sign σ : ℤ) : K)) * ∏ i, A (σ i) i)
      (∑ _i : Fin n, (1 : ℕ))
      (fun σ _ ↦
        (MvPolynomial.IsHomogeneous.prod Finset.univ (fun i ↦ A (σ i) i)
          (fun _ ↦ 1) (fun i _ ↦ hA (σ i) i)).C_mul
            (((Equiv.Perm.sign σ : ℤ) : K)))

/-- Each cofactor of the universal multiplier is homogeneous cubic. -/
theorem adjugate_entry_homogeneous (m : K[X]) (i j : Fin 4) :
    ((universalMultiplier m).adjugate i j).IsHomogeneous 3 := by
  simpa only [Matrix.adjugate_fin_succ_eq_det_submatrix, map_pow, map_neg, map_one]
    using
      (det_homogeneous_of_entries
        ((universalMultiplier m).submatrix j.succAbove i.succAbove)
        (fun a b ↦ universalMultiplier_entry_homogeneous m (j.succAbove a)
          (i.succAbove b))).C_mul ((-1 : K) ^ (j + i : ℕ))

/-- Scalar inverse numerators are homogeneous of degree three, including
when the functional or its numerator is zero. -/
theorem scalarNumerator_homogeneous (m : K[X]) (l : D m →ₗ[K] K) :
    (scalarNumerator m l).IsHomogeneous 3 := by
  exact MvPolynomial.IsHomogeneous.sum Finset.univ _ 3
    (fun i _ ↦ (adjugate_entry_homogeneous m i 0).mul
      (MvPolynomial.isHomogeneous_C (Fin 4) (l (AdjoinRoot.root m ^ i.val))))

end Maxrank444.C3MomentNormBound
