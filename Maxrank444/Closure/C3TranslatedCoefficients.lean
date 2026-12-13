module

public import Maxrank444.Closure.C3DifferenceTransport
public import Maxrank444.Closure.C3AffineRankOne

/-!
# Translation of canonical coefficients and rank-one differences

The algebra equivalence and its root formula are inputs. No spectral or
persistence transport is required: the multiplier is represented by `(Ax)/x`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3TranslatedCoefficients

open Polynomial Step2Closure UpperBound.Step2Cyclic
open C3Persistence.CyclicAlgebra

variable (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)

/-- The Krylov matrix at an algebra element is its multiplication matrix. -/
theorem krylov_eq_mul (w : D m) :
    krylov (companion m) (coordinates m hm w) =
      matrix m hm hd (LinearMap.mul ℂ (D m) w) := by
  have hcomm : matrix m hm hd (LinearMap.mul ℂ (D m) w) * companion m =
      companion m * matrix m hm hd (LinearMap.mul ℂ (D m) w) := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    apply encode_injective m hm hd
    simp only [← Matrix.mulVec_mulVec, encode_matrix, companion_represents_Lz m hm hd]
    change w * (AdjoinRoot.root m * encode m v) =
      AdjoinRoot.root m * (w * encode m v)
    ring
  exact
    let he : (Pi.single (0 : Fin 4) (1 : ℂ)) = ![1, 0, 0, 0] := by
      ext i
      fin_cases i <;> rfl
    let hB : (matrix m hm hd (LinearMap.mul ℂ (D m) w)).mulVec
        (Pi.single 0 1) = coordinates m hm w := by
      rw [matrix_apply, he]
      change coordinates m hm (w * encode m ![1, 0, 0, 0]) = _
      rw [encode_one, mul_one]
    by simpa only [hB, C2SpectralOpen.CyclicWitness.companion_krylov, Matrix.mul_one]
      using C2SpectralOpen.krylov_of_intertwine (companion m) (companion m)
        (matrix m hm hd (LinearMap.mul ℂ (D m) w)) hcomm (Pi.single 0 1)

/-- The canonical coefficients are the coefficients of the reduced quotient
`(Ax)/x`, rather than coefficients in a chosen spectral decomposition. -/
theorem coefficients_eq_coordinates (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ) :
    C3AffineRankOne.coefficients m hm hd A x.val =
      coordinates m hm (A x.val * x.inv) := by
  exact
    let hmul : (krylov (companion m) (coordinates m hm x.val)).mulVec
        (coordinates m hm (A x.val * x.inv)) =
          (matrix m hm hd A).mulVec (coordinates m hm x.val) := by
      rw [krylov_eq_mul m hm hd, matrix_apply, matrix_apply,
        encode_coordinates m hm hd, encode_coordinates m hm hd]
      congr 1
      change x.val * (A x.val * x.inv) = A x.val
      calc
        _ = (x.val * x.inv) * A x.val := by ring
        _ = A x.val := by rw [x.val_inv, one_mul]
    by
      unfold C3AffineRankOne.coefficients
      rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
        (isUnit_iff_ne_zero.mpr (C3RankReduction.krylov_det _ _
          (C3RescaledKrylov.companion_unit_cyclic m hm hd x))), Matrix.one_mulVec]

include hd in
/-- Vanishing higher coordinates gives an actual affine representative. -/
theorem representative_affine (w : D m)
    (h₂ : coordinates m hm w 2 = 0) (h₃ : coordinates m hm w 3 = 0) :
    representative m hm w =
      C (coordinates m hm w 0) + C (coordinates m hm w 1) * X := by
  exact
    let h : representative m hm w = ofFn 4 (coordinates m hm w) :=
      (congrArg (representative m hm) (encode_coordinates m hm hd w)).symm.trans
        (representative_encode m hm hd (coordinates m hm w))
    by simpa [ofFn_eq_sum_monomial, Fin.sum_univ_succ,
      ← C_mul_X_pow_eq_monomial, h₂, h₃] using h

include hd in
/-- An affine algebra element has its displayed affine polynomial as reduced
representative; quartic reduction introduces no higher terms. -/
theorem representative_of_affine (α β : ℂ) :
    representative m hm (algebraMap ℂ (D m) α + β • AdjoinRoot.root m) =
      C α + C β * X := by
  exact
    let he : encode m ![α, β, 0, 0] =
        algebraMap ℂ (D m) α + β • AdjoinRoot.root m := by
      simp [encode, ofFn_eq_sum_monomial, Fin.sum_univ_succ,
        ← C_mul_X_pow_eq_monomial, Algebra.smul_def]
    (congrArg (representative m hm) he.symm).trans
      ((representative_encode m hm hd ![α, β, 0, 0]).trans (by
        simp [ofFn_eq_sum_monomial, Fin.sum_univ_succ, ← C_mul_X_pow_eq_monomial]))

/-- Pull back an affine element through a translated-root equivalence. -/
theorem affine_pullback (n : ℂ[X]) (e : D m ≃ₐ[ℂ] D n) (r : ℂ)
    (he : e (AdjoinRoot.root m) =
      AdjoinRoot.root n + algebraMap ℂ (D n) r)
    (w : D m) (α β : ℂ)
    (hw : e w = algebraMap ℂ (D n) α + β • AdjoinRoot.root n) :
    w = algebraMap ℂ (D m) (α - β * r) + β • AdjoinRoot.root m := by
  exact e.injective (by
    simp only [map_add, AlgEquiv.commutes, he, hw,
      Algebra.smul_def, map_sub, map_mul]
    ring)

include hd in
/-- Translation pulls an affine representative back by `X ↦ X-r`. -/
theorem representative_affine_pullback (n : ℂ[X]) (hn : n.Monic)
    (e : D m ≃ₐ[ℂ] D n) (r : ℂ)
    (he : e (AdjoinRoot.root m) =
      AdjoinRoot.root n + algebraMap ℂ (D n) r)
    (w : D m) (α β : ℂ)
    (hw : representative n hn (e w) = C α + C β * X) :
    representative m hm w = C (α - β * r) + C β * X := by
  exact
    let hwe : e w = algebraMap ℂ (D n) α + β • AdjoinRoot.root n :=
      (mk_representative n hn (e w)).symm.trans
        ((congrArg (AdjoinRoot.mk n) hw).trans (by simp [Algebra.smul_def]))
    (congrArg (representative m hm) (affine_pullback m n e r he w α β hwe)).trans
      (representative_of_affine m hm hd (α - β * r) β)

/-- The element defining the canonical multiplier is functorial in the
algebra equivalence, with the operator transported by conjugation. -/
theorem quotient_transport (n : ℂ[X]) (e : D m ≃ₐ[ℂ] D n)
    (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ) :
    (e.toLinearEquiv.conj A) (Units.map e.toMonoidHom x).val *
        (Units.map e.toMonoidHom x).inv = e (A x.val * x.inv) := by
  simp [map_mul]

/-- Vanishing of the two higher canonical coefficients in the translated
algebra implies their vanishing in the original algebra. The root formula
is the only translation hypothesis needed, so this applies in particular to
`n = m.comp (X + C r)`. -/
theorem higher_coefficients_of_translation (n : ℂ[X]) (hn : n.Monic)
    (hnd : n.natDegree = 4) (e : D m ≃ₐ[ℂ] D n) (r : ℂ)
    (he : e (AdjoinRoot.root m) =
      AdjoinRoot.root n + algebraMap ℂ (D n) r)
    (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ)
    (h₂ : C3AffineRankOne.coefficients n hn hnd (e.toLinearEquiv.conj A)
      (Units.map e.toMonoidHom x).val 2 = 0)
    (h₃ : C3AffineRankOne.coefficients n hn hnd (e.toLinearEquiv.conj A)
      (Units.map e.toMonoidHom x).val 3 = 0) :
    C3AffineRankOne.coefficients m hm hd A x.val 2 = 0 ∧
      C3AffineRankOne.coefficients m hm hd A x.val 3 = 0 := by
  exact
    let hc := coefficients_eq_coordinates n hn hnd (e.toLinearEquiv.conj A)
      (Units.map e.toMonoidHom x)
    let hq := quotient_transport m n e A x
    let h₂' : coordinates n hn (e (A x.val * x.inv)) 2 = 0 := by
      simpa only [hc, hq] using h₂
    let h₃' : coordinates n hn (e (A x.val * x.inv)) 3 = 0 := by
      simpa only [hc, hq] using h₃
    let hp := representative_affine n hn hnd (e (A x.val * x.inv)) h₂' h₃'
    let hb := representative_affine_pullback m hm hd n hn e r he
      (A x.val * x.inv) _ _ hp
    ⟨by
      rw [coefficients_eq_coordinates m hm hd]
      change (representative m hm (A x.val * x.inv)).coeff 2 = 0
      rw [hb]
      simp,
    by
      rw [coefficients_eq_coordinates m hm hd]
      change (representative m hm (A x.val * x.inv)).coeff 3 = 0
      rw [hb]
      simp⟩

/-- Algebra equivalences intertwine canonical differences, independently of
any choice of root and without a pairing hypothesis. -/
theorem difference_transport (n : ℂ[X]) (e : D m ≃ₐ[ℂ] D n)
    (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ) (w : D m) :
    difference n (e.toLinearEquiv.conj A) (Units.map e.toMonoidHom x) (e w) =
      e (difference m A x w) := by
  simp [difference, map_mul]

/-- A rank-one difference transports its column and its pairing element by
the same algebra equivalence when the bilinear pairing is preserved. -/
theorem rank_one_difference_transport (n : ℂ[X]) (hn : n.Monic)
    (e : D m ≃ₐ[ℂ] D n)
    (hpair : ∀ v w, pairing n hn (e v) (e w) = pairing m hm v w)
    (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ) (a d : D m)
    (hG : ∀ w, difference m A x w = pairing m hm d w • a) :
    ∀ v, difference n (e.toLinearEquiv.conj A) (Units.map e.toMonoidHom x) v =
      pairing n hn (e d) v • e a := by
  exact fun v ↦ by
    obtain ⟨w, rfl⟩ := e.surjective v
    rw [difference_transport m n e A x w, hG, map_smul, hpair]

/-- The concrete companion factorization is equivalent to the rank-one
formula for the algebraic difference. The row is bilinear Frobenius duality. -/
theorem cyclicDifference_factorization_iff (A : D m →ₗ[ℂ] D m)
    (x : (D m)ˣ) (a d : D m) :
    cyclicDifference (companion m) (matrix m hm hd A) (coordinates m hm x.val) =
      Matrix.vecMulVec (coordinates m hm a)
        ((C2SpectralOpen.CyclicWitness.frobeniusMatrix m).mulVec (coordinates m hm d)) ↔
      ∀ w, difference m A x w = pairing m hm d w • a := by
  exact
    let hx := C3RescaledKrylov.companion_unit_cyclic m hm hd x
    ⟨fun hG w ↦ by
      have h := congrArg (fun B : AssemblyMatrix ↦
        encode m (B.mulVec (coordinates m hm w))) hG
      simpa only [← matrix_difference m hm hd A x hx, encode_matrix,
        encode_coordinates m hm hd, Matrix.vecMulVec_mulVec, op_smul_eq_smul,
        C3AffineRankOne.row_pairing m hm hd, encode_smul] using h,
    fun hG ↦ by
      apply Matrix.ext_iff_mulVec.mpr
      intro v
      apply encode_injective m hm hd
      have hrow :
          ((C2SpectralOpen.CyclicWitness.frobeniusMatrix m).mulVec
            (coordinates m hm d)) ⬝ᵥ v = pairing m hm d (encode m v) := by
        simpa only [coordinates_encode m hm hd] using
          C3AffineRankOne.row_pairing m hm hd d (encode m v)
      simpa only [← matrix_difference m hm hd A x hx, encode_matrix,
        Matrix.vecMulVec_mulVec, op_smul_eq_smul, encode_smul,
        encode_coordinates m hm hd, hrow] using hG (encode m v)⟩

/-- Concrete companion-coordinate transport of a canonical rank-one
factorization. Both algebra factors are sent through `e`; the target row
is formed using the target Frobenius pairing. -/
theorem cyclicDifference_rank_one_transport (n : ℂ[X]) (hn : n.Monic)
    (hnd : n.natDegree = 4) (e : D m ≃ₐ[ℂ] D n)
    (hpair : ∀ v w, pairing n hn (e v) (e w) = pairing m hm v w)
    (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ) (a d : D m)
    (hG : cyclicDifference (companion m) (matrix m hm hd A)
      (coordinates m hm x.val) =
        Matrix.vecMulVec (coordinates m hm a)
          ((C2SpectralOpen.CyclicWitness.frobeniusMatrix m).mulVec
            (coordinates m hm d))) :
    cyclicDifference (companion n) (matrix n hn hnd (e.toLinearEquiv.conj A))
      (coordinates n hn (Units.map e.toMonoidHom x).val) =
        Matrix.vecMulVec (coordinates n hn (e a))
          ((C2SpectralOpen.CyclicWitness.frobeniusMatrix n).mulVec
            (coordinates n hn (e d))) := by
  exact
    (cyclicDifference_factorization_iff n hn hnd (e.toLinearEquiv.conj A)
      (Units.map e.toMonoidHom x) (e a) (e d)).mpr
        (rank_one_difference_transport m hm n hn e hpair A x a d
          ((cyclicDifference_factorization_iff m hm hd A x a d).mp hG))

end Maxrank444.C3TranslatedCoefficients
