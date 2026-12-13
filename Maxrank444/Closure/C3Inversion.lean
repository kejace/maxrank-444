module

public import Maxrank444.Closure.C3RankThree

/-!
# Inversion on the cyclic multiplier determinant open

The coordinates of the inverse multiplier are the first column of its matrix
inverse. All constructions work with repeated roots of the quartic modulus.
See §6 of `docs/research/step2_c2c3_proof.md` and `step2_audit.md`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3Inversion

open Polynomial UpperBound.Step2Cyclic C3RankThree
open scoped BigOperators Classical

variable {K R : Type*} [Field K] [CommRing R]

/-- Scalar extension of multiplication in the cyclic power basis. -/
def multiplier (m : K[X]) (f : K →+* R) (s : Fin 4 → R) :
    Matrix (Fin 4) (Fin 4) R :=
  ∑ i : Fin 4, s i • f.mapMatrix (companion m ^ i.val)

theorem multiplier_first_column (m : K[X]) (f : K →+* R) (s : Fin 4 → R)
    (i : Fin 4) : multiplier m f s i 0 = s i := by
  fin_cases i <;> simp [multiplier, Fin.sum_univ_succ, companion, pow_succ,
    Matrix.mul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply]

theorem power_first_column (m : K[X]) (f : K →+* R) (i j : Fin 4) :
    f.mapMatrix (companion m ^ j.val) i 0 = (Pi.single j 1 : Fin 4 → R) i := by
  have hs : multiplier m f (Pi.single j 1) = f.mapMatrix (companion m ^ j.val) := by
    simp [multiplier, Pi.single_apply, ite_smul]
  simpa only [hs] using multiplier_first_column m f (Pi.single j 1) i

theorem multiplier_commutes (m : K[X]) (f : K →+* R) (s : Fin 4 → R) :
    Commute (multiplier m f s) (f.mapMatrix (companion m)) := by
  exact Commute.sum_left _ _ _ (fun i _ ↦
    by simpa only [map_pow] using
      ((Commute.refl (f.mapMatrix (companion m))).pow_left i.val).smul_left (s i))

/-- A matrix commuting with the companion is determined by its first column. -/
theorem commutant_entry (m : K[X]) (f : K →+* R)
    (B : Matrix (Fin 4) (Fin 4) R) (hB : Commute B (f.mapMatrix (companion m)))
    (i j : Fin 4) :
    B i j = (f.mapMatrix (companion m ^ j.val) * B) i 0 := by
  calc
    B i j = (B * f.mapMatrix (companion m ^ j.val)) i 0 := by
      simp only [Matrix.mul_apply, power_first_column]
      simp [Pi.single_apply]
    _ = (f.mapMatrix (companion m ^ j.val) * B) i 0 := by
      simpa only [map_pow] using
        congrArg (fun A : Matrix (Fin 4) (Fin 4) R ↦ A i 0) (hB.pow_right j.val).eq

theorem multiplier_reconstruction (m : K[X]) (f : K →+* R)
    (B : Matrix (Fin 4) (Fin 4) R) (hB : Commute B (f.mapMatrix (companion m))) :
    multiplier m f (fun i ↦ B i 0) = B := by
  ext i j
  rw [commutant_entry m f _ (multiplier_commutes m f _) i j,
    commutant_entry m f B hB i j]
  simp only [Matrix.mul_apply, multiplier_first_column]

theorem inverse_commutes (A B : Matrix (Fin 4) (Fin 4) R)
    (hA : IsUnit A.det) (hAB : Commute A B) : Commute A⁻¹ B := by
  change A⁻¹ * B = B * A⁻¹
  apply ((Matrix.isUnit_iff_isUnit_det A).mpr hA).mul_left_cancel
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA, Matrix.one_mul,
    ← Matrix.mul_assoc, hAB.eq, Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA,
    Matrix.mul_one]

/-- The inverse remains a multiplier, with its first column as coordinates. -/
theorem multiplier_inverse (m : K[X]) (f : K →+* R) (s : Fin 4 → R)
    (h : IsUnit (multiplier m f s).det) :
    multiplier m f (fun i ↦ (multiplier m f s)⁻¹ i 0) = (multiplier m f s)⁻¹ := by
  exact multiplier_reconstruction m f _
    (inverse_commutes _ _ h (multiplier_commutes m f s))

theorem map_universalMultiplier (m : K[X]) (g : MvPolynomial (Fin 4) K →+* R) :
    g.mapMatrix (universalMultiplier m) =
      multiplier m (g.comp MvPolynomial.C) (fun i ↦ g (MvPolynomial.X i)) := by
  ext r c
  simp [universalMultiplier, multiplier, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

theorem encode_single_power (m : K[X]) (i : Fin 4) :
    encode m (Pi.single i 1) = AdjoinRoot.root m ^ i.val := by
  simp [encode, ofFn_eq_sum_monomial, Pi.single_apply, apply_ite,
    ← Polynomial.C_mul_X_pow_eq_monomial, AdjoinRoot.mk_X]

theorem encode_power_action (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (k : ℕ) (x : Fin 4 → K) :
    encode m ((companion m ^ k).mulVec x) = AdjoinRoot.root m ^ k * encode m x := by
  induction k with
  | zero => simp only [pow_zero, Matrix.one_mulVec, one_mul]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, companion_represents_Lz m hm hd,
      Lz, ih, pow_succ', mul_assoc]

/-- The coefficients of the inverse linear form are the power pairings. -/
theorem power_pairing (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (x : Fin 4 → K) (i : Fin 4) :
    dualVec (fun j ↦ m.coeff j) x ⬝ᵥ (companion m ^ i.val).mulVec x =
      dualVec (fun j ↦ m.coeff j) (productVec (fun j ↦ m.coeff j) x x) i := by
  calc
    _ = pairing m hm (encode m x) (encode m ((companion m ^ i.val).mulVec x)) :=
      (pairing_coordinates m hm hd _ _).symm
    _ = pairing m hm (encode m x * encode m x) (encode m (Pi.single i 1)) := by
      rw [encode_power_action m hm hd, encode_single_power]
      simp only [pairing]
      congr 1
      ring
    _ = _ := by
      rw [mul_encode m hm hd, pairing_coordinates m hm hd]
      simp [Pi.single_apply]

theorem scalar_power_pairing (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (x : Fin 4 → K) (f : K →+* R) (i : Fin 4) :
    (fun j ↦ f (dualVec (fun k ↦ m.coeff k) x j)) ⬝ᵥ
      (f.mapMatrix (companion m ^ i.val)).mulVec (fun j ↦ f (x j)) =
      f (dualVec (fun j ↦ m.coeff j) (productVec (fun j ↦ m.coeff j) x x) i) := by
  rw [← power_pairing m hm hd x i]
  simp [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply]

/-- The polynomial linear form equals the Frobenius pairing with a multiplier
after arbitrary scalar extension. -/
theorem linearForm_pairing (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (x : Fin 4 → K) (f : K →+* R) (s : Fin 4 → R) :
    MvPolynomial.eval₂Hom f s (inverseLinearForm m x) =
      (fun j ↦ f (dualVec (fun k ↦ m.coeff k) x j)) ⬝ᵥ
        (multiplier m f s).mulVec (fun j ↦ f (x j)) := by
  simp only [inverseLinearForm, map_sum, map_mul, MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_X', multiplier, Matrix.sum_mulVec, dotProduct_sum,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, scalar_power_pairing m hm hd]
  exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)

theorem map_linearForm_pairing (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (x : Fin 4 → K) (g : MvPolynomial (Fin 4) K →+* R) :
    g (inverseLinearForm m x) =
      (fun j ↦ g (MvPolynomial.C (dualVec (fun k ↦ m.coeff k) x j))) ⬝ᵥ
        (g.mapMatrix (universalMultiplier m)).mulVec (fun j ↦ g (MvPolynomial.C (x j))) := by
  rw [map_universalMultiplier]
  have hg : MvPolynomial.eval₂Hom (g.comp MvPolynomial.C)
      (fun i ↦ g (MvPolynomial.X i)) = g := by
    ext <;> simp
  simpa only [hg, RingHom.comp_apply] using
    linearForm_pairing m hm hd x (g.comp MvPolynomial.C) (fun i ↦ g (MvPolynomial.X i))

/-- The adjugate of the inverse is the inverse norm times the original
multiplier. This identity holds over the localization ring itself. -/
theorem adjugate_inverse (A : Matrix (Fin 4) (Fin 4) R) (hA : IsUnit A.det) :
    A⁻¹.adjugate = A⁻¹.det • A := by
  calc
    A⁻¹.adjugate = A⁻¹.adjugate * (A⁻¹ * A) := by
      rw [Matrix.nonsing_inv_mul A hA, Matrix.mul_one]
    _ = _ := by
      rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]

theorem numerator_inverse_on_open (A : Matrix (Fin 4) (Fin 4) R)
    (x d : Fin 4 → R) (hA : IsUnit A.det) :
    numerator A⁻¹ x d = A⁻¹.det * (d ⬝ᵥ A.mulVec x) := by
  simp only [numerator, adjugate_inverse A hA, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]

section Localization

variable (m : K[X]) (S : Type*) [CommRing S]
  [Algebra (MvPolynomial (Fin 4) K) S]
  [IsLocalization (Submonoid.powers (universalMultiplier m).det) S]

/-- The universal multiplier after restricting to the determinant open. -/
def localizedMultiplier : Matrix (Fin 4) (Fin 4) S :=
  (algebraMap (MvPolynomial (Fin 4) K) S).mapMatrix (universalMultiplier m)

omit [IsLocalization (Submonoid.powers (universalMultiplier m).det) S] in
theorem localizedMultiplier_eq : localizedMultiplier m S =
    multiplier m ((algebraMap (MvPolynomial (Fin 4) K) S).comp MvPolynomial.C)
      (fun i ↦ algebraMap (MvPolynomial (Fin 4) K) S (MvPolynomial.X i)) :=
  map_universalMultiplier m _

theorem localizedMultiplier_det_isUnit : IsUnit (localizedMultiplier m S).det := by
  rw [localizedMultiplier, ← RingHom.map_det]
  exact IsLocalization.Away.algebraMap_isUnit (universalMultiplier m).det

/-- Coordinates of the universal inverse, with no choice of quartic roots. -/
def inverseCoordinates : Fin 4 → S := fun i ↦ (localizedMultiplier m S)⁻¹ i 0

/-- Polynomial substitution by the coordinates of the inverse multiplier. -/
def inversionBase : MvPolynomial (Fin 4) K →+* S :=
  MvPolynomial.eval₂Hom
    ((algebraMap (MvPolynomial (Fin 4) K) S).comp MvPolynomial.C)
    (inverseCoordinates m S)

theorem inversionBase_matrix : (inversionBase m S).mapMatrix (universalMultiplier m) =
    (localizedMultiplier m S)⁻¹ := by
  rw [map_universalMultiplier]
  have hc : (inversionBase m S).comp MvPolynomial.C =
      (algebraMap (MvPolynomial (Fin 4) K) S).comp MvPolynomial.C := by
    ext a
    simp [inversionBase]
  rw [hc]
  simp only [inversionBase, MvPolynomial.eval₂Hom_X']
  exact multiplier_reconstruction m _ _
    (inverse_commutes _ _ (localizedMultiplier_det_isUnit m S)
      (by rw [localizedMultiplier_eq m S]; exact multiplier_commutes m _ _))

theorem inversionBase_det_isUnit : IsUnit (inversionBase m S (universalMultiplier m).det) := by
  rw [RingHom.map_det, inversionBase_matrix]
  exact Matrix.isUnit_nonsing_inv_det _ (localizedMultiplier_det_isUnit m S)

/-- Inversion extends to the determinant localization because its new norm
is the determinant of the inverse matrix, and is therefore a unit. -/
def inversionHom : S →+* S :=
  IsLocalization.Away.lift (universalMultiplier m).det (inversionBase_det_isUnit m S)

theorem inversionHom_algebraMap (p : MvPolynomial (Fin 4) K) :
    inversionHom m S (algebraMap (MvPolynomial (Fin 4) K) S p) = inversionBase m S p :=
  IsLocalization.Away.lift_eq _ _ _

theorem inversionHom_C (a : K) :
    inversionHom m S (algebraMap (MvPolynomial (Fin 4) K) S (MvPolynomial.C a)) =
      algebraMap (MvPolynomial (Fin 4) K) S (MvPolynomial.C a) := by
  simp [inversionHom_algebraMap, inversionBase]

theorem inversionHom_X (i : Fin 4) :
    inversionHom m S (algebraMap (MvPolynomial (Fin 4) K) S (MvPolynomial.X i)) =
      (localizedMultiplier m S)⁻¹ i 0 := by
  simp [inversionHom_algebraMap, inversionBase, inverseCoordinates]

theorem inversionHom_matrix : (inversionHom m S).mapMatrix (localizedMultiplier m S) =
    (localizedMultiplier m S)⁻¹ := by
  ext i j
  change inversionHom m S (algebraMap (MvPolynomial (Fin 4) K) S
    (universalMultiplier m i j)) = _
  rw [inversionHom_algebraMap]
  exact congrArg (fun A : Matrix (Fin 4) (Fin 4) S ↦ A i j) (inversionBase_matrix m S)

theorem inversionHom_inverse_matrix :
    (inversionHom m S).mapMatrix (localizedMultiplier m S)⁻¹ = localizedMultiplier m S := by
  have h := ((Matrix.isUnit_iff_isUnit_det (localizedMultiplier m S)).mpr
    (localizedMultiplier_det_isUnit m S)).map_ringInverse (inversionHom m S).mapMatrix
  simpa only [← Matrix.nonsing_inv_eq_ringInverse, inversionHom_matrix,
    Matrix.nonsing_inv_nonsing_inv _ (localizedMultiplier_det_isUnit m S)] using h

theorem inversionHom_square : (inversionHom m S).comp (inversionHom m S) = RingHom.id S := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (universalMultiplier m).det)
  apply MvPolynomial.ringHom_ext
  · intro a
    change inversionHom m S (inversionHom m S
      (algebraMap (MvPolynomial (Fin 4) K) S (MvPolynomial.C a))) = _
    rw [inversionHom_C, inversionHom_C]
    rfl
  · intro i
    change inversionHom m S (inversionHom m S
      (algebraMap (MvPolynomial (Fin 4) K) S (MvPolynomial.X i))) = _
    rw [inversionHom_X]
    have h := congrArg (fun A : Matrix (Fin 4) (Fin 4) S ↦ A i 0)
      (inversionHom_inverse_matrix m S)
    simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, localizedMultiplier_eq m S,
      multiplier_first_column, RingHom.comp_apply, RingHom.id_apply] using h

/-- The localization automorphism induced by inversion of cyclic units. -/
def inversionEquiv : S ≃+* S :=
  RingEquiv.ofRingHom (inversionHom m S) (inversionHom m S)
    (inversionHom_square m S) (inversionHom_square m S)

/-- The unit multiplying the linear form under inversion is the inverse norm. -/
def inversionUnit : Sˣ :=
  (Matrix.isUnit_nonsing_inv_det _ (localizedMultiplier_det_isUnit m S)).unit

theorem inversionUnit_val : (inversionUnit m S : S) = (localizedMultiplier m S)⁻¹.det :=
  IsUnit.unit_spec _

theorem inversionUnit_mul_norm : (inversionUnit m S : S) *
    algebraMap (MvPolynomial (Fin 4) K) S (universalMultiplier m).det = 1 := by
  rw [inversionUnit_val, RingHom.map_det]
  exact Matrix.det_nonsing_inv_mul_det _ (localizedMultiplier_det_isUnit m S)

/-- The numerator identity required by
`C3RankThree.cyclicNumerator_squarefree_of_inversion`. -/
theorem inversionEquiv_cyclicNumerator (hm : m.Monic) (hd : m.natDegree = 4)
    (x : Fin 4 → K) :
    inversionEquiv m S (algebraMap (MvPolynomial (Fin 4) K) S (cyclicNumerator m x)) =
      (inversionUnit m S : S) *
        algebraMap (MvPolynomial (Fin 4) K) S (inverseLinearForm m x) := by
  change inversionHom m S _ = _
  rw [inversionHom_algebraMap, cyclicNumerator, map_numerator, inversionBase_matrix,
    inversionUnit_val]
  simp only [inversionBase, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
  rw [numerator_inverse_on_open _ _ _ (localizedMultiplier_det_isUnit m S)]
  congr 1
  exact (map_linearForm_pairing m hm hd x (algebraMap (MvPolynomial (Fin 4) K) S)).symm

end Localization

/-- Inversion is now constructed, so only the norm factorization remains as
an input to the rank-three squarefreeness criterion. Repeated roots are allowed. -/
theorem cyclicNumerator_squarefree (m : K[X]) (hm : m.Monic)
    (hd : m.natDegree = 4) (x : Fin 4 → K) (hx : IsUnit (encode m x))
    (θ : Fin 4 → K) (hθ : ∀ i, m.eval (θ i) = 0)
    (hN : (universalMultiplier m).det = ∏ i, determinantHyperplane (θ i)) :
    Squarefree (cyclicNumerator m x) := by
  let S := Localization (Submonoid.powers (universalMultiplier m).det)
  exact cyclicNumerator_squarefree_of_inversion m hm hd x hx θ hθ hN
    (inversionEquiv m S) (inversionUnit m S) (inversionEquiv_cyclicNumerator m S hm hd x)

end Maxrank444.C3Inversion
