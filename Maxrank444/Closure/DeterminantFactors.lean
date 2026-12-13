module

public import Maxrank444.Closure.NonunitPlane
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Determinant factor normalization

Exact algebra for §2 of `docs/research/step3_final_closure.md`, with the
normalization at the identity kept explicit.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.DeterminantFactors

open scoped BigOperators

theorem combination_identity (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1) :
    assemblyCombination T (Pi.single 0 1) = 1 := by
  simpa [assemblyCombination] using hT

theorem determinant_identity (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1) :
    MvPolynomial.eval (Pi.single 0 1) (step3DeterminantPolynomial T) = 1 := by
  rw [step3_determinant_polynomial_eval, combination_identity T hT, Matrix.det_one]

theorem determinant_ne_zero (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1) :
    step3DeterminantPolynomial T ≠ 0 :=
  fun hz ↦ (zero_ne_one : (0 : ℂ) ≠ 1)
    (by simpa [hz] using determinant_identity T hT)

theorem factor_at_identity_ne_zero (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (G : MvPolynomial (Fin 4) ℂ) (hG : G ∣ step3DeterminantPolynomial T) :
    MvPolynomial.eval (Pi.single 0 1) G ≠ 0 := by
  obtain ⟨H, hH⟩ := hG
  have he := determinant_identity T hT
  rw [hH, map_mul] at he
  exact left_ne_zero_of_mul (he ▸ one_ne_zero)

/-- Every scalar multiple of a quadratic square has a canonical normalization:
the quadratic takes the value one at the identity. No square root is chosen. -/
theorem quadratic_scalar_identity (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (a : ℂ) (Q : AssemblyMatrix)
    (hF : ∀ c, (assemblyCombination T c).det = a * (c ⬝ᵥ Q.mulVec c) ^ 2) :
    a * Q 0 0 ^ 2 = 1 := by
  simpa [combination_identity T hT] using (hF (Pi.single 0 1)).symm

theorem quadratic_value_ne_zero (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (a : ℂ) (Q : AssemblyMatrix)
    (hF : ∀ c, (assemblyCombination T c).det = a * (c ⬝ᵥ Q.mulVec c) ^ 2) :
    Q 0 0 ≠ 0 :=
  fun hz ↦ (zero_ne_one : (0 : ℂ) ≠ 1)
    (by simpa [hz] using quadratic_scalar_identity T hT a Q hF)

theorem quadratic_smul (a : ℂ) (Q : AssemblyMatrix) (c : AssemblyVector) :
    c ⬝ᵥ (a • Q).mulVec c = a * (c ⬝ᵥ Q.mulVec c) := by
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem quadratic_scalar_normalization (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (a : ℂ) (Q : AssemblyMatrix)
    (hF : ∀ c, (assemblyCombination T c).det = a * (c ⬝ᵥ Q.mulVec c) ^ 2) :
    ∀ c, (assemblyCombination T c).det =
      (c ⬝ᵥ ((Q 0 0)⁻¹ • Q).mulVec c) ^ 2 := by
  intro c
  rw [hF, quadratic_smul, mul_pow]
  have hq := quadratic_value_ne_zero T hT a Q hF
  have he := quadratic_scalar_identity T hT a Q hF
  have ha : a = (Q 0 0)⁻¹ ^ 2 := by
    apply (mul_right_cancel₀ (pow_ne_zero 2 hq))
    rw [he, ← mul_pow, inv_mul_cancel₀ hq, one_pow]
  rw [ha]

/-- Scalar normalization preserves both symmetry and rank. -/
theorem quadratic_normalized_case (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (a : ℂ) (Q : AssemblyMatrix) (hQ : Q.transpose = Q)
    (hr : Q.rank = 3 ∨ Q.rank = 4)
    (hF : ∀ c, (assemblyCombination T c).det = a * (c ⬝ᵥ Q.mulVec c) ^ 2) :
    ∃ Q' : AssemblyMatrix, Step3Quadratic T Q' ∧ Q' 0 0 = 1 := by
  have hq := quadratic_value_ne_zero T hT a Q hF
  have hrank := Matrix.rank_smul_of_mem_nonZeroDivisors Q
    (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero hq))
  refine ⟨(Q 0 0)⁻¹ • Q, ⟨?_, ?_, quadratic_scalar_normalization T hT a Q hF⟩, ?_⟩
  · simpa only [Matrix.transpose_smul] using congrArg ((Q 0 0)⁻¹ • ·) hQ
  · rwa [hrank]
  · exact inv_mul_cancel₀ hq

/-- An arbitrary matrix representing a quadratic can be symmetrized exactly. -/
theorem symmetric_quadratic (Q : AssemblyMatrix) :
    ∃ S : AssemblyMatrix, S.transpose = S ∧
      ∀ c : AssemblyVector, c ⬝ᵥ S.mulVec c = c ⬝ᵥ Q.mulVec c := by
  refine ⟨(1 / 2 : ℂ) • (Q + Q.transpose), ?_, ?_⟩
  · simp only [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,
      add_comm]
  · intro c
    rw [quadratic_smul, Matrix.add_mulVec, dotProduct_add,
      Matrix.dotProduct_transpose_mulVec]
    ring

/-- A repeated linear factor never vanishes at the identity. -/
theorem linear_value_ne_zero (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (Q : AssemblyMatrix)
    (hF : ∀ c, (assemblyCombination T c).det = (ell c) ^ 2 * (c ⬝ᵥ Q.mulVec c)) :
    ell (Pi.single 0 1) ≠ 0 := by
  intro hz
  have he := hF (Pi.single 0 1)
  simp [combination_identity T hT, hz] at he

/-- Normalize a repeated linear equation, absorbing its scale into the residual quadric. -/
theorem linear_normalized_case (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (Q : AssemblyMatrix)
    (hF : ∀ c, (assemblyCombination T c).det = (ell c) ^ 2 * (c ⬝ᵥ Q.mulVec c)) :
    ∃ ell', Step3RepeatedFactor T ell' := by
  let a := ell (Pi.single 0 1)
  have ha : a ≠ 0 := linear_value_ne_zero T hT ell Q hF
  refine ⟨a⁻¹ • ell, ?_, a ^ 2 • Q, ?_⟩
  · exact inv_mul_cancel₀ ha
  · intro c
    rw [hF, quadratic_smul]
    change _ = (a⁻¹ * ell c) ^ 2 * (a ^ 2 * _)
    field_simp

abbrev Coefficients := MvPolynomial (Fin 4) ℂ

/-- The universal translation `c ↦ c - z e₀` on coefficient polynomials. -/
def genericPencil : Coefficients →+* Polynomial Coefficients :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun i ↦ Polynomial.C (MvPolynomial.X i) - if i = 0 then Polynomial.X else 0)

/-- Extend translation by sending `z` to `-z`; the resulting map is an involution. -/
def genericShift : Polynomial Coefficients →+* Polynomial Coefficients :=
  Polynomial.eval₂RingHom genericPencil (-Polynomial.X)

theorem generic_shift_C (p : Coefficients) :
    genericShift (Polynomial.C p) = genericPencil p := by
  simp only [genericShift, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]

theorem generic_shift_X : genericShift Polynomial.X = -Polynomial.X := by
  simp only [genericShift, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

theorem generic_shift_coefficients :
    genericShift.comp genericPencil = Polynomial.C := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [genericShift, genericPencil]
  · intro i
    by_cases hi : i = 0 <;> simp [genericShift, genericPencil, hi]

theorem generic_shift_involutive : Function.Involutive genericShift := by
  have hh : genericShift.comp genericShift = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro p
      change genericShift (genericShift (Polynomial.C p)) = Polynomial.C p
      rw [generic_shift_C]
      exact RingHom.congr_fun generic_shift_coefficients p
    · change genericShift (genericShift Polynomial.X) = Polynomial.X
      rw [generic_shift_X, map_neg, generic_shift_X, neg_neg]
  exact fun p ↦ RingHom.congr_fun hh p

/-- The coordinate change used in the Gauss-lemma argument of §2. -/
def genericShiftEquiv : Polynomial Coefficients ≃+* Polynomial Coefficients where
  toFun := genericShift
  invFun := genericShift
  left_inv := generic_shift_involutive
  right_inv := generic_shift_involutive
  map_mul' := genericShift.map_mul
  map_add' := genericShift.map_add

theorem generic_pencil_injective : Function.Injective genericPencil := by
  intro p q hpq
  apply Polynomial.C_injective
  simpa only [← RingHom.comp_apply, generic_shift_coefficients] using
    congrArg genericShift hpq

theorem generic_pencil_ne_zero {p : Coefficients} (hp : p ≠ 0) :
    genericPencil p ≠ 0 :=
  fun hz ↦ hp (generic_pencil_injective (hz.trans genericPencil.map_zero.symm))

/-- Irreducibility survives the universal translation before passing to the
fraction field. This is the coordinate-change step in §2. -/
theorem generic_pencil_irreducible {p : Coefficients} (hp : Irreducible p) :
    Irreducible (genericPencil p) := by
  have hc : Irreducible (Polynomial.C p : Polynomial Coefficients) :=
    (Polynomial.prime_C_iff.mpr hp.prime).irreducible
  have hh := (MulEquiv.irreducible_iff genericShiftEquiv).mpr hc
  change Irreducible (genericShift (Polynomial.C p)) at hh
  rwa [generic_shift_C] at hh

/-- The degree-four counting argument: a repeated factor has degree one,
or the entire factorization is the square of a single degree-two factor. -/
theorem quartic_degree_cases {ι : Type*} (s : Finset ι) (d m : ι → ℕ)
    (hd : ∀ i ∈ s, 0 < d i) (hm : ∀ i ∈ s, 0 < m i)
    (htotal : ∑ i ∈ s, d i * m i = 4)
    (hrepeated : ∃ i ∈ s, 2 ≤ m i) :
    (∃ i ∈ s, d i = 1 ∧ 2 ≤ m i) ∨
      ∃ i ∈ s, d i = 2 ∧ m i = 2 ∧ s = {i} := by
  classical
  obtain ⟨i, hi, hmi⟩ := hrepeated
  have hbound : d i * m i ≤ 4 := by
    rw [← htotal]
    exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le (d j * m j)) hi
  by_cases hdi : d i = 1
  · exact Or.inl ⟨i, hi, hdi, hmi⟩
  · have htwice : d i * 2 ≤ 4 :=
      (Nat.mul_le_mul_left (d i) hmi).trans hbound
    have hdi2 : d i = 2 := by
      have hpos := hd i hi
      omega
    have hmi2 : m i = 2 := by
      rw [hdi2] at hbound
      omega
    refine Or.inr ⟨i, hi, hdi2, hmi2, Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, ?_⟩⟩
    intro j hj
    by_contra hji
    have hzero : ∑ k ∈ s.erase i, d k * m k = 0 := by
      have he := Finset.sum_erase_add s (fun k ↦ d k * m k) hi
      rw [htotal, hdi2, hmi2] at he
      omega
    have hjbound := Finset.single_le_sum
      (fun k _ ↦ Nat.zero_le (d k * m k)) (Finset.mem_erase.mpr ⟨hji, hj⟩)
    rw [hzero] at hjbound
    have hpos := Nat.mul_pos (hd j hj) (hm j hj)
    omega

/-- Exponentiation multiplies exact root multiplicities. -/
theorem root_multiplicity_pow {K : Type*} [Field K] (p : Polynomial K)
    (n : ℕ) (x : K) :
    Polynomial.rootMultiplicity x (p ^ n) = n * Polynomial.rootMultiplicity x p := by
  classical
  rw [← Polynomial.count_roots, Polynomial.roots_pow, Multiset.count_nsmul,
    Polynomial.count_roots]

theorem root_multiplicity_product {K ι : Type*} [Field K]
    (s : Finset ι) (f : ι → Polynomial K) (m : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) (x : K) :
    Polynomial.rootMultiplicity x (∏ i ∈ s, f i ^ m i) =
      ∑ i ∈ s, m i * Polynomial.rootMultiplicity x (f i) := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty => intro _; simp [← Polynomial.count_roots, Polynomial.roots_one]
  | @insert i s hi ih =>
    intro hf
    have hfi := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, f j ≠ 0 := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hp : (∏ j ∈ s, f j ^ m j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun j hj ↦ pow_ne_zero _ (hfs j hj))
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hfi) hp),
      root_multiplicity_pow, ih hfs]

/-- For pairwise coprime separable factors, each root has exactly the exponent
of its factor. The statement works over a splitting field of any characteristic. -/
theorem root_multiplicity_at_factor {K ι : Type*} [Field K]
    (s : Finset ι) (f : ι → Polynomial K) (m : ι → ℕ)
    (hsep : ∀ i ∈ s, (f i).Separable) (k : ι) (hk : k ∈ s)
    (hcop : ∀ j ∈ s, j ≠ k → IsCoprime (f k) (f j))
    (x : K) (hx : (f k).IsRoot x) :
    Polynomial.rootMultiplicity x (∏ i ∈ s, f i ^ m i) = m k := by
  classical
  have hone : Polynomial.rootMultiplicity x (f k) = 1 := by
    have hpos := (Polynomial.rootMultiplicity_pos (hsep k hk).ne_zero).mpr hx
    have hle := Polynomial.rootMultiplicity_le_one_of_separable (hsep k hk) x
    omega
  rw [root_multiplicity_product s f m (fun i hi ↦ (hsep i hi).ne_zero)]
  rw [Finset.sum_eq_single k]
  · rw [hone, mul_one]
  · intro j hj hjk
    have hn : ¬ (f j).IsRoot x := by
      intro hjx
      obtain ⟨a, b, hab⟩ := hcop j hj hjk
      have he := congrArg (Polynomial.eval x) hab
      simp only [Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.IsRoot.def.mp hx, Polynomial.IsRoot.def.mp hjx,
        mul_zero, add_zero, Polynomial.eval_one] at he
      exact zero_ne_one he
    rw [Polynomial.rootMultiplicity_eq_zero hn, mul_zero]
  · exact fun h ↦ (h hk).elim

def combinationLinear (T : Tensor3 ℂ 4 4 4) : AssemblyVector →ₗ[ℂ] AssemblyMatrix where
  toFun := assemblyCombination T
  map_add' := by
    intro c d
    simp [assemblyCombination, add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro z c
    simp [assemblyCombination, Finset.smul_sum, smul_smul]

theorem generic_pencil_eval (p : Coefficients) (c : AssemblyVector) (z : ℂ) :
    (genericPencil p).eval₂ (MvPolynomial.eval c) z =
      MvPolynomial.eval (c - z • Pi.single 0 1) p := by
  have he : (Polynomial.eval₂RingHom (MvPolynomial.eval c) z).comp genericPencil =
      MvPolynomial.eval (c - z • Pi.single 0 1) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [genericPencil]
    · intro i
      by_cases hi : i = 0 <;> simp [genericPencil, hi]
  exact RingHom.congr_fun he p

/-- Specializing the universal translated determinant gives the characteristic
polynomial, with the dimension-four sign checked explicitly. -/
theorem generic_determinant_eval (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (c : AssemblyVector) (z : ℂ) :
    (genericPencil (step3DeterminantPolynomial T)).eval₂ (MvPolynomial.eval c) z =
      (assemblyCombination T c).charpoly.eval z := by
  rw [generic_pencil_eval, step3_determinant_polynomial_eval, Matrix.eval_charpoly]
  change (combinationLinear T (c - z • Pi.single 0 1)).det = _
  rw [map_sub, map_smul]
  change (assemblyCombination T c - z • assemblyCombination T (Pi.single 0 1)).det = _
  rw [combination_identity T hT]
  have he : assemblyCombination T c - z • (1 : AssemblyMatrix) =
      -(Matrix.scalar (Fin 4) z - assemblyCombination T c) := by
    rw [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
    exact (neg_sub _ _).symm
  rw [he, Matrix.det_neg]
  norm_num

/-- Evaluation in both the slice coefficients and the spectral parameter detects
equality of universal pencils. -/
theorem universal_pencil_ext (P Q : Polynomial Coefficients)
    (h : ∀ (c : AssemblyVector) (z : ℂ),
      P.eval₂ (MvPolynomial.eval c) z = Q.eval₂ (MvPolynomial.eval c) z) : P = Q := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro n
  apply MvPolynomial.funext
  intro c
  have he : P.map (MvPolynomial.eval c) = Q.map (MvPolynomial.eval c) := by
    apply Polynomial.funext
    intro z
    simpa only [Polynomial.eval₂_eq_eval_map] using h c z
  simpa only [Polynomial.coeff_map] using congrArg (fun p : Polynomial ℂ ↦ p.coeff n) he

/-- The matrix with independent slice coefficients. -/
def genericMatrix (T : Tensor3 ℂ 4 4 4) : Matrix (Fin 4) (Fin 4) Coefficients :=
  fun i j ↦ ∑ k, MvPolynomial.C (T k i j) * MvPolynomial.X k

theorem generic_matrix_eval (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector) :
    (genericMatrix T).map (MvPolynomial.eval c) = assemblyCombination T c := by
  ext i j
  simp [genericMatrix, assemblyCombination, mul_comm]

/-- The translated homogeneous determinant is the monic characteristic polynomial
over the coefficient ring itself, before any specialization or fraction-field map. -/
theorem generic_determinant_charpoly (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1) :
    genericPencil (step3DeterminantPolynomial T) = (genericMatrix T).charpoly := by
  apply universal_pencil_ext
  intro c z
  rw [generic_determinant_eval T hT, Polynomial.eval₂_eq_eval_map,
    ← Matrix.charpoly_map, generic_matrix_eval]

theorem generic_determinant_monic (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1) :
    (genericPencil (step3DeterminantPolynomial T)).Monic := by
  rw [generic_determinant_charpoly T hT]
  exact Matrix.charpoly_monic _

theorem generic_determinant_degree (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1) :
    (genericPencil (step3DeterminantPolynomial T)).natDegree = 4 := by
  rw [generic_determinant_charpoly T hT, Matrix.charpoly_natDegree_eq_dim]
  rfl

/-- Every translated determinant factor is primitive, so it is eligible for
Gauss's lemma. Monicity supplies this without a separate leading-term argument. -/
theorem generic_factor_primitive (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (G : Coefficients) (hG : G ∣ step3DeterminantPolynomial T) :
    (genericPencil G).IsPrimitive :=
  Polynomial.isPrimitive_of_dvd (generic_determinant_monic T hT).isPrimitive
    (map_dvd genericPencil hG)

abbrev GenericField := FractionRing Coefficients

/-- A determinant factor considered over the rational function field of the slices. -/
def genericFieldFactor (G : Coefficients) : Polynomial GenericField :=
  (genericPencil G).map (algebraMap Coefficients GenericField)

/-- Gauss's lemma completes the generic irreducibility argument of §2. -/
theorem generic_factor_irreducible (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (G : Coefficients) (hG : G ∣ step3DeterminantPolynomial T) (hGi : Irreducible G) :
    Irreducible (genericFieldFactor G) :=
  (generic_factor_primitive T hT G hG).irreducible_iff_irreducible_map_fraction_map.mp
    (generic_pencil_irreducible hGi)

theorem generic_factor_separable (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (G : Coefficients) (hG : G ∣ step3DeterminantPolynomial T) (hGi : Irreducible G) :
    (genericFieldFactor G).Separable :=
  (generic_factor_irreducible T hT G hG hGi).separable

theorem generic_pencil_dvd_iff (G H : Coefficients) :
    genericPencil G ∣ genericPencil H ↔ G ∣ H := by
  constructor
  · intro h
    have he := map_dvd genericShift h
    change genericShift (genericPencil G) ∣ genericShift (genericPencil H) at he
    have hG := RingHom.congr_fun generic_shift_coefficients G
    have hH := RingHom.congr_fun generic_shift_coefficients H
    change genericShift (genericPencil G) = Polynomial.C G at hG
    change genericShift (genericPencil H) = Polynomial.C H at hH
    rw [hG, hH] at he
    simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_C] using
      map_dvd (Polynomial.evalRingHom 0) he
  · exact map_dvd genericPencil

/-- Distinct irreducible determinant factors stay coprime over the rational
function field; no specialization or numerical eigenvalue calculation is used. -/
theorem generic_factor_coprime (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (G H : Coefficients) (hG : G ∣ step3DeterminantPolynomial T)
    (hGi : Irreducible G) (hGH : ¬G ∣ H) :
    IsCoprime (genericFieldFactor G) (genericFieldFactor H) := by
  classical
  let : EuclideanDomain (Polynomial GenericField) := Polynomial.instEuclideanDomain
  let : IsPrincipalIdealRing (Polynomial GenericField) :=
    EuclideanDomain.instIsPrincipalIdealRing
  apply (generic_factor_irreducible T hT G hG hGi).coprime_iff_not_dvd.mpr
  intro h
  apply hGH
  apply (generic_pencil_dvd_iff G H).mp
  exact (generic_factor_primitive T hT G hG).dvd_of_fraction_map_dvd_fraction_map h

/-- A factorization of the homogeneous determinant gives the same exponents in
the generic characteristic polynomial. -/
theorem generic_factorization {ι : Type*} (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (s : Finset ι) (G : ι → Coefficients) (m : ι → ℕ) (a : ℂ)
    (hF : step3DeterminantPolynomial T = MvPolynomial.C a * ∏ i ∈ s, G i ^ m i) :
    (genericMatrix T).charpoly.map (algebraMap Coefficients GenericField) =
      Polynomial.C (algebraMap Coefficients GenericField (MvPolynomial.C a)) *
        ∏ i ∈ s, genericFieldFactor (G i) ^ m i := by
  have he := congrArg (fun p : Coefficients ↦
    (genericPencil p).map (algebraMap Coefficients GenericField)) hF
  rw [generic_determinant_charpoly T hT] at he
  simpa only [map_mul, map_prod, map_pow, Polynomial.map_mul, Polynomial.map_prod,
    Polynomial.map_pow, genericFieldFactor, genericPencil, MvPolynomial.eval₂Hom_C,
    RingHom.comp_apply, Polynomial.map_C] using he

/-- At every root of an irreducible factor in any splitting extension, the
generic characteristic polynomial has exactly the exponent in the determinant.
This includes arbitrary multiple-root types; separability is needed only for
the individual irreducible factors. -/
theorem generic_root_multiplicity {ι E : Type*} [Field E] [Algebra GenericField E]
    (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (s : Finset ι) (G : ι → Coefficients) (m : ι → ℕ) (a : ℂ) (ha : a ≠ 0)
    (hF : step3DeterminantPolynomial T = MvPolynomial.C a * ∏ i ∈ s, G i ^ m i)
    (hdiv : ∀ i ∈ s, G i ∣ step3DeterminantPolynomial T)
    (hirr : ∀ i ∈ s, Irreducible (G i))
    (k : ι) (hk : k ∈ s) (hdistinct : ∀ j ∈ s, j ≠ k → ¬G k ∣ G j)
    (x : E) (hx : ((genericFieldFactor (G k)).map (algebraMap GenericField E)).IsRoot x) :
    Polynomial.rootMultiplicity x
      (((genericMatrix T).charpoly.map (algebraMap Coefficients GenericField)).map
        (algebraMap GenericField E)) = m k := by
  have hi : Function.Injective (fun b : ℂ ↦
      algebraMap GenericField E (algebraMap Coefficients GenericField (MvPolynomial.C b))) :=
    (algebraMap GenericField E).injective.comp
      ((IsFractionRing.injective Coefficients GenericField).comp
        (MvPolynomial.C_injective (Fin 4) ℂ))
  have han : algebraMap GenericField E
      (algebraMap Coefficients GenericField (MvPolynomial.C a)) ≠ 0 := by
    intro hz
    apply ha
    apply hi
    simpa only [map_zero] using hz
  rw [generic_factorization T hT s G m a hF]
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, Polynomial.map_pow]
  rw [Polynomial.rootMultiplicity_C_mul han]
  apply root_multiplicity_at_factor s
    (fun i ↦ (genericFieldFactor (G i)).map (algebraMap GenericField E)) m
    (fun i hi ↦ (generic_factor_separable T hT (G i) (hdiv i hi) (hirr i hi)).map)
    k hk ?_ x hx
  intro j hj hjk
  exact (generic_factor_coprime T hT (G k) (G j) (hdiv k hk) (hirr k hk)
    (hdistinct j hj hjk)).map (Polynomial.mapRingHom (algebraMap GenericField E))

theorem determinant_homogeneous (T : Tensor3 ℂ 4 4 4) :
    (step3DeterminantPolynomial T).IsHomogeneous 4 := by
  have hentry (i j : Fin 4) :
      (∑ k, MvPolynomial.C (T k i j) * MvPolynomial.X k).IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum Finset.univ _ 1
      (fun k _ ↦ MvPolynomial.isHomogeneous_C_mul_X (T k i j) k)
  change (genericMatrix T).det.IsHomogeneous 4
  rw [Matrix.det_apply']
  apply MvPolynomial.IsHomogeneous.sum Finset.univ _ 4
  intro σ _
  have hp : (∏ i : Fin 4, ∑ k, MvPolynomial.C (T k (σ i) i) *
      MvPolynomial.X k).IsHomogeneous 4 := by
    simpa using MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun _ ↦ 1)
      (fun i _ ↦ hentry (σ i) i)
  simpa only [map_intCast, genericMatrix] using hp.C_mul ((Equiv.Perm.sign σ : ℤ) : ℂ)

theorem determinant_total_degree (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1) :
    (step3DeterminantPolynomial T).totalDegree = 4 :=
  (determinant_homogeneous T).totalDegree (determinant_ne_zero T hT)

theorem irreducible_degree_pos (G : Coefficients) (hG : Irreducible G) :
    0 < G.totalDegree := by
  by_contra hpos
  have he := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_not_pos hpos)
  have hc : G.coeff 0 ≠ 0 := by
    intro hz
    apply hG.ne_zero
    rw [he, hz, map_zero]
  exact hG.not_isUnit (he ▸ (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C)

/-- The polynomial factorization part of §2: a repeated irreducible factor of
the quartic is linear, or its square is the entire determinant up to a nonzero scalar. -/
theorem repeated_factor_degree_cases (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (G : Coefficients) (hG : Irreducible G)
    (hsq : G ^ 2 ∣ step3DeterminantPolynomial T) :
    G.totalDegree = 1 ∨ ∃ a : ℂ, a ≠ 0 ∧ G.totalDegree = 2 ∧
      step3DeterminantPolynomial T = MvPolynomial.C a * G ^ 2 := by
  obtain ⟨H, hH⟩ := hsq
  have hHn : H ≠ 0 := by
    intro hz
    exact determinant_ne_zero T hT (by rw [hH, hz, mul_zero])
  have hGn : G ≠ 0 := hG.ne_zero
  have hdegree := determinant_total_degree T hT
  rw [hH, MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero 2 hGn) hHn,
    pow_two, MvPolynomial.totalDegree_mul_of_isDomain hGn hGn] at hdegree
  have hpos := irreducible_degree_pos G hG
  by_cases hlin : G.totalDegree = 1
  · exact Or.inl hlin
  · have htwo : G.totalDegree = 2 := by omega
    have hzero : H.totalDegree = 0 := by omega
    have he := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hzero
    have ha : H.coeff 0 ≠ 0 := by
      intro hz
      apply hHn
      rw [he, hz, map_zero]
    refine Or.inr ⟨H.coeff 0, ha, htwo, ?_⟩
    exact hH.trans ((congrArg (G ^ 2 * ·) he).trans (mul_comm _ _))

end Maxrank444.DeterminantFactors
