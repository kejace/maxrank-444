module

public import Maxrank444.Closure.C3RankReduction

/-!
# The adjugate cubic in the rank-three exclusion

Standalone algebra for §6 of `docs/research/step2_c2c3_proof.md` and its audit.
The hypotheses concerning localization and the leading repeated root are kept
explicit: no extraction from `PersistentCollision` is asserted here.

The actual cyclic numerator has no determinant-hyperplane factor, including at
multiple roots. Its squarefreeness follows from the supplied norm factorization
and inversion identity. The final lemmas transfer this to the adjugate trace
and exclude a repeated root vanishing at the parameter origin. Constructing the
inversion automorphism, proving the norm factorization, and extracting the
rank-three adjugate factorization and leading collision from the assembly data
remain outside these statements; `Gap_Step2C3RankReduction` is not discharged.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3RankThree

open scoped BigOperators

section Adjugate

variable {R : Type*} [CommRing R]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The cubic numerator, without any invertibility restriction on `S`. -/
def numerator (S : Matrix n n R) (x d : n → R) : R :=
  d ⬝ᵥ S.adjugate.mulVec x

/-- Specialization of the numerator commutes with every scalar ring map. -/
theorem map_numerator {K : Type*} [CommRing K] (f : R →+* K)
    (S : Matrix n n R) (x d : n → R) :
    f (numerator S x d) =
      numerator (f.mapMatrix S) (fun i ↦ f (x i)) (fun i ↦ f (d i)) := by
  simp only [numerator, ← f.map_adjugate]
  simp [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply]

/-- Rank-three adjugate factorization identifies the product of the three
quotient eigenvalues with the numerator. -/
theorem trace_adjugate_product (S G : Matrix n n R) (x d : n → R) (c : R)
    (hG : G.adjugate = c • Matrix.vecMulVec x d) :
    (S * G).adjugate.trace = c * numerator S x d := by
  simp only [Matrix.adjugate_mul_distrib, hG, Matrix.smul_mul,
    Matrix.vecMulVec_mul, Matrix.trace_smul, Matrix.trace_vecMulVec,
    Matrix.dotProduct_mulVec, numerator, smul_eq_mul, dotProduct_comm]

/-- A nonsingular multiplier gives exactly the determinant times an inverse
pairing. The determinant hypothesis guards the denominator. -/
theorem numerator_inverse {K : Type*} [Field K] (S : Matrix n n K)
    (x d : n → K) (hS : S.det ≠ 0) :
    numerator S x d = S.det * (d ⬝ᵥ S⁻¹.mulVec x) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, numerator]
  rw [← mul_assoc, mul_inv_cancel₀ hS, one_mul]

/-- This specialization is the nonvanishing test on a determinant hyperplane:
the adjugate there is a nonzero rank-one operator, and `x` pairs nontrivially
with both its row and its column. It also applies at a repeated root of `m`. -/
theorem numerator_rank_one (S : Matrix n n R) (x d e f : n → R) (c : R)
    (hS : S.adjugate = c • Matrix.vecMulVec e f) :
    numerator S x d = c * (d ⬝ᵥ e) * (f ⬝ᵥ x) := by
  simp only [numerator, hS, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
    dotProduct_smul, op_smul_eq_smul, smul_eq_mul]
  ring

theorem numerator_rank_one_ne_zero {K : Type*} [Field K]
    (S : Matrix n n K) (x d e f : n → K) (c : K)
    (hS : S.adjugate = c • Matrix.vecMulVec e f)
    (hc : c ≠ 0) (hd : d ⬝ᵥ e ≠ 0) (hx : f ⬝ᵥ x ≠ 0) :
    numerator S x d ≠ 0 := by
  rw [numerator_rank_one S x d e f c hS]
  exact mul_ne_zero (mul_ne_zero hc hd) hx

end Adjugate

section QuotientConstant

variable {R : Type*} [CommRing R]

/-- Removing the forced zero leaves minus the adjugate trace as the constant
coefficient. In dimension four this is the product of the quotient roots. -/
theorem quotient_constant (B : Matrix (Fin 4) (Fin 4) R) :
    B.charpoly.divX.coeff 0 = -B.adjugate.trace := by
  have hneg (k : ℕ) : (-1 : Polynomial R).coeff k = if k = 0 then -1 else 0 := by
    rw [Polynomial.coeff_neg, Polynomial.coeff_one]
    split_ifs <;> simp
  rw [Polynomial.coeff_divX]
  simp [Matrix.charpoly, Matrix.det_succ_row_zero,
    Matrix.charmatrix_apply, Matrix.adjugate_fin_succ_eq_det_submatrix,
    Matrix.trace, Matrix.diag, Matrix.submatrix_apply, Fin.sum_univ_succ,
    Polynomial.mul_coeff_one, Fin.succAbove]
  ring_nf
  simp only [hneg, Nat.one_ne_zero, ↓reduceIte]
  ring

end QuotientConstant

section Squarefree

variable {R S : Type*} [CommRing R]
  [UniqueFactorizationMonoid R] [CommRing S]

/-- Clear the localization obstruction. A prime whose image becomes a unit
must divide the determinant `N`. Nonvanishing on each determinant component
excludes such a prime from `F`. The determinant may have repeated factors. -/
theorem squarefree_of_localized (f : R →+* S) (F N : R) (hF : F ≠ 0)
    (hlocal : Squarefree (f F))
    (hden : ∀ p : R, Prime p → IsUnit (f p) → p ∣ N)
    (hboundary : ∀ p : R, Prime p → p ∣ N → ¬ p ∣ F) :
    Squarefree F := by
  apply (squarefree_iff_no_irreducibles hF).mpr
  intro p hp hsq
  have hu : IsUnit (f p) := hlocal _ (by
    simpa only [map_mul] using map_dvd f hsq)
  exact hboundary p hp.prime (hden p hp.prime hu)
    (dvd_of_mul_right_dvd hsq)

/-- Inversion is an automorphism of the unit locus. If it takes the numerator
to a unit times a squarefree linear form, its pullback is squarefree there. -/
theorem squarefree_of_inversion (e : S ≃+* S) (a l : S) (u : Sˣ)
    (he : e a = (u : S) * l) (hl : Squarefree l) : Squarefree a := by
  intro q hq
  have hd : e q * e q ∣ l := by
    have hh := map_dvd e.toRingHom hq
    change e (q * q) ∣ e a at hh
    rw [map_mul, he] at hh
    exact ((associated_unit_mul_left l (u : S) u.isUnit).dvd_iff_dvd_right).mp hh
  simpa using (hl _ hd).map e.symm.toMonoidHom

end Squarefree

section Localization

variable {R S : Type*} [CommRing R] [UniqueFactorizationMonoid R]
  [CommRing S] [Algebra R S]

/-- Squarefreeness survives localization. Clearing a squared numerator gives
`a² ∣ t F`; squarefreeness forces `a ∣ t`, so its localized image is a unit. -/
theorem squarefree_map_localization (M : Submonoid R) [IsLocalization M S]
    (F : R) (hF : Squarefree F) : Squarefree (algebraMap R S F) := by
  intro q hq
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj M q
  have ha : Associated (algebraMap R S a) q := by
    rw [← hs]
    exact associated_mul_unit_left _ _ (IsLocalization.map_units S s)
  have hsq : algebraMap R S (a * a) ∣ algebraMap R S F := by
    rw [map_mul]
    exact (mul_dvd_mul ha.dvd ha.dvd).trans hq
  obtain ⟨t, ht, hat⟩ :=
    (IsLocalization.toLocalizationMap M S).map_dvd_map.mp hsq
  have hat' : a ∣ t := hF.dvd_of_squarefree_of_mul_dvd_mul_left hat
  have hau : IsUnit (algebraMap R S a) :=
    isUnit_of_dvd_unit (map_dvd (algebraMap R S) hat')
      (IsLocalization.map_units S ⟨t, ht⟩)
  rw [← hs] at hau
  exact isUnit_of_mul_isUnit_left hau

omit [UniqueFactorizationMonoid R] in
/-- In a localization away from `N`, precisely the prime divisors of `N`
can become units. Only the direction needed for squarefreeness is asserted. -/
theorem prime_dvd_of_away_unit (N : R) [IsLocalization (Submonoid.powers N) S]
    (p : R) (hp : Prime p) (hu : IsUnit (algebraMap R S p)) : p ∣ N := by
  obtain ⟨s, hs, hps⟩ :=
    (IsLocalization.algebraMap_isUnit_iff (Submonoid.powers N)).mp hu
  obtain ⟨k, rfl⟩ := hs
  exact hp.dvd_of_dvd_pow hps

/-- The inversion argument of §6, with the actual localization API. A
squarefree linear form in the original coordinate ring remains squarefree
after localization; inversion pulls it back; the boundary test clears the
localization. Repeated determinant factors are permitted. -/
theorem squarefree_from_inversion (N F l : R)
    [IsLocalization (Submonoid.powers N) S]
    (e : S ≃+* S) (u : Sˣ)
    (he : e (algebraMap R S F) = (u : S) * algebraMap R S l)
    (hl : Squarefree l) (hF : F ≠ 0)
    (hboundary : ∀ p : R, Prime p → p ∣ N → ¬ p ∣ F) : Squarefree F := by
  apply squarefree_of_localized (algebraMap R S) F N hF
    (squarefree_of_inversion e _ _ u he
      (squarefree_map_localization (Submonoid.powers N) l hl))
  · exact fun p hp hu ↦ prime_dvd_of_away_unit (S := S) N p hp hu
  · exact hboundary

end Localization

section Boundary

variable {R K : Type*} [CommRing R] [CommRing K]

/-- One exact nonzero specialization on a hyperplane proves that its equation
does not divide the numerator. -/
theorem not_dvd_of_specialization (ε : R →+* K) (H F : R)
    (hH : ε H = 0) (hF : ε F ≠ 0) : ¬ H ∣ F := by
  rintro ⟨b, hb⟩
  apply hF
  rw [hb, map_mul, hH, zero_mul]

/-- Nonvanishing on each irreducible determinant hyperplane gives the boundary
test required above. The exponents can exceed one, as for a multiple root of
the quartic modulus. -/
theorem boundary_of_factored_norm [UniqueFactorizationMonoid R]
    {ι : Type*} [Fintype ι] (H : ι → R) (d : ι → ℕ) (c : Rˣ) (N F : R)
    (hN : N = (c : R) * ∏ i, H i ^ d i)
    (hH : ∀ i, Irreducible (H i)) (hF : ∀ i, ¬ H i ∣ F) :
    ∀ p : R, Prime p → p ∣ N → ¬ p ∣ F := by
  intro p hp hpN hpF
  rw [hN] at hpN
  have hpP : p ∣ ∏ i, H i ^ d i :=
    (hp.dvd_or_dvd hpN).resolve_left (fun h ↦
      hp.not_isUnit (isUnit_of_dvd_unit h c.isUnit))
  obtain ⟨i, _, hpi⟩ := (hp.dvd_finsetProd_iff (fun i ↦ H i ^ d i)).mp hpP
  have hi := hp.irreducible.associated_of_dvd (hH i) (hp.dvd_of_dvd_pow hpi)
  exact hF i (hi.symm.dvd.trans hpF)

end Boundary

section LinearForm

/-- Coordinate degrees are additive on nonzero products. The proof follows
`Mathlib/Algebra/MvPolynomial/NoZeroDivisors.lean`, `degreeOf_mul_eq`
(Apache 2.0), using only the equivalences already in the import cone. -/
private theorem degreeOf_mul_of_nonzero {σ K : Type*} [Field K]
    (p q : MvPolynomial σ K) (hp : p ≠ 0) (hq : q ≠ 0) (i : σ) :
    (p * q).degreeOf i = p.degreeOf i + q.degreeOf i := by
  classical
  simp_rw [MvPolynomial.degreeOf_eq_natDegree, map_mul, ← MvPolynomial.renameEquiv_apply]
  rw [Polynomial.natDegree_mul] <;>
    simpa [-MvPolynomial.renameEquiv_apply, EmbeddingLike.map_eq_zero_iff]

/-- A nonzero linear form is squarefree before localization. This also permits
a nonzero constant and does not require a chosen nonzero coefficient. -/
theorem squarefree_linear_form {σ K : Type*} [Field K]
    (F : MvPolynomial σ K) (hF : F ≠ 0) (hdeg : F.totalDegree ≤ 1) :
    Squarefree F := by
  classical
  intro q hq
  obtain ⟨b, hb⟩ := hq
  have hq0 : q ≠ 0 := by
    intro h
    exact hF (by simpa [h] using hb)
  have hb0 : b ≠ 0 := by
    intro h
    exact hF (by simpa [h] using hb)
  have hd (i : σ) : q.degreeOf i = 0 := by
    have hi := (MvPolynomial.degreeOf_le_totalDegree F i).trans hdeg
    rw [hb, degreeOf_mul_of_nonzero (q * q) b (mul_ne_zero hq0 hq0) hb0 i,
      degreeOf_mul_of_nonzero q q hq0 hq0 i] at hi
    omega
  have hc : q = MvPolynomial.C (q.coeff 0) := by
    apply MvPolynomial.vars_eq_empty_iff_eq_C.mp
    apply Finset.eq_empty_iff_forall_notMem.mpr
    exact fun i hi ↦ (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi) (hd i)
  rw [hc]
  apply IsUnit.map MvPolynomial.C (isUnit_iff_ne_zero.mpr ?_)
  intro h
  exact hq0 (by simpa [h] using hc)

end LinearForm

section RepeatedRoot

open Polynomial

variable {R : Type*} [CommRing R]

/-- A repeated root over the parameter ring contributes its square to the
constant coefficient. This also handles an identically zero repeated root. -/
theorem root_square_dvd_constant (p : R[X]) (ρ : R)
    (h : (X - C ρ) ^ 2 ∣ p) : ρ * ρ ∣ p.coeff 0 := by
  simpa [pow_two] using map_dvd (Polynomial.constantCoeff (R := R)) h

/-- Squarefreeness of the constant coefficient excludes every repeated root
which is a nonunit of the parameter ring. -/
theorem no_repeated_root (p : R[X]) (ρ : R) (hp : Squarefree (p.coeff 0))
    (hρ : ¬ IsUnit ρ) : ¬ (X - C ρ) ^ 2 ∣ p := by
  exact fun h ↦ hρ (hp ρ (root_square_dvd_constant p ρ h))

/-- A homogeneous linear root vanishes at the origin, so it cannot be a unit.
The statement uses only its vanishing under a specified specialization. -/
theorem not_isUnit_of_specialization {K : Type*} [CommRing K] [Nontrivial K]
    (ε : R →+* K) (ρ : R) (hρ : ε ρ = 0) : ¬ IsUnit ρ := by
  exact fun h ↦ (h.map ε).ne_zero hρ

/-- The terminal contradiction for the leading quotient cubic. -/
theorem no_repeated_root_of_squarefree_trace (B : Matrix (Fin 4) (Fin 4) R)
    (ρ : R) (hB : Squarefree B.adjugate.trace) (hρ : ¬ IsUnit ρ) :
    ¬ (X - C ρ) ^ 2 ∣ B.charpoly.divX := by
  apply no_repeated_root _ ρ _ hρ
  rw [quotient_constant]
  exact fun q hq ↦ hB q (by simpa only [dvd_neg] using hq)

/-- Once the rank-three adjugate is factored, the squarefree numerator rules
out a leading repeated root. No simplicity of the spectrum is assumed. -/
theorem leading_collision_exclusion (L G : Matrix (Fin 4) (Fin 4) R)
    (x d : Fin 4 → R) (c : Rˣ)
    (hG : G.adjugate = (c : R) • Matrix.vecMulVec x d)
    (hF : Squarefree (numerator L x d)) (ρ : R) (hρ : ¬ IsUnit ρ) :
    ¬ (X - C ρ) ^ 2 ∣ (L * G).charpoly.divX := by
  apply no_repeated_root_of_squarefree_trace _ ρ _ hρ
  rw [trace_adjugate_product L G x d (c : R) hG]
  exact (associated_unit_mul_left _ _ c.isUnit).squarefree_iff.mpr hF

end RepeatedRoot

section DeterminantHyperplanes

open Polynomial UpperBound.Step2Cyclic
open scoped Classical

variable {K : Type*} [Field K]

/-- At the multiplier `θ-z`, the adjugate is explicitly rank one. This
cofactor identity requires only the root equation, including at multiple roots.
The last entry of its column is one, so this adjugate never vanishes. -/
theorem companion_adjugate_at_root (m : K[X]) (θ : K)
    (hroot : θ ^ 4 + m.coeff 3 * θ ^ 3 + m.coeff 2 * θ ^ 2 +
      m.coeff 1 * θ + m.coeff 0 = 0) :
    (θ • (1 : Matrix (Fin 4) (Fin 4) K) - companion m).adjugate =
      Matrix.vecMulVec
        ![θ ^ 3 + m.coeff 3 * θ ^ 2 + m.coeff 2 * θ + m.coeff 1,
          θ ^ 2 + m.coeff 3 * θ + m.coeff 2, θ + m.coeff 3, 1]
        ![1, θ, θ ^ 2, θ ^ 3] := by
  have hc : m.coeff 0 = -(θ ^ 4 + m.coeff 3 * θ ^ 3 +
      m.coeff 2 * θ ^ 2 + m.coeff 1 * θ) := by
    linear_combination hroot
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [companion, Matrix.adjugate_fin_succ_eq_det_submatrix,
      Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove,
      Matrix.smul_apply, Matrix.vecMulVec_apply, hc] <;> ring

/-- The numerator at this explicit point of the determinant hyperplane is
exactly `x(θ)²`, with no derivative of `m` in the denominator. -/
theorem companion_numerator_at_root (m : K[X]) (x : Fin 4 → K) (θ : K)
    (hroot : θ ^ 4 + m.coeff 3 * θ ^ 3 + m.coeff 2 * θ ^ 2 +
      m.coeff 1 * θ + m.coeff 0 = 0) :
    numerator (θ • (1 : Matrix (Fin 4) (Fin 4) K) - companion m)
      x (dualVec (fun i ↦ m.coeff i) x) = ((ofFn 4 x).eval θ) ^ 2 := by
  rw [numerator, companion_adjugate_at_root m θ hroot]
  simp [Matrix.mulVec, Matrix.vecMulVec, dualVec, dotProduct,
    Fin.sum_univ_succ, ofFn_eq_sum_monomial]
  ring

/-- Convert an actual quartic root to the coefficient equation used by the
cofactor certificate. -/
theorem quartic_root_equation (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (θ : K) (hθ : m.eval θ = 0) :
    θ ^ 4 + m.coeff 3 * θ ^ 3 + m.coeff 2 * θ ^ 2 +
      m.coeff 1 * θ + m.coeff 0 = 0 := by
  have he := congrArg (Polynomial.eval θ) (modulus_expansion m hm hd)
  simpa [ofFn_eq_sum_monomial, Fin.sum_univ_succ, add_comm, add_left_comm,
    add_assoc] using he.symm.trans hθ

/-- Evaluation at any root takes units of the cyclic algebra to nonzero
scalars. This is valid for nonreduced quotient algebras too. -/
theorem unit_evaluation_ne_zero (m : K[X]) (x : Fin 4 → K) (θ : K)
    (hθ : m.eval θ = 0) (hx : IsUnit (encode m x)) :
    (ofFn 4 x).eval θ ≠ 0 := by
  let ε : AdjoinRoot m →+* K :=
    AdjoinRoot.lift (RingHom.id K) θ (by simpa only [eval₂_id] using hθ)
  have hε : ε (encode m x) = (ofFn 4 x).eval θ := by
    simp only [ε, encode, AdjoinRoot.lift_mk, eval₂_id]
  exact hε ▸ (hx.map ε).ne_zero

/-- A concrete nonzero value on every determinant hyperplane. The witness is
the multiplier `θ-z`; no generic-point or separability hypothesis is used. -/
theorem companion_hyperplane_nonvanishing (m : K[X]) (hm : m.Monic)
    (hd : m.natDegree = 4) (x : Fin 4 → K) (hx : IsUnit (encode m x))
    (θ : K) (hθ : m.eval θ = 0) :
    numerator (θ • (1 : Matrix (Fin 4) (Fin 4) K) - companion m)
      x (dualVec (fun i ↦ m.coeff i) x) ≠ 0 := by
  rw [companion_numerator_at_root m x θ (quartic_root_equation m hm hd θ hθ)]
  exact pow_ne_zero 2 (unit_evaluation_ne_zero m x θ hθ hx)

end DeterminantHyperplanes

section UniversalMultiplier

open Polynomial UpperBound.Step2Cyclic
open scoped Classical

variable {K : Type*} [Field K]

/-- Multiplication by the generic element in the fixed cyclic power basis. -/
def universalMultiplier (m : K[X]) :
    Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K) :=
  ∑ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) K) •
    (MvPolynomial.C : K →+* MvPolynomial (Fin 4) K).mapMatrix (companion m ^ i.val)

/-- The actual polynomial numerator for a fixed cyclic generator `x`. -/
def cyclicNumerator (m : K[X]) (x : Fin 4 → K) : MvPolynomial (Fin 4) K :=
  numerator (universalMultiplier m) (fun i ↦ MvPolynomial.C (x i))
    (fun i ↦ MvPolynomial.C (dualVec (fun j ↦ m.coeff j) x i))

/-- The linear form `s ↦ φ(x²s)` obtained after inversion on the unit locus. -/
def inverseLinearForm (m : K[X]) (x : Fin 4 → K) : MvPolynomial (Fin 4) K :=
  ∑ i : Fin 4,
    MvPolynomial.C (dualVec (fun j ↦ m.coeff j)
      (productVec (fun j ↦ m.coeff j) x x) i) * MvPolynomial.X i

/-- Evaluation identifies the inverse linear form with the actual Frobenius
pairing on the possibly nonreduced quartic algebra. -/
theorem eval_inverseLinearForm (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (x s : Fin 4 → K) :
    MvPolynomial.eval s (inverseLinearForm m x) =
      pairing m hm (encode m x * encode m x) (encode m s) := by
  rw [mul_encode m hm hd, pairing_coordinates m hm hd]
  simp [inverseLinearForm]

theorem inverseLinearForm_degree (m : K[X]) (x : Fin 4 → K) :
    (inverseLinearForm m x).totalDegree ≤ 1 := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

/-- The linear form cannot vanish identically when `x` is a unit. Perfectness
of the pairing, rather than distinct roots of `m`, is the only input. -/
theorem inverseLinearForm_ne_zero (m : K[X]) (hm : m.Monic)
    (hd : m.natDegree = 4) (x : Fin 4 → K) (hx : IsUnit (encode m x)) :
    inverseLinearForm m x ≠ 0 := by
  let : Nontrivial (D m) := Function.Injective.nontrivial (encode_injective m hm hd)
  intro hz
  apply (hx.mul hx).ne_zero
  apply pairing_nondegenerate m hm hd
  intro w
  obtain ⟨s, rfl⟩ := encode_surjective m hm hd w
  have he := eval_inverseLinearForm m hm hd x s
  rw [hz, map_zero] at he
  exact he.symm

theorem inverseLinearForm_squarefree (m : K[X]) (hm : m.Monic)
    (hd : m.natDegree = 4) (x : Fin 4 → K) (hx : IsUnit (encode m x)) :
    Squarefree (inverseLinearForm m x) := by
  exact squarefree_linear_form _ (inverseLinearForm_ne_zero m hm hd x hx)
    (inverseLinearForm_degree m x)

/-- The equation `s(θ)=0` in the four multiplier coordinates. -/
def determinantHyperplane (θ : K) : MvPolynomial (Fin 4) K :=
  ∑ i : Fin 4, MvPolynomial.C (θ ^ i.val) * MvPolynomial.X i

/-- Each determinant hyperplane is prime: its coefficient in the constant
multiplier coordinate is one, independently of the root multiplicity. -/
theorem determinantHyperplane_prime (θ : K) : Prime (determinantHyperplane θ) := by
  apply (MulEquiv.prime_iff (MvPolynomial.finSuccEquiv K 3)).mp
  have hcases (i : Fin 4) :
      Fin.cases (X : Polynomial (MvPolynomial (Fin 3) K))
        (fun k ↦ C (MvPolynomial.X k)) i =
      ![X, C (MvPolynomial.X 0), C (MvPolynomial.X 1), C (MvPolynomial.X 2)] i := by
    fin_cases i <;> rfl
  have he : MvPolynomial.finSuccEquiv K 3 (determinantHyperplane θ) =
      X - C (-(MvPolynomial.C θ * MvPolynomial.X (0 : Fin 3) +
        MvPolynomial.C (θ ^ 2) * MvPolynomial.X (1 : Fin 3) +
        MvPolynomial.C (θ ^ 3) * MvPolynomial.X (2 : Fin 3))) := by
    simp [determinantHyperplane, Fin.sum_univ_succ,
      MvPolynomial.finSuccEquiv_apply, hcases, add_assoc]
    ring
  rw [he]
  exact Polynomial.prime_X_sub_C _

theorem eval_universalMultiplier (m : K[X]) (s : Fin 4 → K) :
    (MvPolynomial.eval s).mapMatrix (universalMultiplier m) =
      ∑ i : Fin 4, s i • companion m ^ i.val := by
  ext r c
  simp [universalMultiplier, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

theorem eval_cyclicNumerator (m : K[X]) (x s : Fin 4 → K) :
    MvPolynomial.eval s (cyclicNumerator m x) =
      numerator (∑ i : Fin 4, s i • companion m ^ i.val)
        x (dualVec (fun i ↦ m.coeff i) x) := by
  rw [cyclicNumerator, map_numerator, eval_universalMultiplier]
  simp only [MvPolynomial.eval_C]

/-- The exact value at the explicit multiplier `θ-z`. -/
theorem eval_cyclicNumerator_at_root (m : K[X]) (hm : m.Monic)
    (hd : m.natDegree = 4) (x : Fin 4 → K) (θ : K) (hθ : m.eval θ = 0) :
    MvPolynomial.eval ![θ, -1, 0, 0] (cyclicNumerator m x) =
      ((ofFn 4 x).eval θ) ^ 2 := by
  rw [eval_cyclicNumerator]
  have hs : (∑ i : Fin 4, (![θ, -1, 0, 0] : Fin 4 → K) i • companion m ^ i.val) =
      θ • (1 : Matrix (Fin 4) (Fin 4) K) - companion m := by
    simp [Fin.sum_univ_succ, sub_eq_add_neg]
  rw [hs]
  exact companion_numerator_at_root m x θ (quartic_root_equation m hm hd θ hθ)

/-- No determinant hyperplane divides the actual cyclic numerator. This is a
polynomial divisibility statement, not merely generic nonvanishing. -/
theorem determinantHyperplane_not_dvd (m : K[X]) (hm : m.Monic)
    (hd : m.natDegree = 4) (x : Fin 4 → K) (hx : IsUnit (encode m x))
    (θ : K) (hθ : m.eval θ = 0) :
    ¬ determinantHyperplane θ ∣ cyclicNumerator m x := by
  apply not_dvd_of_specialization (MvPolynomial.eval ![θ, -1, 0, 0])
  · simp [determinantHyperplane, Fin.sum_univ_succ]
  · rw [eval_cyclicNumerator_at_root m hm hd x θ hθ]
    exact pow_ne_zero 2 (unit_evaluation_ne_zero m x θ hθ hx)

/-- One root already certifies that the numerator is a nonzero polynomial. -/
theorem cyclicNumerator_ne_zero (m : K[X]) (hm : m.Monic)
    (hd : m.natDegree = 4) (x : Fin 4 → K) (hx : IsUnit (encode m x))
    (θ : K) (hθ : m.eval θ = 0) : cyclicNumerator m x ≠ 0 := by
  intro hz
  have he := eval_cyclicNumerator_at_root m hm hd x θ hθ
  rw [hz, map_zero] at he
  exact (pow_ne_zero 2 (unit_evaluation_ne_zero m x θ hθ hx)) he.symm

/-- Squarefreeness of the actual cyclic numerator from the two remaining
coordinate identities: inversion on the unit locus and factorization of the
norm. Every boundary nondivisibility and the nonzero linear form are proved
above. The root list may have repetitions. -/
theorem cyclicNumerator_squarefree_of_inversion (m : K[X]) (hm : m.Monic)
    (hd : m.natDegree = 4) (x : Fin 4 → K) (hx : IsUnit (encode m x))
    (θ : Fin 4 → K) (hθ : ∀ i, m.eval (θ i) = 0)
    (hN : (universalMultiplier m).det = ∏ i, determinantHyperplane (θ i))
    {S : Type*} [CommRing S] [Algebra (MvPolynomial (Fin 4) K) S]
    [IsLocalization (Submonoid.powers (universalMultiplier m).det) S]
    (e : S ≃+* S) (u : Sˣ)
    (he : e (algebraMap (MvPolynomial (Fin 4) K) S (cyclicNumerator m x)) =
      (u : S) * algebraMap (MvPolynomial (Fin 4) K) S (inverseLinearForm m x)) :
    Squarefree (cyclicNumerator m x) := by
  apply squarefree_from_inversion (universalMultiplier m).det (cyclicNumerator m x)
    (inverseLinearForm m x) e u he (inverseLinearForm_squarefree m hm hd x hx)
    (cyclicNumerator_ne_zero m hm hd x hx (θ 0) (hθ 0))
  apply boundary_of_factored_norm (fun i : Fin 4 ↦ determinantHyperplane (θ i))
    (fun _ ↦ 1) 1 (universalMultiplier m).det (cyclicNumerator m x)
  · simpa only [Units.val_one, one_mul, pow_one] using hN
  · exact fun i ↦ (determinantHyperplane_prime (θ i)).irreducible
  · exact fun i ↦ determinantHyperplane_not_dvd m hm hd x hx (θ i) (hθ i)

/-- Transfer squarefreeness to the actual adjugate trace of the leading
family. The nonzero scalar in the rank-three adjugate becomes a unit in the
coefficient ring, so it introduces no squared factors. -/
theorem cyclic_trace_squarefree (m : K[X]) (x : Fin 4 → K)
    (G : Matrix (Fin 4) (Fin 4) K) (c : K) (hc : c ≠ 0)
    (hG : G.adjugate = c • Matrix.vecMulVec x (dualVec (fun i ↦ m.coeff i) x))
    (hF : Squarefree (cyclicNumerator m x)) :
    Squarefree ((universalMultiplier m *
      (MvPolynomial.C : K →+* MvPolynomial (Fin 4) K).mapMatrix G).adjugate.trace) := by
  let f : K →+* MvPolynomial (Fin 4) K := MvPolynomial.C
  have hmap : (f.mapMatrix G).adjugate =
      f c • Matrix.vecMulVec (fun i ↦ f (x i))
        (fun i ↦ f (dualVec (fun j ↦ m.coeff j) x i)) := by
    rw [← f.map_adjugate, hG]
    ext i j
    simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
  rw [trace_adjugate_product (universalMultiplier m) (f.mapMatrix G)
    (fun i ↦ f (x i)) (fun i ↦ f (dualVec (fun j ↦ m.coeff j) x i)) (f c) hmap]
  exact (associated_unit_mul_left _ _
    (IsUnit.map f (isUnit_iff_ne_zero.mpr hc))).squarefree_iff.mpr hF

/-- The rank-three leading quotient cannot have a repeated homogeneous linear
root, including an identically zero root. Vanishing at the origin is the only
property of the linear root needed in this terminal step. -/
theorem cyclic_leading_collision_exclusion (m : K[X]) (x : Fin 4 → K)
    (G : Matrix (Fin 4) (Fin 4) K) (c : K) (hc : c ≠ 0)
    (hG : G.adjugate = c • Matrix.vecMulVec x (dualVec (fun i ↦ m.coeff i) x))
    (hF : Squarefree (cyclicNumerator m x)) (ρ : MvPolynomial (Fin 4) K)
    (hρ : MvPolynomial.constantCoeff ρ = 0) :
    ¬ (X - C ρ) ^ 2 ∣ (universalMultiplier m *
      (MvPolynomial.C : K →+* MvPolynomial (Fin 4) K).mapMatrix G).charpoly.divX := by
  apply no_repeated_root_of_squarefree_trace _ ρ (cyclic_trace_squarefree m x G c hc hG hF)
  exact not_isUnit_of_specialization MvPolynomial.constantCoeff ρ hρ

end UniversalMultiplier

end Maxrank444.C3RankThree
