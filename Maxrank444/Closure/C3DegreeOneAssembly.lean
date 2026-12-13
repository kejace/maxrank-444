module

public import Maxrank444.Closure.C3DegreeOneOrientation
public import Maxrank444.Closure.C3NonzeroProductMoments
public import Maxrank444.Closure.C3RestrictedIndependence

/-!
# Assembly of the degree-one annihilator case

The support eigenvalue is extracted from the actual (possibly nonmonic)
annihilator modulus. The zero-support reductions below apply after the
translation in §7.3 of `docs/research/step2_c2c3_proof.md`.

The remaining connection to the general companion input is explicit:

* Transport the actual interpolation operators, persistence, coefficients,
  and moment form through translation by the eigenvalue in `degree_one_support`.
* After `zero_support_constraints`, subtract the affine multiplier to obtain
  the base `γ L_e`, where `e = m/X`. Transport the quotient cubic accordingly.
* In the resulting restriction coordinates, establish
  `tr B = 2κ + l(u)` and `T + κ I = B + j d*`. Here
  `κ = γ (m.coeff 2 * σ - tr(M) * σ₁ + σ₂)` and `l = 0`.
  `zero_root_of_trace_and_shift` then gives the unshifted zero root required
  by `normalized_support_contradiction` on the actual spectral open.

The hyperplane eigenvalue comparison itself is proved here from the original
companion persistence hypotheses; it is not an additional spectral premise.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3DegreeOneAssembly

open Polynomial UpperBound.Step2Cyclic Step2Closure
open C3RigidityBalance C3RigidityAnnihilator C3Equation14Reduction
open C3Persistence.CyclicAlgebra C3ZeroProductPairings C3RestrictionFrame

section Support

variable {K : Type*} [Field K]

/-- Degree one gives a supporting eigenvalue without assuming that the literal
Euclidean annihilator modulus is monic, or that the quartic is squarefree. -/
theorem degree_one_support (m : K[X]) (hm : m.Monic) (g : D m)
    (hn : (annihilatorModulus m hm g).natDegree = 1) :
    ∃ r : K, monicModulus m hm g = X - C r ∧
      (X - C r) ∣ m ∧ Lz m g = r • g := by
  classical
  let q := monicModulus m hm g
  have hq : q = X - C (-q.coeff 0) := by
    simpa only [sub_neg_eq_add, map_neg, neg_neg] using
      (monicModulus_monic m hm g).eq_X_add_C
        ((monicModulus_natDegree m hm g).trans hn)
  have hz : g * AdjoinRoot.mk m q = 0 := by
    apply (annihilatorProjection_eq_zero_iff m hm g _).mp
    rw [annihilatorProjection_mk, AdjoinRoot.mk_eq_zero]
    exact dvd_normalize_iff.mpr dvd_rfl
  refine ⟨-q.coeff 0, hq, hq ▸ monicModulus_dvd m hm g, ?_⟩
  rw [hq, map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at hz
  simpa only [mul_sub, Algebra.smul_def, AdjoinRoot.algebraMap_eq, Lz, mul_comm,
    sub_eq_zero] using hz

end Support

section ZeroSupport

variable {K : Type*} [Field K]
variable (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)

include hd

/-- A nonzero vector killed by the root has nonzero top coefficient. -/
theorem support_top_ne_zero (g : D m) (hg : g ≠ 0) (hzg : Lz m g = 0) :
    φ m hm g ≠ 0 := by
  exact fun hz ↦ hg (pairing_nondegenerate m hm hd g (fun w ↦ by
    simp only [pairing, C3RigidityInvertibility.support_mul_evaluation m hm g w hzg,
      map_smul, hz, smul_zero]))

theorem support_unit_pairing_ne_zero (g : D m) (hg : g ≠ 0)
    (hzg : Lz m g = 0) (u : (D m)ˣ) : pairing m hm g u.val ≠ 0 := by
  apply support_top_ne_zero m hm hd (g * u.val)
  · exact fun hz ↦ hg (u.mul_left_eq_zero.mp hz)
  · change AdjoinRoot.root m * (g * u.val) = 0
    rw [← mul_assoc]
    change Lz m g * u.val = 0
    rw [hzg, zero_mul]

omit hd in
/-- On zero support, the two root terms of (14) disappear. -/
theorem support_row (g : D m) (hzg : Lz m g = 0)
    (l σ σ₁ : D m →ₗ[K] K) (β γ : K) (u : D m) :
    g * rigidityRow m l σ σ₁ β γ u = l u • g := by
  have hz : g * AdjoinRoot.root m = 0 := by simpa only [Lz, mul_comm] using hzg
  have hz₂ : g * AdjoinRoot.root m ^ 2 = 0 := by
    rw [pow_two, ← mul_assoc, hz, zero_mul]
  simp only [rigidityRow_apply, mul_add, mul_smul_comm, mul_one,
    hz, hz₂, smul_zero, add_zero]

variable [CharZero K]

/-- Equation (14) determines the entire linear form in degree one. Its only
possible value is a multiple of evaluation at the supporting eigenvalue.
It does not eliminate either higher multiplier coefficient. -/
theorem linear_form_on_zero_support (g : D m) (hg : g ≠ 0) (hzg : Lz m g = 0)
    (l σ σ₁ : D m →ₗ[K] K) (β γ k : K)
    (h14 : ∀ u : (D m)ˣ,
      pairing m hm (g * u.inv) (rigidityRow m l σ σ₁ β γ u.val) = k) :
    (∀ u : D m, l u = l 1 * (representative m hm u).coeff 0) ∧
      l 1 * φ m hm g = k := by
  have htop := support_top_ne_zero m hm hd g hg hzg
  constructor
  · intro u
    have he := congrArg (φ m hm)
      (balance_of_inverse_pairing m hm hd g _ k h14 u)
    rw [support_row m g hzg l σ σ₁ β γ u,
      support_row m g hzg l σ σ₁ β γ 1, smul_mul_assoc,
      C3RigidityInvertibility.support_mul_evaluation m hm g u hzg] at he
    simp only [map_smul, smul_smul, smul_eq_mul] at he
    exact mul_right_cancel₀ htop he
  · have he := h14 1
    simp only [Units.val_one, Units.inv_eq_val_inv, inv_one, mul_one] at he
    change φ m hm (g * rigidityRow m l σ σ₁ β γ 1) = k at he
    simpa only [support_row m g hzg l σ σ₁ β γ 1,
      map_smul, smul_eq_mul] using he

end ZeroSupport

section Compression

/-- The eigenvalue comparison on `σ = 0`, in ambient coordinates. The frame
and the identification of the repeated root are constructed from collision. -/
theorem kernel_eigenvalue_moment (v : AssemblyVector) (hv : v ≠ 0)
    (B : AssemblyMatrix) (hB : Matrix.vecMul v B = 0)
    (i j d y : AssemblyVector) (hi : v ⬝ᵥ i = 0) (hj : v ⬝ᵥ j = 0)
    (hyv : v ⬝ᵥ y = 0) (hy : y ≠ 0) (hdy : d ⬝ᵥ y = 0)
    (k : ℂ) (heigen : B.mulVec y = k • y) (hτ : d ⬝ᵥ i ≠ 0)
    (hcollision : ∀ c : ℂ,
      ¬ (B + Matrix.vecMulVec (j + c • i) d).charpoly.divX.Separable) :
    d ⬝ᵥ B.mulVec i = (d ⬝ᵥ i) * (B.trace - 2 * k) := by
  obtain ⟨r, hr, hmoment⟩ :=
    C3NonzeroProductMoments.kernel_pencil_constraints v hv B hB i j d hi hj hcollision
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hv
  let Bq := C3RestrictionFrame.quotient v p B
  let iq := (selector p).mulVec i
  let jq := (selector p).mulVec j
  let dq := Matrix.vecMul d (frame v p)
  let yq := (selector p).mulVec y
  have hchar (c : ℂ) := frame_update_divX v p hp B hB i j d hi hj c
  have hs (c : ℂ) : (X - C r) ^ 2 ∣
      (Bq + Matrix.vecMulVec (jq + c • iq) dq).charpoly := by
    rw [← hchar c]
    exact hr c
  have hrec : (frame v p).mulVec yq = y := frame_reconstruct v p hp y hyv
  have hrec_i : (frame v p).mulVec iq = i := frame_reconstruct v p hp i hi
  have hτq : dq ⬝ᵥ iq ≠ 0 := by
    simpa only [dq, ← Matrix.dotProduct_mulVec, hrec_i] using hτ
  have hyq : yq ≠ 0 := by
    intro hz
    exact hy (hrec.symm.trans (by rw [hz, Matrix.mulVec_zero]))
  have hdyq : dq ⬝ᵥ yq = 0 := by
    simpa only [dq, ← Matrix.dotProduct_mulVec, hrec] using hdy
  have heigenq : Bq.mulVec yq = k • yq := by
    simp only [Bq, C3RestrictionFrame.quotient, ← Matrix.mulVec_mulVec, hrec,
      heigen, Matrix.mulVec_smul, yq]
  have hkr : k = r := C3RigidityCompression.compression_eigenvalue_eq Bq iq dq yq
    r k hτq (C3RankOneRigidity.common_factor_dvd_adjugatePolynomial Bq iq jq dq _
      (by simpa only [zero_smul, add_zero] using hs 0) (hs 1)) hyq hdyq heigenq
  exact hkr ▸ hmoment

end Compression

section Companion

variable (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)
variable (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ) (a d : D m)

/-- The comparison required on the units of `σ = 0` follows from the actual
companion persistence hypotheses. Only nonvanishing of the slope pairing
remains a separate premise here. -/
theorem companion_sigma_zero_comparison
    (hG : cyclicDifference (companion m) (matrix m hm hd A)
      (coordinates m hm x.val) =
        Matrix.vecMulVec (coordinates m hm a) (frobeniusRow m hm d))
    (hxa : φ m hm (x.val * a) = 0) (hxd : φ m hm (x.val * d) = 0)
    (hp : PersistentCollision (companion m)
      (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
      (matrix m hm hd A) (coordinates m hm x.val))
    (u : (D m)ˣ) (s : ℂ)
    (hσ : pairing m hm u.val x.val = 0)
    (hτ : frobeniusRow m hm d ⬝ᵥ
      coordinates m hm ((↑u⁻¹ : D m) * x.val * a) ≠ 0)
    (hmu : frobeniusRow m hm d ⬝ᵥ
      (C3RigidityMoments.db (companion m) (coordinates m hm x.val)
        (frobeniusRow m hm u.val) (C3AffineRankOne.coefficients m hm hd A x.val 2)
        (C3AffineRankOne.coefficients m hm hd A x.val 3)).mulVec
        (coordinates m hm ((↑u⁻¹ : D m) * x.val * a)) =
      (frobeniusRow m hm d ⬝ᵥ
        coordinates m hm ((↑u⁻¹ : D m) * x.val * a)) * s) :
    (C3AffineRankOne.coefficients m hm hd A x.val 2 +
        C3AffineRankOne.coefficients m hm hd A x.val 3 * (companion m).trace) *
      pairing m hm u.val (Lz m x.val) + s = 0 := by
  let β := C3AffineRankOne.coefficients m hm hd A x.val 2
  let γ := C3AffineRankOne.coefficients m hm hd A x.val 3
  let v := frobeniusRow m hm u.val
  let y := coordinates m hm x.val
  let i := coordinates m hm ((↑u⁻¹ : D m) * x.val * a)
  let j := C3AffineRankOne.offset m hm u x a
  let B := C3RigidityMoments.db (companion m) y v β γ
  let σ₁ := v ⬝ᵥ (companion m).mulVec y
  let σ₂ := v ⬝ᵥ (companion m ^ 2).mulVec y
  have hσv : v ⬝ᵥ y = 0 := (row_coordinates_pairing m hm hd _ _).trans hσ
  have hi : v ⬝ᵥ i = 0 := by
    simpa only [pow_zero, one_mul, Matrix.one_mulVec, hxa] using
      scaled_power_pairing m hm hd x.val a u 0
  have hj : v ⬝ᵥ j = 0 := by
    simpa only [C2SpectralOpen.CyclicWitness.frobeniusMatrix_mulVec, frobeniusRow] using
      C3AffineRankOne.offset_kernel m hm hd u x a (by
        simpa only [one_smul] using
          C3RescaledKrylov.rescaled_krylov_det m hm hd u 1 one_ne_zero)
  have hy : y ≠ 0 := by
    intro hz
    change coordinates m hm x.val = 0 at hz
    apply C3RankOneCollision.unit_row_ne_zero m hm hd x
    change dualVec (fun j ↦ m.coeff j.val) (coordinates m hm x.val) = 0
    rw [← C2SpectralOpen.CyclicWitness.frobeniusMatrix_mulVec m (coordinates m hm x.val), hz,
      Matrix.mulVec_zero]
  have hdy : frobeniusRow m hm d ⬝ᵥ y = 0 := by
    rw [row_coordinates_pairing m hm hd]
    simpa only [pairing, mul_comm] using hxd
  have hmoment := kernel_eigenvalue_moment v
    (C3RankOneCollision.unit_row_ne_zero m hm hd u) B
    (C3MultiplierContribution.db_left_kernel _ _ _ _ _)
    i j (frobeniusRow m hm d) y hi hj hσv hy hdy (β * σ₁ + γ * σ₂)
    (C3RigidityCompression.sigma_zero_eigenvector _ _ _ _ β γ rfl hσv) hτ
    (C3RankOneCollision.explicit_pencil_collision m hm hd A x a d hG hxa hxd hp u)
  have hvalue : B.trace - 2 * (β * σ₁ + γ * σ₂) = s :=
    mul_left_cancel₀ hτ (hmoment.symm.trans hmu)
  have htrace := C3RigidityCompression.sigma_zero_trace _ B y v β γ rfl hσv
  have hσ₁ : σ₁ = pairing m hm u.val (Lz m x.val) := by
    simpa only [σ₁, v, y, pow_one, Lz, pairing, mul_assoc] using
      coordinates_power_pairing m hm hd u.val x.val 1
  change (β + γ * (companion m).trace) * pairing m hm u.val (Lz m x.val) + s = 0
  rw [← hσ₁]
  linear_combination htrace - hvalue

/-- The first half of §7.3 from the original companion hypotheses and the
single linear moment form. Translation to zero support is explicit in `h0`
and `hzg`. No additional trace or eigenvalue assertion is assumed.

In particular, the branch with vanishing cubic coefficient is finished by
the first conjunct. In the other branch, the last conjunct supplies the
product-moment premise of `terminal_on_open_in_one_orientation`. -/
theorem zero_support_constraints
    (hG : cyclicDifference (companion m) (matrix m hm hd A)
      (coordinates m hm x.val) =
        Matrix.vecMulVec (coordinates m hm a) (frobeniusRow m hm d))
    (had : a * d ≠ 0)
    (hxa : φ m hm (x.val * a) = 0) (hxd : φ m hm (x.val * d) = 0)
    (hp : PersistentCollision (companion m)
      (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
      (matrix m hm hd A) (coordinates m hm x.val))
    (h0 : m.eval 0 = 0) (hzg : Lz m (x.val * a * d) = 0)
    (l : D m →ₗ[ℂ] ℂ)
    (hmu : ∀ u : (D m)ˣ, frobeniusRow m hm d ⬝ᵥ
      (C3RigidityMoments.db (companion m) (coordinates m hm x.val)
        (frobeniusRow m hm u.val) (C3AffineRankOne.coefficients m hm hd A x.val 2)
        (C3AffineRankOne.coefficients m hm hd A x.val 3)).mulVec
        (coordinates m hm ((↑u⁻¹ : D m) * x.val * a)) =
      (frobeniusRow m hm d ⬝ᵥ
        coordinates m hm ((↑u⁻¹ : D m) * x.val * a)) * l u.val) :
    C3AffineRankOne.coefficients m hm hd A x.val 2 =
        -(C3AffineRankOne.coefficients m hm hd A x.val 3 * (companion m).trace) ∧
      l = 0 ∧
      C3AffineRankOne.coefficients m hm hd A x.val 3 *
        φ m hm (AdjoinRoot.root m * x.val * a) *
        φ m hm (AdjoinRoot.root m * x.val * d) = 0 := by
  let β := C3AffineRankOne.coefficients m hm hd A x.val 2
  let γ := C3AffineRankOne.coefficients m hm hd A x.val 3
  have hg : x.val * a * d ≠ 0 := by
    exact fun hz ↦ had (x.mul_right_eq_zero.mp (by simpa only [mul_assoc] using hz))
  obtain ⟨hl, hk⟩ := linear_form_on_zero_support m hm hd (x.val * a * d) hg hzg l
    (moment m hm x.val) (moment m hm (Lz m x.val)) β γ
    (γ * φ m hm (AdjoinRoot.root m * x.val * a) *
      φ m hm (AdjoinRoot.root m * x.val * d))
    (fun u ↦ C3NonzeroProductMoments.equation14_of_moment m hm hd x a d u l β γ hxd (hmu u))
  have hτ (u : (D m)ˣ) : frobeniusRow m hm d ⬝ᵥ
      coordinates m hm ((↑u⁻¹ : D m) * x.val * a) ≠ 0 := by
    have he := C3NonzeroProductMoments.product_power_pairing m hm hd x.val a d u 0
    simp only [pow_zero, Matrix.one_mulVec, pairing, mul_one] at he
    rw [he]
    exact support_unit_pairing_ne_zero m hm hd (x.val * a * d) hg hzg (u⁻¹)
  have hc := C3RestrictedIndependence.coefficients_of_unit_comparison
    m hm hd h0 x (β + γ * (companion m).trace) 1 0 (l 1) 1 1 one_ne_zero
    (by
      intro u hu
      have hσ : pairing m hm hu.unit.val x.val = 0 := by
        rw [hu.unit_spec]
        exact u.property
      have he := companion_sigma_zero_comparison m hm hd A x a d hG hxa hxd hp
        hu.unit (l hu.unit.val) hσ (hτ hu.unit) (hmu hu.unit)
      rw [hu.unit_spec, hl (u : D m),
        ← C3RestrictedIndependence.evaluationZero_representative m hm h0 (u : D m)] at he
      simp only [mul_zero, add_zero, one_mul, mul_one, div_one]
      change (β + γ * (companion m).trace) * pairing m hm (u : D m) (Lz m x.val) +
        l 1 * C3RestrictedIndependence.evaluationZero m h0 (u : D m) = 0
      exact he)
  have hβ : β + γ * (companion m).trace = 0 := by simpa using hc.1
  have hl1 : l 1 = 0 := by simpa using hc.2
  refine ⟨?_, ?_, ?_⟩
  · change β = -(γ * (companion m).trace)
    linear_combination hβ
  · ext u
    simp only [hl u, hl1, zero_mul, LinearMap.zero_apply]
  · symm
    simpa only [hl1, zero_mul] using hk

end Companion

section TerminalTrace

/-- The exact missing trace interface at a unit: the first moment factors by
`s`, and `tr B = 2κ + s`. Then the unshifted restriction has a zero root.
Collision by itself does not supply this value of the root. -/
theorem zero_root_of_trace_and_shift
    (B T : Matrix (Fin 3) (Fin 3) ℂ) (i j d : Fin 3 → ℂ) (κ s : ℂ)
    (hτ : d ⬝ᵥ i ≠ 0) (hmu : d ⬝ᵥ B.mulVec i = (d ⬝ᵥ i) * s)
    (htrace : B.trace = 2 * κ + s)
    (hshift : T + κ • (1 : Matrix (Fin 3) (Fin 3) ℂ) = B + Matrix.vecMulVec j d)
    (hcollision : ∀ c : ℂ, ¬ (B + Matrix.vecMulVec (j + c • i) d).charpoly.Separable) :
    T.charpoly.IsRoot 0 := by
  obtain ⟨r, hr⟩ := C3CommonSquare.common_square B i j d hcollision
  have hroot_trace := C3RigidityCompression.trace_of_common_square B i j d r hτ
    (by simpa only [zero_smul, add_zero] using hr 0) (hr 1)
  have he : 2 * r = B.trace - s := by
    simpa only [hmu, mul_div_cancel_left₀ s hτ] using hroot_trace
  have hrκ : r = κ := by linear_combination (he + htrace) / 2
  have hdiv : (X - C κ) ^ 2 ∣ (B + Matrix.vecMulVec j d).charpoly := by
    simpa only [hrκ, zero_smul, add_zero] using hr 0
  obtain ⟨p, hpoly⟩ := hdiv
  have hz : (B + Matrix.vecMulVec j d).charpoly.IsRoot κ := by
    simp [IsRoot, hpoly]
  rw [← hshift, C3ShiftCollision.charpoly_add_scalar, IsRoot, eval_comp] at hz
  simpa only [IsRoot, eval_sub, eval_X, eval_C, sub_self] using hz

/-- The actual quotient operator has image in `uᗮ`, using the original
skew-kernel premise rather than an extra restriction hypothesis. -/
theorem actual_quotient_left_kernel (M ω A : AssemblyMatrix) (u x : AssemblyVector)
    (hω : ω.transpose = ω) (hself : ω * M = M.transpose * ω)
    (hu : (krylov (secularMatrix M ω u) u).det ≠ 0)
    (hk : (assemblySkewFor ω A).mulVec x = 0) :
    Matrix.vecMul (ω.mulVec u) (quotientOperator M ω A u x) = 0 := by
  have hAx : ω.mulVec (A.mulVec x) = A.transpose.mulVec (ω.mulVec x) := by
    simpa only [assemblySkewFor, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
      sub_eq_zero] using hk
  have hz (w : AssemblyVector) :
      (ω.mulVec u) ⬝ᵥ (quotientOperator M ω A u x).mulVec w = 0 := by
    simp only [quotientOperator, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_sub, C3RigidityInvertibility.actual_interpolator_pairing M ω u _ _
        hω hself hu]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← hAx, sub_self]
  ext r
  simpa only [Matrix.dotProduct_mulVec, dotProduct_single, mul_one, Pi.zero_apply] using
    hz (Pi.single r 1)

/-- The terminal contradiction needs a zero root of the *unshifted* quotient,
on an actual spectral open. The root hypothesis is required only for the
original orientation: transposition supplies it for the selected orientation.

`zero_root_of_trace_and_shift` is an interface for proving `hzero` from the
normalized trace calculation. Persistent collision alone is not that input. -/
theorem normalized_support_contradiction
    (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (E : D m ≃ₗ[ℂ] AssemblyVector) (M ω : AssemblyMatrix)
    (hω : ω.transpose = ω) (hself : ω * M = M.transpose * ω)
    (hM : ∀ w, M.mulVec (E w) = E (Lz m w))
    (hpair : ∀ v w, (ω.mulVec (E v)) ⬝ᵥ E w = pairing m hm v w)
    (x : (D m)ˣ) (a d : D m) (e : ℂ[X]) (γ : ℂ)
    (he : m = X * e) (hγ : γ ≠ 0)
    (hg : x.val * a * d ≠ 0) (hzg : Lz m (x.val * a * d) = 0)
    (hxa : pairing m hm x.val a = 0) (hdx : pairing m hm d x.val = 0)
    (hαδ : φ m hm (Lz m (x.val * a)) * φ m hm (Lz m (x.val * d)) = 0)
    (P : AssemblyVector → Prop) (hP : PolynomialOpen P)
    (hadmissible : ∀ u, P (E u) → ∃ f, u * f + Q m hm u u = 1 ∧
      (krylov (secularMatrix M ω (E u)) (E u)).det ≠ 0 ∧ pairing m hm u x.val ≠ 0)
    (hspec : ∀ u, P (E u) → SpectralAt M ω (E u) (E x.val))
    (hzero : ∀ u, P (E u) →
      (quotientOperator M ω
        (γ • Matrix.vecMulVec (E (AdjoinRoot.mk m e)) (ω.mulVec (E (AdjoinRoot.mk m e))) +
          Matrix.vecMulVec (E a) (ω.mulVec (E d))) (E u) (E x.val)).charpoly.divX.IsRoot 0) :
    False := by
  let ε := E (AdjoinRoot.mk m e)
  let L := γ • Matrix.vecMulVec ε (ω.mulVec ε)
  have hL := C3DegreeOneOrientation.support_base_selfAdjoint ω ε γ hω
  have hdet := C3DegreeOneOrientation.gram_det_ne_zero m hm hd E ω hpair
  have hskew (a' d' : D m) (ha' : pairing m hm x.val a' = 0)
      (hd' : pairing m hm d' x.val = 0) :
      (assemblySkewFor ω (L + Matrix.vecMulVec (E a') (ω.mulVec (E d')))).mulVec
        (E x.val) = 0 := by
    apply C3RigidityTranspose.rank_one_skew_kernel ω L (E x.val) (E a') (E d') hω hL
    · rw [hpair, pairing_symm m hm a' x.val]
      exact ha'
    · rw [hpair]
      exact hd'
  obtain ⟨a', d', horient, _, _, _, u, hPu, hkernel⟩ :=
    C3DegreeOneOrientation.terminal_on_open_in_one_orientation m hm hd E M ω hω hself
      hM hpair x a d e γ he hγ hg hzg hxa hdx hαδ P hP hadmissible
  have horth : pairing m hm x.val a' = 0 ∧ pairing m hm d' x.val = 0 := by
    rcases horient with ⟨ha', hd'⟩ | ⟨ha', hd'⟩
    · rw [ha', hd']
      exact ⟨hxa, hdx⟩
    · rw [ha', hd']
      exact ⟨(pairing_symm m hm x.val d).trans hdx,
        (pairing_symm m hm a x.val).trans hxa⟩
  let T := quotientOperator M ω (L + Matrix.vecMulVec (E a') (ω.mulVec (E d')))
    (E u) (E x.val)
  have hz : T.charpoly.divX.IsRoot 0 := by
    dsimp only [T]
    rcases horient with ⟨ha', hd'⟩ | ⟨ha', hd'⟩
    · rw [ha', hd']
      exact hzero u hPu
    · rw [ha', hd']
      rw [C3RigidityTranspose.rank_one_swap_quotient_charpoly M ω L
        (E u) (E x.val) (E a) (E d) hω hdet hself hL (hspec u hPu) (hskew a d hxa hdx)]
      exact hzero u hPu
  have hrow : Matrix.vecMul (ω.mulVec (E u)) T = 0 :=
    actual_quotient_left_kernel M ω _ (E u) (E x.val) hω hself
      (hspec u hPu).2.2.1 (hskew a' d' horth.1 horth.2)
  obtain ⟨_, _, _, hux⟩ := hadmissible u hPu
  have hs : ω.mulVec (E u) ≠ 0 := by
    intro hs
    exact hux (by rw [← hpair, hs, zero_dotProduct])
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hs
  apply C3RigidityInvertibility.three_space_not_zero_root T (ω.mulVec (E u))
    (frame (ω.mulVec (E u)) p) (C3RestrictionFrame.quotient (ω.mulVec (E u)) p T)
    (frame_injective _ p) (frame_row _ p hp) (frame_intertwines _ p hp T hrow) hkernel
  rw [← C3ShiftCollision.frame_divX _ p hp T hrow]
  exact hz

end TerminalTrace

end Maxrank444.C3DegreeOneAssembly
