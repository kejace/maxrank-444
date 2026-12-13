module

public import Maxrank444.Closure.CoefficientSpectralModel
public import Maxrank444.Closure.CoefficientMomentBridge

/-!
# Coefficient elimination with affine-normalizable tests

The coefficient hypothesis is tested only when all coordinates and their sum
are nonzero. The frame sum identity and a polynomial open test implement the
normalization in §4.1 of `docs/research/step1_omega_pfaffian.md`. The product
and exterior arguments follow §4.2; see audits `step1_audit_partA.md` and
`step1_audit_partB.md`, and the application to moving roots in §5.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step1Closure.NormalizedSpectralInputs

open scoped BigOperators Matrix
open Step2Closure CoefficientCyclicModel CoefficientProductElimination
open CoefficientIdealContainment CoefficientSpectralModel CoefficientContraction
open CoefficientExteriorReduction
open UpperBound.Step1Pfaffian
open scoped Classical

/-- The coefficient test restricted to vectors admitting affine normalization. -/
def NormalizedCoefficientVanishes (M ω A : AssemblyMatrix)
    (K : Submodule ℂ AssemblyVector) : Prop :=
  ∀ (R : AssemblyMatrixˣ) (d e : AssemblyVector), AssemblyC2Coordinates M ω R d e →
    ∀ p k : AssemblyVector, (∀ i, p i ≠ 0) → (∑ i, p i) ≠ 0 →
      R.val.mulVec p ∈ K → R.val.mulVec k ∈ K →
      let B := R.val.transpose * ω * A * R.val
      (assemblySkew B).mulVec p = 0 → (assemblySkew B).mulVec k = 0 →
      ∀ Z : AssemblyMatrix, p ⬝ᵥ Z.mulVec p = 0 → k ⬝ᵥ Z.mulVec p = 0 →
        bCoefficient B Z p k = 0

/-- Every unrestricted coefficient test implies the normalized test. -/
theorem normalized_of_coefficientVanishes (M ω A : AssemblyMatrix)
    (K : Submodule ℂ AssemblyVector) (h : CoefficientVanishes M ω A K) :
    NormalizedCoefficientVanishes M ω A K :=
  fun R d e hR p k hp _ ↦ h R d e hR p k hp

/-- A rank-one test realizes every covector annihilating the plane. -/
theorem coefficient_annihilator (M ω A : AssemblyMatrix)
    (K : Submodule ℂ AssemblyVector) (h : NormalizedCoefficientVanishes M ω A K)
    (R : AssemblyMatrixˣ) (d e p k : AssemblyVector)
    (hR : AssemblyC2Coordinates M ω R d e) (hp : ∀ i, p i ≠ 0)
    (hsum : ∑ i, p i ≠ 0)
    (hxp : R.val.mulVec p ∈ K) (hxk : R.val.mulVec k ∈ K)
    (hpk : (assemblySkew (R.val.transpose * ω * A * R.val)).mulVec p = 0)
    (hkk : (assemblySkew (R.val.transpose * ω * A * R.val)).mulVec k = 0)
    (Y : AssemblyVector) (hpY : p ⬝ᵥ Y = 0) (hkY : k ⬝ᵥ Y = 0) :
    let B := R.val.transpose * ω * A * R.val
    ∑ i, ((B.mulVec k) i * p i - (B.mulVec p) i * k i) * Y i = 0 := by
  let Z : AssemblyMatrix := Matrix.vecMulVec Y (Pi.single 0 (p 0)⁻¹)
  have hZ : Z.mulVec p = Y := by
    simp only [Z, Matrix.vecMulVec_mulVec, single_dotProduct, inv_mul_cancel₀ (hp 0),
      MulOpposite.op_one, one_smul]
  have he := h R d e hR p k hp hsum hxp hxk hpk hkk Z
    (by simpa only [hZ] using hpY) (by simpa only [hZ] using hkY)
  rw [bCoefficient_sum _ _ _ _ hp,
    vecMul_eq_of_skew_kernel _ _ hpk, vecMul_eq_of_skew_kernel _ _ hkk, hZ] at he
  exact he

variable {M : AssemblyMatrix} (C : Model M)

/-- The normalized coefficient test is the spectral trilinear difference. -/
theorem frame_test_zero (ω A : AssemblyMatrix) (K : Submodule ℂ AssemblyVector)
    (R : AssemblyMatrixˣ) (d e : AssemblyVector)
    (hR : AssemblyC2Coordinates M ω R d e)
    (hω : ω.transpose = ω) (hself : ω * M = M.transpose * ω)
    (hK : ∀ v ∈ K, (assemblySkewFor ω A).mulVec v = 0)
    (hb : NormalizedCoefficientVanishes M ω A K)
    (x k : AssemblyVector) (hx : x ∈ K) (hk : k ∈ K)
    (hp : ∀ i, (R.inv.mulVec x) i ≠ 0)
    (hsum : ∑ i, (R.inv.mulVec x) i ≠ 0)
    (Y : UpperBound.Step2Cyclic.D C.m)
    (hY : Y ∈ (UpperBound.Step1Pfaffian.omegaForm C.m (C.functional ω)).orthogonal
      (C.plane K)) :
    spectralTripleMap (frameCovector C ω R) d (C.e x) (C.e (A.mulVec k)) Y -
      spectralTripleMap (frameCovector C ω R) d (C.e k) (C.e (A.mulVec x)) Y = 0 := by
  have horth (v : AssemblyVector) (hv : v ∈ K) : v ⬝ᵥ ω.mulVec (C.e.symm Y) = 0 := by
    have he := hY (C.e v) ((C.image_mem_plane K v).mpr hv)
    change C.functional ω (C.e v * Y) = 0 at he
    simpa only [← C.form_eq_multiplication ω hself, C.form_apply,
      C.e.symm_apply_apply] using he
  have hxR : R.val.mulVec (R.inv.mulVec x) = x := by
    rw [Matrix.mulVec_mulVec, R.val_inv, Matrix.one_mulVec]
  have hkR : R.val.mulVec (R.inv.mulVec k) = k := by
    rw [Matrix.mulVec_mulVec, R.val_inv, Matrix.one_mulVec]
  have hxK : R.val.mulVec (R.inv.mulVec x) ∈ K := hxR.symm ▸ hx
  have hkK : R.val.mulVec (R.inv.mulVec k) ∈ K := hkR.symm ▸ hk
  have he := coefficient_annihilator M ω A K hb R d e
    (R.inv.mulVec x) (R.inv.mulVec k) hR hp hsum hxK hkK
    (frame_kernel ω A R K hω hK _ hxK) (frame_kernel ω A R K hω hK _ hkK)
    ((R.val.transpose * ω).mulVec (C.e.symm Y))
    ((frame_pairing ω R x _).trans (horth x hx))
    ((frame_pairing ω R k _).trans (horth k hk))
  rw [frame_triple_difference C ω R d hR.1 hR.2.2.1]
  simpa only [Matrix.mulVec_mulVec, Matrix.mul_assoc, R.val_inv,
    Matrix.mul_one] using he

/-- Every admissible perturbation supplies a concrete spectral resolvent
and its coefficient zero test. -/
theorem spectral_resolvent_exists (ω A : AssemblyMatrix)
    (K : Submodule ℂ AssemblyVector) (hω : ω.transpose = ω) (hdet : ω.det ≠ 0)
    (hself : ω * M = M.transpose * ω)
    (hK : ∀ v ∈ K, (assemblySkewFor ω A).mulVec v = 0)
    (hb : NormalizedCoefficientVanishes M ω A K)
    (x k : AssemblyVector) (hx : x ∈ K) (hk : k ∈ K)
    (u : AssemblyVector) (hu : SpectralAt M ω u x) :
    ∃ T : UpperBound.Step2Cyclic.D C.m →ₗ[ℂ]
        UpperBound.Step2Cyclic.D C.m →ₗ[ℂ] UpperBound.Step2Cyclic.D C.m →ₗ[ℂ] ℂ,
      IdealResolventAt C.m (C.functional ω) (C.e u) T ∧
      ∀ Y ∈ (UpperBound.Step1Pfaffian.omegaForm C.m (C.functional ω)).orthogonal
        (C.plane K), T (C.e x) (C.e (A.mulVec k)) Y -
          T (C.e k) (C.e (A.mulVec x)) Y = 0 := by
  obtain ⟨R, d, e, p, hR⟩ := gap_step2C2ResolventFrame M ω hω hdet hself u x hu
  have hpa : p = (u ⬝ᵥ ω.mulVec x)⁻¹ • R.inv.mulVec x := by
    apply Matrix.mulVec_injective_of_isUnit R.isUnit
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, R.val_inv, Matrix.one_mulVec]
    exact hR.2.2.2.1
  have hp (i : Fin 4) : (R.inv.mulVec x) i ≠ 0 := by
    intro hi
    apply hR.2.1.1 i
    simp only [hpa, Pi.smul_apply, hi, smul_zero]
  exact ⟨spectralTripleMap (frameCovector C ω R) d,
    frame_resolvent C ω R d e hR.1 hω hself u hR.2.2.2.2,
    frame_test_zero C ω A K R d e hR.1 hω hself hK hb x k hx hk hp
      (fun hz ↦ hu.2.2.2.2 ((frame_coordinate_sum ω R hω u x hR.2.2.2.2).symm.trans hz))⟩

/-- The extra polynomial open test for the sum of spectral coordinates. -/
def pairingTest (ω : AssemblyMatrix) (x : AssemblyVector) : MvPolynomial (Fin 4) ℂ :=
  ∑ i, MvPolynomial.C ((ω.mulVec x) i) * MvPolynomial.X i

theorem eval_pairingTest (ω : AssemblyMatrix) (u x : AssemblyVector) :
    MvPolynomial.eval u (pairingTest ω x) = u ⬝ᵥ ω.mulVec x := by
  simp [pairingTest, dotProduct, mul_comm]

/-- Nonsingularity makes the additional excluded hyperplane proper. -/
theorem pairingTest_ne_zero (ω : AssemblyMatrix) (hdet : ω.det ≠ 0)
    (x : AssemblyVector) (hx : x ≠ 0) : pairingTest ω x ≠ 0 :=
  fun hz ↦ hx (Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det ω).mpr (isUnit_iff_ne_zero.mpr hdet))
    (funext fun i ↦ by
      simpa only [eval_pairingTest, map_zero, single_dotProduct, one_mul,
        Matrix.mulVec_zero, Pi.zero_apply] using
        congrArg (MvPolynomial.eval (Pi.single i 1)) hz))

section TopologicalInputs

variable [TopologicalSpace (UpperBound.Step2Cyclic.D C.m)]
    [IsTopologicalAddGroup (UpperBound.Step2Cyclic.D C.m)]
    [ContinuousSMul ℂ (UpperBound.Step2Cyclic.D C.m)]
    [T2Space (UpperBound.Step2Cyclic.D C.m)]
    [FiniteDimensional ℂ (UpperBound.Step2Cyclic.D C.m)]

/-- All spectral inputs to `coefficient_product_ideal_containment`, constructed
from normalized coefficient vanishing and a cyclic model. No reducedness is assumed. -/
theorem spectral_inputs (ω A : AssemblyMatrix)
    (K : Submodule ℂ AssemblyVector) (hcyc : AssemblyCyclic M)
    (hω : ω.transpose = ω) (hdet : ω.det ≠ 0)
    (hself : ω * M = M.transpose * ω)
    (hK : ∀ v ∈ K, (assemblySkewFor ω A).mulVec v = 0)
    (hb : NormalizedCoefficientVanishes M ω A K)
    (x k : AssemblyVector) (hx : x ∈ K) (hx0 : x ≠ 0) (hk : k ∈ K) :
    ∃ (W : Set (UpperBound.Step2Cyclic.D C.m))
      (T : UpperBound.Step2Cyclic.D C.m → UpperBound.Step2Cyclic.D C.m →ₗ[ℂ]
        UpperBound.Step2Cyclic.D C.m →ₗ[ℂ] UpperBound.Step2Cyclic.D C.m →ₗ[ℂ] ℂ),
      IsOpen W ∧ Dense W ∧ (∀ u ∈ W, IsUnit u) ∧
      (∀ u ∈ W, IdealResolventAt C.m (C.functional ω) u (T u)) ∧
      ∀ u ∈ W, ∀ Y ∈
        (UpperBound.Step1Pfaffian.omegaForm C.m (C.functional ω)).orthogonal (C.plane K),
        T u (C.e x) (C.e (A.mulVec k)) Y - T u (C.e k) (C.e (A.mulVec x)) Y = 0 := by
  obtain ⟨q, hq, hspec⟩ := fixed_spectral_polynomial ω hcyc hω hdet hself x hx0
  let p := q * ((unitTestMatrix C).det * pairingTest ω x)
  have hp : p ≠ 0 :=
    mul_ne_zero hq (mul_ne_zero (unitTest_ne_zero C) (pairingTest_ne_zero ω hdet x hx0))
  let W : Set (UpperBound.Step2Cyclic.D C.m) :=
    {v | MvPolynomial.eval (C.e.symm v) p ≠ 0}
  have htests (v : UpperBound.Step2Cyclic.D C.m) (hv : v ∈ W) :
      SpectralAt M ω (C.e.symm v) x ∧ IsUnit v := by
    have he : MvPolynomial.eval (C.e.symm v) q ≠ 0 ∧
        MvPolynomial.eval (C.e.symm v) (unitTestMatrix C).det ≠ 0 ∧
        MvPolynomial.eval (C.e.symm v) (pairingTest ω x) ≠ 0 := by
      simpa only [W, Set.mem_ofPred_eq, p, map_mul, mul_ne_zero_iff] using hv
    exact ⟨(hspec _).mp he.1, by
      simpa only [C.e.apply_symm_apply] using (unitTest_iff C _).mp he.2.1⟩
  have hex (v : W) : ∃ T : UpperBound.Step2Cyclic.D C.m →ₗ[ℂ]
        UpperBound.Step2Cyclic.D C.m →ₗ[ℂ] UpperBound.Step2Cyclic.D C.m →ₗ[ℂ] ℂ,
      IdealResolventAt C.m (C.functional ω) (v : UpperBound.Step2Cyclic.D C.m) T ∧
      ∀ Y ∈ (UpperBound.Step1Pfaffian.omegaForm C.m (C.functional ω)).orthogonal
        (C.plane K), T (C.e x) (C.e (A.mulVec k)) Y -
          T (C.e k) (C.e (A.mulVec x)) Y = 0 := by
    simpa only [C.e.apply_symm_apply] using
      spectral_resolvent_exists C ω A K hω hdet hself hK hb x k hx hk
        (C.e.symm v) (htests v v.property).1
  choose T hT hzero using hex
  let S (v : UpperBound.Step2Cyclic.D C.m) := if hv : v ∈ W then T ⟨v, hv⟩ else 0
  refine ⟨W, S, ?_, ?_, fun v hv ↦ (htests v hv).2, ?_, ?_⟩
  · exact (isOpen_ne.preimage p.continuous_eval).preimage
      C.e.symm.toLinearMap.continuous_of_finiteDimensional
  · exact (principal_open_dense p hp).preimage
      C.e.symm.toContinuousLinearEquiv.toHomeomorph.isOpenMap
  · intro v hv
    simpa only [S, dite_eq_left hv] using hT ⟨v, hv⟩
  · intro v hv
    simpa only [S, dite_eq_left hv] using hzero ⟨v, hv⟩

end TopologicalInputs

/-- The dense normalized tests eliminate the multiplication component. -/
theorem product_eq (ω A : AssemblyMatrix)
    (K : Submodule ℂ AssemblyVector) (hcyc : AssemblyCyclic M)
    (hω : ω.transpose = ω) (hdet : ω.det ≠ 0)
    (hself : ω * M = M.transpose * ω)
    (hK : ∀ v ∈ K, (assemblySkewFor ω A).mulVec v = 0)
    (hdim : Module.finrank ℂ K = 2)
    (hb : NormalizedCoefficientVanishes M ω A K)
    (x k : AssemblyVector) (hx : x ∈ K) (hk : k ∈ K) :
    C.e x * C.e (A.mulVec k) = C.e k * C.e (A.mulVec x) := by
  by_cases hx0 : x = 0
  · simp [hx0]
  let : FiniteDimensional ℂ (UpperBound.Step2Cyclic.D C.m) := C.monic.finite_adjoinRoot
  let : NormedAddCommGroup (UpperBound.Step2Cyclic.D C.m) :=
    NormedAddCommGroup.induced _ _ C.e.symm C.e.symm.injective
  let : NormedSpace ℂ (UpperBound.Step2Cyclic.D C.m) :=
    NormedSpace.induced ℂ _ _ C.e.symm
  obtain ⟨W, T, hopen, hdense, hunit, hT, hzero⟩ :=
    spectral_inputs C ω A K hcyc hω hdet hself hK hb x k hx hx0 hk
  exact CoefficientMomentBridge.coefficient_product_eq C.m C.monic C.degree (C.functional ω)
    (C.multiplication_nondegenerate ω hdet hself) (C.plane K)
    ((C.plane_finrank K).trans hdim)
    (C.e x) (C.e k) (C.e (A.mulVec x)) (C.e (A.mulVec k)) W
    hopen hdense hunit T hT hzero

/-- Product balance follows from normalized coefficient tests alone. -/
theorem cyclicProductBalanced (M ω A : AssemblyMatrix)
    (K : Submodule ℂ AssemblyVector) (hcyc : AssemblyCyclic M)
    (hω : ω.transpose = ω) (hdet : ω.det ≠ 0)
    (hself : ω * M = M.transpose * ω) (hdim : Module.finrank ℂ K = 2)
    (hK : ∀ v ∈ K, (assemblySkewFor ω A).mulVec v = 0)
    (hb : NormalizedCoefficientVanishes M ω A K) : CyclicProductBalanced M A K :=
  let C := ofCyclic M hcyc
  ⟨C.m, C.e, C.monic, C.degree, C.intertwines,
    fun x hx k hk ↦ product_eq C ω A K hcyc hω hdet hself hK hdim hb x k hx hk⟩

/-- The exterior contraction needs only tests with nonzero coordinate sum. -/
theorem coefficient_contraction_in_frame (M ω A : AssemblyMatrix)
    (K : Submodule ℂ AssemblyVector) (R : AssemblyMatrixˣ)
    (d e p k : AssemblyVector) (Q : AssemblyMatrix)
    (hω : ω.transpose = ω) (hR : AssemblyC2Coordinates M ω R d e)
    (hK : ∀ x ∈ K, (assemblySkewFor ω A).mulVec x = 0)
    (hb : NormalizedCoefficientVanishes M ω A K)
    (hp : ∀ i, p i ≠ 0) (hsum : ∑ i, p i ≠ 0)
    (hpK : R.val.mulVec p ∈ K) (hkK : R.val.mulVec k ∈ K)
    (hQ : Q.transpose = -Q)
    (hboundary : (R.inv * M * R.val) * Q - Q * (R.inv * M * R.val).transpose =
      symmetricMatrix p ((R.inv * A * R.val).mulVec k) -
        symmetricMatrix k ((R.inv * A * R.val).mulVec p))
    (z : AssemblyVector) (hpz : p ⬝ᵥ z = 0) (hkz : k ⬝ᵥ z = 0) :
    ∑ j, (Q.mulVec z) j = 0 := by
  let B := R.val.transpose * ω * A * R.val
  have hB : Matrix.diagonal d * (R.inv * A * R.val) = B := by
    rw [← hR.1]
    simp only [B, Matrix.mul_assoc, ← Matrix.mul_assoc R.val R.inv,
      R.val_inv, Matrix.one_mul]
  have hC : Matrix.diagonal d * (R.inv * M * R.val) =
      Matrix.diagonal e + assemblyOnes := by
    rw [← hR.1]
    simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc R.val R.inv,
      R.val_inv, Matrix.one_mul] using hR.2.1
  have hker (v : AssemblyVector) (hv : R.val.mulVec v ∈ K) :
      (assemblySkew B).mulVec v = 0 := by
    rw [show assemblySkew B = R.val.transpose * assemblySkewFor ω A * R.val from
      skew_congruence ω A R.val hω]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hK _ hv, Matrix.mulVec_zero]
  let Z : AssemblyMatrix := Matrix.vecMulVec z (Pi.single 0 (p 0)⁻¹)
  have hZ : Z.mulVec p = z := by
    simp [Z, Matrix.vecMulVec_mulVec, single_dotProduct, hp 0]
  have hcoef : bCoefficient B Z p k = 0 :=
    hb R d e hR p k hp hsum hpK hkK (hker p hpK) (hker k hkK) Z
      (by simpa only [hZ] using hpz) (by simpa only [hZ] using hkz)
  have he := frame_coefficient_eq_contraction (R.inv * M * R.val) Q
    (R.inv * A * R.val) d e p k Z hC hQ hboundary hp
    (by simpa only [hB] using hker p hpK)
    (by simpa only [hB] using hker k hkK)
  rw [hB, hZ] at he
  exact he.symm.trans hcoef

/-- The frame sum identity discharges normalization in the scalar contraction. -/
theorem coefficient_scalar_contraction (M ω A P : AssemblyMatrix)
    (K : Submodule ℂ AssemblyVector) (x y : AssemblyVector)
    (hω : ω.transpose = ω) (hdet : ω.det ≠ 0)
    (hself : ω * M = M.transpose * ω)
    (hK : ∀ v ∈ K, (assemblySkewFor ω A).mulVec v = 0)
    (hb : NormalizedCoefficientVanishes M ω A K) (hx : x ∈ K) (hy : y ∈ K)
    (hP : P.transpose = -P)
    (hboundary : M * P - P * M.transpose =
      symmetricMatrix x (A.mulVec y) - symmetricMatrix y (A.mulVec x))
    (z : AssemblyVector) (hz : ∀ v ∈ K, z ⬝ᵥ v = 0)
    (u : AssemblyVector) (hu : SpectralAt M ω u x) :
    u ⬝ᵥ ω.mulVec (P.mulVec z) = 0 := by
  obtain ⟨R, d, e, p, hR⟩ := gap_step2C2ResolventFrame M ω hω hdet hself u x hu
  let a := R.inv.mulVec x
  let k := R.inv.mulVec y
  let Q := R.inv * P * R.inv.transpose
  let t := R.val.transpose.mulVec z
  have hRa : R.val.mulVec a = x := by
    simp only [a, Matrix.mulVec_mulVec, R.val_inv, Matrix.one_mulVec]
  have hRk : R.val.mulVec k = y := by
    simp only [k, Matrix.mulVec_mulVec, R.val_inv, Matrix.one_mulVec]
  have hpa : p = (u ⬝ᵥ ω.mulVec x)⁻¹ • a := by
    apply Matrix.mulVec_injective_of_isUnit R.isUnit
    rw [Matrix.mulVec_smul, hRa]
    exact hR.2.2.2.1
  have ha (i : Fin 4) : a i ≠ 0 := by
    intro hi
    apply hR.2.1.1 i
    simp only [hpa, Pi.smul_apply, hi, smul_zero]
  have hAp : (R.inv * A * R.val).mulVec a = R.inv.mulVec (A.mulVec x) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hRa]
  have hAk : (R.inv * A * R.val).mulVec k = R.inv.mulVec (A.mulVec y) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hRk]
  have hbound : (R.inv * M * R.val) * Q - Q * (R.inv * M * R.val).transpose =
      symmetricMatrix a ((R.inv * A * R.val).mulVec k) -
        symmetricMatrix k ((R.inv * A * R.val).mulVec a) := by
    rw [hAp, hAk]
    change (R.inv * M * R.val) * (R.inv * P * R.inv.transpose) -
      (R.inv * P * R.inv.transpose) * (R.inv * M * R.val).transpose = _
    rw [boundary_frame, hboundary, Matrix.mul_sub, Matrix.sub_mul,
      symmetric_frame, symmetric_frame]
  have hat : a ⬝ᵥ t = 0 := by
    rw [Matrix.dotProduct_transpose_mulVec, hRa]
    exact hz x hx
  have hkt : k ⬝ᵥ t = 0 := by
    rw [Matrix.dotProduct_transpose_mulVec, hRk]
    exact hz y hy
  have hc := coefficient_contraction_in_frame M ω A K R d e a k Q hω hR.1 hK hb
    ha (fun hz ↦ hu.2.2.2.2
      ((frame_coordinate_sum ω R hω u x hR.2.2.2.2).symm.trans hz))
    (by simpa only [hRa] using hx) (by simpa only [hRk] using hy)
    (skew_frame R.inv P hP) hbound t hat hkt
  have ht : R.inv.transpose * R.val.transpose = 1 := by
    rw [← Matrix.transpose_mul, R.val_inv, Matrix.transpose_one]
  have hQt : Q.mulVec t = R.inv.mulVec (P.mulVec z) := by
    simp only [Q, t, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      ht, Matrix.mul_one]
  have he : (∑ j, (Q.mulVec t) j) = u ⬝ᵥ ω.mulVec (P.mulVec z) :=
    (congrArg (fun v : AssemblyVector ↦ ∑ j, v j) hQt).trans
      (frame_coordinate_sum ω R hω u (P.mulVec z) hR.2.2.2.2)
  exact he.symm.trans hc

/-- Normalized tests and the exact exterior preimage force every annihilator
contraction to vanish. Density uses the C2 principal spectral open, which
already excludes the zero normalization pairing. -/
theorem coefficient_annihilator_contraction (M ω A P : AssemblyMatrix)
    (K : Submodule ℂ AssemblyVector) (x y : AssemblyVector)
    (hcyc : AssemblyCyclic M) (hω : ω.transpose = ω) (hdet : ω.det ≠ 0)
    (hself : ω * M = M.transpose * ω)
    (hK : ∀ v ∈ K, (assemblySkewFor ω A).mulVec v = 0)
    (hb : NormalizedCoefficientVanishes M ω A K) (hx : x ∈ K) (hx0 : x ≠ 0) (hy : y ∈ K)
    (hP : P.transpose = -P)
    (hboundary : M * P - P * M.transpose =
      symmetricMatrix x (A.mulVec y) - symmetricMatrix y (A.mulVec x))
    (f : Module.Dual ℂ AssemblyVector) (hf : f ∈ K.dualAnnihilator) :
    P.mulVec ((dotProductEquiv ℂ (Fin 4)).symm f) = 0 := by
  let z := (dotProductEquiv ℂ (Fin 4)).symm f
  have hz (v : AssemblyVector) (hv : v ∈ K) : z ⬝ᵥ v = 0 := by
    have he := LinearMap.congr_fun ((dotProductEquiv ℂ (Fin 4)).apply_symm_apply f) v
    exact he.trans ((Submodule.mem_dualAnnihilator f).mp hf v hv)
  have hL := linear_zero_of_spectral_fixed M ω hcyc hω hdet hself x hx0
    (dotProductEquiv ℂ (Fin 4) (ω.mulVec (P.mulVec z)))
    (fun u hu ↦ by
      change ω.mulVec (P.mulVec z) ⬝ᵥ u = 0
      rw [dotProduct_comm]
      exact coefficient_scalar_contraction M ω A P K x y hω hdet hself hK hb
        hx hy hP hboundary z hz u hu)
  have hv : ω.mulVec (P.mulVec z) = 0 := by
    apply (dotProductEquiv ℂ (Fin 4)).injective
    simpa only [map_zero] using hL
  apply Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det ω).mpr (isUnit_iff_ne_zero.mpr hdet))
  simpa only [Matrix.mulVec_zero] using hv

/-- The exterior half of elimination also uses only normalized tests. -/
theorem planeSymmetricRelation (M ω A : AssemblyMatrix)
    (K : Submodule ℂ AssemblyVector) (hcyc : AssemblyCyclic M)
    (hω : ω.transpose = ω) (hdet : ω.det ≠ 0)
    (hself : ω * M = M.transpose * ω) (hdim : Module.finrank ℂ K = 2)
    (hK : ∀ v ∈ K, (assemblySkewFor ω A).mulVec v = 0)
    (hb : NormalizedCoefficientVanishes M ω A K) (hbal : CyclicProductBalanced M A K) :
    PlaneSymmetricRelation M A K := by
  let b := Module.finBasisOfFinrankEq ℂ K hdim
  have hx0 : (b 0 : AssemblyVector) ≠ 0 := by
    intro hz
    exact b.ne_zero 0 (Subtype.ext hz)
  obtain ⟨P, hP, hboundary⟩ := balanced_skew_preimage M A K hbal
    (b 0) (b 0).property (b 1) (b 1).property
  apply planeRelation_of_contracted_skew_preimage M A K b P hP hboundary
  intro f hf
  exact coefficient_annihilator_contraction M ω A P K (b 0) (b 1)
    hcyc hω hdet hself hK hb (b 0).property hx0 (b 1).property hP hboundary f hf

/-- The coefficient lemma with only affine-normalizable coefficient tests. -/
theorem affineLift_of_normalized (M ω A : AssemblyMatrix)
    (K : Submodule ℂ AssemblyVector) (hcyc : AssemblyCyclic M)
    (hω : ω.transpose = ω) (hdet : ω.det ≠ 0)
    (hself : ω * M = M.transpose * ω) (hdim : Module.finrank ℂ K = 2)
    (hK : ∀ v ∈ K, (assemblySkewFor ω A).mulVec v = 0)
    (hb : NormalizedCoefficientVanishes M ω A K) : AffineLift M A K :=
  affineLift_of_planeSymmetricRelation M A K hdim
    (planeSymmetricRelation M ω A K hcyc hω hdet hself hdim hK hb
      (cyclicProductBalanced M ω A K hcyc hω hdet hself hdim hK hb))

/-- Under the coefficient lemma's hypotheses, the normalized test recovers
all coefficient tests through the affine lift. -/
theorem coefficientVanishes_of_normalized (M ω A : AssemblyMatrix)
    (K : Submodule ℂ AssemblyVector) (hcyc : AssemblyCyclic M)
    (hω : ω.transpose = ω) (hdet : ω.det ≠ 0)
    (hself : ω * M = M.transpose * ω) (hdim : Module.finrank ℂ K = 2)
    (hK : ∀ v ∈ K, (assemblySkewFor ω A).mulVec v = 0)
    (hb : NormalizedCoefficientVanishes M ω A K) : CoefficientVanishes M ω A K :=
  coefficientVanishes_of_affineLift M ω A K
    (affineLift_of_normalized M ω A K hcyc hω hdet hself hdim hK hb)

end Maxrank444.Step1Closure.NormalizedSpectralInputs
