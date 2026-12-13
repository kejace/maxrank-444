module

public import Maxrank444.Closure.CoefficientIdealContainment
public import Maxrank444.Closure.CoefficientCyclicModel
public import Maxrank444.Closure.CoefficientContraction
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Concrete spectral resolvents in cyclic coordinates

The frame covectors in §4.1 of `docs/research/step1_omega_pfaffian.md`
give the resolvent identities (8) and the coefficient test (6) of §4.2.
See also `step1_audit_partA.md` and `step1_audit_partB.md`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step1Closure.CoefficientSpectralModel

open scoped BigOperators Matrix
open Step2Closure CoefficientCyclicModel CoefficientProductElimination
open CoefficientIdealContainment

variable {M : AssemblyMatrix} (C : Model M)

/-- The covectors of a normalized orthogonal spectral frame. -/
def frameCovector (ω : AssemblyMatrix) (R : AssemblyMatrixˣ) (i : Fin 4) :
    UpperBound.Step2Cyclic.D C.m →ₗ[ℂ] ℂ :=
  (LinearMap.proj i).comp (((R.val.transpose * ω).toLin').comp C.e.symm.toLinearMap)

@[simp] theorem frameCovector_apply (ω : AssemblyMatrix) (R : AssemblyMatrixˣ)
    (i : Fin 4) (v : UpperBound.Step2Cyclic.D C.m) :
    frameCovector C ω R i v = ((R.val.transpose * ω).mulVec (C.e.symm v)) i := rfl

/-- Orthogonal covectors are the coordinates multiplied by their norms. -/
theorem frame_covector_coordinates (ω : AssemblyMatrix) (R : AssemblyMatrixˣ)
    (d : AssemblyVector) (hgram : R.val.transpose * ω * R.val = Matrix.diagonal d)
    (v : AssemblyVector) :
    (R.val.transpose * ω).mulVec v =
      (Matrix.diagonal d).mulVec (R.inv.mulVec v) := by
  simp only [← hgram, Matrix.mulVec_mulVec, Matrix.mul_assoc, R.val_inv,
    Matrix.mul_one]

/-- Pair a coordinate vector with the corresponding frame covector. -/
theorem frame_pairing (ω : AssemblyMatrix) (R : AssemblyMatrixˣ)
    (v w : AssemblyVector) :
    R.inv.mulVec v ⬝ᵥ (R.val.transpose * ω).mulVec w = v ⬝ᵥ ω.mulVec w := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec,
    Matrix.mulVec_mulVec, R.val_inv, Matrix.one_mulVec, dotProduct_comm]

/-- Orthogonal expansion, with all frame denominators nonzero. -/
theorem frame_expansion (ω : AssemblyMatrix) (R : AssemblyMatrixˣ)
    (d : AssemblyVector) (hgram : R.val.transpose * ω * R.val = Matrix.diagonal d)
    (hd : ∀ i, d i ≠ 0) (v w : AssemblyVector) :
    (∑ i, ((R.val.transpose * ω).mulVec v) i *
      ((R.val.transpose * ω).mulVec w) i / d i) = v ⬝ᵥ ω.mulVec w := by
  rw [frame_covector_coordinates ω R d hgram v,
    frame_covector_coordinates ω R d hgram w]
  simp only [Matrix.mulVec_diagonal, mul_div_assoc,
    mul_div_cancel_left₀ _ (hd _)]
  simpa only [dotProduct, frame_covector_coordinates ω R d hgram w,
    Matrix.mulVec_diagonal, mul_left_comm, mul_assoc] using frame_pairing ω R v w

/-- The chosen normalization sends the perturbing vector to four ones. -/
theorem frame_normalization (ω : AssemblyMatrix) (R : AssemblyMatrixˣ)
    (u : AssemblyVector)
    (hnorm : R.val.transpose.mulVec (ω.mulVec u) = fun _ ↦ 1) (i : Fin 4) :
    frameCovector C ω R i (C.e u) = 1 := by
  simpa only [frameCovector_apply, C.e.symm_apply_apply,
    ← Matrix.mulVec_mulVec] using congrFun hnorm i

/-- The sum of frame coordinates is the pairing with the perturbing vector. -/
theorem frame_coordinate_sum (ω : AssemblyMatrix) (R : AssemblyMatrixˣ)
    (hω : ω.transpose = ω) (u v : AssemblyVector)
    (hnorm : R.val.transpose.mulVec (ω.mulVec u) = fun _ ↦ 1) :
    (∑ i, (R.inv.mulVec v) i) = u ⬝ᵥ ω.mulVec v := by
  rw [show (∑ i, (R.inv.mulVec v) i) =
    (fun _ ↦ (1 : ℂ)) ⬝ᵥ R.inv.mulVec v by simp [dotProduct], ← hnorm,
    dotProduct_comm, Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec,
    R.val_inv, Matrix.one_mulVec, dotProduct_comm,
    ← Matrix.dotProduct_transpose_mulVec, hω]

/-- The frame action is the diagonal action plus the rank-one term. -/
theorem frame_generator (ω : AssemblyMatrix) (R : AssemblyMatrixˣ)
    (d e : AssemblyVector) (hR : AssemblyC2Coordinates M ω R d e)
    (hω : ω.transpose = ω) (u v : AssemblyVector)
    (hnorm : R.val.transpose.mulVec (ω.mulVec u) = fun _ ↦ 1) (i : Fin 4) :
    ((R.val.transpose * ω).mulVec (M.mulVec v)) i =
      (e i / d i) * ((R.val.transpose * ω).mulVec v) i + u ⬝ᵥ ω.mulVec v := by
  have hleft : (R.val.transpose * ω).mulVec (M.mulVec v) =
      (Matrix.diagonal e + assemblyOnes).mulVec (R.inv.mulVec v) := by
    simp only [← hR.2.1, Matrix.mulVec_mulVec, Matrix.mul_assoc, R.val_inv,
      Matrix.mul_one]
  simp only [hleft, frame_covector_coordinates ω R d hR.1 v,
    Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal,
    div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ (hR.2.2.1 _)]
  simpa only [assemblyOnes, Matrix.mulVec, dotProduct, one_mul] using
    congrArg (fun a : ℂ ↦ e i * (R.inv.mulVec v) i + a)
      (frame_coordinate_sum ω R hω u v hnorm)

/-- Concrete spectral covectors supply both identities (8) in the cyclic model. -/
theorem frame_resolvent (ω : AssemblyMatrix) (R : AssemblyMatrixˣ)
    (d e : AssemblyVector) (hR : AssemblyC2Coordinates M ω R d e)
    (hω : ω.transpose = ω) (hself : ω * M = M.transpose * ω)
    (u : AssemblyVector)
    (hnorm : R.val.transpose.mulVec (ω.mulVec u) = fun _ ↦ 1) :
    IdealResolventAt C.m (C.functional ω) (C.e u)
      (spectralTripleMap (frameCovector C ω R) d) := by
  apply ideal_spectral_resolvent C.m (C.functional ω) (C.e u)
    (frameCovector C ω R) d (fun i ↦ e i / d i)
  · exact frame_normalization C ω R u hnorm
  · intro v w
    simpa only [frameCovector_apply, ← C.form_eq_multiplication ω hself,
      C.form_apply] using frame_expansion ω R d hR.1 hR.2.2.1 (C.e.symm v) (C.e.symm w)
  · intro i v
    simpa only [frameCovector_apply, C.symm_intertwines,
      ← C.form_eq_multiplication ω hself, C.form_apply, C.e.symm_apply_apply] using
      frame_generator ω R d e hR hω u (C.e.symm v) hnorm i

/-- The coefficient test is the spectral trilinear difference. -/
theorem frame_triple_difference (ω : AssemblyMatrix) (R : AssemblyMatrixˣ)
    (d : AssemblyVector) (hgram : R.val.transpose * ω * R.val = Matrix.diagonal d)
    (hd : ∀ i, d i ≠ 0) (x k Ax Ak : AssemblyVector)
    (Y : UpperBound.Step2Cyclic.D C.m) :
    spectralTripleMap (frameCovector C ω R) d (C.e x) (C.e Ak) Y -
      spectralTripleMap (frameCovector C ω R) d (C.e k) (C.e Ax) Y =
    ∑ i, (((R.val.transpose * ω).mulVec Ak) i * (R.inv.mulVec x) i -
      ((R.val.transpose * ω).mulVec Ax) i * (R.inv.mulVec k) i) *
      ((R.val.transpose * ω).mulVec (C.e.symm Y)) i := by
  simp only [spectralTripleMap_apply, spectralTriple, frameCovector_apply,
    C.e.symm_apply_apply, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [frame_covector_coordinates ω R d hgram x,
    frame_covector_coordinates ω R d hgram k]
  simp only [Matrix.mulVec_diagonal]
  field_simp [hd i]

/-- Kernel membership survives passage to an orthogonal frame. -/
theorem frame_kernel (ω A : AssemblyMatrix) (R : AssemblyMatrixˣ)
    (K : Submodule ℂ AssemblyVector) (hω : ω.transpose = ω)
    (hK : ∀ v ∈ K, (assemblySkewFor ω A).mulVec v = 0)
    (v : AssemblyVector) (hv : R.val.mulVec v ∈ K) :
    (assemblySkew (R.val.transpose * ω * A * R.val)).mulVec v = 0 := by
  rw [skew_congruence ω A R.val hω]
  simp only [← Matrix.mulVec_mulVec, hK _ hv, Matrix.mulVec_zero]

/-- Vanishing of the coefficient gives exactly the test `hzero` for the
concrete trilinear resolvent, with no exterior preimage assumed. -/
theorem frame_test_zero (ω A : AssemblyMatrix) (K : Submodule ℂ AssemblyVector)
    (R : AssemblyMatrixˣ) (d e : AssemblyVector)
    (hR : AssemblyC2Coordinates M ω R d e)
    (hω : ω.transpose = ω) (hself : ω * M = M.transpose * ω)
    (hK : ∀ v ∈ K, (assemblySkewFor ω A).mulVec v = 0)
    (hb : CoefficientVanishes M ω A K)
    (x k : AssemblyVector) (hx : x ∈ K) (hk : k ∈ K)
    (hp : ∀ i, (R.inv.mulVec x) i ≠ 0)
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
    (R.inv.mulVec x) (R.inv.mulVec k) hR hp hxK hkK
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
    (hb : CoefficientVanishes M ω A K)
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
    frame_test_zero C ω A K R d e hR.1 hω hself hK hb x k hx hk hp⟩

/-- The transported standard basis used for the regular representation. -/
def spectralRegularBasis : Module.Basis (Fin 4) ℂ (UpperBound.Step2Cyclic.D C.m) :=
  (Pi.basisFun ℂ (Fin 4)).map C.e

/-- A matrix of linear polynomials detecting invertibility in the cyclic algebra. -/
def unitTestMatrix : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) ℂ) :=
  fun i j ↦ ∑ k, MvPolynomial.C
    (idealRegularMatrix (spectralRegularBasis C) (C.e (Pi.single k 1)) i j) *
      MvPolynomial.X k

theorem eval_unitTestMatrix (u : AssemblyVector) :
    (unitTestMatrix C).map (MvPolynomial.eval u) =
      idealRegularMatrix (spectralRegularBasis C) (C.e u) := by
  have he : C.e u = ∑ k, u k • C.e (Pi.single k 1) := by
    simpa only [map_sum, map_smul] using congrArg C.e (pi_eq_sum_univ' u)
  ext i j
  simp [unitTestMatrix, he, map_smul, mul_comm]

/-- The regular determinant is the exact unit test, also for repeated roots. -/
theorem unitTest_iff (u : AssemblyVector) :
    MvPolynomial.eval u (unitTestMatrix C).det ≠ 0 ↔ IsUnit (C.e u) := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, eval_unitTestMatrix]
  exact ((Matrix.isUnit_iff_isUnit_det _).trans isUnit_iff_ne_zero).symm.trans
    (idealRegularMatrix_isUnit (spectralRegularBasis C) (C.e u))

/-- The unit test is nonzero because it succeeds at the algebra's identity. -/
theorem unitTest_ne_zero : (unitTestMatrix C).det ≠ 0 := by
  intro hz
  have he := (unitTest_iff C (C.e.symm 1)).mpr (by simp)
  exact he (by rw [hz, map_zero])

/-- A nonzero polynomial has a Euclidean dense principal open. The proof
uses polynomial extensionality on a box of infinite open coordinate sets. -/
theorem principal_open_dense {ι : Type*} [Finite ι] (q : MvPolynomial ι ℂ)
    (hq : q ≠ 0) : Dense {u : ι → ℂ | MvPolynomial.eval u q ≠ 0} := by
  rw [dense_iff_inter_open]
  intro U hU ⟨u, hu⟩
  by_contra hn
  simp only [Set.nonempty_def, Set.mem_inter_iff, Set.mem_ofPred_eq,
    not_exists, not_and, not_not] at hn
  obtain ⟨s, hs, hsub⟩ := isOpen_pi_iff'.mp hU u hu
  apply hq
  apply MvPolynomial.funext_set s
    (fun i ↦ infinite_of_mem_nhds _ ((hs i).1.mem_nhds (hs i).2))
  intro v hv
  simpa only [map_zero] using hn v (hsub hv)

/-- Restriction of the C2 polynomial to a fixed nonzero test vector. -/
theorem fixed_spectral_polynomial (ω : AssemblyMatrix) (hcyc : AssemblyCyclic M)
    (hω : ω.transpose = ω) (hdet : ω.det ≠ 0)
    (hself : ω * M = M.transpose * ω) (x : AssemblyVector) (hx : x ≠ 0) :
    ∃ q : MvPolynomial (Fin 4) ℂ, q ≠ 0 ∧
      ∀ u, MvPolynomial.eval u q ≠ 0 ↔ SpectralAt M ω u x := by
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
  obtain ⟨t, ht, _⟩ := step2_polynomialOpen_common
    (gap_step2C2SpectralOpen M ω hcyc hω hdet hself 1 b
      ⟨fun _ ↦ 1, by simpa [b, vector] using hx⟩)
    (show PolynomialOpen (fun _ : Parameters 1 ↦ True) from
      ⟨1, one_ne_zero, fun _ _ ↦ trivial⟩)
  have hu : SpectralAt M ω (parameterU t) x := by
    apply CoefficientContraction.spectralAt_of_smul_right M ω _ x (t (Sum.inr 0))
    simpa [parameterX, vector, b] using ht
  exact ⟨q, fun hz ↦ (he _).mpr hu (by simp [hz]), he⟩

section TopologicalInputs

variable [TopologicalSpace (UpperBound.Step2Cyclic.D C.m)]
    [IsTopologicalAddGroup (UpperBound.Step2Cyclic.D C.m)]
    [ContinuousSMul ℂ (UpperBound.Step2Cyclic.D C.m)]
    [T2Space (UpperBound.Step2Cyclic.D C.m)]
    [FiniteDimensional ℂ (UpperBound.Step2Cyclic.D C.m)]

/-- All spectral inputs to `coefficient_product_ideal_containment`, constructed
from coefficient vanishing and a cyclic model. No reducedness is assumed. -/
theorem spectral_inputs (ω A : AssemblyMatrix)
    (K : Submodule ℂ AssemblyVector) (hcyc : AssemblyCyclic M)
    (hω : ω.transpose = ω) (hdet : ω.det ≠ 0)
    (hself : ω * M = M.transpose * ω)
    (hK : ∀ v ∈ K, (assemblySkewFor ω A).mulVec v = 0)
    (hb : CoefficientVanishes M ω A K)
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
  let p := q * (unitTestMatrix C).det
  have hp : p ≠ 0 := mul_ne_zero hq (unitTest_ne_zero C)
  let W : Set (UpperBound.Step2Cyclic.D C.m) :=
    {v | MvPolynomial.eval (C.e.symm v) p ≠ 0}
  have htests (v : UpperBound.Step2Cyclic.D C.m) (hv : v ∈ W) :
      SpectralAt M ω (C.e.symm v) x ∧ IsUnit v := by
    have he : MvPolynomial.eval (C.e.symm v) q ≠ 0 ∧
        MvPolynomial.eval (C.e.symm v) (unitTestMatrix C).det ≠ 0 := by
      simpa only [W, Set.mem_ofPred_eq, p, map_mul, mul_ne_zero_iff] using hv
    exact ⟨(hspec _).mp he.1, by
      simpa only [C.e.apply_symm_apply] using (unitTest_iff C _).mp he.2⟩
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

/-- The concrete spectral model proves `hR ⊆ K`, the input to the
annihilator split toward `Gap_CoefficientProductElimination`.
The auxiliary topology is transported from the original vector space. -/
theorem product_ideal_containment (ω A : AssemblyMatrix)
    (K : Submodule ℂ AssemblyVector) (hcyc : AssemblyCyclic M)
    (hω : ω.transpose = ω) (hdet : ω.det ≠ 0)
    (hself : ω * M = M.transpose * ω)
    (hK : ∀ v ∈ K, (assemblySkewFor ω A).mulVec v = 0)
    (hb : CoefficientVanishes M ω A K)
    (x k : AssemblyVector) (hx : x ∈ K) (hk : k ∈ K)
    (r : UpperBound.Step2Cyclic.D C.m) :
    (C.e x * C.e (A.mulVec k) - C.e k * C.e (A.mulVec x)) * r ∈ C.plane K := by
  by_cases hx0 : x = 0
  · simp [hx0]
  let : FiniteDimensional ℂ (UpperBound.Step2Cyclic.D C.m) := C.monic.finite_adjoinRoot
  let : NormedAddCommGroup (UpperBound.Step2Cyclic.D C.m) :=
    NormedAddCommGroup.induced _ _ C.e.symm C.e.symm.injective
  let : NormedSpace ℂ (UpperBound.Step2Cyclic.D C.m) :=
    NormedSpace.induced ℂ _ _ C.e.symm
  obtain ⟨W, T, hopen, hdense, hunit, hT, hzero⟩ :=
    spectral_inputs C ω A K hcyc hω hdet hself hK hb x k hx hx0 hk
  exact coefficient_product_ideal_containment C.m (C.functional ω)
    (C.multiplication_nondegenerate ω hdet hself) (C.plane K)
    (C.e x) (C.e k) (C.e (A.mulVec x)) (C.e (A.mulVec k)) W
    hopen hdense hunit T hT hzero r

end Maxrank444.Step1Closure.CoefficientSpectralModel
