module

public import Maxrank444.Closure.CoefficientProductElimination

/-!
# Cyclic coordinates for coefficient elimination

The cyclic basis gives the quartic algebra used in §2.1 and §4.2 of
`docs/research/step1_omega_pfaffian.md` (audits A and B). No assumption on
the roots of the quartic is needed.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step1Closure.CoefficientCyclicModel

open Polynomial
open LinearMap (BilinForm)
open scoped BigOperators Matrix
open UpperBound.Step2Cyclic
open Module
open scoped Classical

/-- The ordered cyclic basis supplied by `AssemblyCyclicVector`. -/
def cyclicBasis (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) : Basis (Fin 4) ℂ AssemblyVector :=
  basisOfLinearIndependentOfCardEqFinrank hx (by simp [AssemblyVector])

@[simp] theorem cyclicBasis_apply (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) (i : Fin 4) :
    cyclicBasis M x hx i = (M ^ i.val).mulVec x := by
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hx
    (by simp)) i

/-- Coordinates of the first dependent power in the cyclic basis. -/
def recurrence (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) : Fin 4 → ℂ :=
  (cyclicBasis M x hx).equivFun ((M ^ 4).mulVec x)

/-- The monic quartic relation, constructed directly from the cyclic vector. -/
def modulus (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) : ℂ[X] :=
  X ^ 4 - ofFn 4 (recurrence M x hx)

theorem modulus_monic (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) : (modulus M x hx).Monic := by
  exact monic_X_pow_sub (ofFn_degree_lt _)

theorem modulus_natDegree (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) : (modulus M x hx).natDegree = 4 := by
  apply natDegree_eq_of_degree_eq_some
  exact (degree_sub_eq_left_of_degree_lt (by
    simpa using ofFn_degree_lt (recurrence M x hx))).trans (degree_X_pow 4)

/-- Cyclic coordinates followed by the existing quartic quotient equivalence. -/
def cyclicEquiv (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) : AssemblyVector ≃ₗ[ℂ] D (modulus M x hx) :=
  (cyclicBasis M x hx).equivFun.trans
    (coordinatesEquiv _ (modulus_monic M x hx) (modulus_natDegree M x hx)).symm

@[simp] theorem cyclicEquiv_apply (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) (y : AssemblyVector) :
    cyclicEquiv M x hx y =
      encode (modulus M x hx) ((cyclicBasis M x hx).equivFun y) := rfl

theorem encode_single_power (m : ℂ[X]) (i : Fin 4) :
    encode m (Pi.single i 1) = AdjoinRoot.root m ^ i.val := by
  simp [encode, ofFn_eq_sum_monomial, Pi.single_apply, apply_ite,
    ← C_mul_X_pow_eq_monomial]

@[simp] theorem cyclicEquiv_basis (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) (i : Fin 4) :
    cyclicEquiv M x hx (cyclicBasis M x hx i) =
      AdjoinRoot.root (modulus M x hx) ^ i.val := by
  rw [cyclicEquiv_apply, show (cyclicBasis M x hx).equivFun (cyclicBasis M x hx i) =
    Pi.single i 1 by
      ext j
      rw [Basis.equivFun_self]
      simp only [Pi.single_apply, eq_comm]]
  exact encode_single_power _ i

theorem root_four (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) :
    AdjoinRoot.root (modulus M x hx) ^ 4 =
      encode (modulus M x hx) (recurrence M x hx) := by
  have h := AdjoinRoot.mk_self (f := modulus M x hx)
  change AdjoinRoot.mk (modulus M x hx) (X ^ 4 - ofFn 4 (recurrence M x hx)) = 0 at h
  simpa only [map_sub, map_pow, AdjoinRoot.mk_X, sub_eq_zero, encode] using h

/-- The constructed equivalence sends the matrix action to multiplication by `z`. -/
theorem cyclicEquiv_intertwines (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) (y : AssemblyVector) :
    cyclicEquiv M x hx (M.mulVec y) =
      AdjoinRoot.root (modulus M x hx) * cyclicEquiv M x hx y := by
  let e := cyclicEquiv M x hx
  let z := AdjoinRoot.root (modulus M x hx)
  have hp (i : Fin 4) : e ((M ^ i.val).mulVec x) = z ^ i.val := by
    rw [← cyclicBasis_apply M x hx i]
    exact cyclicEquiv_basis M x hx i
  have hstep (n : ℕ) : M.mulVec ((M ^ n).mulVec x) =
      (M ^ (n + 1)).mulVec x := by rw [Matrix.mulVec_mulVec, ← pow_succ']
  have hlin : e.toLinearMap.comp M.toLin' =
      (LinearMap.mulLeft ℂ z).comp e.toLinearMap := by
    apply (cyclicBasis M x hx).ext
    intro i
    change e (M.mulVec (cyclicBasis M x hx i)) = z * e (cyclicBasis M x hx i)
    rw [show e (cyclicBasis M x hx i) = z ^ i.val from cyclicEquiv_basis M x hx i,
      cyclicBasis_apply, hstep]
    fin_cases i
    · simpa using hp 1
    · simpa [pow_succ'] using hp 2
    · simpa [pow_succ'] using hp 3
    · change encode (modulus M x hx) (recurrence M x hx) = z * z ^ 3
      simpa only [pow_succ'] using (root_four M x hx).symm
  exact LinearMap.congr_fun hlin y

/-- All cyclic coordinate data needed by `CyclicProductBalanced`. -/
structure Model (M : AssemblyMatrix) where
  m : ℂ[X]
  monic : m.Monic
  degree : m.natDegree = 4
  e : AssemblyVector ≃ₗ[ℂ] D m
  intertwines : ∀ y, e (M.mulVec y) = AdjoinRoot.root m * e y

/-- Construct the model from cyclicity alone. -/
def ofCyclic (M : AssemblyMatrix) (hM : AssemblyCyclic M) : Model M where
  m := modulus M hM.choose hM.choose_spec
  monic := modulus_monic M hM.choose hM.choose_spec
  degree := modulus_natDegree M hM.choose hM.choose_spec
  e := cyclicEquiv M hM.choose hM.choose_spec
  intertwines := cyclicEquiv_intertwines M hM.choose hM.choose_spec

section Symmetrizer

variable {M : AssemblyMatrix} (C : Model M)

/-- Pull the original symmetrizer to the cyclic algebra. -/
def Model.form (ω : AssemblyMatrix) : BilinForm ℂ (D C.m) :=
  LinearMap.BilinForm.congr C.e ω.toBilin'

@[simp] theorem Model.form_apply (ω : AssemblyMatrix) (v w : D C.m) :
    C.form ω v w = C.e.symm v ⬝ᵥ ω.mulVec (C.e.symm w) :=
  Matrix.toBilin'_apply' ω _ _

@[simp] theorem Model.form_apply_image (ω : AssemblyMatrix) (v w : AssemblyVector) :
    C.form ω (C.e v) (C.e w) = v ⬝ᵥ ω.mulVec w := by
  simp only [Model.form_apply, C.e.symm_apply_apply]

theorem Model.form_nondegenerate (ω : AssemblyMatrix) (hω : ω.det ≠ 0) :
    (C.form ω).Nondegenerate :=
  LinearMap.BilinForm.Nondegenerate.congr C.e
    (LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' ω hω)

theorem Model.form_symmetric (ω : AssemblyMatrix) (hω : ω.transpose = ω)
    (v w : D C.m) : C.form ω v w = C.form ω w v := by
  simpa only [Model.form_apply, hω] using
    Matrix.dotProduct_transpose_mulVec ω (C.e.symm v) (C.e.symm w)

theorem matrix_form_balanced (ω M : AssemblyMatrix) (hM : ω * M = M.transpose * ω)
    (v w : AssemblyVector) :
    ω.toBilin' (M.mulVec v) w = ω.toBilin' v (M.mulVec w) := by
  simp only [Matrix.toBilin'_apply']
  rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec,
    Matrix.mulVec_mulVec, ← hM, Matrix.mulVec_mulVec]

theorem Model.symm_intertwines (v : D C.m) :
    C.e.symm (AdjoinRoot.root C.m * v) = M.mulVec (C.e.symm v) := by
  apply C.e.injective
  simp only [C.e.apply_symm_apply, C.intertwines]

/-- Matrix self-adjointness becomes balance for the cyclic generator. -/
theorem Model.form_balanced (ω : AssemblyMatrix) (hM : ω * M = M.transpose * ω)
    (v w : D C.m) :
    C.form ω (Lz C.m v) w = C.form ω v (Lz C.m w) := by
  change ω.toBilin' (C.e.symm (AdjoinRoot.root C.m * v)) (C.e.symm w) =
    ω.toBilin' (C.e.symm v) (C.e.symm (AdjoinRoot.root C.m * w))
  rw [C.symm_intertwines, C.symm_intertwines]
  exact matrix_form_balanced ω M hM _ _

/-- The multiplication functional belonging to this symmetrizer. It need
not be the top-coefficient functional of `Step2Cyclic`. -/
def Model.functional (ω : AssemblyMatrix) : D C.m →ₗ[ℂ] ℂ := C.form ω 1

/-- Every transported symmetrizer is its associated multiplication pairing. -/
theorem Model.form_eq_omegaForm (ω : AssemblyMatrix) (hM : ω * M = M.transpose * ω) :
    C.form ω = UpperBound.Step1Pfaffian.omegaForm C.m (C.functional ω) :=
  UpperBound.Step1Pfaffian.eq_omegaForm_of_Lz C.m (C.form ω) (C.form_balanced ω hM)

theorem Model.form_eq_multiplication (ω : AssemblyMatrix)
    (hM : ω * M = M.transpose * ω) (v w : D C.m) :
    C.form ω v w = C.functional ω (v * w) := by
  exact congrArg (fun B : BilinForm ℂ (D C.m) ↦ B v w) (C.form_eq_omegaForm ω hM)

/-- Nondegeneracy in the form consumed by the annihilator lemmas. -/
theorem Model.multiplication_nondegenerate (ω : AssemblyMatrix)
    (hω : ω.det ≠ 0) (hM : ω * M = M.transpose * ω) (v : D C.m)
    (hv : ∀ w, C.functional ω (v * w) = 0) : v = 0 := by
  apply (C.form_nondegenerate ω hω).1 v
  intro w
  rw [C.form_eq_multiplication ω hM]
  exact hv w

end Symmetrizer

section PlaneTransport

variable {M : AssemblyMatrix} (C : Model M)

/-- The slice operator in cyclic coordinates. -/
def Model.operator (A : AssemblyMatrix) : D C.m →ₗ[ℂ] D C.m :=
  C.e.conj A.toLin'

@[simp] theorem Model.operator_apply (A : AssemblyMatrix) (v : D C.m) :
    C.operator A v = C.e (A.mulVec (C.e.symm v)) := rfl

@[simp] theorem Model.operator_apply_image (A : AssemblyMatrix) (v : AssemblyVector) :
    C.operator A (C.e v) = C.e (A.mulVec v) := by
  simp only [Model.operator_apply, C.e.symm_apply_apply]

theorem Model.operator_generator :
    C.operator M = LinearMap.mulLeft ℂ (AdjoinRoot.root C.m) := by
  ext v
  simp only [Model.operator_apply, C.intertwines, C.e.apply_symm_apply,
    LinearMap.mulLeft_apply]

/-- The test plane in the quotient algebra. -/
def Model.plane (K : Submodule ℂ AssemblyVector) : Submodule ℂ (D C.m) :=
  K.map C.e.toLinearMap

theorem Model.mem_plane_iff (K : Submodule ℂ AssemblyVector) (v : D C.m) :
    v ∈ C.plane K ↔ C.e.symm v ∈ K := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    change C.e.symm (C.e x) ∈ K
    rw [C.e.symm_apply_apply]
    exact hx
  · intro hv
    exact ⟨C.e.symm v, hv, C.e.apply_symm_apply v⟩

@[simp] theorem Model.image_mem_plane (K : Submodule ℂ AssemblyVector)
    (v : AssemblyVector) : C.e v ∈ C.plane K ↔ v ∈ K := by
  rw [C.mem_plane_iff, C.e.symm_apply_apply]

theorem Model.plane_finrank (K : Submodule ℂ AssemblyVector) :
    Module.finrank ℂ (C.plane K) = Module.finrank ℂ K :=
  C.e.finrank_map_eq K

theorem Model.algebra_finrank : Module.finrank ℂ (D C.m) = 4 := by
  rw [← C.e.finrank_eq]
  simp [AssemblyVector]

/-- The skew-kernel condition means self-adjointness when one argument is
in the test plane. This is the kernel hypothesis used in equation (5). -/
theorem matrix_form_balance_of_skew_kernel (ω A : AssemblyMatrix)
    (hω : ω.transpose = ω) (v w : AssemblyVector)
    (hv : (assemblySkewFor ω A).mulVec v = 0) :
    ω.toBilin' v (A.mulVec w) = ω.toBilin' (A.mulVec v) w := by
  have hv' : ω.mulVec (A.mulVec v) = A.transpose.mulVec (ω.mulVec v) := by
    simpa only [assemblySkewFor, Matrix.sub_mulVec, Matrix.mulVec_mulVec,
      sub_eq_zero] using hv
  simp only [Matrix.toBilin'_apply']
  calc
    v ⬝ᵥ ω.mulVec (A.mulVec w) = A.mulVec w ⬝ᵥ ω.mulVec v := by
      simpa only [hω] using Matrix.dotProduct_transpose_mulVec ω v (A.mulVec w)
    _ = w ⬝ᵥ A.transpose.mulVec (ω.mulVec v) := by
      rw [Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
    _ = w ⬝ᵥ ω.mulVec (A.mulVec v) := by rw [hv']
    _ = A.mulVec v ⬝ᵥ ω.mulVec w := by
      simpa only [hω] using Matrix.dotProduct_transpose_mulVec ω w (A.mulVec v)

theorem Model.form_balance_on_plane (ω A : AssemblyMatrix)
    (K : Submodule ℂ AssemblyVector) (hω : ω.transpose = ω)
    (hK : ∀ x ∈ K, (assemblySkewFor ω A).mulVec x = 0)
    (v : D C.m) (hv : v ∈ C.plane K) (w : D C.m) :
    C.form ω v (C.operator A w) = C.form ω (C.operator A v) w := by
  simpa only [Model.form_apply, Model.operator_apply, C.e.symm_apply_apply,
    Matrix.toBilin'_apply'] using
    matrix_form_balance_of_skew_kernel ω A hω (C.e.symm v) (C.e.symm w)
      (hK _ ((C.mem_plane_iff K v).mp hv))

theorem Model.functional_balance_on_plane (ω A : AssemblyMatrix)
    (K : Submodule ℂ AssemblyVector) (hω : ω.transpose = ω)
    (hM : ω * M = M.transpose * ω)
    (hK : ∀ x ∈ K, (assemblySkewFor ω A).mulVec x = 0)
    (v : D C.m) (hv : v ∈ C.plane K) (w : D C.m) :
    C.functional ω (v * C.operator A w) = C.functional ω (C.operator A v * w) := by
  simpa only [C.form_eq_multiplication ω hM] using
    C.form_balance_on_plane ω A K hω hK v hv w

/-- Once the multiplication component is eliminated in these coordinates,
the model discharges exactly the existential conclusion of the product gap. -/
theorem Model.cyclicProductBalanced (A : AssemblyMatrix) (K : Submodule ℂ AssemblyVector)
    (hproduct : ∀ v ∈ C.plane K, ∀ w ∈ C.plane K,
      v * C.operator A w = w * C.operator A v) : CyclicProductBalanced M A K := by
  refine ⟨C.m, C.e, C.monic, C.degree, C.intertwines, ?_⟩
  intro v hv w hw
  simpa only [C.operator_apply_image] using
    hproduct (C.e v) ((C.image_mem_plane K v).mpr hv)
      (C.e w) ((C.image_mem_plane K w).mpr hw)

end PlaneTransport

end Maxrank444.Step1Closure.CoefficientCyclicModel
