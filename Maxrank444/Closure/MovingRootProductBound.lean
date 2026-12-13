module

public import Maxrank444.Closure.CoefficientCyclicModel
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The product bound from a uniform lift on a hyperplane

Pulling multiplication pairings back through the cyclic model turns a
linear equation on symmetric symmetrizers into one equation on the dual
of the cyclic algebra. Uniform orthogonality then puts the product of
the kernel and image in the coannihilator of that equation's kernel.
This proves only the upper bound; the product is allowed to be zero.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.MovingRootProductBound

open Step1Closure.CoefficientCyclicModel
open scoped Matrix

/-- The multiplication pairing in the original vector coordinates.
This is the construction of `MovingQuotient.pairingForm`, specialized
to a cyclic model so that no moving quotient implementation is imported. -/
def pullbackForm {M : AssemblyMatrix} (C : Model M)
    (φ : Module.Dual ℂ (AdjoinRoot C.m)) :
    LinearMap.BilinForm ℂ AssemblyVector :=
  LinearMap.mk₂ ℂ (fun x y ↦ φ (C.e x * C.e y))
    (fun x y z ↦ by simp [add_mul]) (fun a x y ↦ by simp)
    (fun x y z ↦ by simp [mul_add]) (fun a x y ↦ by simp)

/-- Linear pullback of functionals to matrices of multiplication pairings. -/
def pullback {M : AssemblyMatrix} (C : Model M) :
    Module.Dual ℂ (AdjoinRoot C.m) →ₗ[ℂ] AssemblyMatrix where
  toFun φ i j := φ (C.e (Pi.single i 1) * C.e (Pi.single j 1))
  map_add' φ ψ := by ext i j; rfl
  map_smul' a φ := by ext i j; rfl

/-- Evaluation of the pulled back matrix is multiplication followed by `φ`. -/
theorem pullback_apply {M : AssemblyMatrix} (C : Model M)
    (φ : Module.Dual ℂ (AdjoinRoot C.m)) (x y : AssemblyVector) :
    x ⬝ᵥ (pullback C φ).mulVec y = φ (C.e x * C.e y) := by
  rw [← Matrix.toBilin'_apply',
    show pullback C φ = (pullbackForm C φ).toMatrix' from rfl,
    Matrix.toBilin'_toMatrix']
  rfl

/-- Commutativity makes every pulled back multiplication pairing symmetric. -/
theorem pullback_symmetric {M : AssemblyMatrix} (C : Model M)
    (φ : Module.Dual ℂ (AdjoinRoot C.m)) :
    (pullback C φ).transpose = pullback C φ :=
  Matrix.ext fun _i _j ↦ congrArg φ (mul_comm _ _)

/-- The cyclic generator is self-adjoint for every pulled back pairing. -/
theorem pullback_selfadjoint {M : AssemblyMatrix} (C : Model M)
    (φ : Module.Dual ℂ (AdjoinRoot C.m)) :
    pullback C φ * M = M.transpose * pullback C φ := by
  have hxy (x y : AssemblyVector) :
      x ⬝ᵥ (pullback C φ * M).mulVec y =
        x ⬝ᵥ (M.transpose * pullback C φ).mulVec y := by
    simp only [← Matrix.mulVec_mulVec]
    rw [pullback_apply, Matrix.dotProduct_transpose_mulVec, dotProduct_comm,
      pullback_apply, C.intertwines, C.intertwines]
    exact congrArg φ ((mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm)
  exact Matrix.ext fun i j ↦ by simpa using hxy (Pi.single i 1) (Pi.single j 1)

/-- A subspace annihilated by the kernel of one equation on the dual
has dimension at most one, including when that equation is zero. -/
theorem finrank_le_one_of_dual_hyperplane
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : Module.Dual ℂ V →ₗ[ℂ] ℂ) (P : Submodule ℂ V)
    (hann : ∀ φ, f φ = 0 → ∀ v ∈ P, φ v = 0) :
    Module.finrank ℂ P ≤ 1 := by
  have hP : P ≤ (LinearMap.ker f).dualCoannihilator :=
    fun v hv ↦ (Submodule.mem_dualCoannihilator v).mpr
      (fun φ hφ ↦ hann φ hφ v hv)
  have hd := Subspace.finrank_add_finrank_dualCoannihilator_eq (LinearMap.ker f)
  have hr : Module.finrank ℂ (LinearMap.range f) +
      Module.finrank ℂ (LinearMap.ker f) = Module.finrank ℂ V :=
    f.finrank_range_add_finrank_ker.trans Subspace.dual_finrank_eq
  have hb : Module.finrank ℂ (LinearMap.range f) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range f)
  exact (Submodule.finrank_mono hP).trans (by omega)

/-- Pairing in cyclic coordinates, without a nondegeneracy hypothesis. -/
theorem pullback_apply_preimages {M : AssemblyMatrix} (C : Model M)
    (φ : Module.Dual ℂ (AdjoinRoot C.m)) (v w : AdjoinRoot C.m) :
    φ (v * w) = C.e.symm v ⬝ᵥ (pullback C φ).mulVec (C.e.symm w) := by
  simpa only [C.e.apply_symm_apply] using
    (pullback_apply C φ (C.e.symm v) (C.e.symm w)).symm

/-- Orthogonality annihilates the span of all transported products. -/
theorem annihilates_product {M : AssemblyMatrix} (C : Model M)
    (φ : Module.Dual ℂ (AdjoinRoot C.m)) (K U : Submodule ℂ AssemblyVector)
    (horth : ∀ x ∈ K, ∀ y ∈ U, x ⬝ᵥ (pullback C φ).mulVec y = 0)
    (v : AdjoinRoot C.m) (hv : v ∈ C.plane K * C.plane U) : φ v = 0 :=
  Submodule.mul_induction_on hv
    (fun x hx y hy ↦ (pullback_apply_preimages C φ x y).trans
      (horth _ ((C.mem_plane_iff K x).mp hx) _ ((C.mem_plane_iff U y).mp hy)))
    (fun x y hx hy ↦ (map_add φ x y).trans
      ((congrArg₂ (· + ·) hx hy).trans (add_zero 0)))

/-- Orthogonality to `ω * B` is orthogonality to the image of `B`. -/
theorem orthogonality_on_range (ω B : AssemblyMatrix)
    (horth : ∀ x ∈ LinearMap.ker B.mulVecLin, ∀ y : AssemblyVector,
      x ⬝ᵥ (ω * B).mulVec y = 0) :
    ∀ x ∈ LinearMap.ker B.mulVecLin,
      ∀ y ∈ LinearMap.range B.mulVecLin, x ⬝ᵥ ω.mulVec y = 0 :=
  fun x hx _y ⟨z, hz⟩ ↦
    (congrArg (fun w : AssemblyVector ↦ x ⬝ᵥ ω.mulVec w) hz).symm.trans
      ((congrArg (fun w : AssemblyVector ↦ x ⬝ᵥ w)
        (Matrix.mulVec_mulVec z ω B)).trans (horth x hx z))

/-- A lift orthogonal on one linear hyperplane of symmetric symmetrizers
has kernel-image product of dimension at most one. Neither the equation
`l` nor the product is required to be nonzero. -/
theorem finrank_product_le_one (M : AssemblyMatrix) (C : Model M)
    (l : AssemblyMatrix →ₗ[ℂ] ℂ) (B : AssemblyMatrix)
    (horth : ∀ ω : AssemblyMatrix, ω.transpose = ω →
      ω * M = M.transpose * ω → l ω = 0 →
      ∀ x ∈ LinearMap.ker B.mulVecLin, ∀ y : AssemblyVector,
        x ⬝ᵥ (ω * B).mulVec y = 0) :
    Module.finrank ℂ (C.plane (LinearMap.ker B.mulVecLin) *
      C.plane (LinearMap.range B.mulVecLin)) ≤ 1 := by
  let : FiniteDimensional ℂ (AdjoinRoot C.m) :=
    FiniteDimensional.of_surjective C.e.toLinearMap C.e.surjective
  exact finrank_le_one_of_dual_hyperplane (l.comp (pullback C)) _
    (fun φ hφ ↦ annihilates_product C φ _ _
      (orthogonality_on_range _ B
        (horth _ (pullback_symmetric C φ) (pullback_selfadjoint C φ) hφ)))

/-- Consume the orthogonality conclusion of `AffineLiftCover.uniform_lift`.
It suffices that its linear family `S` contain the symmetric symmetrizers
on the chosen root hyperplane; no open-set data is needed at this step. -/
theorem finrank_product_le_one_of_uniform_lift
    (M : AssemblyMatrix) (C : Model M) (l : AssemblyMatrix →ₗ[ℂ] ℂ)
    (B : AssemblyMatrix) (S : Submodule ℂ AssemblyMatrix)
    (hS : ∀ ω : AssemblyMatrix, ω.transpose = ω →
      ω * M = M.transpose * ω → l ω = 0 → ω ∈ S)
    (horth : ∀ ω ∈ S, ∀ x : AssemblyVector, B.mulVec x = 0 →
      ∀ y : AssemblyVector, x ⬝ᵥ (ω * B).mulVec y = 0) :
    Module.finrank ℂ (C.plane (LinearMap.ker B.mulVecLin) *
      C.plane (LinearMap.range B.mulVecLin)) ≤ 1 :=
  finrank_product_le_one M C l B
    (fun ω hsym hself hl x hx y ↦ horth ω (hS ω hsym hself hl) x hx y)

end Maxrank444.MovingRootProductBound
