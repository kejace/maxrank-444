module

public import Maxrank444.Main
public import Maxrank444.UpperBound.Step1Pfaffian
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Data.Set.Finite.Basic

/-!
# From normalized coefficients to the annihilator plane

The fixed-coordinate argument of §4.1 of `step1_omega_pfaffian.md`.
Cancellation makes the coefficient alternating in the kernel basis. Varying
the first basis vector then tests both transverse images. The span assertion
in (4) is supplied explicitly, as permitted by the interface.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step1Closure.NormalizedCoefficientPlane

open scoped BigOperators Matrix
open UpperBound.Step1Pfaffian

/-- The actual transverse matrix gives precisely the abstract coefficient. -/
theorem doubleCoefficient_eq (B D : AssemblyMatrix) (p k : AssemblyVector) :
    assemblyDoubleCoefficient B D p k = bCoefficient B (assemblySkew D) p k := by
  simp only [assemblyDoubleCoefficient, bCoefficient, assemblyResidual,
    normalizedMatrix, ← Matrix.mulVec_mulVec]

/-- The alternating factor left after cancelling the coordinate denominators. -/
def alternatingFactor (B : AssemblyMatrix) (p k : AssemblyVector) : AssemblyVector :=
  fun i ↦ (Matrix.vecMul k B) i * p i - (Matrix.vecMul p B) i * k i

/-- Cancellation isolates the dependence on the tested covector `Zp`. -/
theorem coefficient_eq_dot (B Z : AssemblyMatrix) (p k : AssemblyVector)
    (hp : ∀ i, p i ≠ 0) :
    bCoefficient B Z p k = alternatingFactor B p k ⬝ᵥ Z.mulVec p := by
  exact bCoefficient_sum B Z p k hp

/-- Scaling the first basis vector scales the alternating factor. -/
theorem alternatingFactor_smul (B : AssemblyMatrix) (p k : AssemblyVector) (a : ℂ) :
    alternatingFactor B (a • p) k = a • alternatingFactor B p k := by
  ext i
  simp only [alternatingFactor, Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul]
  ring

/-- The repeated term cancels: this is alternation of `H` in §4.1. -/
theorem alternatingFactor_shift (B : AssemblyMatrix) (p k : AssemblyVector) (t : ℂ) :
    alternatingFactor B (p + t • k) k = alternatingFactor B p k := by
  ext i
  simp only [alternatingFactor, Matrix.add_vecMul, Matrix.smul_vecMul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Normalization loses no information: the coefficient has degree two in `p`. -/
theorem zero_of_normalized_zero (B D : AssemblyMatrix) (p k : AssemblyVector)
    (hpair : AssemblyKernelPair B p k) (hp : ∀ i, p i ≠ 0)
    (hsum : ∑ i, p i ≠ 0)
    (hzero : ∀ q l, AssemblyNormalizedPoint q → AssemblyKernelPair B q l →
      assemblyDoubleCoefficient B D q l = 0) :
    alternatingFactor B p k ⬝ᵥ (assemblySkew D).mulVec p = 0 := by
  let a : ℂ := (∑ i, p i)⁻¹
  have ha : a ≠ 0 := inv_ne_zero hsum
  have hq : AssemblyNormalizedPoint (a • p) := by
    refine ⟨fun i ↦ mul_ne_zero ha (hp i), ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hsum
  have hqpair : AssemblyKernelPair B (a • p) k := by
    refine ⟨hpair.1, hpair.2.1, ?_, hpair.2.2.2.1, ?_⟩
    · rw [Matrix.mulVec_smul, hpair.2.2.1, smul_zero]
    · simpa only [one_smul] using
        (LinearIndependent.pair_smul_smul_iff (isUnit_iff_ne_zero.mpr ha)
          (isUnit_one : IsUnit (1 : ℂ))).mpr hpair.2.2.2.2
  have hz := hzero (a • p) k hq hqpair
  rw [doubleCoefficient_eq, coefficient_eq_dot _ _ _ _ hq.1,
    alternatingFactor_smul, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul] at hz
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left ha)).resolve_left ha

/-- A nonzero shear can avoid all coordinate hyperplanes and the sum hyperplane.
Only finitely many parameters are excluded; no analytic density is needed. -/
theorem exists_regular_shift (p k : AssemblyVector) (hp : ∀ i, p i ≠ 0)
    (hsum : ∑ i, p i ≠ 0) :
    ∃ t : ℂ, t ≠ 0 ∧ (∀ i, (p + t • k) i ≠ 0) ∧
      ∑ i, (p + t • k) i ≠ 0 := by
  classical
  let bad : Finset ℂ := insert 0 (insert (-(∑ i, p i) / (∑ i, k i))
    (Finset.univ.image (fun i : Fin 4 ↦ -p i / k i)))
  obtain ⟨t, ht⟩ := bad.exists_notMem
  refine ⟨t, fun h ↦ ht (by simp [bad, h]), ?_, ?_⟩
  · intro i hi
    change p i + t * k i = 0 at hi
    by_cases hki : k i = 0
    · exact hp i (by simpa only [hki, mul_zero, add_zero] using hi)
    · have he : t = -p i / k i := (eq_div_iff hki).mpr (by linear_combination hi)
      apply ht
      apply Finset.mem_insert_of_mem
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, he.symm⟩
  · intro hi
    have he : (∑ i, p i) + t * (∑ i, k i) = 0 := by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum] using hi
    by_cases hks : ∑ i, k i = 0
    · exact hsum (by simpa only [hks, mul_zero, add_zero] using he)
    · have htroot : t = -(∑ i, p i) / (∑ i, k i) :=
        (eq_div_iff hks).mpr (by linear_combination he)
      exact ht (by simp [bad, htroot])

/-- Vanishing for normalized witnesses with the actual `D` tests both images
of the kernel basis under its skew part. -/
theorem transverse_images_zero (B D : AssemblyMatrix) (p k : AssemblyVector)
    (hpair : AssemblyKernelPair B p k) (hp : ∀ i, p i ≠ 0)
    (hsum : ∑ i, p i ≠ 0)
    (hzero : ∀ q l, AssemblyNormalizedPoint q → AssemblyKernelPair B q l →
      assemblyDoubleCoefficient B D q l = 0) :
    alternatingFactor B p k ⬝ᵥ (assemblySkew D).mulVec p = 0 ∧
      alternatingFactor B p k ⬝ᵥ (assemblySkew D).mulVec k = 0 := by
  have hbase := zero_of_normalized_zero B D p k hpair hp hsum hzero
  obtain ⟨t, ht, htp, htsum⟩ := exists_regular_shift p k hp hsum
  have hshift : AssemblyKernelPair B (p + t • k) k := by
    refine ⟨hpair.1, hpair.2.1, ?_, hpair.2.2.2.1, ?_⟩
    · simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hpair.2.2.1,
        hpair.2.2.2.1, smul_zero, add_zero]
    · exact (LinearIndependent.pair_add_smul_left_iff t).mpr hpair.2.2.2.2
  have hz := zero_of_normalized_zero B D (p + t • k) k hshift htp htsum hzero
  rw [alternatingFactor_shift, Matrix.mulVec_add, Matrix.mulVec_smul,
    dotProduct_add, dotProduct_smul, hbase, zero_add] at hz
  exact ⟨hbase, (mul_eq_zero.mp hz).resolve_left ht⟩

/-- The fixed-coordinate passage from absence of a normalized actual-`D`
witness to the full coefficient test (6).

The explicit span hypothesis is (4) in §4. With rank two, vanishing root
Pfaffian and linear Pfaffian, and invertible transverse skew form, it is the
usual isomorphism from the kernel onto its annihilator. Supplying that span
here isolates the normalization argument from its separate linear algebra. -/
theorem coefficient_zero_on_annihilator (B D : AssemblyMatrix) (p k : AssemblyVector)
    (hpair : AssemblyKernelPair B p k) (hp : ∀ i, p i ≠ 0)
    (hsum : ∑ i, p i ≠ 0)
    (hspan : ∀ z : AssemblyVector, p ⬝ᵥ z = 0 → k ⬝ᵥ z = 0 →
      ∃ a b : ℂ, z = a • (assemblySkew D).mulVec p + b • (assemblySkew D).mulVec k)
    (hno : ¬ ∃ q l : AssemblyVector, AssemblyNormalizedPoint q ∧
      AssemblyKernelPair B q l ∧ assemblyDoubleCoefficient B D q l ≠ 0)
    (Z : AssemblyMatrix) (hpZ : p ⬝ᵥ Z.mulVec p = 0)
    (hkZ : k ⬝ᵥ Z.mulVec p = 0) : bCoefficient B Z p k = 0 := by
  have hzero (q l : AssemblyVector) (hq : AssemblyNormalizedPoint q)
      (hl : AssemblyKernelPair B q l) : assemblyDoubleCoefficient B D q l = 0 := by
    by_contra hn
    exact hno ⟨q, l, hq, hl, hn⟩
  obtain ⟨hfirst, hsecond⟩ := transverse_images_zero B D p k hpair hp hsum hzero
  obtain ⟨a, b, hz⟩ := hspan (Z.mulVec p) hpZ hkZ
  rw [coefficient_eq_dot _ _ _ _ hp, hz, dotProduct_add, dotProduct_smul,
    dotProduct_smul, hfirst, hsecond, smul_zero, smul_zero, add_zero]

end Maxrank444.Step1Closure.NormalizedCoefficientPlane
