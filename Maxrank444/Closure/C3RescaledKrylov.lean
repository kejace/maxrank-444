module

public import Maxrank444.Closure.C3KernelChart

/-!
# Rescaled unit Krylov charts

The denominator and quotient-chart obligations in the auxiliary collision
lemmas follow from the unit hypotheses. Rank-one feedback preserves every
finite Krylov span; no condition on the spectrum is needed (§5).
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3RescaledKrylov

open Step2Closure
open UpperBound.Step2Cyclic
open C3Persistence.CyclicAlgebra

/-- The span of the first `n` iterates, before any dimension bound. -/
def krylovSpan (A : AssemblyMatrix) (v : AssemblyVector) (n : ℕ) :
    Submodule ℂ AssemblyVector :=
  Submodule.span ℂ (Set.range (fun i : Fin n ↦ (A ^ i.val).mulVec v))

theorem krylovSpan_mono (A : AssemblyMatrix) (v : AssemblyVector) {n k : ℕ}
    (h : n ≤ k) : krylovSpan A v n ≤ krylovSpan A v k := by
  exact Submodule.span_mono (by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i.val, lt_of_lt_of_le i.isLt h⟩, rfl⟩)

theorem power_mem_krylovSpan (A : AssemblyMatrix) (v : AssemblyVector) (n : ℕ) :
    (A ^ n).mulVec v ∈ krylovSpan A v (n + 1) :=
  Submodule.subset_span ⟨⟨n, Nat.lt_succ_self n⟩, rfl⟩

theorem feedback_apply (A : AssemblyMatrix) (v r w : AssemblyVector) :
    (A - Matrix.vecMulVec v r).mulVec w = A.mulVec w - (r ⬝ᵥ w) • v := by
  rw [Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul]

theorem feedback_step (A : AssemblyMatrix) (v r : AssemblyVector) (n : ℕ) :
    krylovSpan A v (n + 1) ≤ (krylovSpan A v (n + 2)).comap
      (A - Matrix.vecMulVec v r).mulVecLin := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change (A - Matrix.vecMulVec v r).mulVec ((A ^ i.val).mulVec v) ∈
    krylovSpan A v (n + 2)
  rw [feedback_apply, Matrix.mulVec_mulVec, ← pow_succ']
  exact Submodule.sub_mem _
    (Submodule.subset_span ⟨⟨i.val + 1, by omega⟩, rfl⟩)
    (Submodule.smul_mem _ _ (by
      change v ∈ Submodule.span ℂ
        (Set.range (fun j : Fin (n + 2) ↦ (A ^ j.val).mulVec v))
      exact Submodule.subset_span ⟨0, by simp⟩))

theorem feedback_power_mem (A : AssemblyMatrix) (v r : AssemblyVector) (n : ℕ) :
    ((A - Matrix.vecMulVec v r) ^ n).mulVec v ∈ krylovSpan A v (n + 1) := by
  induction n with
  | zero => simpa using power_mem_krylovSpan A v 0
  | succ n hn =>
    simpa only [Submodule.mem_comap, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, ← pow_succ'] using
      feedback_step A v r n hn

theorem feedback_span_le (A : AssemblyMatrix) (v r : AssemblyVector) (n : ℕ) :
    krylovSpan (A - Matrix.vecMulVec v r) v n ≤ krylovSpan A v n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact krylovSpan_mono A v (Nat.succ_le_of_lt i.isLt) (feedback_power_mem A v r i.val)

/-- Feedback along the initial vector preserves every finite Krylov span. -/
theorem feedback_span (A : AssemblyMatrix) (v r : AssemblyVector) (n : ℕ) :
    krylovSpan (A - Matrix.vecMulVec v r) v n = krylovSpan A v n := by
  apply le_antisymm (feedback_span_le A v r n)
  simpa only [Matrix.vecMulVec_neg, sub_neg_eq_add, sub_add_cancel] using
    feedback_span_le (A - Matrix.vecMulVec v r) v (-r) n

/-- In particular feedback preserves cyclicity, even with multiple eigenvalues. -/
theorem feedback_cyclic_iff (A : AssemblyMatrix) (v r : AssemblyVector) :
    AssemblyCyclicVector (A - Matrix.vecMulVec v r) v ↔ AssemblyCyclicVector A v := by
  simp only [AssemblyCyclicVector, linearIndependent_iff_card_eq_finrank_span,
    Set.finrank]
  change Fintype.card (Fin 4) = Module.finrank ℂ
      (krylovSpan (A - Matrix.vecMulVec v r) v 4) ↔
    Fintype.card (Fin 4) = Module.finrank ℂ (krylovSpan A v 4)
  rw [feedback_span]

variable (m : Polynomial ℂ) (hm : m.Monic) (hd : m.natDegree = 4)

include hd

/-- Multiplication by a unit is an invertible matrix in the power basis. -/
theorem unit_multiplier_isUnit (u : (D m)ˣ) :
    IsUnit (matrix m hm hd (LinearMap.mul ℂ (D m) u.val)) := by
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  intro w
  refine ⟨coordinates m hm (u.inv * encode m w), ?_⟩
  apply encode_injective m hm hd
  rw [encode_matrix, encode_coordinates m hm hd]
  change u.val * (u.inv * encode m w) = encode m w
  rw [← mul_assoc, u.val_inv, one_mul]

/-- Every unit is cyclic for multiplication by `z`, including repeated-root
quartic algebras. -/
theorem companion_unit_cyclic (u : (D m)ˣ) :
    AssemblyCyclicVector (companion m) (coordinates m hm u.val) := by
  let B := matrix m hm hd (LinearMap.mul ℂ (D m) u.val)
  have hcomm : B * companion m = companion m * B := by
    apply Matrix.ext_iff_mulVec.mpr
    intro w
    apply encode_injective m hm hd
    simp only [B, ← Matrix.mulVec_mulVec, encode_matrix, companion_represents_Lz m hm hd]
    change u.val * (AdjoinRoot.root m * encode m w) =
      AdjoinRoot.root m * (u.val * encode m w)
    ring
  have hB : B.mulVec (Pi.single 0 1) = coordinates m hm u.val := by
    rw [matrix_apply]
    have he : (Pi.single (0 : Fin 4) (1 : ℂ)) = ![1, 0, 0, 0] := by
      ext i
      fin_cases i <;> rfl
    change coordinates m hm (u.val * encode m (Pi.single 0 1)) = _
    rw [he, encode_one, mul_one]
  have hk := C2SpectralOpen.krylov_of_intertwine (companion m) (companion m)
    B hcomm (Pi.single 0 1)
  rw [hB, C2SpectralOpen.CyclicWitness.companion_krylov, Matrix.mul_one] at hk
  change LinearIndependent ℂ (krylov (companion m) (coordinates m hm u.val)).col
  apply Matrix.linearIndependent_col_iff_isUnit.mpr
  rw [hk]
  exact unit_multiplier_isUnit m hm hd u

theorem companion_isUnit_cyclic (w : D m) (hw : IsUnit w) :
    AssemblyCyclicVector (companion m) (coordinates m hm w) := by
  obtain ⟨u, rfl⟩ := hw
  exact companion_unit_cyclic m hm hd u

/-- Nonzero scalar multiples of units remain cyclic for multiplication by `z`. -/
theorem rescaled_unit_cyclic (u : (D m)ˣ) (a : ℂ) (ha : a ≠ 0) :
    AssemblyCyclicVector (companion m) (coordinates m hm (a • u.val)) := by
  apply companion_isUnit_cyclic m hm hd
  rw [Algebra.smul_def]
  exact ((isUnit_iff_ne_zero.mpr ha).map (algebraMap ℂ (D m))).mul u.isUnit

/-- The rescaled Krylov denominator required by the auxiliary family never
vanishes for a unit. -/
theorem rescaled_krylov_det (u : (D m)ˣ) (a : ℂ) (ha : a ≠ 0) :
    (krylov (matrixF m hm (a • u.val)) (coordinates m hm (a • u.val))).det ≠ 0 := by
  apply C3RankReduction.krylov_det
  exact (feedback_cyclic_iff (companion m) (coordinates m hm (a • u.val))
    (dualVec (fun j ↦ m.coeff j) (coordinates m hm (a • u.val)))).mpr
      (rescaled_unit_cyclic m hm hd u a ha)

/-- A unit supplies the nonzero kernel vector required by the fixed chart. -/
theorem unit_kernel_chart (x : (D m)ˣ) :
    ∃ E : AssemblyMatrix →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ,
      ∀ B : AssemblyMatrix, B.mulVec (coordinates m hm x.val) = 0 →
        B.charpoly.divX = (E B).charpoly := by
  apply C3Persistence.kernel_chart (coordinates m hm x.val)
  have hx := (companion_unit_cyclic m hm hd x).ne_zero (0 : Fin 4)
  simpa only [Fin.val_zero, pow_zero, Matrix.one_mulVec] using hx

/-- Persistence on every auxiliary fiber, with the quotient chart and all
rescaled Krylov denominators discharged from the original unit data. -/
theorem auxiliary_collision (A : D m →ₗ[ℂ] D m) (x u : (D m)ˣ)
    (hpersist : PersistentCollision (companion m)
      (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
      (matrix m hm hd A) (coordinates m hm x.val)) :
    ∀ c : ℂ,
      ¬ (matrix m hm hd
        (T m hm hd u.val (auxiliaryF m hm u c) A x.val)).charpoly.divX.Separable := by
  obtain ⟨E, hchart⟩ := unit_kernel_chart m hm hd x
  exact C3Persistence.CyclicAlgebra.auxiliary_collision m hm hd A x u hpersist
    E hchart (rescaled_krylov_det m hm hd u)

/-- The leading operator `L_(x/u) G` inherits collision using only persistence
in the original companion model and the two units. -/
theorem auxiliary_leading_collision (A : D m →ₗ[ℂ] D m) (x u : (D m)ˣ)
    (hpersist : PersistentCollision (companion m)
      (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
      (matrix m hm hd A) (coordinates m hm x.val)) :
    ¬ (matrix m hm hd
      ((LinearMap.mul ℂ (D m) (x.val * u.inv)).comp
        (difference m A x))).charpoly.divX.Separable := by
  obtain ⟨E, hchart⟩ := unit_kernel_chart m hm hd x
  exact C3Persistence.CyclicAlgebra.auxiliary_leading_collision m hm hd A x u hpersist
    E hchart (rescaled_krylov_det m hm hd u)

end Maxrank444.C3RescaledKrylov
