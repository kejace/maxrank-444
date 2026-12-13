module

public import Maxrank444.Closure.Step0Reduction

/-!
# The pointwise cyclic-vector criterion in dimension four

The pointwise part of Lemma 1(a) in `docs/research/step0_audit.md`:
a noncyclic complex operator has an eigenspace of dimension at least two.
The minimal polynomial detects cyclic vectors; its linear factors control
nullity, including repeated factors (generalized eigenspaces).
-/

@[expose] public section

noncomputable section

namespace Maxrank444

open Matrix Polynomial

/-- A vector on which polynomial evaluation detects every nonzero polynomial
in the operator. This follows from the faithful-vector theorem over a PID. -/
theorem shiftCriterion_exists_separating_vector (f : Module.End ℂ AssemblyVector) :
    ∃ x : AssemblyVector, ∀ p : ℂ[X], (aeval f p) x = 0 ↔ aeval f p = 0 := by
  obtain ⟨x, hx⟩ := Module.exists_ker_toSpanSingleton_eq_annihilator
    ℂ[X] (Module.AEval' f)
  refine ⟨(Module.AEval.of ℂ AssemblyVector f).symm x, ?_⟩
  intro p
  change p ∈ LinearMap.ker (LinearMap.toSpanSingleton ℂ[X] (Module.AEval' f) x) ↔ _
  rw [hx, Module.AEval.annihilator_eq_ker_aeval]
  rfl

/-- Degree four of the minimal polynomial supplies a cyclic vector in the
coefficient convention used by the assembly. -/
theorem shiftCriterion_cyclic_of_minpoly_natDegree (A : AssemblyMatrix)
    (hdeg : (minpoly ℂ A).natDegree = 4) : AssemblyCyclic A := by
  let f : Module.End ℂ AssemblyVector := A.toLin'
  obtain ⟨x, hx⟩ := shiftCriterion_exists_separating_vector f
  have hf : (minpoly ℂ f).natDegree = 4 := by simpa [f] using hdeg
  have hi : LinearIndependent ℂ (fun i : Fin 4 ↦ f ^ i.val) := by
    simpa only [Function.comp_def, Fin.val_cast] using
      (linearIndependent_pow (K := ℂ) f).comp (Fin.cast hf.symm) (Fin.cast_injective _)
  have hpow (i : Fin 4) : (f ^ i.val) x = (A ^ i.val).mulVec x := by
    rw [← Matrix.toLin'_pow]
    rfl
  refine ⟨x, Fintype.linearIndependent_iff.mpr ?_⟩
  intro c hc i
  apply Fintype.linearIndependent_iff.mp hi c ?_ i
  have hp := (hx (∑ j : Fin 4, monomial j.val (c j))).mp ?_
  · simpa only [map_sum, aeval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul] using hp
  · simpa only [map_sum, aeval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, LinearMap.sum_apply, LinearMap.smul_apply, hpow] using hc

/-- Nullities add subadditively under composition. In particular, repeated
linear factors are controlled without assuming diagonalizability. -/
theorem shiftCriterion_finrank_ker_mul_le (f g : Module.End ℂ AssemblyVector) :
    Module.finrank ℂ (LinearMap.ker (f * g)) ≤
      Module.finrank ℂ (LinearMap.ker f) + Module.finrank ℂ (LinearMap.ker g) := by
  have h := g.lift_rank_comap_le (LinearMap.ker f)
  simp only [← Submodule.finrank_eq_rank, Cardinal.lift_natCast] at h
  exact_mod_cast h

/-- If an eigenspace has dimension at most one, its order-`n` generalized
eigenspace has dimension at most `n`. This includes every repeated-root case. -/
theorem shiftCriterion_finrank_genEigenspace_le (f : Module.End ℂ AssemblyVector)
    (a : ℂ) (hd : Module.finrank ℂ (f.eigenspace a) ≤ 1) (n : ℕ) :
    Module.finrank ℂ (f.genEigenspace a n) ≤ n := by
  rw [Module.End.genEigenspace_nat]
  induction n with
  | zero =>
    change Module.finrank ℂ (LinearMap.ker (LinearMap.id : Module.End ℂ AssemblyVector)) ≤ 0
    rw [LinearMap.ker_id, finrank_bot ℂ AssemblyVector]
  | succ n ih =>
    rw [pow_succ]
    have hk : Module.finrank ℂ (LinearMap.ker (f - a • 1)) ≤ 1 := by
      rwa [← Module.End.eigenspace_def]
    exact (shiftCriterion_finrank_ker_mul_le _ _).trans (Nat.add_le_add ih hk)

/-- The analogous bound for all primary factors together. Repetitions in the
multiset retain their multiplicity, so no square-free hypothesis is used. -/
theorem shiftCriterion_finrank_ker_prod_le (f : Module.End ℂ AssemblyVector)
    (hd : ∀ a : ℂ, Module.finrank ℂ (f.eigenspace a) ≤ 1) (s : Multiset ℂ) :
    Module.finrank ℂ (LinearMap.ker
      (aeval f ((s.map fun a ↦ (X - C a : ℂ[X])).prod))) ≤ s.card := by
  induction s using Multiset.induction_on with
  | empty =>
    change Module.finrank ℂ (LinearMap.ker (aeval f (1 : ℂ[X]))) ≤ 0
    rw [map_one]
    change Module.finrank ℂ (LinearMap.ker (LinearMap.id : Module.End ℂ AssemblyVector)) ≤ 0
    rw [LinearMap.ker_id, finrank_bot ℂ AssemblyVector]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul]
    have hk : Module.finrank ℂ (LinearMap.ker (aeval f (X - C a))) ≤ 1 := by
      rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
        ← Module.End.eigenspace_def]
      exact hd a
    have h := (shiftCriterion_finrank_ker_mul_le _ _).trans (Nat.add_le_add hk ih)
    simpa only [Multiset.card_cons, Nat.add_comm] using h

/-- Over `ℂ`, one-dimensional eigenspaces force the minimal polynomial to
have the full degree. Its roots are counted with multiplicity. -/
theorem shiftCriterion_minpoly_natDegree_eq_four (f : Module.End ℂ AssemblyVector)
    (hd : ∀ a : ℂ, Module.finrank ℂ (f.eigenspace a) ≤ 1) :
    (minpoly ℂ f).natDegree = 4 := by
  have hs := IsAlgClosed.splits (minpoly ℂ f)
  have hm : (minpoly ℂ f).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral f)
  have hb := shiftCriterion_finrank_ker_prod_le f hd (minpoly ℂ f).roots
  rw [← hs.eq_prod_roots_of_monic hm, minpoly.aeval, LinearMap.ker_zero,
    finrank_top, Module.finrank_pi, Fintype.card_fin,
    ← hs.natDegree_eq_card_roots] at hb
  have hu := Polynomial.natDegree_le_of_dvd (LinearMap.minpoly_dvd_charpoly f)
    f.charpoly_monic.ne_zero
  rw [LinearMap.charpoly_natDegree, Module.finrank_pi, Fintype.card_fin] at hu
  exact Nat.le_antisymm hu hb

/-- The assembly's matrix convention agrees with the endomorphism eigenspace. -/
theorem shiftCriterion_eigenspace_eq_ker (A : AssemblyMatrix) (a : ℂ) :
    Module.End.eigenspace A.toLin' a = LinearMap.ker (A - a • 1).mulVecLin := by
  ext y
  rw [Module.End.mem_eigenspace_iff, LinearMap.mem_ker]
  change A.mulVec y = a • y ↔ (A - a • 1).mulVec y = 0
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]

/-- Rank-nullity in the exact coordinates used by `Gap_Step0PointwiseShift`. -/
theorem shiftCriterion_rank_add_eigenspace_finrank (A : AssemblyMatrix) (a : ℂ) :
    (A - a • (1 : AssemblyMatrix)).rank +
      Module.finrank ℂ (Module.End.eigenspace A.toLin' a) = 4 := by
  rw [shiftCriterion_eigenspace_eq_ker]
  simpa only [Matrix.rank, Module.finrank_pi, Fintype.card_fin] using
    (A - a • 1).mulVecLin.finrank_range_add_finrank_ker

/-- A scalar shift has rank at most two exactly when its eigenspace has
geometric multiplicity at least two. -/
theorem shiftCriterion_rank_le_two_iff (A : AssemblyMatrix) (a : ℂ) :
    (A - a • (1 : AssemblyMatrix)).rank ≤ 2 ↔
      2 ≤ Module.finrank ℂ (Module.End.eigenspace A.toLin' a) := by
  have h := shiftCriterion_rank_add_eigenspace_finrank A a
  omega

/-- The cyclic-vector criterion, with all geometric multiplicities bounded
by one. Neither semisimplicity nor distinct roots are assumed. -/
theorem shiftCriterion_cyclic_of_eigenspaces (A : AssemblyMatrix)
    (hd : ∀ a : ℂ, Module.finrank ℂ (Module.End.eigenspace A.toLin' a) ≤ 1) :
    AssemblyCyclic A := by
  apply shiftCriterion_cyclic_of_minpoly_natDegree
  simpa only [Matrix.minpoly_toLin'] using
    shiftCriterion_minpoly_natDegree_eq_four A.toLin' hd

/-- The contrapositive form of the cyclic-vector criterion used in the audit. -/
theorem shiftCriterion_exists_large_eigenspace (A : AssemblyMatrix)
    (h : ¬ AssemblyCyclic A) :
    ∃ a : ℂ, 2 ≤ Module.finrank ℂ (Module.End.eigenspace A.toLin' a) := by
  by_contra! hd
  apply h
  apply shiftCriterion_cyclic_of_eigenspaces
  intro a
  have ha := hd a
  omega

/-- Unconditional closure of the pointwise scalar-shift gap. -/
theorem gap_step0PointwiseShift : Gap_Step0PointwiseShift := by
  intro A h
  obtain ⟨a, ha⟩ := shiftCriterion_exists_large_eigenspace A h
  exact ⟨a, (shiftCriterion_rank_le_two_iff A a).mpr ha⟩

end Maxrank444
