module

public import Maxrank444.Closure.MovingLinearSelection
public import Maxrank444.Closure.MovingLinearPlane
public import Maxrank444.Closure.MovingRepeated
public import Maxrank444.Closure.ExceptionalSimpleAssembly
public import Maxrank444.Closure.FixedRepeatedDescent

@[expose] public section

namespace Maxrank444.MovingLinearDescent
open MovingLinearSelection

/-- A simple zero eigenvalue forces corank one, without any cyclicity assumption. -/
theorem rank_three (A : AssemblyMatrix) (e : AssemblyVector) (he : e ≠ 0)
    (hk : A.mulVec e = 0) (hs : A.charpoly.derivative.eval 0 ≠ 0) : A.rank = 3 := by
  have hl : ¬ A.rank ≤ 2 := by
    intro h
    apply hs
    rw [MovingLinearPlane.charpoly_derivative_zero,
      FixedRepeatedDescent.adjugate_zero_of_rank_le_two A h, Matrix.trace_zero, neg_zero]
  have hle : Submodule.span ℂ {e} ≤ LinearMap.ker A.mulVecLin := by
    apply Submodule.span_le.mpr
    rintro _ (rfl : _ = e)
    exact hk
  have hpos : 1 ≤ Module.finrank ℂ (LinearMap.ker A.mulVecLin) := by
    simpa only [finrank_span_singleton he] using Submodule.finrank_mono hle
  have hd := A.mulVecLin.finrank_range_add_finrank_ker
  change A.rank + Module.finrank ℂ (LinearMap.ker A.mulVecLin) =
    Module.finrank ℂ AssemblyVector at hd
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
  omega

/-- Translate the general slice chart to the zero plane of its eigenvalue form. -/
theorem kernel_plane (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (lam : AssemblyVector →ₗ[ℂ] ℂ) (hl : NormalizedLinearEigenvalue T lam)
    (hg : Step3GeneralOn Set.univ (simpleLinearData T lam)) :
    ∃ K, Step3KernelPlane T lam K := by
  apply MovingLinearPlane.exists_kernelPlane T hT lam hl.1
  apply MovingRepeated.descend_general_to_plane lam hl.1
  obtain ⟨q, hq, h⟩ := hg
  refine ⟨q, hq, ?_⟩
  intro c hc hqc
  obtain ⟨hs, e, f, _, he, _, _, hk, _, hspan⟩ :=
    (simpleLinearData_iff_centered T hT.1 lam c).mp (h c hc hqc)
  have hr : (assemblyCombination T c).charpoly.IsRoot (lam c) := by
    rw [Polynomial.IsRoot, Matrix.eval_charpoly, Matrix.scalar_apply,
      ← Matrix.smul_one_eq_diagonal, ← neg_sub, Matrix.det_neg, hl.2 c, mul_zero]
  have hd := (ExceptionalSimpleAssembly.shift_simple _ (lam c) _ hr hs).2
  have heq : assemblyCombination T (c - lam c • Pi.single 0 1) =
      assemblyCombination T c - lam c • (1 : AssemblyMatrix) := by
    simp [assemblyCombination, sub_smul, Finset.sum_sub_distrib, Pi.single_apply, hT.1]
  rw [sub_self, ← heq] at hd
  exact ⟨rank_three _ e he hk hd, e, he, hk,
    MovingRepeated.orbit_finrank_le_two_of_pair T e f hspan, hd⟩

end Maxrank444.MovingLinearDescent
