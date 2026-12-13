module

public import Maxrank444.Closure.FixedRootPolynomialFrame
public import Maxrank444.Closure.FixedRootPivot
public import Maxrank444.Closure.FixedRootCommutingExit

@[expose] public section

namespace Maxrank444.Step1Closure
open FixedRootPolynomialFrame FixedRootCommutingExit

/-- A nonzero skew entry selects a rational lift chart. If every entry vanishes,
freeze the original fixed root instead of the varying polynomial representative. -/
theorem fixedRootDichotomy_of_localTests (ht : Gap_FixedRootLocalTests) :
    Gap_FixedRootDichotomy := by
  intro hcoef T hT hcyc hfixed
  rcases ht hcoef T hT hcyc hfixed with hg | hc | hl
  · exact Or.inl hg
  · exact Or.inr (Or.inl hc)
  right
  obtain ⟨x, p, hp, hj⟩ := FixedRootSystem.fixedRoot_lift_joint_chart T hfixed hl
  obtain ⟨a, d, hne, hf⟩ := polynomial_frame_of_joint_chart T hT x p hp hj
  let r := frameOpen T x a d p
  by_cases hex : ∃ c s : AssemblyVector, MvPolynomial.eval (Sum.elim c s) r ≠ 0 ∧
      (skew T x a d).map (MvPolynomial.eval (Sum.elim c s)) ≠ 0
  · exact Or.inr (FixedRootPivot.rankTwoLiftFamily_of_fixed_root_chart T x r
      (coefficientFrame T x a d) (skew T x a d) hex hf)
  left
  obtain ⟨c₀, s₀, hr₀⟩ := hne
  let q : MvPolynomial (Fin 4 ⊕ (Fin 4 × Fin 4)) ℂ :=
    MvPolynomial.rename Sum.inl (FixedLiftRationalSelection.freezeAux s₀ r)
  have hq (c : AssemblyVector) (ω : AssemblyMatrix) :
      MvPolynomial.eval (Sum.elim c (fun ij ↦ ω ij.1 ij.2)) q =
        MvPolynomial.eval (Sum.elim c s₀) r := by
    rw [MvPolynomial.eval_rename]
    exact FixedLiftRationalSelection.eval_freezeAux s₀ r c
  refine ⟨q, ⟨c₀, FixedSymmetrizerChart.chart T x c₀ s₀,
    (hf c₀ s₀ hr₀).1, (hq c₀ _).trans_ne hr₀⟩, ?_⟩
  intro c ω _ hqne
  have hr : MvPolynomial.eval (Sum.elim c s₀) r ≠ 0 := (hq c ω) ▸ hqne
  obtain ⟨hc, ⟨b, e, hli, _, hb⟩, _⟩ := hj c s₀ ((eval_frameOpen T x a d c s₀ p).mp hr).1
  apply FixedCommutingChart.commutingMember_of_root_basis T c b e ω hli
  apply commute_of_skew_zero_on_fiber T x c s₀ r _ hc hr
  intro s hs
  obtain ⟨hc', hu, hi, hm, _, _, hd, he, _⟩ := hf c s hs
  have hz := not_not.mp (fun hn ↦ hex ⟨c, s, hs, hn⟩)
  exact skew_zero_of_pfaffian_zero T _ c b _ hc' hu hi hm (he.symm.trans hz) hd (hb _ hc').1

end Maxrank444.Step1Closure
