module

public import Maxrank444.Closure.C3DegreeOneAssembly
public import Maxrank444.Closure.C3LinearMoments

@[expose] public section

namespace Maxrank444.C3SupportReduction
open Polynomial UpperBound.Step2Cyclic Step2Closure
open C3RigidityBalance C3RigidityAnnihilator C3Equation14Reduction
open C3Persistence.CyclicAlgebra C3ZeroProductPairings C3RestrictionFrame

/-- A nonzero element cannot have a constant annihilator modulus. -/
theorem support_of_small_degree (m : ℂ[X]) (hm : m.Monic) (g : D m) (hg : g ≠ 0)
    (hn : ¬ 2 ≤ (annihilatorModulus m hm g).natDegree) :
    ∃ r : ℂ, m.IsRoot r ∧ Lz m g = r • g := by
  have hnz : (annihilatorModulus m hm g).natDegree ≠ 0 := by
    intro hz
    let q := monicModulus m hm g
    have hd : q.natDegree = 0 := (monicModulus_natDegree m hm g).trans hz
    have hc := (monicModulus_monic m hm g).coeff_natDegree
    change q.coeff q.natDegree = 1 at hc
    rw [hd] at hc
    have hq : q = 1 := (eq_C_of_natDegree_eq_zero hd).trans (by rw [hc, map_one])
    have he : g * AdjoinRoot.mk m q = 0 := by
      apply (annihilatorProjection_eq_zero_iff m hm g _).mp
      rw [annihilatorProjection_mk, AdjoinRoot.mk_eq_zero]
      exact dvd_normalize_iff.mpr dvd_rfl
    exact hg (by simpa only [hq, map_one, mul_one] using he)
  obtain ⟨r, _, hr, he⟩ := C3DegreeOneAssembly.degree_one_support m hm g (by omega)
  exact ⟨r, dvd_iff_isRoot.mp hr, he⟩

end Maxrank444.C3SupportReduction
