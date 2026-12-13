module

public import Maxrank444.Closure.LiftCofactorFamily
public import Maxrank444.Closure.LiftCofactorReduction
public import Maxrank444.Closure.LiftQuadraticUniqueness

@[expose] public section

namespace Maxrank444.Step1Closure
open MvPolynomial LiftCofactorFamily

/-- A linear relation would yield two independent relations of degree at most two. -/
theorem gap_liftSpanHighDimension : Gap_LiftSpanHighDimension := by
  intro T r a hT h hn hd
  obtain ⟨b, S, hS, _, hc, hz, hp⟩ := high_span_interface T r a h hn hd
  have scale (x) (hx : x ∈ S) (t : ℂ) : t • x ∈ S := by
    rw [hS] at hx ⊢
    obtain ⟨D, hD, s, rfl⟩ := hx
    exact ⟨D, hD, t * s, (mul_smul t s _).symm⟩
  let V (p : MvPolynomial (Fin 3) ℂ) := ∀ x ∈ S, eval x p = 0
  have prop (p q : MvPolynomial (Fin 3) ℂ) (dp : p.totalDegree ≤ 2)
      (dq : q.totalDegree ≤ 2) (np : p ≠ 0) (vp : V p) (vq : V q) :
      ∃ c : ℂ, q = C c * p := by
    apply Closure.LiftQuadraticUniqueness.quadratic_relations_proportional S hc
      (fun f g hfg ↦ hp f g (fun x hx ↦ by rw [map_mul]; exact hfg x hx)) q p dq dp np
    · exact fun x hx t ↦ vq _ (scale x hx t)
    · exact fun x hx t ↦ vp _ (scale x hx t)
  apply LiftCofactorReduction.smallSlice_of_coordinate_equations T r a hT h hn hd b S
  · intro x hx
    exact ((eval x).map_adjugate (LiftSpanCofactor.planePolynomial
      (fun k ↦ (b k).val))).symm.trans (hz x hx)
  · intro p dp vp
    by_contra np
    have d : (X (0 : Fin 3) * p).totalDegree ≤ 2 :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega)
    obtain ⟨c, he⟩ := prop p (X 0 * p) (by omega) d np vp
      (fun x hx ↦ by rw [map_mul, vp x hx, mul_zero])
    have he' := congrArg totalDegree (mul_right_cancel₀ np he)
    simp at he'
  · exact hp
  · intro p q dp dq np vp vq
    obtain ⟨c, he⟩ := prop p q dp dq np vp vq
    exact ⟨c, by rw [smul_eq_C_mul, he]⟩

end Maxrank444.Step1Closure
