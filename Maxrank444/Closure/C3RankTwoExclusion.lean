module

public import Maxrank444.Closure.C3RankTwoCoordinates
public import Maxrank444.Closure.C3RankTwoZeroPairing
public import Maxrank444.Closure.C3RankTwoTerminal

@[expose] public section

namespace Maxrank444.C3RankTwoExclusion
open Polynomial Step2Closure UpperBound.Step2Cyclic
open C3Persistence.CyclicAlgebra C3LeadingBridge C3ZeroProductPairings
open C2SpectralOpen.CyclicWitness

/-- The polynomial product fixes the same nonzero scalar for every admissible
    unit. Thus the auxiliary pairing identities give the terminal contradiction. -/
theorem rank_ne_two (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ)
    (hk : (assemblySkewFor (frobeniusMatrix m) (matrix m hm hd A)).mulVec
      (coordinates m hm x.val) = 0)
    (hp : PersistentCollision (companion m) (frobeniusMatrix m)
      (matrix m hm hd A) (coordinates m hm x.val)) :
    (cyclicDifference (companion m) (matrix m hm hd A) (coordinates m hm x.val)).rank ≠ 2 := by
  intro hr
  obtain ⟨U, V, _, ⟨F⟩⟩ := C3RankTwoCoordinates.exists_frame m hm hd A x hk hp hr
  have cert := fun (s : (D m)ˣ) (ht : φ m hm (s.val * F.g) ≠ 0)
      (hn : φ m hm (s.val * (F.h * F.b)) ≠ 0) ↦
    C3RankTwoAction.certified_equation_in_s m hm hd A x s F.a F.h F.b F.d F.g
      F.factorization F.a_ne_zero F.d_ne_zero F.ad_zero F.ab_eq_g F.xa_zero F.xd_zero
      (C3RankTwoZeroPairing.zero_pairing m hm hd A x s F hp ht hn)
  obtain ⟨s, hs, ht, hn⟩ := C3TriangularCoordinates.Frame.unit_parameter m hm hd F
  obtain ⟨k, hkn, he, _⟩ := cert hs.unit ht hn
  apply C3RankTwoTerminal.triangular_rank_two_terminal_contradiction m hm hd
    F.a F.h F.b F.d F.ad_zero (F.ab_eq_g.trans F.hd_eq_g.symm)
    (F.ab_eq_g.symm ▸ F.g_ne_zero) (C3RankTwoAction.multiplierCoefficients m hm hd A x 3)
    (φ m hm (AdjoinRoot.root m * x.val * F.a))
    (φ m hm (AdjoinRoot.root m * x.val * F.d)) k hkn
  intro u hu hv
  rw [F.ab_eq_g] at hu ⊢
  obtain ⟨l, _, hl, eq⟩ := cert u hu hv
  have hkl : k = l := C_injective (mul_left_cancel₀ hm.ne_zero (he.symm.trans hl))
  rw [hkl]
  exact eq

end Maxrank444.C3RankTwoExclusion
