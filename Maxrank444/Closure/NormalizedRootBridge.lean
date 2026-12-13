module

public import Maxrank444.Closure.NormalizedCoefficientPlane
public import Maxrank444.Closure.DoubleRootAnnihilator
public import Maxrank444.Closure.NormalizedSpectralInputs

@[expose] public section

namespace Maxrank444.Step1Closure
open NormalizedCoefficientPlane NormalizedSpectralInputs DoubleRootAnnihilator
open scoped Matrix

/-- At a rank-two double root the failure of the normalized witness forces
    the full coefficient test, including dependent pairs. -/
theorem coefficientVanishes_of_failed_test (M ω A D : AssemblyMatrix)
    (K : Submodule ℂ AssemblyVector) (hcyc : AssemblyCyclic M)
    (hω : ω.transpose = ω) (hdet : ω.det ≠ 0)
    (hself : ω * M = M.transpose * ω) (hdim : Module.finrank ℂ K = 2)
    (hK : ∀ v ∈ K, (assemblySkewFor ω A).mulVec v = 0)
    (hr : (assemblySkewFor ω A).rank = 2)
    (hp : assemblyPfaffian (assemblySkewFor ω A) = 0)
    (hl : assemblyPfaffianLinear (assemblySkewFor ω A) (assemblySkewFor ω D) = 0)
    (ht : assemblyPfaffian (assemblySkewFor ω D) ≠ 0)
    (hno : ¬ AssemblyCoefficientTest M ω A D) : CoefficientVanishes M ω A K := by
  apply coefficientVanishes_of_normalized M ω A K hcyc hω hdet hself hdim hK
  intro R d e hR p k hpi hs _ _ B hpk hkk Z hZp hZk
  let E := R.val.transpose * ω * D * R.val
  obtain ⟨hr', hp', hl', ht'⟩ := spectral_frame_conditions ω A D R hω hr hp hl ht
  by_cases hi : LinearIndependent ℂ ![p, k]
  · have pair : AssemblyKernelPair B p k := ⟨hr', hp', hpk, hkk, hi⟩
    refine coefficient_zero_on_annihilator B E p k pair hpi hs ?_ ?_ Z hZp hZk
    · intro z hz hk
      obtain ⟨a, b, hab⟩ := (assembly_annihilator_iff B E p k pair hl' ht' z).mp ⟨hz, hk⟩
      exact ⟨a, b, hab.symm⟩
    · rintro ⟨q, l, hq, hpair, hn⟩
      exact hno ⟨R, d, e, q, l, hR, hq, hpair, hn⟩
  rw [coefficient_eq_dot B Z p k hpi]
  suffices hz : alternatingFactor B p k = 0 by rw [hz, zero_dotProduct]
  rw [linearIndependent_fin2] at hi
  change ¬ (k ≠ 0 ∧ ∀ a : ℂ, a • k ≠ p) at hi
  by_cases hk : k = 0
  · ext i
    simp [alternatingFactor, hk]
  obtain ⟨a, ha⟩ := not_forall.mp (fun h ↦ hi ⟨hk, h⟩)
  rw [← not_ne_iff.mp ha, alternatingFactor_smul]
  have hz : alternatingFactor B k k = 0 := by ext i; simp [alternatingFactor]
  rw [hz, smul_zero]

end Maxrank444.Step1Closure
