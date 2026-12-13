module

public import Maxrank444.Closure.HyperplaneJointOpen
public import Maxrank444.Closure.MovingEncoding

/-! Constructibility upgrades fibrewise rank-two witnesses to one joint principal open. -/

@[expose] public section

namespace Maxrank444
open Step3Closure Step3Closure.MovingSelection Step3Closure.MovingEncoding

theorem restricted_data_definable (T : Tensor3 ℂ 4 4 4) :
    Definable Variables (fun x ↦ Nonempty (Step3RestrictedData T
      (x ∘ Sum.inl) (Matrix.of fun i j ↦ x (.inr (i, j))))) := by
  apply Definable.congr (Q := fun x ↦ Nonempty (Step3RestrictedData T
    (x ∘ Sum.inl) (Matrix.of fun i j ↦ x (.inr (i, j)))))
    (P := fun x ↦ ∃ a b θ ρ E, restrictedFields T
      (x ∘ Sum.inl) (Matrix.of fun i j ↦ x (.inr (i, j))) a b θ ρ E)
  · simp only [restrictedFields, Step3RestrictionTest, Step3Symmetrizer,
      Fintype.linearIndependent_iff, rank_two_iff_normal]
    moving_encoding_def
  · intro x
    constructor
    · rintro ⟨a, b, θ, ρ, E, hρ, heigen, hH, hframe, htest, hroot⟩
      exact ⟨⟨a, b, θ, ρ, E, hρ, heigen, hH, hframe, htest, hroot⟩⟩
    · rintro ⟨D⟩
      exact ⟨D.a, D.b, D.θ, D.ρ, D.E, D.rho_ne, D.eigenrow, D.hyperplane,
        D.frame, D.test, D.root⟩

theorem gap_step3HyperplanePersistence : Gap_Step3HyperplanePersistence := by
  intro T hT hroot
  obtain ⟨q, hq, hg⟩ := hroot
  obtain ⟨s, hs, hsem⟩ := restricted_data_definable T
  obtain ⟨F, hF⟩ := MovingProjection.constructible_description s hs
  have heq (c : AssemblyVector) (ω : AssemblyMatrix) :
      Nonempty (Step3RestrictedData T c ω) ↔ F.holds c ω :=
    (hsem (coordinates c ω)).symm.trans (hF c ω)
  obtain ⟨r, hr, hsub, hy | hn⟩ := F.refine T q hq
  · exact ⟨r, hr, fun c ω hc hne ↦ (heq c ω).mpr (hy c ω ⟨hc, hne⟩)⟩
  · obtain ⟨c, ω, hc, hd⟩ := HyperplaneJointOpen.restrictedData_in_basicOpen hT r hr
      (fun c ω h ↦ hg c ω h.1 (hsub c ω h).2)
    exact (hn c ω hc ((heq c ω).mp hd)).elim

theorem gap_step3Restriction : Gap_Step3Restriction :=
  gap_step3Restriction_of_hyperplane_subgaps gap_step3NonunitHyperplane gap_step3HyperplanePersistence

end Maxrank444
