module

public import Maxrank444.Closure.RepeatedLineNonzeroZ
public import Maxrank444.Closure.BorderNormalization

/-!
# The first-coordinate exclusion in the nonzero-z line case

Section 3.2 of `docs/research/step3_final_closure.md`, checked in
`docs/research/step3_audit.md`, excludes a row direction vanishing on `b`.
The small-slice exclusion comes from the standing tensor hypotheses via
the recorded reduction, rather than from `Step3RepeatedConditions`.
-/

@[expose] public section

namespace Maxrank444.LineNonzeroExclusion

/-- The all-mode small-slice exclusion transports through a recorded reduction. -/
theorem noSmallSlice_of_reduces {T U : Tensor3 ℂ 4 4 4}
    (hsmall : ¬ AssemblySmallSlice T) (hred : AssemblyReducesTo T U) :
    ¬ AssemblySmallSlice U :=
  fun hs ↦ hsmall ((borderSmallSlice_reduces_iff hred).mpr hs)

/-- Under exactly the hypotheses of `Gap_Step3RepeatedLineNonzeroZ`, the
common row direction does not vanish on the first coordinate of `U`.
The rank, wedge, and nonzero-z hypotheses are retained for direct use by
the spectral construction; this exclusion only needs the standing
small-slice exclusion, its transport, and the row factorization. -/
theorem first_coordinate_ne_zero
    (T : Tensor3 ℂ 4 4 4) (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2) (tau : Fin 3 → ℂ) (v : Step3Vector2)
    (hT : AssemblyStanding T)
    (hred : AssemblyReducesTo T (step3RepeatedTensor P h r))
    (_hcond : Step3RepeatedConditions P h r) (_htau : tau ≠ 0) (_hv : v ≠ 0)
    (hr : ∀ u, r u = tau u • v) (_hz : r 2 ≠ 0) : v 0 ≠ 0 :=
  RepeatedLineNonzeroZ.first_coordinate_ne_zero P h r tau v hr
    (noSmallSlice_of_reduces hT.2.1 hred)

end Maxrank444.LineNonzeroExclusion
