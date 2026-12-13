module

public import Maxrank444.Closure.C3DegreeOneAssembly
public import Maxrank444.Closure.C3CompanionTransport

/-!
# The companion spectral open for the normalized support argument

This supplies the open and admissibility inputs of
`C3DegreeOneAssembly.normalized_support_contradiction` in the power basis.
The fixed vector is a unit; every perturbing vector on the open is also a
unit. The zero-root input is separate from these open-data constructions.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3SupportOpen

open Polynomial Step2Closure UpperBound.Step2Cyclic
open C3Persistence.CyclicAlgebra

variable (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)

/-- The established spectral locus, with the support vector fixed. -/
def supportOpen (x : D m) : AssemblyVector → Prop :=
  fun u ↦ SpectralAt (companion m) (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
    u (coordinates m hm x)

include hd in
/-- A unit gives the nonzero fixed vector required by the spectral open. -/
theorem coordinates_unit_ne_zero (x : (D m)ˣ) : coordinates m hm x.val ≠ 0 := by
  simpa only [Fin.val_zero, pow_zero, Matrix.one_mulVec] using
    (C3RescaledKrylov.companion_unit_cyclic m hm hd x).ne_zero (0 : Fin 4)

include hd in
/-- The concrete fixed-vector locus contains a nonempty principal open. -/
theorem polynomialOpen_supportOpen (x : (D m)ˣ) :
    PolynomialOpen (supportOpen m hm x.val) := by
  exact C3Persistence.spectral_open_fixed (companion m)
    (C2SpectralOpen.CyclicWitness.frobeniusMatrix m) (companion_cyclic m)
    (by rw [C2SpectralOpen.CyclicWitness.frobeniusMatrix_det]; exact one_ne_zero)
    (C2SpectralOpen.CyclicWitness.frobeniusMatrix_selfAdjoint m)
    (coordinates m hm x.val) (coordinates_unit_ne_zero m hm hd x)

include hd in
/-- Every algebra element on the spectral open is a unit: feedback cyclicity
implies cyclicity for the companion, hence invertible multiplication. -/
theorem isUnit_of_supportOpen (x u : D m)
    (hu : supportOpen m hm x (coordinates m hm u)) : IsUnit u := by
  simpa only [encode_coordinates m hm hd] using
    C3CompanionTransport.isUnit_encode_of_cyclic m hm hd (coordinates m hm u)
      ((C3RescaledKrylov.feedback_cyclic_iff (companion m) (coordinates m hm u)
        ((C2SpectralOpen.CyclicWitness.frobeniusMatrix m).mulVec
          (coordinates m hm u))).mp
        (Matrix.linearIndependent_col_iff_isUnit.mpr
          ((Matrix.isUnit_iff_isUnit_det _).mpr
            (isUnit_iff_ne_zero.mpr hu.2.2.1))))

include hd in
/-- The normalization witness is the actual auxiliary fiber at one. The
Krylov denominator and pairing are already nonzero on the spectral open. -/
theorem admissible_of_supportOpen (x u : D m)
    (hu : supportOpen m hm x ((coordinatesEquiv m hm hd) u)) :
    ∃ f, u * f + Q m hm u u = 1 ∧
      (krylov (secularMatrix (companion m)
        (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
        ((coordinatesEquiv m hm hd) u)) ((coordinatesEquiv m hm hd) u)).det ≠ 0 ∧
      pairing m hm u x ≠ 0 := by
  exact ⟨auxiliaryF m hm (isUnit_of_supportOpen m hm hd x u hu).unit 1,
    by simpa only [(isUnit_of_supportOpen m hm hd x u hu).unit_spec, one_smul] using
      auxiliary_normalization m hm (isUnit_of_supportOpen m hm hd x u hu).unit 1,
    hu.2.2.1,
    by simpa only [C2SpectralOpen.CyclicWitness.pairing_coordinates_matrix m hm hd,
      encode_coordinates m hm hd] using
      (show coordinates m hm u ⬝ᵥ
        (C2SpectralOpen.CyclicWitness.frobeniusMatrix m).mulVec
          (coordinates m hm x) ≠ 0 from hu.2.2.2.2)⟩

include hd in
/-- Open data in exactly the power-basis interface of
`C3DegreeOneAssembly.normalized_support_contradiction`. The concrete witness
is `supportOpen m hm x.val`; the extra unit conclusion applies to every point
of that open, not just to the principal open contained in it. -/
theorem exists_support_open (x : (D m)ˣ) :
    ∃ P : AssemblyVector → Prop, PolynomialOpen P ∧
      (∀ u : D m, P ((coordinatesEquiv m hm hd) u) → IsUnit u) ∧
      (∀ u : D m, P ((coordinatesEquiv m hm hd) u) →
        ∃ f, u * f + Q m hm u u = 1 ∧
          (krylov (secularMatrix (companion m)
            (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
            ((coordinatesEquiv m hm hd) u)) ((coordinatesEquiv m hm hd) u)).det ≠ 0 ∧
          pairing m hm u x.val ≠ 0) ∧
      (∀ u : D m, P ((coordinatesEquiv m hm hd) u) →
        SpectralAt (companion m) (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
          ((coordinatesEquiv m hm hd) u) ((coordinatesEquiv m hm hd) x.val)) := by
  exact ⟨supportOpen m hm x.val, polynomialOpen_supportOpen m hm hd x,
    isUnit_of_supportOpen m hm hd x.val, admissible_of_supportOpen m hm hd x.val,
    fun _ hu ↦ hu⟩

end Maxrank444.C3SupportOpen
