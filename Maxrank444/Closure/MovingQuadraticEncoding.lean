module

public import Maxrank444.Closure.MovingEncoding

/-!
# Constructible encoding of the moving quadratic incidence

The zero eigenvector and the eigenvector with nonzero eigenvalue are retained
as existential witnesses. The inclusion for every slice combination is
equivalent to four slice tests, each expressed by two scalar witnesses.
The resulting constructible set has exactly the complex points required by
`FixedQuadraticIncidence.general_quadric_of_general_exists_root`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.MovingQuadraticEncoding

open Step3Closure.MovingEncoding Step3Closure.MovingSelection Topology
open scoped BigOperators

/-- The moving quadratic predicate on the centered coefficient vector. -/
def movingEigenlines (T : Tensor3 ℂ 4 4 4) (b : AssemblyVector) : Prop :=
  ∃ (e f : AssemblyVector) (δ : ℂ),
    e ≠ 0 ∧ f ≠ 0 ∧ δ ≠ 0 ∧
    (assemblyCombination T b).mulVec e = 0 ∧
    (assemblyCombination T b).mulVec f = δ • f ∧
    ∀ d, (assemblyCombination T d).mulVec e ∈ Submodule.span ℂ {e, f}

/-- Testing the image in any subspace only requires the four slices. -/
theorem combination_mem_iff_slices (T : Tensor3 ℂ 4 4 4)
    (e : AssemblyVector) (W : Submodule ℂ AssemblyVector) :
    (∀ d, (assemblyCombination T d).mulVec e ∈ W) ↔
      ∀ k, (T k).mulVec e ∈ W := by
  constructor
  · intro h k
    simpa [assemblyCombination, Pi.single_apply] using h (Pi.single k 1)
  · intro h d
    rw [assemblyCombination, Matrix.sum_mulVec]
    apply W.sum_mem
    intro k _
    rw [Matrix.smul_mulVec]
    exact W.smul_mem (d k) (h k)

/-- The span tests are finite existential systems of vector equations.
No independence hypothesis on the two generators is needed for this encoding. -/
theorem inclusion_iff_finite_tests (T : Tensor3 ℂ 4 4 4)
    (e f : AssemblyVector) :
    (∀ d, (assemblyCombination T d).mulVec e ∈ Submodule.span ℂ {e, f}) ↔
      ∀ k : Fin 4, ∃ a b : ℂ, a • e + b • f = (T k).mulVec e := by
  rw [combination_mem_iff_slices]
  simp only [Submodule.mem_span_pair]

/-- An exact polynomial system for the requested predicate, before eliminating
the eigenvectors, eigenvalue, and coefficients of the four span tests. -/
theorem movingEigenlines_iff_polynomial_system (T : Tensor3 ℂ 4 4 4)
    (b : AssemblyVector) :
    movingEigenlines T b ↔
      ∃ (e f : AssemblyVector) (δ : ℂ),
        e ≠ 0 ∧ f ≠ 0 ∧ δ ≠ 0 ∧
        (assemblyCombination T b).mulVec e = 0 ∧
        (assemblyCombination T b).mulVec f = δ • f ∧
        ∀ k : Fin 4, ∃ a c : ℂ, a • e + c • f = (T k).mulVec e := by
  simp only [movingEigenlines, inclusion_iff_finite_tests]

/-- Projection of the finite polynomial tests is constructible. -/
theorem movingEigenlines_definable (T : Tensor3 ℂ 4 4 4) :
    Definable (Fin 4) (movingEigenlines T) := by
  unfold movingEigenlines
  simp only [inclusion_iff_finite_tests]
  moving_encoding_def

/-- The four-coordinate spectral interface for selected-root incidence.
The right hand side is the requested predicate, with no extra hypotheses. -/
theorem movingEigenlines_constructible (T : Tensor3 ℂ 4 4 4) :
    ∃ s : Set (PrimeSpectrum (MvPolynomial (Fin 4) ℂ)), IsConstructible s ∧
      ∀ b : AssemblyVector, MvPolynomial.pointToPoint (k := ℂ) b ∈ s ↔
        ∃ (e f : AssemblyVector) (δ : ℂ),
          e ≠ 0 ∧ f ≠ 0 ∧ δ ≠ 0 ∧
          (assemblyCombination T b).mulVec e = 0 ∧
          (assemblyCombination T b).mulVec f = δ • f ∧
          ∀ d, (assemblyCombination T d).mulVec e ∈ Submodule.span ℂ {e, f} :=
  movingEigenlines_definable T

/-- Elimination leaves a finite disjunction of polynomial equations and one
inequation on the coefficient coordinates alone. -/
theorem movingEigenlines_polynomial_description (T : Tensor3 ℂ 4 4 4) :
    ∃ S : PrimeSpectrum.ConstructibleSetData (MvPolynomial (Fin 4) ℂ),
      ∀ b : AssemblyVector, movingEigenlines T b ↔
        ∃ B ∈ S, (∀ i, MvPolynomial.eval b (B.g i) = 0) ∧
          MvPolynomial.eval b B.f ≠ 0 := by
  obtain ⟨s, hs, hsem⟩ := movingEigenlines_definable T
  obtain ⟨S, hS⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hs
  refine ⟨S, fun b ↦ ?_⟩
  simpa only [← hS, PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion,
    Step3Closure.MovingProjection.mem_basic_iff, exists_prop] using (hsem b).symm

/-- Intersecting the incidence with any quadratic zero locus is constructible. -/
theorem quadricMovingEigenlines_constructible (T : Tensor3 ℂ 4 4 4)
    (Q : AssemblyMatrix) :
    ∃ s : Set (PrimeSpectrum (MvPolynomial (Fin 4) ℂ)), IsConstructible s ∧
      ∀ b : AssemblyVector, MvPolynomial.pointToPoint (k := ℂ) b ∈ s ↔
        b ⬝ᵥ Q.mulVec b = 0 ∧ movingEigenlines T b := by
  apply Definable.and (hQ := movingEigenlines_definable T)
  apply Definable.eq
  · moving_encoding_poly
  · exact Polynomial.const 0

/-- Polynomial pullback to coefficient and selected-root coordinates. -/
theorem centeredMovingEigenlines_constructible (T : Tensor3 ℂ 4 4 4) :
    ∃ s : Set (PrimeSpectrum (MvPolynomial (Fin 4 ⊕ Unit) ℂ)), IsConstructible s ∧
      ∀ x : (Fin 4 ⊕ Unit) → ℂ, MvPolynomial.pointToPoint (k := ℂ) x ∈ s ↔
        movingEigenlines T ((x ∘ Sum.inl) - x (.inr ()) • Pi.single 0 1) := by
  change Definable (Fin 4 ⊕ Unit) _
  simp only [movingEigenlines, inclusion_iff_finite_tests, Pi.sub_def]
  moving_encoding_def

end Maxrank444.MovingQuadraticEncoding
