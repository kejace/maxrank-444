module

public import Maxrank444.Closure.MovingQuadraticEncoding

/-!
# Constructible encoding of residual quadratic eigenline data

Both the zero eigenvalue and the other eigenvalue are required to be simple.
The span condition is encoded by the four slice tests from
`MovingQuadraticEncoding`. Polynomial pullback and existential projection
also give the coefficient locus admitting a centered residual datum.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.ResidualQuadraticEncoding

open Step3Closure.MovingEncoding Topology

/-- Residual quadratic data, retaining simplicity at both eigenvalues. -/
def residualEigenlines (T : Tensor3 ℂ 4 4 4) (b : AssemblyVector) : Prop :=
  (assemblyCombination T b).charpoly.derivative.eval 0 ≠ 0 ∧
    ∃ (e f : AssemblyVector) (δ : ℂ),
      e ≠ 0 ∧ f ≠ 0 ∧ δ ≠ 0 ∧
      (assemblyCombination T b).mulVec e = 0 ∧
      (assemblyCombination T b).mulVec f = δ • f ∧
      (assemblyCombination T b).charpoly.derivative.eval δ ≠ 0 ∧
      ∀ d, (assemblyCombination T d).mulVec e ∈ Submodule.span ℂ {e, f}

/-- Evaluating the derivative of a polynomial matrix's characteristic
polynomial at a polynomial scalar is again polynomial in the coordinates. -/
theorem charpolyDerivative_polynomial {σ : Type*}
    {A : (σ → ℂ) → AssemblyMatrix} {z : (σ → ℂ) → ℂ}
    (hA : ∀ i j, Polynomial (fun x ↦ A x i j)) (hz : Polynomial z) :
    Polynomial (fun x ↦ (A x).charpoly.derivative.eval (z x)) := by
  let M : Matrix (Fin 4) (Fin 4) (MvPolynomial σ ℂ) :=
    fun i j ↦ Classical.choose (hA i j)
  have hM (x : σ → ℂ) : M.map (MvPolynomial.eval x) = A x :=
    funext fun i ↦ funext fun j ↦ Classical.choose_spec (hA i j) x
  obtain ⟨p, hp⟩ := hz
  refine ⟨M.charpoly.derivative.eval p, fun x ↦ ?_⟩
  rw [← Polynomial.eval_map_apply, ← Polynomial.derivative_map,
    ← Matrix.charpoly_map, hM, hp]

/-- A polynomial scalar family gives a constructible simple-root test. -/
theorem simpleAt_definable {σ : Type*}
    {A : (σ → ℂ) → AssemblyMatrix} {z : (σ → ℂ) → ℂ}
    (hA : ∀ i j, Polynomial (fun x ↦ A x i j)) (hz : Polynomial z) :
    Definable σ (fun x ↦ (A x).charpoly.derivative.eval (z x) ≠ 0) :=
  (Definable.eq (charpolyDerivative_polynomial hA hz) (Polynomial.const 0)).neg

/-- Substituting polynomial coordinates in any multivariate polynomial. -/
theorem polynomial_eval {σ τ : Type*} {g : (σ → ℂ) → τ → ℂ}
    (hg : ∀ i, Polynomial (fun x ↦ g x i)) (p : MvPolynomial τ ℂ) :
    Polynomial (fun x ↦ MvPolynomial.eval (g x) p) := by
  exact
    let q := fun i ↦ Classical.choose (hg i)
    ⟨MvPolynomial.eval₂ MvPolynomial.C q p, fun x ↦
      (MvPolynomial.eval_assoc q x p).symm.trans
        (congrArg (fun y ↦ MvPolynomial.eval y p)
          (funext fun i ↦ Classical.choose_spec (hg i) x))⟩

/-- Constructibility is preserved by polynomial changes of coordinates.
The proof pulls back the finite basic description, including inequations. -/
theorem definable_polynomial_pullback {σ τ : Type*}
    {P : (τ → ℂ) → Prop} {g : (σ → ℂ) → τ → ℂ}
    (hP : Definable τ P) (hg : ∀ i, Polynomial (fun x ↦ g x i)) :
    Definable σ (fun x ↦ P (g x)) := by
  obtain ⟨s, hs, hsem⟩ := hP
  obtain ⟨S, hS⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hs
  have hB (B : S) : Definable σ (fun x ↦
      (∀ i, MvPolynomial.eval (g x) (B.val.g i) = 0) ∧
        MvPolynomial.eval (g x) B.val.f ≠ 0) :=
    (Definable.all fun i ↦ Definable.eq (polynomial_eval hg (B.val.g i))
      (Polynomial.const 0)).and
      ((Definable.eq (polynomial_eval hg B.val.f) (Polynomial.const 0)).neg)
  apply (Definable.any hB).congr
  intro x
  simpa only [← hS, PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion,
    Step3Closure.MovingProjection.mem_basic_iff, Subtype.exists, exists_prop]
    using hsem (g x)

/-- The exact residual predicate is constructible in coefficient space. -/
theorem residualEigenlines_definable (T : Tensor3 ℂ 4 4 4) :
    Definable (Fin 4) (residualEigenlines T) := by
  unfold residualEigenlines
  simp only [MovingQuadraticEncoding.inclusion_iff_finite_tests]
  apply Definable.and
  · apply simpleAt_definable
    · intro i j
      moving_encoding_poly
    · exact Polynomial.const 0
  · apply Definable.ex
    apply Definable.ex
    apply Definable.exScalar
    refine Definable.and ?_ (Definable.and ?_ (Definable.and ?_
      (Definable.and ?_ (Definable.and ?_ (Definable.and ?_ ?_)))))
    all_goals first
      | apply simpleAt_definable <;> (intros; moving_encoding_poly)
      | moving_encoding_def

/-- Spectral constructibility with exactly the requested complex points. -/
theorem residualEigenlines_constructible (T : Tensor3 ℂ 4 4 4) :
    ∃ s : Set (PrimeSpectrum (MvPolynomial (Fin 4) ℂ)), IsConstructible s ∧
      ∀ b : AssemblyVector, MvPolynomial.pointToPoint (k := ℂ) b ∈ s ↔
        (assemblyCombination T b).charpoly.derivative.eval 0 ≠ 0 ∧
          ∃ (e f : AssemblyVector) (δ : ℂ),
            e ≠ 0 ∧ f ≠ 0 ∧ δ ≠ 0 ∧
            (assemblyCombination T b).mulVec e = 0 ∧
            (assemblyCombination T b).mulVec f = δ • f ∧
            (assemblyCombination T b).charpoly.derivative.eval δ ≠ 0 ∧
            ∀ d, (assemblyCombination T d).mulVec e ∈ Submodule.span ℂ {e, f} :=
  residualEigenlines_definable T

/-- Pullback of any constructible coefficient predicate to coefficients and
one selected centering scalar. -/
theorem centered_definable (P : AssemblyVector → Prop)
    (hP : Definable (Fin 4) P) :
    Definable (Fin 4 ⊕ Unit) (fun x ↦
      P ((x ∘ Sum.inl) - x (.inr ()) • Pi.single 0 1)) := by
  apply definable_polynomial_pullback hP
  intro i
  exact (Polynomial.coord (Sum.inl i : Fin 4 ⊕ Unit)).sub
    ((Polynomial.coord (Sum.inr () : Fin 4 ⊕ Unit)).mul
      (Polynomial.const ((Pi.single 0 1 : AssemblyVector) i)))

/-- Existential selection of the centering scalar preserves constructibility
on the four original coefficient coordinates. -/
theorem exists_centered_definable (P : AssemblyVector → Prop)
    (hP : Definable (Fin 4) P) :
    Definable (Fin 4) (fun c ↦ ∃ ν : ℂ, P (c - ν • Pi.single 0 1)) :=
  Definable.exScalar (centered_definable P hP)

/-- The generic centered existence locus, with its complex-point semantics. -/
theorem exists_centered_constructible (P : AssemblyVector → Prop)
    (hP : Definable (Fin 4) P) :
    ∃ s : Set (PrimeSpectrum (MvPolynomial (Fin 4) ℂ)), IsConstructible s ∧
      ∀ c : AssemblyVector, MvPolynomial.pointToPoint (k := ℂ) c ∈ s ↔
        ∃ ν : ℂ, P (c - ν • Pi.single 0 1) :=
  exists_centered_definable P hP

/-- Centered residual incidence before eliminating the selected scalar. -/
theorem centeredResidualEigenlines_constructible (T : Tensor3 ℂ 4 4 4) :
    ∃ s : Set (PrimeSpectrum (MvPolynomial (Fin 4 ⊕ Unit) ℂ)), IsConstructible s ∧
      ∀ x : (Fin 4 ⊕ Unit) → ℂ, MvPolynomial.pointToPoint (k := ℂ) x ∈ s ↔
        residualEigenlines T ((x ∘ Sum.inl) - x (.inr ()) • Pi.single 0 1) :=
  centered_definable _ (residualEigenlines_definable T)

/-- The requested coefficient locus admitting some centered residual datum. -/
theorem exists_centeredResidualEigenlines_constructible (T : Tensor3 ℂ 4 4 4) :
    ∃ s : Set (PrimeSpectrum (MvPolynomial (Fin 4) ℂ)), IsConstructible s ∧
      ∀ c : AssemblyVector, MvPolynomial.pointToPoint (k := ℂ) c ∈ s ↔
        ∃ ν : ℂ, residualEigenlines T (c - ν • Pi.single 0 1) :=
  exists_centered_constructible _ (residualEigenlines_definable T)

end Maxrank444.ResidualQuadraticEncoding
