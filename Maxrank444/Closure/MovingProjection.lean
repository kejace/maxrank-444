module

public import Maxrank444.Closure.MovingSelection
public import Mathlib.RingTheory.Spectrum.Prime.Chevalley
public import Mathlib.RingTheory.Nullstellensatz

/-!
# Projection of polynomial incidence on complex points

Helpers for the constructibility step in §6 of
`docs/research/step3_final_closure.md`. All helpers live in a separate
namespace from the principal-open selection argument.

The projection and complex-point bridge are proved here. The remaining
application is to encode `Step3RestrictedData` together with `Step3FixedMember`
as a constructible incidence; this file does not assert that encoding.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step3Closure.MovingProjection

open MovingSelection Topology

/-- A prime containing the equations and avoiding one inequation gives an
actual complex point with the same properties, by the Nullstellensatz. -/
theorem exists_point_avoiding {τ : Type*} [Finite τ]
    (P : PrimeSpectrum (MvPolynomial τ ℂ)) (I : Ideal (MvPolynomial τ ℂ))
    (hIP : I ≤ P.asIdeal) (f : MvPolynomial τ ℂ) (hf : f ∉ P.asIdeal) :
    ∃ y : τ → ℂ, (∀ p ∈ I, MvPolynomial.eval y p = 0) ∧
      MvPolynomial.eval y f ≠ 0 := by
  exact Classical.byContradiction fun h ↦ hf
    ((P.isPrime.radical_le_iff.mpr hIP)
      ((MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I).le
        (fun y hy ↦ Classical.byContradiction fun hn ↦ h ⟨y, hy, hn⟩)))

/-- Polynomial maps commute with the passage from complex points to primes. -/
theorem comap_point {σ τ : Type*}
    (f : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ) (y : τ → ℂ) :
    PrimeSpectrum.comap f.toRingHom (MvPolynomial.pointToPoint (k := ℂ) y) =
      MvPolynomial.pointToPoint (k := ℂ)
        (fun i ↦ MvPolynomial.eval y (f (MvPolynomial.X i))) := by
  exact PrimeSpectrum.ext (Ideal.ext fun p ↦ by
    simpa only [PrimeSpectrum.comap, Ideal.mem_comap, MvPolynomial.pointToPoint,
      MvPolynomial.mem_vanishingIdeal_singleton_iff, AlgHom.comp_apply,
      Function.comp_def, MvPolynomial.aeval_eq_eval, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom] using
      Iff.of_eq (congrArg (fun z : ℂ ↦ z = 0)
        (DFunLike.congr_fun
          (MvPolynomial.aeval_unique ((MvPolynomial.aeval y).comp f)) p)))

/-- Interpret a basic spectral constructible set as polynomial tests. -/
theorem mem_basic_iff {τ : Type*}
    (B : PrimeSpectrum.BasicConstructibleSetData (MvPolynomial τ ℂ)) (y : τ → ℂ) :
    MvPolynomial.pointToPoint (k := ℂ) y ∈ B.toSet ↔
      (∀ i, MvPolynomial.eval y (B.g i) = 0) ∧ MvPolynomial.eval y B.f ≠ 0 := by
  simp [PrimeSpectrum.BasicConstructibleSetData.toSet, PrimeSpectrum.mem_zeroLocus,
    Set.range_subset_iff, MvPolynomial.pointToPoint, MvPolynomial.aeval_eq_eval]

/-- Every polynomial map between finite-dimensional affine spaces is of finite
presentation; callers of the projection theorem need no extra hypothesis. -/
theorem map_finitePresentation {σ τ : Type*} [Finite σ] [Finite τ]
    (f : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ) :
    f.toRingHom.FinitePresentation := by
  exact RingHom.FinitePresentation.of_finiteType.mp
    (RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℂ (MvPolynomial σ ℂ))
      (f.comp_algebraMap.symm ▸ RingHom.finiteType_algebraMap.mpr inferInstance))

/-- A prime in a basic constructible fiber over a complex point can be
replaced by a complex point in that same fiber. The base coordinates are
retained by adding their equations before applying the Nullstellensatz. -/
theorem basic_fiber_lift {σ τ : Type*} [Finite τ]
    (f : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ)
    (B : PrimeSpectrum.BasicConstructibleSetData (MvPolynomial τ ℂ))
    (P : PrimeSpectrum (MvPolynomial τ ℂ)) (hP : P ∈ B.toSet)
    (x : σ → ℂ) (hx : PrimeSpectrum.comap f.toRingHom P =
      MvPolynomial.pointToPoint (k := ℂ) x) :
    ∃ y : τ → ℂ, MvPolynomial.pointToPoint (k := ℂ) y ∈ B.toSet ∧
      ∀ i, MvPolynomial.eval y (f (MvPolynomial.X i)) = x i := by
  exact
    let I := Ideal.span (Set.range B.g ∪ Set.range
      (fun i ↦ f (MvPolynomial.X i) - MvPolynomial.C (x i)))
    have hIP : I ≤ P.asIdeal := Ideal.span_le.mpr (Set.union_subset
      (Set.range_subset_iff.mpr fun i ↦ hP.1 ⟨i, rfl⟩)
      (Set.range_subset_iff.mpr fun i ↦ by
        simpa only [SetLike.mem_coe, map_sub, show f (MvPolynomial.C (x i)) =
          MvPolynomial.C (x i) from f.commutes (x i)] using
          (show f (MvPolynomial.X i - MvPolynomial.C (x i)) ∈ P.asIdeal from
            (show MvPolynomial.X i - MvPolynomial.C (x i) ∈
                (PrimeSpectrum.comap f.toRingHom P).asIdeal from
              hx.symm ▸ (show MvPolynomial.X i - MvPolynomial.C (x i) ∈
                  (MvPolynomial.pointToPoint (k := ℂ) x).asIdeal from by
                simp [MvPolynomial.pointToPoint])))))
    (exists_point_avoiding P I hIP B.f
      (fun hf ↦ hP.2 (Set.singleton_subset_iff.mpr hf))).elim fun y hy ↦
        ⟨y, (mem_basic_iff B y).mpr
          ⟨fun i ↦ hy.1 _ (Ideal.subset_span (Or.inl ⟨i, rfl⟩)), hy.2⟩,
          fun i ↦ sub_eq_zero.mp (by
            simpa only [map_sub, MvPolynomial.eval_C] using
              hy.1 _ (Ideal.subset_span (Or.inr ⟨i, rfl⟩)))⟩

/-- For constructible incidence, a spectral fiber over a complex point is
nonempty exactly when it has a complex-valued witness. No closed-image or
closed-fiber assertion is needed. -/
theorem point_mem_image_iff {σ τ : Type*} [Finite τ]
    (f : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ)
    (s : Set (PrimeSpectrum (MvPolynomial τ ℂ))) (hs : IsConstructible s)
    (x : σ → ℂ) :
    MvPolynomial.pointToPoint (k := ℂ) x ∈ PrimeSpectrum.comap f.toRingHom '' s ↔
      ∃ y : τ → ℂ, MvPolynomial.pointToPoint (k := ℂ) y ∈ s ∧
        ∀ i, MvPolynomial.eval y (f (MvPolynomial.X i)) = x i := by
  exact (PrimeSpectrum.exists_constructibleSetData_iff.mpr hs).elim fun S hS ↦
    ⟨fun ⟨P, hP, hx⟩ ↦
      (show ∃ B ∈ S, P ∈ B.toSet from by
        simpa only [← hS, PrimeSpectrum.ConstructibleSetData.toSet,
          Set.mem_iUnion, exists_prop] using hP).elim fun B hB ↦
        (basic_fiber_lift f B P hB.2 x hx).elim fun y hy ↦
          ⟨y, hS ▸ Set.mem_iUnion.mpr ⟨B, Set.mem_iUnion.mpr ⟨hB.1, hy.1⟩⟩,
            hy.2⟩,
      fun ⟨y, hy, hxy⟩ ↦ ⟨MvPolynomial.pointToPoint y, hy,
        (comap_point f y).trans (congrArg (MvPolynomial.pointToPoint (k := ℂ))
          (funext hxy))⟩⟩

/-- Finite conjunction of polynomial equations in the selection syntax. -/
def allZero : List Coeff → PolynomialFormula
  | [] => .zero 0
  | p :: ps => .conj (.zero p) (allZero ps)

theorem allZero_holds (ps : List Coeff) (c : AssemblyVector) (ω : AssemblyMatrix) :
    (allZero ps).holds c ω ↔ ∀ p ∈ ps, evaluate p c ω = 0 := by
  induction ps <;> simp_all [allZero, PolynomialFormula.holds, evaluate]

/-- Basic spectral constructible sets have descriptions in the existing
twenty-coordinate polynomial syntax. -/
theorem basic_description (B : PrimeSpectrum.BasicConstructibleSetData Coeff) :
    ∃ F : PolynomialFormula, ∀ c ω,
      (MvPolynomial.pointToPoint (k := ℂ) (coordinates c ω) ∈ B.toSet ↔
        F.holds c ω) := by
  exact ⟨.conj (allZero (List.ofFn B.g)) (.neg (.zero B.f)), fun c ω ↦ by
    simpa [PolynomialFormula.holds, allZero_holds, List.mem_ofFn, evaluate] using
      mem_basic_iff B (coordinates c ω)⟩

/-- Finite unions of basic spectral sets translate to finite Boolean tests. -/
theorem data_description (S : PrimeSpectrum.ConstructibleSetData Coeff) :
    ∃ F : PolynomialFormula, ∀ c ω,
      (MvPolynomial.pointToPoint (k := ℂ) (coordinates c ω) ∈ S.toSet ↔
        F.holds c ω) := by
  exact Finset.induction_on S
    ⟨.neg (.zero 0), fun c ω ↦ by
      simp [PrimeSpectrum.ConstructibleSetData.toSet, PolynomialFormula.holds, evaluate]⟩
    (fun B S _ ih ↦ (basic_description B).elim fun F hF ↦ ih.elim fun G hG ↦
      ⟨.neg (.conj (.neg F) (.neg G)), fun c ω ↦ by
        classical
        have hS : PrimeSpectrum.ConstructibleSetData.toSet (insert B S) =
            B.toSet ∪ PrimeSpectrum.ConstructibleSetData.toSet S := by
          simp only [PrimeSpectrum.ConstructibleSetData.toSet, ← Finset.mem_coe,
            Finset.coe_insert, Set.biUnion_insert]
        simp only [hS, Set.mem_union, hF c ω, hG c ω, PolynomialFormula.holds,
          not_and_or, not_not]⟩)

/-- Pullback to the assembly coordinates translates every constructible
spectral set into the polynomial syntax used by moving selection. -/
theorem constructible_description (s : Set (PrimeSpectrum Coeff))
    (hs : IsConstructible s) :
    ∃ F : PolynomialFormula, ∀ c ω,
      (MvPolynomial.pointToPoint (k := ℂ) (coordinates c ω) ∈ s ↔ F.holds c ω) := by
  exact (PrimeSpectrum.exists_constructibleSetData_iff.mpr hs).elim fun S hS ↦
    (data_description S).elim fun F hF ↦
      ⟨F, fun c ω ↦ by simpa only [hS] using hF c ω⟩

/-- Chevalley on spectra and the complex-fiber lemma together give a finite
polynomial description of projection along any polynomial map. -/
theorem polynomial_map_projection_description {τ : Type*} [Finite τ]
    (f : Coeff →ₐ[ℂ] MvPolynomial τ ℂ)
    (s : Set (PrimeSpectrum (MvPolynomial τ ℂ))) (hs : IsConstructible s) :
    ∃ F : PolynomialFormula, ∀ c ω,
      ((∃ y : τ → ℂ, MvPolynomial.pointToPoint (k := ℂ) y ∈ s ∧
        ∀ i, MvPolynomial.eval y (f (MvPolynomial.X i)) = coordinates c ω i) ↔
          F.holds c ω) := by
  exact (constructible_description _
    (PrimeSpectrum.isConstructible_comap_image (map_finitePresentation f) hs)).elim
      fun F hF ↦ ⟨F, fun c ω ↦
        (point_mem_image_iff f s hs (coordinates c ω)).symm.trans (hF c ω)⟩

/-- A fiber of coordinate projection is precisely the tuple formed by the
given base coordinates and freely chosen auxiliary coordinates. -/
theorem rename_fiber_iff {σ τ : Type*}
    (s : Set (PrimeSpectrum (MvPolynomial (σ ⊕ τ) ℂ))) (x : σ → ℂ) :
    (∃ y : σ ⊕ τ → ℂ, MvPolynomial.pointToPoint (k := ℂ) y ∈ s ∧
      ∀ i, MvPolynomial.eval y (MvPolynomial.rename Sum.inl
        (MvPolynomial.X i : MvPolynomial σ ℂ)) = x i) ↔
      ∃ z : τ → ℂ, MvPolynomial.pointToPoint (k := ℂ) (Sum.elim x z) ∈ s := by
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ ⟨fun j ↦ y (.inr j),
    (show y = Sum.elim x (fun j ↦ y (.inr j)) from
      funext fun k ↦ Sum.casesOn k
        (fun i ↦ by
          simpa only [MvPolynomial.rename_X, MvPolynomial.eval_X, Sum.elim_inl] using hxy i)
        (fun _ ↦ rfl)) ▸ hy⟩,
    fun ⟨z, hz⟩ ↦ ⟨Sum.elim x z, hz, fun i ↦ by simp⟩⟩

/-- Existential quantification of auxiliary complex coordinates preserves
spectral constructibility, including the precise complex-point semantics.
This generic form supports successive elimination of several tuples. -/
theorem exists_projection_constructible {σ τ : Type*} [Finite σ] [Finite τ]
    (s : Set (PrimeSpectrum (MvPolynomial (σ ⊕ τ) ℂ))) (hs : IsConstructible s) :
    ∃ t : Set (PrimeSpectrum (MvPolynomial σ ℂ)), IsConstructible t ∧
      ∀ x : σ → ℂ, MvPolynomial.pointToPoint (k := ℂ) x ∈ t ↔
        ∃ z : τ → ℂ, MvPolynomial.pointToPoint (k := ℂ) (Sum.elim x z) ∈ s := by
  exact
    let f : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial (σ ⊕ τ) ℂ := MvPolynomial.rename Sum.inl
    ⟨PrimeSpectrum.comap f.toRingHom '' s,
      PrimeSpectrum.isConstructible_comap_image (map_finitePresentation f) hs,
      fun x ↦ (point_mem_image_iff f s hs x).trans (rename_fiber_iff s x)⟩

/-- Universal polynomial conditions can be handled by complementing an
existential projection. In particular, a universal symmetrizer test need
not be replaced by a parameter-dependent choice of symmetrizer basis. -/
theorem forall_projection_constructible {σ τ : Type*} [Finite σ] [Finite τ]
    (s : Set (PrimeSpectrum (MvPolynomial (σ ⊕ τ) ℂ))) (hs : IsConstructible s) :
    ∃ t : Set (PrimeSpectrum (MvPolynomial σ ℂ)), IsConstructible t ∧
      ∀ x : σ → ℂ, MvPolynomial.pointToPoint (k := ℂ) x ∈ t ↔
        ∀ z : τ → ℂ, MvPolynomial.pointToPoint (k := ℂ) (Sum.elim x z) ∈ s := by
  exact (exists_projection_constructible sᶜ hs.compl).elim fun t ht ↦
    ⟨tᶜ, ht.1.compl, fun x ↦ by
      simpa only [Set.mem_compl_iff, not_exists, not_not] using not_congr (ht.2 x)⟩

/-- Coordinate projection of any constructible incidence has a finite
polynomial description on complex points. This is global, so it can also be
restricted to whichever basic open supplies the restricted data. -/
theorem projection_description {τ : Type*} [Finite τ]
    (s : Set (PrimeSpectrum (MvPolynomial (Variables ⊕ τ) ℂ)))
    (hs : IsConstructible s) :
    ∃ F : PolynomialFormula, ∀ c ω,
      ((∃ z : τ → ℂ, MvPolynomial.pointToPoint (k := ℂ)
        (Sum.elim (coordinates c ω) z) ∈ s) ↔ F.holds c ω) := by
  exact (polynomial_map_projection_description (MvPolynomial.rename Sum.inl) s hs).elim
    fun F hF ↦ ⟨F, fun c ω ↦
      (rename_fiber_iff s (coordinates c ω)).symm.trans (hF c ω)⟩

/-- Eliminate auxiliary complex coordinates from a finite union of systems
of polynomial equations with one inequation each. The result uses exactly
`MovingSelection.PolynomialFormula`, with no spectral notions in its semantics. -/
theorem incidence_description {τ : Type*} [Finite τ]
    (S : PrimeSpectrum.ConstructibleSetData (MvPolynomial (Variables ⊕ τ) ℂ)) :
    ∃ F : PolynomialFormula, ∀ c ω,
      ((∃ z : τ → ℂ, ∃ B ∈ S,
        (∀ i, MvPolynomial.eval (Sum.elim (coordinates c ω) z) (B.g i) = 0) ∧
          MvPolynomial.eval (Sum.elim (coordinates c ω) z) B.f ≠ 0) ↔ F.holds c ω) := by
  exact (projection_description S.toSet S.isConstructible_toSet).elim fun F hF ↦
    ⟨F, fun c ω ↦ by
      simpa only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion,
        mem_basic_iff, exists_prop] using hF c ω⟩

end Maxrank444.Step3Closure.MovingProjection
