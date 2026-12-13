module

public import Maxrank444.Closure.NonunitPlane

/-!
# Principal-open refinement for moving-member selection

The selection in §§1–2 of `docs/research/step3_final_closure.md` needs
constructibility after projecting the restricted-data incidence. This file
separates that algebraic elimination problem from the principal-open argument.
The latter works relative to the cyclic/symmetrizer locus, without assuming
that arbitrary pointwise choices persist on an open set.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step3Closure.MovingSelection

abbrev Variables := Fin 4 ⊕ (Fin 4 × Fin 4)
abbrev Coeff := MvPolynomial Variables ℂ

/-- The same twenty coordinates used in `AssemblyGeneral`. -/
def coordinates (c : AssemblyVector) (ω : AssemblyMatrix) : Variables → ℂ :=
  Sum.elim c (fun ij ↦ ω ij.1 ij.2)

/-- A polynomial evaluated on the coefficient/form parameters. -/
def evaluate (q : Coeff) (c : AssemblyVector) (ω : AssemblyMatrix) : ℂ :=
  MvPolynomial.eval (coordinates c ω) q

/-- The principal open is always relative to the cyclic/symmetrizer locus. -/
def basicOpen (T : Tensor3 ℂ 4 4 4) (q : Coeff)
    (c : AssemblyVector) (ω : AssemblyMatrix) : Prop :=
  AssemblyCyclicData T c ω ∧ evaluate q c ω ≠ 0

theorem basicOpen_mul_iff (T : Tensor3 ℂ 4 4 4) (q r : Coeff)
    (c : AssemblyVector) (ω : AssemblyMatrix) :
    basicOpen T (q * r) c ω ↔ basicOpen T q c ω ∧ basicOpen T r c ω := by
  simp only [basicOpen, evaluate, map_mul, mul_ne_zero_iff]
  tauto

/-- Failure of a general fixed case gives a nonfixed witness in every
nonempty principal open. This statement alone does not give a nonfixed open. -/
theorem nonfixed_in_every_basicOpen {T : Tensor3 ℂ 4 4 4}
    (hnot : ¬ Step3FixedInput T) (q : Coeff)
    (hq : ∃ c ω, basicOpen T q c ω) :
    ∃ c ω, basicOpen T q c ω ∧
      ¬ ∃ D : Step3RestrictedData T c ω, Step3FixedMember D := by
  by_contra! h
  apply hnot
  exact ⟨q, hq, fun c ω hc hne ↦ h c ω ⟨hc, hne⟩⟩

/-- Fixedness can be checked on any symmetrizer basis. With a finite basis,
the universal symmetrizer quantifier is therefore a finite linear system. -/
theorem fixed_iff_on_basis {T c ω} (D : Step3RestrictedData T c ω)
    {ι : Type*} (b : Module.Basis ι ℂ (step3SymmetrizerSpace (assemblyCombination T c))) :
    Step3FixedMember D ↔ ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧ ∀ i,
      s • step3Restriction D.E (b i).val (assemblyCombination T D.a) +
        t • step3Restriction D.E (b i).val (assemblyCombination T D.b) = 0 := by
  constructor
  · rintro ⟨s, t, hn, h⟩
    exact ⟨s, t, hn, fun i ↦ h (b i).val (b i).property⟩
  · rintro ⟨s, t, hn, h⟩
    have hL :
        s • step3RestrictionOn (assemblyCombination T c) D.E (assemblyCombination T D.a) +
          t • step3RestrictionOn (assemblyCombination T c) D.E (assemblyCombination T D.b) =
            0 := b.ext h
    exact ⟨s, t, hn, fun σ hσ ↦ LinearMap.congr_fun hL ⟨σ, hσ⟩⟩

/-- Finite Boolean polynomial tests on the twenty assembly parameters.
This is syntax for a certificate, not an assertion that an existential
incidence admits such a certificate. -/
inductive PolynomialFormula where
  | zero (p : Coeff)
  | neg (F : PolynomialFormula)
  | conj (F G : PolynomialFormula)

/-- Interpretation of a finite polynomial certificate. -/
def PolynomialFormula.holds : PolynomialFormula → AssemblyVector → AssemblyMatrix → Prop
  | .zero p, c, ω => evaluate p c ω = 0
  | .neg F, c, ω => ¬ F.holds c ω
  | .conj F G, c, ω => F.holds c ω ∧ G.holds c ω

/-- A finite polynomial test is constant on a smaller nonempty principal open.
In the zero-test branch, either multiply the domain polynomial by the test
polynomial, or the test already vanishes everywhere on the current domain. -/
theorem PolynomialFormula.refine (F : PolynomialFormula)
    (T : Tensor3 ℂ 4 4 4) (q : Coeff) (hq : ∃ c ω, basicOpen T q c ω) :
    ∃ r : Coeff, (∃ c ω, basicOpen T r c ω) ∧
      (∀ c ω, basicOpen T r c ω → basicOpen T q c ω) ∧
      ((∀ c ω, basicOpen T r c ω → F.holds c ω) ∨
        (∀ c ω, basicOpen T r c ω → ¬ F.holds c ω)) := by
  induction F generalizing q
  case zero p =>
    exact (Classical.em (∃ c ω, basicOpen T (q * p) c ω)).elim
      (fun hp ↦ ⟨q * p, hp,
        fun c ω hc ↦ ((basicOpen_mul_iff T q p c ω).mp hc).1,
        Or.inr fun c ω hc ↦ ((basicOpen_mul_iff T q p c ω).mp hc).2.2⟩)
      (fun hp ↦ ⟨q, hq, fun _ _ hc ↦ hc,
        Or.inl fun c ω hc ↦ Classical.byContradiction fun hn ↦
          hp ⟨c, ω, (basicOpen_mul_iff T q p c ω).mpr ⟨hc, hc.1, hn⟩⟩⟩)
  case neg F ih =>
    exact (ih q hq).elim fun r hr ↦ ⟨r, hr.1, hr.2.1,
      hr.2.2.elim
        (fun hF ↦ Or.inr fun c ω hc hn ↦ hn (hF c ω hc))
        (fun hF ↦ Or.inl hF)⟩
  case conj F G ihF ihG =>
    exact (ihF q hq).elim fun r hr ↦ hr.2.2.elim
      (fun hF ↦ (ihG r hr.1).elim fun s hs ↦
        ⟨s, hs.1, fun c ω hc ↦ hr.2.1 c ω (hs.2.1 c ω hc),
          hs.2.2.elim
            (fun hG ↦ Or.inl fun c ω hc ↦
              ⟨hF c ω (hs.2.1 c ω hc), hG c ω hc⟩)
            (fun hG ↦ Or.inr fun c ω hc hFG ↦ hG c ω hc hFG.2)⟩)
      (fun hF ↦ ⟨r, hr.1, hr.2.1,
        Or.inr fun c ω hc hFG ↦ hF c ω hc hFG.1⟩)

/-- A finitely described locus which contains no nonempty principal open can
be avoided on a refinement of any given nonempty principal open. The
description only needs to hold on the original domain. -/
theorem avoid_of_description {T : Tensor3 ℂ 4 4 4}
    (P : AssemblyVector → AssemblyMatrix → Prop) (F : PolynomialFormula)
    (q : Coeff) (hq : ∃ c ω, basicOpen T q c ω)
    (hF : ∀ c ω, basicOpen T q c ω → (P c ω ↔ F.holds c ω))
    (hnot : ¬ AssemblyGeneral T P) :
    ∃ r : Coeff, (∃ c ω, basicOpen T r c ω) ∧
      (∀ c ω, basicOpen T r c ω → basicOpen T q c ω) ∧
      ∀ c ω, basicOpen T r c ω → ¬ P c ω := by
  exact (F.refine T q hq).elim fun r hr ↦ hr.2.2.elim
    (fun hy ↦ False.elim (hnot ⟨r, hr.1, fun c ω hc hne ↦
      (hF c ω (hr.2.1 c ω ⟨hc, hne⟩)).mpr (hy c ω ⟨hc, hne⟩)⟩))
    (fun hn ↦ ⟨r, hr.1, hr.2.1, fun c ω hc hp ↦
      hn c ω hc ((hF c ω (hr.2.1 c ω hc)).mp hp)⟩)

/-- The purely logical consequence available before constructibility:
there is an actual nonfixed restricted datum at some cyclic/symmetrizer
point. No openness assertion is inferred from this witness. -/
theorem exists_nonfixed_data {T : Tensor3 ℂ 4 4 4}
    (hrestricted : Step3RestrictedInput T) (hnot : ¬ Step3FixedInput T) :
    ∃ c ω, AssemblyCyclicData T c ω ∧
      ∃ D : Step3RestrictedData T c ω, ¬ Step3FixedMember D := by
  obtain ⟨q, hq, hdata⟩ := hrestricted
  obtain ⟨c, ω, hc, hn⟩ := nonfixed_in_every_basicOpen hnot q hq
  exact (hdata c ω hc.1 hc.2).elim fun D ↦
    ⟨c, ω, hc.1, D, fun hf ↦ hn ⟨D, hf⟩⟩

/-- Once the projected fixed-data locus has a finite polynomial description,
the principal-open part of moving selection follows. The output uses the
same polynomial witness as the refinement and retains the original domain.

The hypothesis `hF` is an explicit certificate to be proved by elimination;
this theorem does not assert or assume it for the actual incidence globally. -/
theorem selection_of_fixed_description {T : Tensor3 ℂ 4 4 4}
    (q : Coeff) (hq : ∃ c ω, basicOpen T q c ω)
    (hdata : ∀ c ω, basicOpen T q c ω → Nonempty (Step3RestrictedData T c ω))
    (F : PolynomialFormula)
    (hF : ∀ c ω, basicOpen T q c ω →
      ((∃ D : Step3RestrictedData T c ω, Step3FixedMember D) ↔ F.holds c ω))
    (hnot : ¬ Step3FixedInput T) :
    AssemblyGeneral T (fun c ω ↦
      ∃ D : Step3RestrictedData T c ω, ¬ Step3FixedMember D) := by
  exact (avoid_of_description
    (fun c ω ↦ ∃ D : Step3RestrictedData T c ω, Step3FixedMember D)
    F q hq hF hnot).elim fun r hr ↦
      ⟨r, hr.1, fun c ω hc hne ↦
        (hdata c ω (hr.2.1 c ω ⟨hc, hne⟩)).elim fun D ↦
          ⟨D, fun hf ↦ hr.2.2 c ω ⟨hc, hne⟩ ⟨D, hf⟩⟩⟩

/-- The nonfixed open yields moving members by the proved pointwise
dichotomy, without any further choice of parameter open. -/
theorem moving_of_nonfixed_open {T : Tensor3 ℂ 4 4 4}
    (h : AssemblyGeneral T (fun c ω ↦
      ∃ D : Step3RestrictedData T c ω, ¬ Step3FixedMember D)) :
    Step3MovingInput T := by
  obtain ⟨q, hq, hdata⟩ := h
  exact ⟨q, hq, fun c ω hc hne ↦ (hdata c ω hc hne).elim fun D hD ↦
    ⟨D, (step3_restriction_dichotomy D).resolve_left hD⟩⟩

/-- Eliminate the two constant relation coefficients by two-row minors.
This also covers the zero-column case, and does not need a chosen pivot. -/
theorem relation_iff_minors {J : Type*} (u v : J → ℂ) :
    (∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧ ∀ j, s * u j + t * v j = 0) ↔
      ∀ i j, u i * v j = u j * v i := by
  constructor
  · rintro ⟨s, t, hs | ht, h⟩ i j
    · apply mul_left_cancel₀ hs
      linear_combination v j * h i - v i * h j
    · apply mul_left_cancel₀ ht
      linear_combination u i * h j - u j * h i
  · intro h
    by_cases hu : u = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, fun j ↦ by simp [hu]⟩
    · obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := Function.ne_iff.mp hu
      refine ⟨-v i, u i, Or.inr hi, ?_⟩
      intro j
      linear_combination h i j

/-- The restriction column flattened over a symmetrizer basis and the three
alternating coordinates. -/
def basisColumn {T c ω} (D : Step3RestrictedData T c ω) {ι : Type*}
    (b : Module.Basis ι ℂ (step3SymmetrizerSpace (assemblyCombination T c)))
    (a : AssemblyVector) : ι × Fin 3 → ℂ :=
  fun ij ↦ step3Restriction D.E (b ij.1).val (assemblyCombination T a) ij.2

/-- Fixedness is exactly the vanishing of the two-row minors of the flattened
columns. For a finite basis this eliminates both the constant coefficients
and the universal symmetrizer quantifier. Polynomial dependence on the
parameters and projection of the restricted-data incidence remain separate. -/
theorem fixed_iff_basis_minors {T c ω} (D : Step3RestrictedData T c ω)
    {ι : Type*} (b : Module.Basis ι ℂ (step3SymmetrizerSpace (assemblyCombination T c))) :
    Step3FixedMember D ↔ ∀ i j : ι × Fin 3,
      basisColumn D b D.a i * basisColumn D b D.b j =
        basisColumn D b D.a j * basisColumn D b D.b i := by
  apply (fixed_iff_on_basis D b).trans
  rw [← relation_iff_minors]
  constructor
  · rintro ⟨s, t, hn, h⟩
    exact ⟨s, t, hn, fun ij ↦ congrFun (h ij.1) ij.2⟩
  · rintro ⟨s, t, hn, h⟩
    exact ⟨s, t, hn, fun i ↦ funext fun j ↦ h (i, j)⟩

end Maxrank444.Step3Closure.MovingSelection
