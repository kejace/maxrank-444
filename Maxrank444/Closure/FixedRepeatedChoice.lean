module

public import Maxrank444.Closure.FixedRepeatedDescent
public import Maxrank444.Closure.FixedSymmetrizerChart
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Finite choice of a repeated determinant factor

The factor in the pointwise right/left alternative of §2.2 of
`docs/research/step3_final_closure.md` may vary with the cyclic slice.
Its values on the four coordinate vectors are roots of four fixed
characteristic polynomials, so there are only finitely many choices.
Polynomial orbit minors then select one choice on a nonempty open.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.FixedRepeatedChoice

open FixedRepeatedDescent

/-- Every coordinate value of a repeated factor is an eigenvalue of the
corresponding slice. This uses the exact determinant identity. -/
theorem repeatedFactor_basis_isRoot (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell) (i : Fin 4) :
    (T i).charpoly.IsRoot (ell (Pi.single i 1)) := by
  have hz := centered_det_zero T hT ell hf (Pi.single i 1)
  have he : assemblyCombination T (Pi.single i 1) = T i := by
    simp [assemblyCombination, Pi.single_apply]
  rw [he] at hz
  change (T i).charpoly.eval _ = 0
  rw [Matrix.eval_charpoly]
  have hn : Matrix.scalar (Fin 4) (ell (Pi.single i 1)) - T i =
      -(T i - ell (Pi.single i 1) • 1) := by
    simp [Matrix.scalar, Algebra.algebraMap_eq_smul_one, neg_sub]
  rw [hn, Matrix.det_neg, hz, mul_zero]

/-- Normalized repeated linear factors form a finite set: a linear form is
determined by its coordinate values, each in a finite root set. -/
theorem finite_repeatedFactors (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1) :
    Set.Finite {ell : AssemblyVector →ₗ[ℂ] ℂ | Step3RepeatedFactor T ell} := by
  let R (i : Fin 4) := {z : ℂ // (T i).charpoly.IsRoot z}
  have hR (i : Fin 4) : Finite (R i) :=
    (Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic (T i)).ne_zero).to_subtype
  let f : {ell : AssemblyVector →ₗ[ℂ] ℂ // Step3RepeatedFactor T ell} →
      ((i : Fin 4) → R i) := fun ell i ↦
    ⟨ell.val (Pi.single i 1), repeatedFactor_basis_isRoot T hT ell.val ell.property i⟩
  have hf : Function.Injective f := by
    intro ell ell' h
    apply Subtype.ext
    apply (Pi.basisFun ℂ (Fin 4)).ext
    intro i
    simpa only [Pi.basisFun_apply] using congrArg Subtype.val (congrFun h i)
  exact Set.finite_coe_iff.mpr (Finite.of_injective f hf)

/-- A finite union of loci defined by polynomial equations which covers a
nonempty basic open has one member containing a nonempty basic open.
The additional property `P` is retained during selection. -/
theorem general_finite_closed_choice {ι κ : Type*} [Finite ι]
    (p : ι → κ → Coeff) (P : AssemblyVector → Prop)
    (h : Step3GeneralOn Set.univ (fun c ↦ P c ∧
      ∃ i, ∀ j, MvPolynomial.eval c (p i j) = 0)) :
    ∃ i, Step3GeneralOn Set.univ (fun c ↦ P c ∧
      ∀ j, MvPolynomial.eval c (p i j) = 0) := by
  classical
  let := Fintype.ofFinite ι
  have aux (s : Finset ι) :
      Step3GeneralOn Set.univ (fun c ↦ P c ∧
        ∃ i ∈ s, ∀ j, MvPolynomial.eval c (p i j) = 0) →
      ∃ i ∈ s, Step3GeneralOn Set.univ (fun c ↦ P c ∧
        ∀ j, MvPolynomial.eval c (p i j) = 0) := by
    induction s using Finset.induction_on with
    | empty =>
      rintro ⟨q, ⟨c, hc, hn⟩, hq⟩
      obtain ⟨_, i, hi, _⟩ := hq c hc hn
      exact (Finset.notMem_empty i hi).elim
    | @insert a s ha ih =>
      rintro ⟨q, hq, h⟩
      by_cases hp : ∀ c, MvPolynomial.eval c q ≠ 0 →
          ∀ j, MvPolynomial.eval c (p a j) = 0
      · exact ⟨a, Finset.mem_insert_self _ _, q, hq,
          fun c hc hn ↦ ⟨(h c hc hn).1, hp c hn⟩⟩
      · push Not at hp
        obtain ⟨c₀, hq₀, j, hj⟩ := hp
        have hs : Step3GeneralOn Set.univ (fun c ↦ P c ∧
            ∃ i ∈ s, ∀ j, MvPolynomial.eval c (p i j) = 0) := by
          refine ⟨q * p a j, ⟨c₀, Set.mem_univ _, ?_⟩, ?_⟩
          · simpa only [map_mul] using mul_ne_zero hq₀ hj
          · intro c hc hn
            have hn' : MvPolynomial.eval c q ≠ 0 ∧
                MvPolynomial.eval c (p a j) ≠ 0 := by
              simpa only [map_mul, mul_ne_zero_iff] using hn
            obtain ⟨hP, i, hi, hz⟩ := h c hc hn'.1
            refine ⟨hP, i, ?_, hz⟩
            rcases Finset.mem_insert.mp hi with rfl | hi
            · exact (hn'.2 (hz j)).elim
            · exact hi
        obtain ⟨i, hi, hgen⟩ := ih hs
        exact ⟨i, Finset.mem_insert_of_mem hi, hgen⟩
  have hs : Step3GeneralOn Set.univ (fun c ↦ P c ∧
      ∃ i ∈ (Finset.univ : Finset ι), ∀ j, MvPolynomial.eval c (p i j) = 0) := by
    simpa only [Finset.mem_univ, true_and] using h
  obtain ⟨i, _, hi⟩ := aux Finset.univ hs
  exact ⟨i, hi⟩

/-- Each entry is the product of one right orbit minor and one left orbit
minor. Their simultaneous vanishing encodes the disjunction of the sides. -/
def alternativeEquations (T : Tensor3 ℂ 4 4 4) (ell : AssemblyVector →ₗ[ℂ] ℂ)
    (a : (Fin 4 × Fin 4 × Fin 4) × (Fin 4 × Fin 4 × Fin 4)) : Coeff :=
  orbitMinors T (centeredMatrix T ell) a.1.1 a.1.2.1 a.1.2.2 *
    orbitMinors (transposeTensor T) (centeredMatrix (transposeTensor T) ell)
      a.2.1 a.2.2.1 a.2.2.2

/-- On cyclic slices the right/left alternative for a given repeated factor
is a closed polynomial condition, with no adjugate pivot choice. -/
theorem alternative_iff_equations (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (c : AssemblyVector) (hc : AssemblyCyclic (assemblyCombination T c)) :
    (rightAlternative T ell c ∨ rightAlternative (transposeTensor T) ell c) ↔
      ∀ a, MvPolynomial.eval c (alternativeEquations T ell a) = 0 := by
  have hr := cyclic_centered_rank_three T hT.1 ell hf c hc
  have he : assemblyCombination (transposeTensor T) c - ell c • 1 =
      (assemblyCombination T c - ell c • 1).transpose := by
    simp only [transpose_combination, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one]
  have hrT : (assemblyCombination (transposeTensor T) c - ell c • 1).rank = 3 := by
    rw [he, Matrix.rank_transpose, hr]
  have hR := rightAlternative_iff_minors T hT.1 ell hf c hr
  have hL := rightAlternative_iff_minors (transposeTensor T) (standing_transpose T hT).1
    ell (repeatedFactor_transpose T ell hf) c hrT
  constructor
  · rintro (h | h) a
    · simp only [alternativeEquations, map_mul,
        hR.mp h a.1.1 a.1.2.1 a.1.2.2, zero_mul]
    · simp only [alternativeEquations, map_mul,
        hL.mp h a.2.1 a.2.2.1 a.2.2.2, mul_zero]
  · intro h
    by_cases hz : ∀ j i k,
        MvPolynomial.eval c (orbitMinors T (centeredMatrix T ell) j i k) = 0
    · exact Or.inl (hR.mpr hz)
    · push Not at hz
      obtain ⟨j, i, k, hn⟩ := hz
      refine Or.inr (hL.mpr ?_)
      intro j' i' k'
      have hp := h ((j, i, k), (j', i', k'))
      change MvPolynomial.eval c (_ * _) = 0 at hp
      rw [map_mul] at hp
      exact (mul_eq_zero.mp hp).resolve_left hn

/-- Although the repeated factor is allowed to vary pointwise, one fixed
factor satisfies the right/left alternative on a nonempty cyclic open. -/
theorem exists_general_cyclic_alternative (T : Tensor3 ℂ 4 4 4)
    (hT : AssemblyStanding T)
    (h : Step3GeneralOn Set.univ (fun c ↦
      AssemblyCyclic (assemblyCombination T c) ∧
        ∃ ell : AssemblyVector →ₗ[ℂ] ℂ, Step3RepeatedFactor T ell ∧
          (rightAlternative T ell c ∨ rightAlternative (transposeTensor T) ell c))) :
    ∃ ell : AssemblyVector →ₗ[ℂ] ℂ, Step3RepeatedFactor T ell ∧
      Step3GeneralOn Set.univ (fun c ↦
        AssemblyCyclic (assemblyCombination T c) ∧
          (rightAlternative T ell c ∨ rightAlternative (transposeTensor T) ell c)) := by
  let Factors := {ell : AssemblyVector →ₗ[ℂ] ℂ // Step3RepeatedFactor T ell}
  have : Finite Factors := (finite_repeatedFactors T hT.1).to_subtype
  have hclosed : Step3GeneralOn Set.univ (fun c ↦
      AssemblyCyclic (assemblyCombination T c) ∧
        ∃ ell : Factors, ∀ a,
          MvPolynomial.eval c (alternativeEquations T ell.val a) = 0) := by
    obtain ⟨q, hq, h⟩ := h
    refine ⟨q, hq, ?_⟩
    intro c hc hn
    obtain ⟨hcyc, ell, hf, halt⟩ := h c hc hn
    exact ⟨hcyc, ⟨ell, hf⟩, (alternative_iff_equations T hT ell hf c hcyc).mp halt⟩
  obtain ⟨ell, q, hq, h⟩ := general_finite_closed_choice
    (fun ell : Factors ↦ alternativeEquations T ell.val)
    (fun c ↦ AssemblyCyclic (assemblyCombination T c)) hclosed
  refine ⟨ell.val, ell.property, q, hq, ?_⟩
  intro c hc hn
  obtain ⟨hcyc, hminor⟩ := h c hc hn
  exact ⟨hcyc, (alternative_iff_equations T hT ell.val ell.property c hcyc).mpr hminor⟩

/-- Descent from a pointwise choice of repeated factor and of side. The
factor and side supplied to `Step3PlaneInput` are fixed on a nonempty open. -/
theorem planeInput_of_general_cyclic_choice (T : Tensor3 ℂ 4 4 4)
    (hT : AssemblyStanding T)
    (h : Step3GeneralOn Set.univ (fun c ↦
      AssemblyCyclic (assemblyCombination T c) ∧
        ∃ ell : AssemblyVector →ₗ[ℂ] ℂ, Step3RepeatedFactor T ell ∧
          (rightAlternative T ell c ∨ rightAlternative (transposeTensor T) ell c))) :
    Step3PlaneInput T := by
  obtain ⟨ell, hf, hgen⟩ := exists_general_cyclic_alternative T hT h
  exact planeInput_of_general_cyclic_alternative T hT ell hf hgen

/-- Chart interface: the four auxiliary coordinates may affect both the
selected factor and side. Freezing them and finite closed selection remove
both choices before applying the fixed-factor descent theorem. -/
theorem planeInput_of_cyclic_chart_choice (T : Tensor3 ℂ 4 4 4)
    (hT : AssemblyStanding T) (q : MvPolynomial (Fin 4 ⊕ Fin 4) ℂ)
    (hne : ∃ c s : AssemblyVector, MvPolynomial.eval (Sum.elim c s) q ≠ 0)
    (h : ∀ c s : AssemblyVector, MvPolynomial.eval (Sum.elim c s) q ≠ 0 →
      AssemblyCyclic (assemblyCombination T c) ∧
        ∃ ell : AssemblyVector →ₗ[ℂ] ℂ, Step3RepeatedFactor T ell ∧
          (rightAlternative T ell c ∨ rightAlternative (transposeTensor T) ell c)) :
    Step3PlaneInput T :=
  planeInput_of_general_cyclic_choice T hT (coefficient_general_of_chart _ q hne h)

/-- The original general cyclic/symmetrizer locus supplies a nonempty
polynomial chart through `FixedSymmetrizerChart.general_chart`. Consequently
the pointwise repeated-factor alternative already implies the plane input. -/
theorem planeInput_of_assemblyGeneral_choice (T : Tensor3 ℂ 4 4 4)
    (hT : AssemblyStanding T)
    (h : AssemblyGeneral T (fun c _ ↦
      ∃ ell : AssemblyVector →ₗ[ℂ] ℂ, Step3RepeatedFactor T ell ∧
        (rightAlternative T ell c ∨ rightAlternative (transposeTensor T) ell c))) :
    Step3PlaneInput T := by
  obtain ⟨x, q, hne, hq⟩ := Step1Closure.FixedSymmetrizerChart.general_chart T _ h
  apply planeInput_of_cyclic_chart_choice T hT q hne
  intro c s hn
  exact ⟨(hq c s hn).1.1, (hq c s hn).2⟩

end Maxrank444.FixedRepeatedChoice
