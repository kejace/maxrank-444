module

public import Maxrank444.Closure.MovingQuadraticEncoding
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Finite selection of moving simple linear eigenvalues

Coordinate values put the global linear eigenvalues in a finite product of
root sets. Constructibility of the simple eigenvector incidence then permits
simultaneous exclusion of all these branches on a nonempty principal open,
conditional on the fixed-branch invariant-plane theorem.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.MovingLinearSelection

open Step3Closure.MovingEncoding Topology
open scoped BigOperators

/-- The normalized global linear eigenvalues of the slice space. -/
def NormalizedLinearEigenvalue (T : Tensor3 ℂ 4 4 4)
    (lam : AssemblyVector →ₗ[ℂ] ℂ) : Prop :=
  lam (Pi.single 0 1) = 1 ∧
    ∀ d, (assemblyCombination T d - lam d • (1 : AssemblyMatrix)).det = 0

/-- A coordinate value of a global linear eigenvalue is a root of the
corresponding slice's characteristic polynomial. -/
theorem basis_isRoot (T : Tensor3 ℂ 4 4 4) (lam : AssemblyVector →ₗ[ℂ] ℂ)
    (hlam : NormalizedLinearEigenvalue T lam) (i : Fin 4) :
    (T i).charpoly.IsRoot (lam (Pi.single i 1)) := by
  have hz := hlam.2 (Pi.single i 1)
  have he : assemblyCombination T (Pi.single i 1) = T i := by
    simp [assemblyCombination, Pi.single_apply]
  rw [he] at hz
  change (T i).charpoly.eval _ = 0
  rw [Matrix.eval_charpoly]
  have hn : Matrix.scalar (Fin 4) (lam (Pi.single i 1)) - T i =
      -(T i - lam (Pi.single i 1) • 1) := by
    simp [Matrix.scalar, Algebra.algebraMap_eq_smul_one, neg_sub]
  rw [hn, Matrix.det_neg, hz, mul_zero]

/-- There are finitely many normalized global linear eigenvalues.
Neither cyclicity nor a repeated factor is needed for this reduction. -/
theorem finite_normalizedLinearEigenvalues (T : Tensor3 ℂ 4 4 4) :
    Set.Finite {lam | NormalizedLinearEigenvalue T lam} := by
  let R (i : Fin 4) := {z : ℂ // (T i).charpoly.IsRoot z}
  have hR (i : Fin 4) : Finite (R i) :=
    (Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic (T i)).ne_zero).to_subtype
  let f : {lam // NormalizedLinearEigenvalue T lam} → ((i : Fin 4) → R i) :=
    fun lam i ↦ ⟨lam.val (Pi.single i 1), basis_isRoot T lam.val lam.property i⟩
  have hf : Function.Injective f := by
    intro lam lam' h
    apply Subtype.ext
    apply (Pi.basisFun ℂ (Fin 4)).ext
    intro i
    simpa only [Pi.basisFun_apply] using congrArg Subtype.val (congrFun h i)
  exact Set.finite_coe_iff.mpr (Finite.of_injective f hf)

/-- The exact simple-root and two-eigenvector data at the fixed linear value. -/
def simpleLinearData (T : Tensor3 ℂ 4 4 4) (lam : AssemblyVector →ₗ[ℂ] ℂ)
    (c : AssemblyVector) : Prop :=
  (assemblyCombination T c).charpoly.derivative.eval (lam c) ≠ 0 ∧
    ∃ (θ : ℂ) (eν eθ : AssemblyVector), θ ≠ lam c ∧ eν ≠ 0 ∧ eθ ≠ 0 ∧
      (assemblyCombination T c).mulVec eν = lam c • eν ∧
      (assemblyCombination T c).mulVec eθ = θ • eθ ∧
      ∀ d, (assemblyCombination T d).mulVec eν ∈ Submodule.span ℂ {eν, eθ}

def universalMatrix (T : Tensor3 ℂ 4 4 4) :
    Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) ℂ) :=
  ∑ k : Fin 4, (MvPolynomial.X k : MvPolynomial (Fin 4) ℂ) •
    (T k).map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 4) ℂ)

private theorem universalMatrix_eval (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector) :
    (universalMatrix T).map (MvPolynomial.eval c) = assemblyCombination T c := by
  ext i j
  simp [universalMatrix, assemblyCombination, Matrix.sum_apply, Matrix.smul_apply]

/-- A coefficient polynomial testing simplicity at the chosen linear value. -/
def simplicityPolynomial (T : Tensor3 ℂ 4 4 4) (lam : AssemblyVector →ₗ[ℂ] ℂ) :
    MvPolynomial (Fin 4) ℂ :=
  (universalMatrix T).charpoly.derivative.eval (step3LinearPolynomial lam)

theorem simplicityPolynomial_eval (T : Tensor3 ℂ 4 4 4)
    (lam : AssemblyVector →ₗ[ℂ] ℂ) (c : AssemblyVector) :
    MvPolynomial.eval c (simplicityPolynomial T lam) =
      (assemblyCombination T c).charpoly.derivative.eval (lam c) := by
  unfold simplicityPolynomial
  rw [← Polynomial.eval_map_apply, ← Polynomial.derivative_map,
    ← Matrix.charpoly_map, universalMatrix_eval, step3_linear_polynomial_eval]

/-- Centering identifies the eigenvector incidence with the existing moving
quadratic encoding; the other root is shifted by the same scalar. -/
theorem simpleLinearData_iff_centered (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (lam : AssemblyVector →ₗ[ℂ] ℂ) (c : AssemblyVector) :
    simpleLinearData T lam c ↔
      (assemblyCombination T c).charpoly.derivative.eval (lam c) ≠ 0 ∧
        MovingQuadraticEncoding.movingEigenlines T (c - lam c • Pi.single 0 1) := by
  have hc : assemblyCombination T (c - lam c • Pi.single 0 1) =
      assemblyCombination T c - lam c • (1 : AssemblyMatrix) := by
    simp [assemblyCombination, sub_smul, Finset.sum_sub_distrib, Pi.single_apply, hT]
  simp only [simpleLinearData, MovingQuadraticEncoding.movingEigenlines, hc,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  constructor
  · rintro ⟨hs, θ, e, f, hθ, he, hf, hMe, hMf, hspan⟩
    exact ⟨hs, e, f, θ - lam c, he, hf, sub_ne_zero.mpr hθ,
      by rw [hMe, sub_self], by rw [hMf, sub_smul], hspan⟩
  · rintro ⟨hs, e, f, δ, he, hf, hδ, hMe, hMf, hspan⟩
    refine ⟨hs, δ + lam c, e, f, ?_, he, hf, sub_eq_zero.mp hMe, ?_, hspan⟩
    · intro h
      exact hδ (add_right_cancel (h.trans (zero_add _).symm))
    · rw [add_smul]
      exact sub_eq_iff_eq_add.mp hMf

/-- The simple linear branch is constructible in the four coefficient
coordinates. The eigenvector witnesses are eliminated by the existing
moving quadratic encoding after a linear change of coefficients. -/
theorem simpleLinearData_definable (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (lam : AssemblyVector →ₗ[ℂ] ℂ) : Definable (Fin 4) (simpleLinearData T lam) := by
  let f : AssemblyVector →ₗ[ℂ] AssemblyVector :=
    LinearMap.id - lam.smulRight (Pi.single 0 1)
  have hEval (p : MvPolynomial (Fin 4) ℂ) :
      Polynomial (fun c ↦ MvPolynomial.eval (f c) p) :=
    ⟨step3PolynomialPullback f p, step3_polynomial_pullback_eval f p⟩
  obtain ⟨S, hS⟩ := MovingQuadraticEncoding.movingEigenlines_polynomial_description T
  have hB (B : S) : Definable (Fin 4) (fun c ↦
      (∀ i, MvPolynomial.eval (f c) (B.val.g i) = 0) ∧
        MvPolynomial.eval (f c) B.val.f ≠ 0) :=
    (Definable.all fun i ↦ Definable.eq (hEval (B.val.g i)) (Polynomial.const 0)).and
      ((Definable.eq (hEval B.val.f) (Polynomial.const 0)).neg)
  have hinc : Definable (Fin 4) (fun c ↦
      MovingQuadraticEncoding.movingEigenlines T (c - lam c • Pi.single 0 1)) := by
    apply (Definable.any hB).congr
    intro c
    simpa only [Subtype.exists, exists_prop, f, LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.smulRight_apply] using (hS (f c)).symm
  have hs : Definable (Fin 4) (fun c ↦
      (assemblyCombination T c).charpoly.derivative.eval (lam c) ≠ 0) :=
    (Definable.eq ⟨simplicityPolynomial T lam, simplicityPolynomial_eval T lam⟩
      (Polynomial.const 0)).neg
  exact (hs.and hinc).congr fun c ↦ (simpleLinearData_iff_centered T hT lam c).symm

/-- Spectral constructibility with the exact complex-point semantics. -/
theorem simpleLinearData_constructible (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (lam : AssemblyVector →ₗ[ℂ] ℂ) :
    ∃ s : Set (PrimeSpectrum (MvPolynomial (Fin 4) ℂ)), IsConstructible s ∧
      ∀ c : AssemblyVector,
        MvPolynomial.pointToPoint (k := ℂ) c ∈ s ↔ simpleLinearData T lam c :=
  simpleLinearData_definable T hT lam

/-- A nonzero coefficient polynomial defines a nonempty principal open. -/
theorem exists_eval_ne_zero (p : MvPolynomial (Fin 4) ℂ) (hp : p ≠ 0) :
    ∃ c : AssemblyVector, MvPolynomial.eval c p ≠ 0 := by
  by_contra! h
  exact hp (MvPolynomial.funext fun c ↦ by simpa only [map_zero] using h c)

/-- A constructible coefficient locus containing no nonempty principal open
is annihilated by a nonzero polynomial. Each basic piece either has a
nonzero defining equation, or is itself a principal open. -/
theorem constructible_annihilator (P : AssemblyVector → Prop)
    (hP : Definable (Fin 4) P) (hnot : ¬ Step3GeneralOn Set.univ P) :
    ∃ p : MvPolynomial (Fin 4) ℂ, p ≠ 0 ∧
      ∀ c, P c → MvPolynomial.eval c p = 0 := by
  classical
  obtain ⟨s, hs, hsem⟩ := hP
  obtain ⟨S, hS⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hs
  have hsem' (c : AssemblyVector) : P c ↔
      ∃ B : S, MvPolynomial.pointToPoint (k := ℂ) c ∈ B.val.toSet := by
    simpa only [← hS, PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion,
      Subtype.exists, exists_prop] using (hsem c).symm
  have hB (B : S) : ∃ p : MvPolynomial (Fin 4) ℂ, p ≠ 0 ∧
      ∀ c, MvPolynomial.pointToPoint (k := ℂ) c ∈ B.val.toSet →
        MvPolynomial.eval c p = 0 := by
    by_cases hg : ∀ i, B.val.g i = 0
    · by_cases hf : B.val.f = 0
      · refine ⟨1, one_ne_zero, ?_⟩
        intro c hc
        exact False.elim (((Step3Closure.MovingProjection.mem_basic_iff B.val c).mp
          hc).2 (by rw [hf, map_zero]))
      · obtain ⟨c₀, hc₀⟩ := exists_eval_ne_zero B.val.f hf
        exact False.elim (hnot ⟨B.val.f, ⟨c₀, Set.mem_univ _, hc₀⟩,
          fun c _ hc ↦ (hsem' c).mpr ⟨B,
            (Step3Closure.MovingProjection.mem_basic_iff B.val c).mpr
              ⟨fun i ↦ by rw [hg i, map_zero], hc⟩⟩⟩)
    · obtain ⟨i, hi⟩ := not_forall.mp hg
      exact ⟨B.val.g i, hi, fun c hc ↦
        ((Step3Closure.MovingProjection.mem_basic_iff B.val c).mp hc).1 i⟩
  choose p hp hzero using hB
  refine ⟨∏ B : S, p B, Finset.prod_ne_zero_iff.mpr (fun B _ ↦ hp B), ?_⟩
  intro c hc
  obtain ⟨B, hB⟩ := (hsem' c).mp hc
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ B) (hzero B c hB)

/-- Finite-choice reduction for the simple linear branch. Once the
fixed-linear-value theorem is supplied, absence of an invariant plane
excludes every normalized linear branch simultaneously on one principal
open. Standing hypotheses, cyclicity and the repeated factor can be
specialized into `hclose`; this selection step only uses the identity slice. -/
theorem exclude_all_simple_linear_data (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (hnot : ¬ Step3InvariantPlane T)
    (hclose : ∀ lam, NormalizedLinearEigenvalue T lam →
      Step3GeneralOn Set.univ (simpleLinearData T lam) → Step3InvariantPlane T) :
    ∃ p : MvPolynomial (Fin 4) ℂ, p ≠ 0 ∧
      ∀ c, MvPolynomial.eval c p ≠ 0 →
        ∀ lam, NormalizedLinearEigenvalue T lam → ¬ simpleLinearData T lam c := by
  classical
  let L := {lam // NormalizedLinearEigenvalue T lam}
  have : Finite L := (finite_normalizedLinearEigenvalues T).to_subtype
  let : Fintype L := Fintype.ofFinite L
  have hL (lam : L) : ∃ p : MvPolynomial (Fin 4) ℂ, p ≠ 0 ∧
      ∀ c, simpleLinearData T lam.val c → MvPolynomial.eval c p = 0 :=
    constructible_annihilator _ (simpleLinearData_definable T hT lam.val)
      (fun hgen ↦ hnot (hclose lam.val lam.property hgen))
  choose p hp hzero using hL
  refine ⟨∏ lam : L, p lam, Finset.prod_ne_zero_iff.mpr (fun lam _ ↦ hp lam), ?_⟩
  intro c hc lam hlam hdata
  apply hc
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨lam, hlam⟩ : L))
    (hzero ⟨lam, hlam⟩ c hdata)

/-- The simultaneous exclusion is a nonempty principal open, in precisely
the shared coefficient-general interface. -/
theorem general_no_simple_linear_data (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (hnot : ¬ Step3InvariantPlane T)
    (hclose : ∀ lam, NormalizedLinearEigenvalue T lam →
      Step3GeneralOn Set.univ (simpleLinearData T lam) → Step3InvariantPlane T) :
    Step3GeneralOn Set.univ (fun c ↦
      ∀ lam, NormalizedLinearEigenvalue T lam → ¬ simpleLinearData T lam c) := by
  obtain ⟨p, hp, havoid⟩ := exclude_all_simple_linear_data T hT hnot hclose
  obtain ⟨c, hc⟩ := exists_eval_ne_zero p hp
  exact ⟨p, ⟨c, Set.mem_univ _, hc⟩, fun c _ hc ↦ havoid c hc⟩

/-- Step 3's ambient interface. The geometric fixed-branch theorem remains
an explicit conditional input; this lemma performs only finite selection
and constructible open avoidance, with no kernel-plane construction. -/
theorem exclude_simple_linear_branch (T : Tensor3 ℂ 4 4 4)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hT : AssemblyStanding T)
    (hcyc : ∃ c, AssemblyCyclic (assemblyCombination T c))
    (hf : Step3RepeatedFactor T ell) (hnot : ¬ Step3InvariantPlane T)
    (hclose : AssemblyStanding T →
      (∃ c, AssemblyCyclic (assemblyCombination T c)) → Step3RepeatedFactor T ell →
      ∀ lam, NormalizedLinearEigenvalue T lam →
        Step3GeneralOn Set.univ (simpleLinearData T lam) → Step3InvariantPlane T) :
    Step3GeneralOn Set.univ (fun c ↦
      ∀ lam, NormalizedLinearEigenvalue T lam → ¬ simpleLinearData T lam c) :=
  general_no_simple_linear_data T hT.1 hnot (hclose hT hcyc hf)

end Maxrank444.MovingLinearSelection
