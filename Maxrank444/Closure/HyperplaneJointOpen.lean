module

public import Maxrank444.Closure.HyperplanePersistence
public import Maxrank444.Closure.MovingSelection

/-!
# Uniform restriction tests on principal opens

Finite eigenline selection can preserve a rank-two witness at every point of
a smaller symmetrizer-fibre open. This is stronger than retaining one point.
Passing from these fibre opens to one joint open as the cyclic slice varies
requires a polynomial description of the projected bad locus.

All helpers in this file live in `Maxrank444.HyperplaneJointOpen`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.HyperplaneJointOpen

open scoped BigOperators
open HyperplanePersistence
open Step3Closure.MovingSelection

/-- Remove all indices having a nonzero polynomial test simultaneously.
The arbitrary witness predicate is retained at every point of the refinement;
in particular it may include the exact rank-two and kernel conditions. -/
theorem finite_cover_refinement {ι I J : Type*} [Fintype I]
    (q : MvPolynomial ι ℂ) (hq : q ≠ 0)
    (p : I → J → MvPolynomial ι ℂ) (W : I → (ι → ℂ) → Prop)
    (hcover : ∀ x, MvPolynomial.eval x q ≠ 0 → ∃ i, W i x)
    (hzero : ∀ i x, W i x → ∀ j, MvPolynomial.eval x (p i j) = 0) :
    ∃ r : MvPolynomial ι ℂ, r ≠ 0 ∧ ∀ x, MvPolynomial.eval x r ≠ 0 →
      MvPolynomial.eval x q ≠ 0 ∧ ∃ i, (∀ j, p i j = 0) ∧ W i x := by
  classical
  let B := {i : I // ¬ ∀ j, p i j = 0}
  have hb : ∀ i : B, ∃ j, p i.val j ≠ 0 := by
    intro i
    exact not_forall.mp i.property
  choose j hj using hb
  refine ⟨q * ∏ i : B, p i.val (j i),
    mul_ne_zero hq (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hj i)), ?_⟩
  intro x hx
  have hx' : MvPolynomial.eval x q ≠ 0 ∧
      ∀ i : B, MvPolynomial.eval x (p i.val (j i)) ≠ 0 := by
    simpa only [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
      Finset.mem_univ, forall_true_left] using hx
  exact ⟨hx'.1, (hcover x hx'.1).elim fun i hi ↦
    ⟨i, Classical.byContradiction (fun hn ↦
      hx'.2 ⟨i, hn⟩ (hzero i x hi (j ⟨i, hn⟩))), hi⟩⟩

/-- A finite cover by restriction tests refines to a single open on which
every point has a witness with an identity on the entire symmetrizer space.
The selected index can still depend on the point. -/
theorem finite_restriction_refinement {ι I : Type*} [Fintype ι] [Fintype I]
    (M A B : AssemblyMatrix) (E : I → Matrix (Fin 4) (Fin 3) ℂ)
    (σ : (ι → ℂ) →ₗ[ℂ] AssemblyMatrix)
    (hσ : ∀ τ, Step3Symmetrizer M τ → ∃ x, σ x = τ)
    (q : MvPolynomial ι ℂ) (hq : q ≠ 0) (W : I → (ι → ℂ) → Prop)
    (hcover : ∀ x, MvPolynomial.eval x q ≠ 0 → ∃ i, W i x)
    (hzero : ∀ i x, W i x → ∀ j k,
      step3Restriction (E i) (σ x) A j * step3Restriction (E i) (σ x) B k =
        step3Restriction (E i) (σ x) A k * step3Restriction (E i) (σ x) B j) :
    ∃ r : MvPolynomial ι ℂ, r ≠ 0 ∧ ∀ x, MvPolynomial.eval x r ≠ 0 →
      MvPolynomial.eval x q ≠ 0 ∧ ∃ i,
        Step3RestrictionTest M A B (E i) ∧ W i x := by
  exact (finite_cover_refinement q hq (fun i ↦ minorPolynomial σ (E i) A B) W
    hcover (fun i x hx jk ↦ by rw [minorPolynomial_eval, hzero i x hx, sub_self])).elim
    fun r hr ↦ ⟨r, hr.1, fun x hx ↦ (hr.2 x hx).elim fun hq hi ↦
      ⟨hq, hi.elim fun i h ↦
        ⟨i, restrictionTest_of_minorPolynomial_zero M A B (E i) σ hσ h.1, h.2⟩⟩⟩

/-- The uniform finite refinement retains genuine rank-two roots at every
point. The identity and root always concern the same hyperplane. -/
theorem finite_root_refinement {ι I : Type*} [Fintype ι] [Fintype I]
    (M A B : AssemblyMatrix) (ρ : I → AssemblyVector)
    (E : I → Matrix (Fin 4) (Fin 3) ℂ)
    (hρ : ∀ i, ρ i ≠ 0) (hE : ∀ i y, ρ i ⬝ᵥ (E i).mulVec y = 0)
    (σ : (ι → ℂ) →ₗ[ℂ] AssemblyMatrix)
    (hsym : ∀ x, (σ x).transpose = σ x)
    (hσ : ∀ τ, Step3Symmetrizer M τ → ∃ x, σ x = τ)
    (q : MvPolynomial ι ℂ) (hq : q ≠ 0)
    (hcover : ∀ x, MvPolynomial.eval x q ≠ 0 → ∃ i, ∃ s t : ℂ,
      (s ≠ 0 ∨ t ≠ 0) ∧ (assemblySkewFor (σ x) (s • A + t • B)).rank = 2 ∧
      ∀ z, (assemblySkewFor (σ x) (s • A + t • B)).mulVec z = 0 → ρ i ⬝ᵥ z = 0) :
    ∃ r : MvPolynomial ι ℂ, r ≠ 0 ∧ ∀ x, MvPolynomial.eval x r ≠ 0 →
      MvPolynomial.eval x q ≠ 0 ∧ ∃ i, Step3RestrictionTest M A B (E i) ∧
        ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧
          (assemblySkewFor (σ x) (s • A + t • B)).rank = 2 ∧
          ∀ z, (assemblySkewFor (σ x) (s • A + t • B)).mulVec z = 0 →
            ρ i ⬝ᵥ z = 0 := by
  apply finite_restriction_refinement M A B E σ hσ q hq _ hcover
  exact fun i x hx j k ↦ hx.elim fun s hs ↦ hs.elim fun t ht ↦
    minors_of_relation _ _ s t ht.1 (by
      have hz : step3MemberRestrictionLinear (E i) (σ x) (s • A + t • B) = 0 :=
        restriction_zero_of_root (σ x) (s • A + t • B) (hsym x)
          (ρ i) (hρ i) (E i) (hE i) ht.2.1 ht.2.2
      rw [map_add, map_smul, map_smul] at hz
      exact hz) j k

/-- Uniform finite-eigenline selection on a fixed cyclic fibre. No choice of
one eigenline for all points is asserted: at each point the selected line
has both an all-symmetrizer restriction identity and an actual rank-two root. -/
theorem eigen_hyperplane_refinement {ι : Type*} [Fintype ι]
    (M A B : AssemblyMatrix) (v : AssemblyVector) (hv : AssemblyCyclicVector M v)
    (σ : (ι → ℂ) →ₗ[ℂ] AssemblyMatrix)
    (hsym : ∀ x, (σ x).transpose = σ x)
    (hσ : ∀ τ, Step3Symmetrizer M τ → ∃ x, σ x = τ)
    (q : MvPolynomial ι ℂ) (hq : q ≠ 0)
    (hcover : ∀ x, MvPolynomial.eval x q ≠ 0 →
      ∃ (s t : ℂ) (ρ : AssemblyVector) (θ : ℂ), (s ≠ 0 ∨ t ≠ 0) ∧ ρ ≠ 0 ∧
        Matrix.vecMul ρ M = θ • ρ ∧
        (assemblySkewFor (σ x) (s • A + t • B)).rank = 2 ∧
        ∀ z, (assemblySkewFor (σ x) (s • A + t • B)).mulVec z = 0 → ρ ⬝ᵥ z = 0) :
    ∃ p : MvPolynomial ι ℂ, p ≠ 0 ∧ ∀ x, MvPolynomial.eval x p ≠ 0 →
      MvPolynomial.eval x q ≠ 0 ∧
      ∃ (ρ : AssemblyVector) (θ : ℂ) (E : Matrix (Fin 4) (Fin 3) ℂ),
        ρ ≠ 0 ∧ Matrix.vecMul ρ M = θ • ρ ∧
        (∀ z, (∃ y, E.mulVec y = z) ↔ ρ ⬝ᵥ z = 0) ∧
        Step3RestrictionTest M A B E ∧
        ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧
          (assemblySkewFor (σ x) (s • A + t • B)).rank = 2 ∧
          ∀ z, (assemblySkewFor (σ x) (s • A + t • B)).mulVec z = 0 → ρ ⬝ᵥ z = 0 := by
  exact
    let f : Module.End ℂ AssemblyVector := M.vecMulLinear
    let r := fun θ : f.Eigenvalues ↦ Classical.choose
      (Module.End.HasEigenvalue.exists_hasEigenvector (f := f) (μ := θ.val) θ.property)
    let hr := fun θ : f.Eigenvalues ↦ Classical.choose_spec
      (Module.End.HasEigenvalue.exists_hasEigenvector (f := f) (μ := θ.val) θ.property)
    let E := fun θ : f.Eigenvalues ↦ Classical.choose (hyperplane_frame (r θ) (hr θ).2)
    let hE := fun θ : f.Eigenvalues ↦ Classical.choose_spec
      (hyperplane_frame (r θ) (hr θ).2)
    let hc := fun x hx ↦ (hcover x hx).elim fun s hs ↦ hs.elim fun t ht ↦
      ht.elim fun ρ hρ ↦ hρ.elim fun θ hθ ↦
        let i : f.Eigenvalues := ⟨θ, Module.End.hasEigenvalue_of_hasEigenvector
          (show f.HasEigenvector θ ρ from
            ⟨Module.End.mem_eigenspace_iff.mpr hθ.2.2.1, hθ.2.1⟩)⟩
        ⟨i, s, t, hθ.1, hθ.2.2.2.1, fun z hz ↦
          step3_eigenrow_kernel hv (hr i).apply_eq_smul hθ.2.2.1 hθ.2.1
            (hθ.2.2.2.2 z hz)⟩
    (finite_root_refinement M A B r E (fun i ↦ (hr i).2)
      (fun i y ↦ (hE i _).mp ⟨y, rfl⟩) σ hsym hσ q hq hc).elim fun p hp ↦
        ⟨p, hp.1, fun x hx ↦ (hp.2 x hx).elim fun hq hi ↦
          ⟨hq, hi.elim fun i h ↦
            ⟨r i, i.val, E i, (hr i).2, (hr i).apply_eq_smul, hE i, h.1, h.2⟩⟩⟩

/-- Restricted data exist at every point of a nonempty principal open in
the full symmetrizer fibre. Admissibility and the original domain polynomial
are retained. The coefficient vector `c` is still fixed in this theorem. -/
theorem restrictedData_on_fibre_open (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector)
    (hT : AssemblyStanding T) (hcyc : AssemblyCyclic (assemblyCombination T c))
    (p : MvPolynomial (Fin (Module.finrank ℂ
      (step3SymmetrizerSpace (assemblyCombination T c)))) ℂ) (hp : p ≠ 0)
    (hinput : ∀ x, MvPolynomial.eval x p ≠ 0 →
      AssemblyCyclicData T c (symmetrizerCoordinates (assemblyCombination T c) x) ∧
        Step3HyperplaneRoot T c (symmetrizerCoordinates (assemblyCombination T c) x)) :
    ∃ q : MvPolynomial (Fin (Module.finrank ℂ
      (step3SymmetrizerSpace (assemblyCombination T c)))) ℂ,
      q ≠ 0 ∧ ∀ x, MvPolynomial.eval x q ≠ 0 →
        MvPolynomial.eval x p ≠ 0 ∧
        AssemblyCyclicData T c (symmetrizerCoordinates (assemblyCombination T c) x) ∧
        Nonempty (Step3RestrictedData T c
          (symmetrizerCoordinates (assemblyCombination T c) x)) := by
  exact
    let ⟨a, b, hframe, hspan⟩ := complement_frame T c hT hcyc
    let ⟨v, hv⟩ := hcyc
    let M := assemblyCombination T c
    let σ := symmetrizerCoordinates M
    let hcover := fun x hx ↦
      root_in_complement T c a b (σ x) (hinput x hx).1 hspan (hinput x hx).2
    (eigen_hyperplane_refinement M (assemblyCombination T a) (assemblyCombination T b)
      v hv σ (fun x ↦ (symmetrizerCoordinates_mem M x).1)
      (symmetrizerCoordinates_surjective M) p hp hcover).elim fun q hq ↦
        ⟨q, hq.1, fun x hx ↦ (hq.2 x hx).elim fun hp h ↦
          ⟨hp, (hinput x hp).1, h.elim fun ρ hρ ↦ hρ.elim fun θ hθ ↦
            hθ.elim fun E hE ↦ ⟨{
              a := a
              b := b
              θ := θ
              ρ := ρ
              E := E
              rho_ne := hE.1
              eigenrow := hE.2.1
              hyperplane := hE.2.2.1
              frame := hframe
              test := hE.2.2.2.1
              root := hE.2.2.2.2
            }⟩⟩⟩

/-- Restrict a joint basic open to any fibre in which it has an admissible
point. The determinant factor retains invertibility everywhere on the fibre
open, while the coordinates still describe all symmetrizers. -/
theorem fibre_domain {T : Tensor3 ℂ 4 4 4} (q : Coeff)
    (c : AssemblyVector) (ω : AssemblyMatrix) (h : basicOpen T q c ω) :
    ∃ p : MvPolynomial (Fin (Module.finrank ℂ
      (step3SymmetrizerSpace (assemblyCombination T c)))) ℂ,
      p ≠ 0 ∧ ∀ x, MvPolynomial.eval x p ≠ 0 →
        basicOpen T q c (symmetrizerCoordinates (assemblyCombination T c) x) := by
  exact
    let M := assemblyCombination T c
    let σ := symmetrizerCoordinates M
    let ⟨x₀, hx₀⟩ := symmetrizerCoordinates_surjective M ω ⟨h.1.2.1, h.1.2.2.2⟩
    let p := fibrePolynomial c σ q * Matrix.det (Matrix.of (matrixPolynomial σ))
    let he : ∀ x, MvPolynomial.eval x p = evaluate q c (σ x) * (σ x).det :=
      fun x ↦ by
        simp only [p, map_mul, fibrePolynomial_eval, matrixPolynomial_det_eval, evaluate,
          coordinates]
    let hp₀ : MvPolynomial.eval x₀ p ≠ 0 := by
      rw [he, hx₀]
      exact mul_ne_zero h.2 h.1.2.2.1
    ⟨p, (fun hp ↦ hp₀ (by rw [hp, map_zero])), fun x hx ↦
      let hn := mul_ne_zero_iff.mp ((he x) ▸ hx)
      let hm := symmetrizerCoordinates_mem M x
      ⟨⟨h.1.1, hm.1, hn.2, hm.2⟩, hn.1⟩⟩

/-- Every coefficient fibre met by the given obstruction open contains a
nonempty fibre open of restricted data. This quantifies over `c`, but the
polynomial witness is allowed to depend on `c`. -/
theorem restrictedData_on_every_fibre {T : Tensor3 ℂ 4 4 4}
    (hT : AssemblyStanding T) (q : Coeff)
    (hroot : ∀ c ω, basicOpen T q c ω → Step3HyperplaneRoot T c ω)
    (c : AssemblyVector) (ω : AssemblyMatrix) (h : basicOpen T q c ω) :
    ∃ p : MvPolynomial (Fin (Module.finrank ℂ
      (step3SymmetrizerSpace (assemblyCombination T c)))) ℂ,
      p ≠ 0 ∧ ∀ x, MvPolynomial.eval x p ≠ 0 →
        basicOpen T q c (symmetrizerCoordinates (assemblyCombination T c) x) ∧
        Nonempty (Step3RestrictedData T c
          (symmetrizerCoordinates (assemblyCombination T c) x)) := by
  exact (fibre_domain q c ω h).elim fun p hp ↦
    (restrictedData_on_fibre_open T c hT h.1.1 p hp.1
      (fun x hx ↦ ⟨(hp.2 x hx).1,
        hroot c (symmetrizerCoordinates (assemblyCombination T c) x) (hp.2 x hx)⟩)).elim
      fun r hr ↦ ⟨r, hr.1, fun x hx ↦
        ⟨hp.2 x (hr.2 x hx).1, (hr.2 x hx).2.2⟩⟩

/-- Every nonempty joint basic open on which obstructed roots exist contains
an actual restricted datum in that same open. This is the density statement
needed for constructibility descent, with the domain polynomial retained. -/
theorem restrictedData_in_basicOpen {T : Tensor3 ℂ 4 4 4}
    (hT : AssemblyStanding T) (q : Coeff) (hq : ∃ c ω, basicOpen T q c ω)
    (hroot : ∀ c ω, basicOpen T q c ω → Step3HyperplaneRoot T c ω) :
    ∃ c ω, basicOpen T q c ω ∧ Nonempty (Step3RestrictedData T c ω) := by
  exact hq.elim fun c hc ↦ hc.elim fun ω hω ↦
    (restrictedData_on_every_fibre hT q hroot c ω hω).elim fun p hp ↦
      (exists_eval_ne_zero p hp.1).elim fun x hx ↦
        ⟨c, symmetrizerCoordinates (assemblyCombination T c) x, hp.2 x hx⟩

/-- The projected bad locus contains no nonempty joint basic open inside
the obstruction domain. Together with a finite polynomial description of
that locus, `MovingSelection.avoid_of_description` would give the required
joint open. Such a description is not inferred from the fibre refinements. -/
theorem bad_locus_not_general {T : Tensor3 ℂ 4 4 4}
    (hT : AssemblyStanding T) (q : Coeff)
    (hroot : ∀ c ω, basicOpen T q c ω → Step3HyperplaneRoot T c ω) :
    ¬ AssemblyGeneral T (fun c ω ↦
      basicOpen T q c ω ∧ ¬ Nonempty (Step3RestrictedData T c ω)) := by
  exact fun h ↦ h.elim fun r hr ↦
    (restrictedData_in_basicOpen hT r hr.1
      (fun c ω hc ↦ hroot c ω (hr.2 c ω hc.1 hc.2).1)).elim fun c hc ↦
        hc.elim fun ω hω ↦ (hr.2 c ω hω.1.1 hω.1.2).2 hω.2

end Maxrank444.HyperplaneJointOpen
