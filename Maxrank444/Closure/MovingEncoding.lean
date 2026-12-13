module

public import Maxrank444.Closure.MovingProjection

/-!
# Constructible encoding for moving-member selection

All quantifiers below range over finite tuples of complex numbers. In particular,
the symmetrizer quantifier includes singular forms, as required by the restriction
test in §1 of `docs/research/step3_final_closure.md`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step3Closure.MovingEncoding

open MovingSelection Topology
open scoped BigOperators

/-- A scalar function given by a polynomial in the indicated coordinates. -/
def Polynomial {σ : Type*} (f : (σ → ℂ) → ℂ) : Prop :=
  ∃ p : MvPolynomial σ ℂ, ∀ x, MvPolynomial.eval x p = f x

theorem Polynomial.const {σ : Type*} (a : ℂ) : Polynomial (fun _ : σ → ℂ ↦ a) :=
  ⟨MvPolynomial.C a, fun _ ↦ MvPolynomial.eval_C a⟩

theorem Polynomial.coord {σ : Type*} (i : σ) : Polynomial (fun x : σ → ℂ ↦ x i) :=
  ⟨MvPolynomial.X i, fun _ ↦ MvPolynomial.eval_X i⟩

theorem Polynomial.add {σ : Type*} {f g : (σ → ℂ) → ℂ}
    (hf : Polynomial f) (hg : Polynomial g) : Polynomial (fun x ↦ f x + g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun x ↦ by simp only [map_add, hp, hq]⟩

theorem Polynomial.sub {σ : Type*} {f g : (σ → ℂ) → ℂ}
    (hf : Polynomial f) (hg : Polynomial g) : Polynomial (fun x ↦ f x - g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p - q, fun x ↦ by simp only [map_sub, hp, hq]⟩

theorem Polynomial.mul {σ : Type*} {f g : (σ → ℂ) → ℂ}
    (hf : Polynomial f) (hg : Polynomial g) : Polynomial (fun x ↦ f x * g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun x ↦ by simp only [map_mul, hp, hq]⟩

theorem Polynomial.sum {σ ι : Type*} (s : Finset ι) {f : ι → (σ → ℂ) → ℂ}
    (hf : ∀ i ∈ s, Polynomial (f i)) : Polynomial (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  choose p hp using fun i : s ↦ hf i i.property
  refine ⟨∑ i : s, p i, fun x ↦ ?_⟩
  simp only [map_sum, hp]
  exact Finset.sum_attach s (fun i ↦ f i x)

theorem Polynomial.rename {σ τ : Type*} {f : (σ → ℂ) → ℂ}
    (hf : Polynomial f) (r : σ → τ) : Polynomial (fun x ↦ f (x ∘ r)) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨MvPolynomial.rename r p, fun x ↦ by
    rw [MvPolynomial.eval_rename]
    exact hp (x ∘ r)⟩

/-- A predicate which is the complex-point interpretation of a constructible set. -/
def Definable (σ : Type*) (P : (σ → ℂ) → Prop) : Prop :=
  ∃ s : Set (PrimeSpectrum (MvPolynomial σ ℂ)), IsConstructible s ∧
    ∀ x, MvPolynomial.pointToPoint (k := ℂ) x ∈ s ↔ P x

theorem Definable.const {σ : Type*} (P : Prop) : Definable σ (fun _ ↦ P) := by
  classical
  by_cases h : P
  · exact ⟨Set.univ, .univ, fun _ ↦ by simp only [Set.mem_univ, h]⟩
  · exact ⟨∅, .empty, fun _ ↦ by simp only [Set.mem_empty_iff_false, h]⟩

theorem Definable.congr {σ : Type*} {P Q : (σ → ℂ) → Prop}
    (h : Definable σ P) (hPQ : ∀ x, P x ↔ Q x) : Definable σ Q := by
  obtain ⟨s, hs, hP⟩ := h
  exact ⟨s, hs, fun x ↦ (hP x).trans (hPQ x)⟩

theorem Definable.eq {σ : Type*} {f g : (σ → ℂ) → ℂ}
    (hf : Polynomial f) (hg : Polynomial g) : Definable σ (fun x ↦ f x = g x) := by
  obtain ⟨p, hp⟩ := hf.sub hg
  let B : PrimeSpectrum.BasicConstructibleSetData (MvPolynomial σ ℂ) :=
    { f := 1, n := 1, g := fun _ ↦ p }
  have hB : IsConstructible B.toSet := by
    simpa [PrimeSpectrum.ConstructibleSetData.toSet] using
      (show PrimeSpectrum.ConstructibleSetData (MvPolynomial σ ℂ) from {B}).isConstructible_toSet
  refine ⟨B.toSet, hB, fun x ↦ ?_⟩
  simpa [B, hp, sub_eq_zero] using MovingProjection.mem_basic_iff B x

theorem Definable.neg {σ : Type*} {P : (σ → ℂ) → Prop}
    (h : Definable σ P) : Definable σ (fun x ↦ ¬ P x) := by
  obtain ⟨s, hs, hP⟩ := h
  exact ⟨sᶜ, hs.compl, fun x ↦ by simp only [Set.mem_compl_iff, hP]⟩

theorem Definable.and {σ : Type*} {P Q : (σ → ℂ) → Prop}
    (hP : Definable σ P) (hQ : Definable σ Q) : Definable σ (fun x ↦ P x ∧ Q x) := by
  obtain ⟨s, hs, hP⟩ := hP
  obtain ⟨t, ht, hQ⟩ := hQ
  exact ⟨s ∩ t, hs.inter ht, fun x ↦ by simp only [Set.mem_inter_iff, hP, hQ]⟩

theorem Definable.or {σ : Type*} {P Q : (σ → ℂ) → Prop}
    (hP : Definable σ P) (hQ : Definable σ Q) : Definable σ (fun x ↦ P x ∨ Q x) := by
  obtain ⟨s, hs, hP⟩ := hP
  obtain ⟨t, ht, hQ⟩ := hQ
  exact ⟨s ∪ t, hs.union ht, fun x ↦ by simp only [Set.mem_union, hP, hQ]⟩

theorem Definable.imp {σ : Type*} {P Q : (σ → ℂ) → Prop}
    (hP : Definable σ P) (hQ : Definable σ Q) : Definable σ (fun x ↦ P x → Q x) :=
  (hP.neg.or hQ).congr fun _ ↦ by tauto

theorem Definable.iff {σ : Type*} {P Q : (σ → ℂ) → Prop}
    (hP : Definable σ P) (hQ : Definable σ Q) : Definable σ (fun x ↦ P x ↔ Q x) :=
  ((hP.imp hQ).and (hQ.imp hP)).congr fun _ ↦ ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.mp, h.mpr⟩⟩

theorem Definable.all {σ ι : Type*} [Finite ι] {P : ι → (σ → ℂ) → Prop}
    (hP : ∀ i, Definable σ (P i)) : Definable σ (fun x ↦ ∀ i, P i x) := by
  choose s hs hP using hP
  exact ⟨⋂ i, s i, IsConstructible.iInter hs, fun x ↦ by simp only [Set.mem_iInter, hP]⟩

theorem Definable.ex {σ τ : Type*} [Finite σ] [Finite τ]
    {P : (σ → ℂ) → (τ → ℂ) → Prop}
    (hP : Definable (σ ⊕ τ) (fun x ↦ P (x ∘ Sum.inl) (x ∘ Sum.inr))) :
    Definable σ (fun x ↦ ∃ y, P x y) := by
  obtain ⟨s, hs, hP⟩ := hP
  obtain ⟨t, ht, h⟩ := MovingProjection.exists_projection_constructible s hs
  exact ⟨t, ht, fun x ↦ by simp only [h, hP, Function.comp_def, Sum.elim_inl,
    Sum.elim_inr]⟩

theorem Definable.forall {σ τ : Type*} [Finite σ] [Finite τ]
    {P : (σ → ℂ) → (τ → ℂ) → Prop}
    (hP : Definable (σ ⊕ τ) (fun x ↦ P (x ∘ Sum.inl) (x ∘ Sum.inr))) :
    Definable σ (fun x ↦ ∀ y, P x y) := by
  obtain ⟨s, hs, hP⟩ := hP
  obtain ⟨t, ht, h⟩ := MovingProjection.forall_projection_constructible s hs
  exact ⟨t, ht, fun x ↦ by simp only [h, hP, Function.comp_def, Sum.elim_inl,
    Sum.elim_inr]⟩

theorem Definable.any {σ ι : Type*} [Finite ι] {P : ι → (σ → ℂ) → Prop}
    (hP : ∀ i, Definable σ (P i)) : Definable σ (fun x ↦ ∃ i, P i x) :=
  ((Definable.all fun i ↦ (hP i).neg).neg).congr fun _ ↦ Classical.not_forall_not

theorem Definable.eqVec {σ ι : Type*} [Finite ι] {f g : (σ → ℂ) → ι → ℂ}
    (hf : ∀ i, Polynomial (fun x ↦ f x i)) (hg : ∀ i, Polynomial (fun x ↦ g x i)) :
    Definable σ (fun x ↦ f x = g x) :=
  (Definable.all fun i ↦ Definable.eq (hf i) (hg i)).congr fun _ ↦ funext_iff.symm

theorem Definable.eqMatrix {σ ι κ : Type*} [Finite ι] [Finite κ]
    {f g : (σ → ℂ) → Matrix ι κ ℂ}
    (hf : ∀ i j, Polynomial (fun x ↦ f x i j))
    (hg : ∀ i j, Polynomial (fun x ↦ g x i j)) : Definable σ (fun x ↦ f x = g x) :=
  (Definable.all fun i ↦ Definable.eqVec (hf i) (hg i)).congr fun _ ↦ funext_iff.symm

theorem Polynomial.prod {σ ι : Type*} (s : Finset ι) {f : ι → (σ → ℂ) → ℂ}
    (hf : ∀ i ∈ s, Polynomial (f i)) : Polynomial (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  choose p hp using fun i : s ↦ hf i i.property
  refine ⟨∏ i : s, p i, fun x ↦ ?_⟩
  simp only [map_prod, hp]
  exact Finset.prod_attach s (fun i ↦ f i x)

theorem Polynomial.det {σ ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : (σ → ℂ) → Matrix ι ι ℂ} (hA : ∀ i j, Polynomial (fun x ↦ A x i j)) :
    Polynomial (fun x ↦ (A x).det) := by
  simp only [Matrix.det_apply']
  exact Polynomial.sum _ fun p _ ↦ (Polynomial.const _).mul
    (Polynomial.prod _ fun i _ ↦ hA _ _)

/-- The fixed rank-two normal form, with an arbitrary finite reindexing. -/
def rankTwoNormal (e : Fin 4 ≃ Fin 2 ⊕ Fin 2) : AssemblyMatrix :=
  (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ).submatrix e e

theorem rankTwoNormal_rank (e : Fin 4 ≃ Fin 2 ⊕ Fin 2) : (rankTwoNormal e).rank = 2 := by
  classical
  rw [rankTwoNormal, Matrix.rank_submatrix]
  have hD : (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) =
      Matrix.diagonal (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.fromBlocks, Matrix.diagonal, Matrix.one_apply]
  rw [hD, Matrix.rank_diagonal]
  let e' : {i : Fin 2 ⊕ Fin 2 // Sum.elim (fun _ ↦ (1 : ℂ)) (fun _ ↦ 0) i ≠ 0} ≃ Fin 2 :=
    { toFun := fun i ↦ match i with
        | ⟨Sum.inl j, _⟩ => j
        | ⟨Sum.inr _, h⟩ => False.elim (h rfl)
      invFun := fun j ↦ ⟨Sum.inl j, one_ne_zero⟩
      left_inv := fun i ↦ by
        rcases i with ⟨i | i, h⟩
        · rfl
        · exact False.elim (h rfl)
      right_inv := fun _ ↦ rfl }
  exact Fintype.card_congr e'

/-- Rank is encoded by polynomial factorization equations and two determinant
inequations. The finite choice of reindexing is a finite disjunction. -/
theorem rank_two_iff_normal (A : AssemblyMatrix) :
    A.rank = 2 ↔ ∃ V U : AssemblyMatrix, V.det ≠ 0 ∧ U.det ≠ 0 ∧
      ∃ e : Fin 4 ≃ Fin 2 ⊕ Fin 2, V * A * U = rankTwoNormal e := by
  constructor
  · intro h
    have hn := Matrix.exists_rank_normal_form A
    rw [h] at hn
    obtain ⟨V, U, e, hV, hU, he⟩ := hn
    exact ⟨V, U, (Matrix.isUnit_iff_isUnit_det V).mp hV |>.ne_zero,
      (Matrix.isUnit_iff_isUnit_det U).mp hU |>.ne_zero, e, he⟩
  · rintro ⟨V, U, hV, hU, e, he⟩
    have hr := congrArg Matrix.rank he
    simpa only [Matrix.rank_mul_eq_left_of_det_ne_zero U (V * A) hU,
      Matrix.rank_mul_eq_right_of_det_ne_zero V A hV, rankTwoNormal_rank] using hr

theorem Definable.exScalar {σ : Type*} [Finite σ]
    {P : (σ → ℂ) → ℂ → Prop}
    (hP : Definable (σ ⊕ Unit) (fun x ↦ P (x ∘ Sum.inl) (x (.inr ())))) :
    Definable σ (fun x ↦ ∃ a, P x a) :=
  (Definable.ex (τ := Unit) hP).congr fun _ ↦
    ⟨fun ⟨z, hz⟩ ↦ ⟨z (), hz⟩, fun ⟨a, ha⟩ ↦ ⟨fun _ ↦ a, ha⟩⟩

theorem Definable.exMatrix {σ ι κ : Type*} [Finite σ] [Finite ι] [Finite κ]
    {P : (σ → ℂ) → Matrix ι κ ℂ → Prop}
    (hP : Definable (σ ⊕ (ι × κ))
      (fun x ↦ P (x ∘ Sum.inl) (Matrix.of fun i j ↦ x (.inr (i, j))))) :
    Definable σ (fun x ↦ ∃ A, P x A) :=
  (Definable.ex (τ := ι × κ) hP).congr fun _ ↦
    ⟨fun ⟨z, hz⟩ ↦ ⟨fun i j ↦ z (i, j), hz⟩,
      fun ⟨A, hA⟩ ↦ ⟨fun ij ↦ A ij.1 ij.2, hA⟩⟩

theorem Definable.forallMatrix {σ ι κ : Type*} [Finite σ] [Finite ι] [Finite κ]
    {P : (σ → ℂ) → Matrix ι κ ℂ → Prop}
    (hP : Definable (σ ⊕ (ι × κ))
      (fun x ↦ P (x ∘ Sum.inl) (Matrix.of fun i j ↦ x (.inr (i, j))))) :
    Definable σ (fun x ↦ ∀ A, P x A) :=
  (Definable.forall (τ := ι × κ) hP).congr fun _ ↦
    ⟨fun h A ↦ h (fun ij ↦ A ij.1 ij.2), fun h z ↦ h (fun i j ↦ z (i, j))⟩

theorem Polynomial.vec3 {σ : Type*} {f g h : (σ → ℂ) → ℂ}
    (hf : Polynomial f) (hg : Polynomial g) (hh : Polynomial h) (i : Fin 3) :
    Polynomial (fun x ↦ ![f x, g x, h x] i) := by
  fin_cases i <;> assumption

theorem Polynomial.vec4 {σ : Type*} {f g h k : (σ → ℂ) → ℂ}
    (hf : Polynomial f) (hg : Polynomial g) (hh : Polynomial h) (hk : Polynomial k)
    (i : Fin 4) : Polynomial (fun x ↦ ![f x, g x, h x, k x] i) := by
  fin_cases i <;> assumption

theorem Polynomial.matrixVec4 {σ ι κ : Type*}
    {f g h k : (σ → ℂ) → Matrix ι κ ℂ}
    (hf : ∀ i j, Polynomial (fun x ↦ f x i j))
    (hg : ∀ i j, Polynomial (fun x ↦ g x i j))
    (hh : ∀ i j, Polynomial (fun x ↦ h x i j))
    (hk : ∀ i j, Polynomial (fun x ↦ k x i j))
    (a : Fin 4) (i : ι) (j : κ) :
    Polynomial (fun x ↦ ![f x, g x, h x, k x] a i j) := by
  fin_cases a
  · exact hf i j
  · exact hg i j
  · exact hh i j
  · exact hk i j

theorem Polynomial.transpose {σ ι κ : Type*} {A : (σ → ℂ) → Matrix ι κ ℂ}
    (hA : ∀ i j, Polynomial (fun x ↦ A x i j)) (i : κ) (j : ι) :
    Polynomial (fun x ↦ (A x).transpose i j) := hA j i

theorem Polynomial.matrixMul {σ ι κ ν : Type*} [Fintype κ]
    {A : (σ → ℂ) → Matrix ι κ ℂ} {B : (σ → ℂ) → Matrix κ ν ℂ}
    (hA : ∀ i j, Polynomial (fun x ↦ A x i j))
    (hB : ∀ i j, Polynomial (fun x ↦ B x i j)) (i : ι) (j : ν) :
    Polynomial (fun x ↦ (A x * B x) i j) :=
  Polynomial.sum _ fun k _ ↦ (hA i k).mul (hB k j)

/-- The fields of the shared restricted datum, with its finite coordinates exposed. -/
def restrictedFields (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector) (ω : AssemblyMatrix)
    (a b : AssemblyVector) (θ : ℂ) (ρ : AssemblyVector)
    (E : Matrix (Fin 4) (Fin 3) ℂ) : Prop :=
  ρ ≠ 0 ∧
  Matrix.vecMul ρ (assemblyCombination T c) = θ • ρ ∧
  (∀ x, (∃ y, E.mulVec y = x) ↔ ρ ⬝ᵥ x = 0) ∧
  LinearIndependent ℂ
    ![1, assemblyCombination T c, assemblyCombination T a, assemblyCombination T b] ∧
  Step3RestrictionTest (assemblyCombination T c)
    (assemblyCombination T a) (assemblyCombination T b) E ∧
  ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧
    (assemblySkewFor ω (s • assemblyCombination T a + t • assemblyCombination T b)).rank = 2 ∧
    ∀ x, (assemblySkewFor ω
      (s • assemblyCombination T a + t • assemblyCombination T b)).mulVec x = 0 →
        ρ ⬝ᵥ x = 0

/-- Fixedness depends only on the displayed coordinates, not on the proof fields. -/
def fixedFields (T : Tensor3 ℂ 4 4 4) (c a b : AssemblyVector)
    (E : Matrix (Fin 4) (Fin 3) ℂ) : Prop :=
  ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧ ∀ σ,
    Step3Symmetrizer (assemblyCombination T c) σ →
      s • step3Restriction E σ (assemblyCombination T a) +
        t • step3Restriction E σ (assemblyCombination T b) = 0

theorem fixed_data_iff_fields (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector)
    (ω : AssemblyMatrix) :
    (∃ D : Step3RestrictedData T c ω, Step3FixedMember D) ↔
      ∃ a b θ ρ E, restrictedFields T c ω a b θ ρ E ∧ fixedFields T c a b E := by
  constructor
  · rintro ⟨D, hD⟩
    exact ⟨D.a, D.b, D.θ, D.ρ, D.E,
      ⟨D.rho_ne, D.eigenrow, D.hyperplane, D.frame, D.test, D.root⟩, hD⟩
  · rintro ⟨a, b, θ, ρ, E, ⟨hρ, heigen, hH, hframe, htest, hroot⟩, hfixed⟩
    exact ⟨⟨a, b, θ, ρ, E, hρ, heigen, hH, hframe, htest, hroot⟩, hfixed⟩

/- These tactics only assemble the closure lemmas above. Each scalar leaf is
certified by an actual multivariate polynomial; quantifiers use the proved
complex-point projection theorems in `MovingProjection`. -/
syntax "moving_encoding_poly" : tactic
macro_rules
| `(tactic| moving_encoding_poly) => `(tactic| (
  simp (config := { failIfUnchanged := false }) only
    [Function.comp_def, assemblyCombination, assemblySkewFor, step3Restriction,
    Matrix.mul_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.transpose_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, Matrix.of_apply,
    Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Matrix.sum_apply,
    Finset.sum_apply]
  first
  | with_reducible exact Polynomial.coord _
  | with_reducible exact Polynomial.const _
  | with_reducible apply Polynomial.det; intro _ _
  | with_reducible apply Polynomial.transpose; intro _ _
  | with_reducible apply Polynomial.matrixMul <;> intro _ _
  | with_reducible apply Polynomial.add
  | with_reducible apply Polynomial.sub
  | with_reducible apply Polynomial.mul
  | with_reducible apply Polynomial.sum; intro _ _
  | with_reducible apply Polynomial.vec3
  | with_reducible apply Polynomial.vec4
  | with_reducible apply Polynomial.matrixVec4 <;> intro _ _
  all_goals moving_encoding_poly))

syntax "moving_encoding_def" : tactic
macro_rules
| `(tactic| moving_encoding_def) => `(tactic| (
  first
  | exact Definable.const _
  | apply Definable.and
  | apply Definable.or
  | apply Definable.iff
  | apply Definable.neg
  | apply Definable.imp
  | apply Definable.exScalar
  | apply Definable.exMatrix
  | apply Definable.ex
  | apply Definable.forallMatrix
  | apply Definable.forall
  | apply Definable.all; intro _
  | apply Definable.any; intro _
  | apply Definable.eqMatrix <;> intro _ _ <;> moving_encoding_poly
  | apply Definable.eqVec <;> intro _ <;> moving_encoding_poly
  | apply Definable.eq <;> moving_encoding_poly
  all_goals moving_encoding_def))

/-- Concrete encoding of the projected fixed-data incidence in the twenty
assembly coordinates. Frame, hyperplane, symmetrizer, and kernel tests retain
their full finite-vector quantifiers. -/
theorem fixed_data_definable (T : Tensor3 ℂ 4 4 4) :
    Definable Variables (fun x ↦ ∃ D : Step3RestrictedData T
      (x ∘ Sum.inl) (Matrix.of fun i j ↦ x (.inr (i, j))), Step3FixedMember D) := by
  apply Definable.congr (Q := fun x ↦ ∃ D : Step3RestrictedData T
    (x ∘ Sum.inl) (Matrix.of fun i j ↦ x (.inr (i, j))), Step3FixedMember D)
    (P := fun x ↦ ∃ a b θ ρ E, restrictedFields T
      (x ∘ Sum.inl) (Matrix.of fun i j ↦ x (.inr (i, j))) a b θ ρ E ∧
      fixedFields T (x ∘ Sum.inl) a b E)
  · simp only [restrictedFields, fixedFields, Step3RestrictionTest, Step3Symmetrizer,
      Fintype.linearIndependent_iff, rank_two_iff_normal]
    moving_encoding_def
  · exact fun x ↦ (fixed_data_iff_fields T _ _).symm

/-- Elimination produces the finite Boolean polynomial certificate required by
`selection_of_fixed_description`, globally on the assembly coordinates. -/
theorem fixed_data_description (T : Tensor3 ℂ 4 4 4) :
    ∃ F : PolynomialFormula, ∀ c ω,
      ((∃ D : Step3RestrictedData T c ω, Step3FixedMember D) ↔ F.holds c ω) := by
  obtain ⟨s, hs, hsem⟩ := fixed_data_definable T
  obtain ⟨F, hF⟩ := MovingProjection.constructible_description s hs
  exact ⟨F, fun c ω ↦ (hsem (coordinates c ω)).symm.trans (hF c ω)⟩

/-- Constructible selection on the complement of the general fixed case. -/
theorem gap_step3MovingSelection : Gap_Step3MovingSelection := by
  intro T _ hrestricted hnot
  obtain ⟨q, hq, hdata⟩ := hrestricted
  obtain ⟨F, hF⟩ := fixed_data_description T
  exact selection_of_fixed_description q hq
    (fun c ω hc ↦ hdata c ω hc.1 hc.2) F (fun c ω _ ↦ hF c ω) hnot

end Maxrank444.Step3Closure.MovingEncoding
