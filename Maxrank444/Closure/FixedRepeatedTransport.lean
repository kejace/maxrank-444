module

public import Maxrank444.Closure.FixedQuadraticTransport
public import Maxrank444.Closure.FixedRepeatedBlocks
public import Maxrank444.Closure.FixedRepeatedDescent

/-!
# Fixed repeated-member transport

Pointwise transport for §2.2 of `docs/research/step3_final_closure.md`.
The hyperplane matrix in the new frame is arbitrary with the specified range;
no agreement between its three coordinates and the old ones is required.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.FixedRepeatedTransport

open scoped BigOperators
open FixedQuadraticTransport

/-- Covariant transport of the symmetrizer used to record the root. -/
def formToFrame (P : AssemblyMatrixˣ) (ω : AssemblyMatrix) : AssemblyMatrix :=
  P.val.transpose * ω * P.val

/-- The skew form transforms by congruence. -/
theorem skew_toFrame (P : AssemblyMatrixˣ) (ω A : AssemblyMatrix) :
    assemblySkewFor (formToFrame P ω) (inFrame P A) =
      P.val.transpose * assemblySkewFor ω A * P.val := by
  have hc (X : AssemblyMatrix) : P.inv.transpose * (P.val.transpose * X) = X := by
    rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, P.val_inv,
      Matrix.transpose_one, Matrix.one_mul]
  have hv (X : AssemblyMatrix) : P.val * (P.inv * X) = X := by
    rw [← Matrix.mul_assoc, P.val_inv, Matrix.one_mul]
  simp only [assemblySkewFor, formToFrame, inFrame, Matrix.transpose_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hc, hv]

/-- A new basis with the prescribed range factors through the old embedding. -/
theorem hyperplane_factor (P : AssemblyMatrixˣ) (ρ : AssemblyVector)
    (E E' : Matrix (Fin 4) (Fin 3) ℂ)
    (hE : ∀ x, (∃ y, E.mulVec y = x) ↔ ρ ⬝ᵥ x = 0)
    (hE' : ∀ x, (∃ y, E'.mulVec y = x) ↔ Matrix.vecMul ρ P.val ⬝ᵥ x = 0) :
    ∃ F : Matrix (Fin 3) (Fin 3) ℂ, P.val * E' = E * F := by
  have hc (j : Fin 3) : ∃ y, E.mulVec y = P.val.mulVec (E'.transpose j) := by
    apply (hE _).mpr
    rw [Matrix.dotProduct_mulVec]
    apply (hE' _).mp
    exact ⟨Pi.single j 1, by ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
  choose f hf using hc
  exact ⟨fun i j ↦ f j i, by ext i j; exact (congrFun (hf j) i).symm⟩

/-- A single zero restriction survives arbitrary hyperplane rebasing. -/
theorem restriction_zero_toFrame (P : AssemblyMatrixˣ) (A : AssemblyMatrix)
    (ρ : AssemblyVector) (E E' : Matrix (Fin 4) (Fin 3) ℂ)
    (hE : ∀ x, (∃ y, E.mulVec y = x) ↔ ρ ⬝ᵥ x = 0)
    (hE' : ∀ x, (∃ y, E'.mulVec y = x) ↔ Matrix.vecMul ρ P.val ⬝ᵥ x = 0)
    (σ : AssemblyMatrix) (hσ : σ.transpose = σ)
    (h : step3Restriction E (formFromFrame P σ) A = 0) :
    step3Restriction E' σ (inFrame P A) = 0 := by
  obtain ⟨F, hF⟩ := hyperplane_factor P ρ E E' hE hE'
  have hz := restriction_matrix_zero E (formFromFrame P σ) A (form_symm P σ hσ) h
  have hm : E'.transpose * assemblySkewFor σ (inFrame P A) * E' = 0 := by
    rw [← skew_inFrame]
    calc
      _ = (P.val * E').transpose * assemblySkewFor (formFromFrame P σ) A *
          (P.val * E') := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = F.transpose * (E.transpose * assemblySkewFor (formFromFrame P σ) A * E) * F := by
        rw [hF]
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hz]; simp
  simp [step3Restriction, hm]

/-- Restriction vanishing is invariant under similarity, centering, and an
arbitrary change of basis of the eigen-hyperplane. -/
theorem restriction_toFrame (P : AssemblyMatrixˣ) (M A : AssemblyMatrix)
    (θ : ℂ) (ρ : AssemblyVector) (E E' : Matrix (Fin 4) (Fin 3) ℂ)
    (hE : ∀ x, (∃ y, E.mulVec y = x) ↔ ρ ⬝ᵥ x = 0)
    (hE' : ∀ x, (∃ y, E'.mulVec y = x) ↔ Matrix.vecMul ρ P.val ⬝ᵥ x = 0)
    (h : ∀ σ, Step3Symmetrizer M σ → step3Restriction E σ A = 0)
    (σ : AssemblyMatrix) (hσ : Step3Symmetrizer (inFrame P (M - θ • 1)) σ) :
    step3Restriction E' σ (inFrame P A) = 0 := by
  exact restriction_zero_toFrame P A ρ E E' hE hE' σ hσ.1
    (h _ (symmetrizer_shift M _ θ (symmetrizer_fromFrame P _ σ hσ)))

/-- Similarity is an injective linear operation on matrices. -/
def frameLinear (P : AssemblyMatrixˣ) : AssemblyMatrix →ₗ[ℂ] AssemblyMatrix where
  toFun := inFrame P
  map_add' A B := by simp [inFrame, Matrix.mul_add, Matrix.add_mul]
  map_smul' a A := by simp [inFrame]

theorem frameLinear_injective (P : AssemblyMatrixˣ) : Function.Injective (frameLinear P) := by
  intro A B h
  have hc := congrArg (fun X : AssemblyMatrix ↦ P.val * X * P.inv) h
  have hu (X : AssemblyMatrix) : P.val * inFrame P X * P.inv = X := by
    simp only [inFrame, ← Matrix.mul_assoc]
    rw [P.val_inv, Matrix.one_mul, Matrix.mul_assoc, P.val_inv, Matrix.mul_one]
  change P.val * inFrame P A * P.inv = P.val * inFrame P B * P.inv at hc
  simpa only [hu] using hc

/-- Centering the second member preserves a four-element frame. -/
theorem centered_frame {V : Type*} [AddCommGroup V] [Module ℂ V]
    (u v a b : V) (hi : LinearIndependent ℂ ![u, v, a, b]) (θ : ℂ) :
    LinearIndependent ℂ ![u, v - θ • u, a, b] := by
  apply Fintype.linearIndependent_iff.mpr
  intro f hf i
  have hr : ∑ j : Fin 4, ![f 0 - f 1 * θ, f 1, f 2, f 3] j • ![u, v, a, b] j = 0 := by
    calc
      _ = ∑ j : Fin 4, f j • ![u, v - θ • u, a, b] j := by
        simp [Fin.sum_univ_succ, smul_sub, sub_smul, smul_smul]
        abel
      _ = 0 := hf
  have hz := Fintype.linearIndependent_iff.mp hi _ hr
  have h1 : f 1 = 0 := by simpa using hz 1
  fin_cases i
  · simpa [h1] using hz 0
  · exact h1
  · simpa using hz 2
  · simpa using hz 3

/-- Any nonzero constant relation between two columns forces their minors to vanish. -/
theorem minors_of_relation (p q : Fin 3 → ℂ) (s t : ℂ)
    (hn : s ≠ 0 ∨ t ≠ 0) (h : s • p + t • q = 0) (i j : Fin 3) :
    p i * q j = p j * q i := by
  have hi : s * p i + t * q i = 0 := congrFun h i
  have hj : s * p j + t * q j = 0 := congrFun h j
  rcases hn with hs | ht
  · apply (mul_left_cancel₀ hs)
    linear_combination hi * q j - hj * q i
  · apply (mul_left_cancel₀ ht)
    linear_combination hj * p i - hi * p j

/-- Similarity preserves the selected repeated determinant factor. -/
theorem repeatedFactor_toFrame (P : AssemblyMatrixˣ) (T : Tensor3 ℂ 4 4 4)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell) :
    Step3RepeatedFactor (tensorInFrame P T) ell := by
  obtain ⟨he, Q, hQ⟩ := hf
  exact ⟨he, Q, fun c ↦ by rw [combination_inFrame, inFrame_det, hQ]⟩

theorem inFrame_add_smul (P : AssemblyMatrixˣ) (A B : AssemblyMatrix) (s t : ℂ) :
    inFrame P (s • A + t • B) = s • inFrame P A + t • inFrame P B := by
  simp [inFrame, Matrix.mul_add, Matrix.add_mul]

/-- The constant column relation is transported without changing its coefficients. -/
theorem fixed_relation_toFrame {T c ω} (D : Step3RestrictedData T c ω)
    (hfixed : Step3FixedMember D) (P : AssemblyMatrixˣ) (δ : ℂ)
    (E' : Matrix (Fin 4) (Fin 3) ℂ)
    (hE' : ∀ x, (∃ y, E'.mulVec y = x) ↔ Matrix.vecMul D.ρ P.val ⬝ᵥ x = 0) :
    ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧ ∀ σ,
      Step3Symmetrizer (inFrame P (assemblyCombination T c - δ • 1)) σ →
      s • step3Restriction E' σ (assemblyCombination (tensorInFrame P T) D.a) +
        t • step3Restriction E' σ (assemblyCombination (tensorInFrame P T) D.b) = 0 := by
  obtain ⟨s, t, hn, hr⟩ := step3_fixed_member_restriction D hfixed
  refine ⟨s, t, hn, ?_⟩
  intro σ hσ
  have h := restriction_toFrame P (assemblyCombination T c)
    (s • assemblyCombination T D.a + t • assemblyCombination T D.b)
    δ D.ρ D.E E' D.hyperplane hE' hr σ hσ
  rw [inFrame_add_smul] at h
  change step3MemberRestrictionLinear E' σ
    (s • inFrame P (assemblyCombination T D.a) +
      t • inFrame P (assemblyCombination T D.b)) = 0 at h
  rw [map_add, map_smul, map_smul] at h
  simpa only [combination_inFrame, step3MemberRestrictionLinear, LinearMap.coe_mk, AddHom.coe_mk] using h

/-- The root's rank is unchanged by congruence. -/
theorem skew_rank_toFrame (P : AssemblyMatrixˣ) (ω A : AssemblyMatrix) :
    (assemblySkewFor (formToFrame P ω) (inFrame P A)).rank =
      (assemblySkewFor ω A).rank := by
  rw [skew_toFrame,
    Matrix.rank_mul_eq_left_of_isUnit_det P.val _ (Matrix.isUnits_det_units P)]
  exact Matrix.rank_mul_eq_right_of_isUnit_det P.val.transpose _
    (by simpa only [Matrix.det_transpose] using Matrix.isUnits_det_units P)

/-- The kernel of the transported root lies in the transported eigen-hyperplane. -/
theorem skew_kernel_toFrame (P : AssemblyMatrixˣ) (ω A : AssemblyMatrix)
    (ρ : AssemblyVector) (h : ∀ x, (assemblySkewFor ω A).mulVec x = 0 → ρ ⬝ᵥ x = 0)
    (x : AssemblyVector)
    (hx : (assemblySkewFor (formToFrame P ω) (inFrame P A)).mulVec x = 0) :
    Matrix.vecMul ρ P.val ⬝ᵥ x = 0 := by
  rw [skew_toFrame] at hx
  have hc := congrArg P.inv.transpose.mulVec hx
  have hm : P.inv.transpose * (P.val.transpose * assemblySkewFor ω A * P.val) =
      assemblySkewFor ω A * P.val := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul,
      P.val_inv, Matrix.transpose_one, Matrix.one_mul]
  rw [Matrix.mulVec_mulVec, hm, ← Matrix.mulVec_mulVec, Matrix.mulVec_zero] at hc
  rw [← Matrix.dotProduct_mulVec]
  exact h _ hc

/-- The eigenrow transforms contragrediently and its eigenvalue is centered. -/
theorem eigenrow_toFrame (P : AssemblyMatrixˣ) (M : AssemblyMatrix)
    (ρ : AssemblyVector) (θ δ : ℂ) (h : Matrix.vecMul ρ M = θ • ρ) :
    Matrix.vecMul (Matrix.vecMul ρ P.val) (inFrame P (M - δ • 1)) =
      (θ - δ) • Matrix.vecMul ρ P.val := by
  have hc : P.val * inFrame P (M - δ • 1) = (M - δ • 1) * P.val := by
    simp only [inFrame, ← Matrix.mul_assoc, P.val_inv, Matrix.one_mul]
  rw [Matrix.vecMul_vecMul, hc, ← Matrix.vecMul_vecMul]
  simp only [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one, h,
    Matrix.sub_vecMul, Matrix.smul_vecMul, sub_smul]

/-- Center and conjugate the matrix frame, retaining both complementary members. -/
theorem frame_toFrame {T c ω} (D : Step3RestrictedData T c ω)
    (P : AssemblyMatrixˣ) (δ : ℂ) :
    LinearIndependent ℂ ![1, inFrame P (assemblyCombination T c - δ • 1),
      assemblyCombination (tensorInFrame P T) D.a,
      assemblyCombination (tensorInFrame P T) D.b] := by
  have hi := (centered_frame _ _ _ _ D.frame δ).map_injOn (frameLinear P)
    (frameLinear_injective P).injOn
  have he : ![1, inFrame P (assemblyCombination T c - δ • 1),
      assemblyCombination (tensorInFrame P T) D.a,
      assemblyCombination (tensorInFrame P T) D.b] =
      frameLinear P ∘ ![1, assemblyCombination T c - δ • 1,
        assemblyCombination T D.a, assemblyCombination T D.b] := by
    funext i
    fin_cases i <;> simp [frameLinear, inFrame_one, combination_inFrame]
  rw [he]
  exact hi

/-- Vanishing minors give a nonzero relation, also when both columns vanish. -/
theorem relation_of_minors (p q : Fin 3 → ℂ)
    (h : ∀ i j, p i * q j = p j * q i) :
    ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧ s • p + t • q = 0 := by
  classical
  by_cases hp : p = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hp]⟩
  obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
    by_contra! hn
    exact hp (funext hn)
  refine ⟨-q i, p i, Or.inr hi, ?_⟩
  ext j
  change -q i * p j + p i * q j = 0
  linear_combination h i j

/-- Test (1) itself transports, without choosing a fixed or moving branch. -/
theorem test_toFrame {T c ω} (D : Step3RestrictedData T c ω)
    (P : AssemblyMatrixˣ) (δ : ℂ) (E' : Matrix (Fin 4) (Fin 3) ℂ)
    (hE' : ∀ x, (∃ y, E'.mulVec y = x) ↔ Matrix.vecMul D.ρ P.val ⬝ᵥ x = 0) :
    Step3RestrictionTest (inFrame P (assemblyCombination T c - δ • 1))
      (assemblyCombination (tensorInFrame P T) D.a)
      (assemblyCombination (tensorInFrame P T) D.b) E' := by
  intro σ hσ i j
  have hs := symmetrizer_shift (assemblyCombination T c) _ δ
    (symmetrizer_fromFrame P _ σ hσ)
  obtain ⟨s, t, hn, hr⟩ := relation_of_minors _ _ (D.test _ hs)
  have hz : step3Restriction D.E (formFromFrame P σ)
      (s • assemblyCombination T D.a + t • assemblyCombination T D.b) = 0 := by
    change step3MemberRestrictionLinear D.E (formFromFrame P σ) _ = 0
    rw [map_add, map_smul, map_smul]
    exact hr
  have ht := restriction_zero_toFrame P _ D.ρ D.E E' D.hyperplane hE' σ hσ.1 hz
  rw [inFrame_add_smul] at ht
  change step3MemberRestrictionLinear E' σ _ = 0 at ht
  rw [map_add, map_smul, map_smul] at ht
  apply minors_of_relation _ _ s t hn _ i j
  simpa only [combination_inFrame, step3MemberRestrictionLinear,
    LinearMap.coe_mk, AddHom.coe_mk] using ht

/-- Center at `ell c` and conjugate all slices, with any prescribed basis for
`ker (ρ P)`. The coefficients `a,b` are retained verbatim. -/
def transportedData {T c ω} (D : Step3RestrictedData T c ω) (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (P : AssemblyMatrixˣ)
    (E' : Matrix (Fin 4) (Fin 3) ℂ)
    (hE' : ∀ x, (∃ y, E'.mulVec y = x) ↔ Matrix.vecMul D.ρ P.val ⬝ᵥ x = 0) :
    Step3RestrictedData (tensorInFrame P T) (c - ell c • Pi.single 0 1)
      (formToFrame P ω) where
  a := D.a
  b := D.b
  θ := D.θ - ell c
  ρ := Matrix.vecMul D.ρ P.val
  E := E'
  rho_ne := by
    intro hz
    apply D.rho_ne
    have hc := congrArg (fun x ↦ Matrix.vecMul x P.inv) hz
    simpa only [Matrix.vecMul_vecMul, P.val_inv, Matrix.vecMul_one,
      Matrix.zero_vecMul] using hc
  eigenrow := by
    rw [combination_inFrame, shifted_combination T hT]
    exact eigenrow_toFrame P _ D.ρ D.θ (ell c) D.eigenrow
  hyperplane := hE'
  frame := by
    simpa only [combination_inFrame, shifted_combination T hT] using frame_toFrame D P (ell c)
  test := by
    simpa only [combination_inFrame, shifted_combination T hT] using test_toFrame D P (ell c) E' hE'
  root := by
    obtain ⟨s, t, hn, hr, hk⟩ := D.root
    refine ⟨s, t, hn, ?_, ?_⟩
    · rw [combination_inFrame, combination_inFrame, ← inFrame_add_smul, skew_rank_toFrame]
      exact hr
    · intro x hx
      apply skew_kernel_toFrame P ω _ D.ρ hk x
      simpa only [combination_inFrame, ← inFrame_add_smul] using hx

/-- A fixed member remains fixed in the new frame and the specified hyperplane basis. -/
theorem fixedMember_toFrame {T c ω} (D : Step3RestrictedData T c ω) (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (P : AssemblyMatrixˣ)
    (E' : Matrix (Fin 4) (Fin 3) ℂ)
    (hE' : ∀ x, (∃ y, E'.mulVec y = x) ↔ Matrix.vecMul D.ρ P.val ⬝ᵥ x = 0)
    (hfixed : Step3FixedMember D) :
    Step3FixedMember (transportedData D hT ell P E' hE') := by
  obtain ⟨s, t, hn, hr⟩ := fixed_relation_toFrame D hfixed P (ell c) E' hE'
  refine ⟨s, t, hn, ?_⟩
  intro σ hσ
  apply hr σ
  simpa only [combination_inFrame, shifted_combination T hT] using hσ

/-- The identity slice is retained by the similarity. -/
theorem identity_toFrame (P : AssemblyMatrixˣ) (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1) :
    tensorInFrame P T 0 = 1 := by
  change inFrame P (T 0) = 1
  rw [hT, inFrame_one]

/-- Multiplication by the similarity sends a nonzero vector to a nonzero vector. -/
theorem vector_ne_toFrame (P : AssemblyMatrixˣ) (e : AssemblyVector) (he : e ≠ 0) :
    P.val.mulVec e ≠ 0 := by
  intro hz
  apply he
  have hc := congrArg P.inv.mulVec hz
  simpa only [Matrix.mulVec_mulVec, P.inv_val, Matrix.one_mulVec,
    Matrix.mulVec_zero] using hc

/-- The orbit matrices intertwine by the same invertible left factor. -/
theorem orbitMatrix_fromFrame (P : AssemblyMatrixˣ) (T : Tensor3 ℂ 4 4 4)
    (e : AssemblyVector) :
    FixedRepeatedDescent.orbitMatrix T (P.val.mulVec e) =
      P.val * FixedRepeatedDescent.orbitMatrix (tensorInFrame P T) e := by
  ext i k
  change (T k).mulVec (P.val.mulVec e) i =
    (P.val.mulVec ((inFrame P (T k)).mulVec e)) i
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hm : T k * P.val = P.val * inFrame P (T k) := by
    simp only [inFrame, ← Matrix.mul_assoc, P.val_inv, Matrix.one_mul]
  rw [hm]

/-- Full slice-space orbit dimension is preserved, with no normalization hypothesis. -/
theorem orbit_finrank_fromFrame (P : AssemblyMatrixˣ) (T : Tensor3 ℂ 4 4 4)
    (e : AssemblyVector) :
    Module.finrank ℂ (step3Orbit T (P.val.mulVec e)) =
      Module.finrank ℂ (step3Orbit (tensorInFrame P T) e) := by
  rw [← FixedRepeatedDescent.orbitMatrix_rank, ← FixedRepeatedDescent.orbitMatrix_rank,
    orbitMatrix_fromFrame]
  exact Matrix.rank_mul_eq_right_of_isUnit_det P.val _ (Matrix.isUnits_det_units P)

/-- Any orbit bound in the canonical frame pulls back to the original slices. -/
theorem orbit_bound_fromFrame (P : AssemblyMatrixˣ) (T : Tensor3 ℂ 4 4 4)
    (e : AssemblyVector) (n : ℕ)
    (h : Module.finrank ℂ (step3Orbit (tensorInFrame P T) e) ≤ n) :
    Module.finrank ℂ (step3Orbit T (P.val.mulVec e)) ≤ n := by
  rwa [orbit_finrank_fromFrame]

/-- An eigenline and its full orbit bound pull back together. -/
theorem rightAlternative_fromFrame (P : AssemblyMatrixˣ) (T : Tensor3 ℂ 4 4 4)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (c : AssemblyVector)
    (h : FixedRepeatedDescent.rightAlternative (tensorInFrame P T) ell c) :
    FixedRepeatedDescent.rightAlternative T ell c := by
  obtain ⟨e, he, hAe, ho⟩ := h
  refine ⟨P.val.mulVec e, vector_ne_toFrame P e he, ?_, orbit_bound_fromFrame P T e 2 ho⟩
  rw [combination_inFrame] at hAe
  have hc := congrArg P.val.mulVec hAe
  have hm : P.val * inFrame P (assemblyCombination T c) = assemblyCombination T c * P.val := by
    simp only [inFrame, ← Matrix.mul_assoc, P.val_inv, Matrix.one_mul]
  rw [Matrix.mulVec_mulVec, hm, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul] at hc
  exact hc

/-- Centering does not change the selected eigenline or its orbit bound. -/
theorem rightAlternative_centered_iff (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hell : ell (Pi.single 0 1) = 1)
    (c : AssemblyVector) :
    FixedRepeatedDescent.rightAlternative T ell (c - ell c • Pi.single 0 1) ↔
      FixedRepeatedDescent.rightAlternative T ell c := by
  constructor
  · rintro ⟨e, he, hAe, ho⟩
    refine ⟨e, he, ?_, ho⟩
    rw [FixedRepeated.centered_mem ell hell, zero_smul,
      shifted_combination T hT, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec] at hAe
    exact sub_eq_zero.mp hAe
  · rintro ⟨e, he, hAe, ho⟩
    refine ⟨e, he, ?_, ho⟩
    rw [FixedRepeated.centered_mem ell hell, zero_smul,
      shifted_combination T hT, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, hAe, sub_self]

/-- Pull back a canonical centered right alternative at the original coefficient. -/
theorem centered_rightAlternative_fromFrame (P : AssemblyMatrixˣ)
    (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hell : ell (Pi.single 0 1) = 1)
    (c : AssemblyVector)
    (h : FixedRepeatedDescent.rightAlternative (tensorInFrame P T) ell
      (c - ell c • Pi.single 0 1)) :
    FixedRepeatedDescent.rightAlternative T ell c := by
  exact (rightAlternative_centered_iff T hT ell hell c).mp
    (rightAlternative_fromFrame P T ell _ h)

/-- Apply the canonical `j4` fixed-member orbit test and undo the similarity. -/
theorem fixed_orbitj4_fromFrame {T c ω} (D : Step3RestrictedData T c ω)
    (hT : T 0 = 1) (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (P : AssemblyMatrixˣ)
    (hM : inFrame P (assemblyCombination T c - ell c • 1) = step3J4)
    (hE : ∀ x, (∃ y, step3J4Hyperplane.mulVec y = x) ↔
      Matrix.vecMul D.ρ P.val ⬝ᵥ x = 0)
    (hfixed : Step3FixedMember D) :
    Module.finrank ℂ (step3Orbit T (P.val.mulVec (Pi.single 0 1))) ≤ 2 := by
  apply orbit_bound_fromFrame P T (Pi.single 0 1) 2
  exact FixedRepeated.j4_fixed_orbit (identity_toFrame P T hT) ell
    (repeatedFactor_toFrame P T ell hf) (FixedRepeated.centered_mem ell hf.1 c)
    (transportedData D hT ell P step3J4Hyperplane hE)
    (by rw [combination_inFrame, shifted_combination T hT]; exact hM)
    rfl (fixedMember_toFrame D hT ell P step3J4Hyperplane hE hfixed)

/-- Apply the canonical `31` fixed-member orbit test and undo the similarity. -/
theorem fixed_orbit31_fromFrame {T c ω} (D : Step3RestrictedData T c ω)
    (hT : T 0 = 1) (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (P : AssemblyMatrixˣ) (θ : ℂ) (hθ : θ ≠ 0)
    (hM : inFrame P (assemblyCombination T c - ell c • 1) = FixedRepeatedBlocks.jordan31 θ)
    (hE : ∀ x, (∃ y, FixedRepeatedBlocks.hyperplane31.mulVec y = x) ↔
      Matrix.vecMul D.ρ P.val ⬝ᵥ x = 0)
    (hfixed : Step3FixedMember D) :
    Module.finrank ℂ (step3Orbit T (P.val.mulVec (Pi.single 0 1))) ≤ 2 := by
  apply orbit_bound_fromFrame P T (Pi.single 0 1) 2
  exact FixedRepeatedBlocks.fixed_orbit31 (identity_toFrame P T hT) ell
    (repeatedFactor_toFrame P T ell hf) (FixedRepeated.centered_mem ell hf.1 c)
    (transportedData D hT ell P FixedRepeatedBlocks.hyperplane31 hE) θ hθ
    (by rw [combination_inFrame, shifted_combination T hT]; exact hM)
    rfl (fixedMember_toFrame D hT ell P FixedRepeatedBlocks.hyperplane31 hE hfixed)

/-- Apply the canonical `22` fixed-member orbit test and undo the similarity. -/
theorem fixed_orbit22_fromFrame {T c ω} (D : Step3RestrictedData T c ω)
    (hT : T 0 = 1) (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (P : AssemblyMatrixˣ) (θ : ℂ) (hθ : θ ≠ 0)
    (hM : inFrame P (assemblyCombination T c - ell c • 1) = FixedRepeatedBlocks.jordan22 θ)
    (hE : ∀ x, (∃ y, FixedRepeatedBlocks.hyperplane22.mulVec y = x) ↔
      Matrix.vecMul D.ρ P.val ⬝ᵥ x = 0)
    (hfixed : Step3FixedMember D) :
    Module.finrank ℂ (step3Orbit T (P.val.mulVec (Pi.single 0 1))) ≤ 2 := by
  apply orbit_bound_fromFrame P T (Pi.single 0 1) 2
  exact FixedRepeatedBlocks.fixed_orbit22 (identity_toFrame P T hT) ell
    (repeatedFactor_toFrame P T ell hf) (FixedRepeated.centered_mem ell hf.1 c)
    (transportedData D hT ell P FixedRepeatedBlocks.hyperplane22 hE) θ hθ
    (by rw [combination_inFrame, shifted_combination T hT]; exact hM)
    rfl (fixedMember_toFrame D hT ell P FixedRepeatedBlocks.hyperplane22 hE hfixed)

/-- Apply the canonical `211` fixed-member orbit test and undo the similarity. -/
theorem fixed_orbit211_fromFrame {T c ω} (D : Step3RestrictedData T c ω)
    (hT : T 0 = 1) (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (P : AssemblyMatrixˣ) (ν θ : ℂ) (hν : ν ≠ 0) (hθ : θ ≠ 0)
    (hM : inFrame P (assemblyCombination T c - ell c • 1) = FixedRepeatedBlocks.jordan211 ν θ)
    (hE : ∀ x, (∃ y, FixedRepeatedBlocks.hyperplane22.mulVec y = x) ↔
      Matrix.vecMul D.ρ P.val ⬝ᵥ x = 0)
    (hfixed : Step3FixedMember D) :
    Module.finrank ℂ (step3Orbit T (P.val.mulVec (Pi.single 0 1))) ≤ 2 := by
  apply orbit_bound_fromFrame P T (Pi.single 0 1) 2
  exact FixedRepeatedBlocks.fixed_orbit211 (identity_toFrame P T hT) ell
    (repeatedFactor_toFrame P T ell hf) (FixedRepeated.centered_mem ell hf.1 c)
    (transportedData D hT ell P FixedRepeatedBlocks.hyperplane22 hE) ν θ hν hθ
    (by rw [combination_inFrame, shifted_combination T hT]; exact hM)
    rfl (fixedMember_toFrame D hT ell P FixedRepeatedBlocks.hyperplane22 hE hfixed)

end Maxrank444.FixedRepeatedTransport
