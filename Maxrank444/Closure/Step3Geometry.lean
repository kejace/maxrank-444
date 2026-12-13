module

public import Maxrank444.Closure.Step3Noncyclic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.Polynomial
public import Mathlib.Algebra.Polynomial.Div

/-!
# Restriction algebra and geometric obligations in Step 3

The sources are §§1–2 of `docs/research/step3_final_closure.md` and
§6 of `docs/paper/maxrank444.tex`. The rank-one-space theorem used below
is the already proved `rank_le_one_space`; no geometric genericity is
inferred from a pointwise dichotomy.
-/

@[expose] public section

noncomputable section

namespace Maxrank444

open scoped BigOperators

@[elab_as_elim]
private lemma fin2_rec {motive : Fin 2 → Prop} (h0 : motive 0) (h1 : motive 1) : ∀ i, motive i := by
  rintro ⟨_ | _ | n, hn⟩; exacts [h0, h1, by omega]

@[elab_as_elim]
private lemma fin3_rec {motive : Fin 3 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2) :
    ∀ i, motive i := by
  rintro ⟨_ | _ | _ | n, hn⟩; exacts [h0, h1, h2, by omega]

@[elab_as_elim]
private lemma fin4_rec {motive : Fin 4 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2)
    (h3 : motive 3) : ∀ i, motive i := by
  rintro ⟨_ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, by omega]

/-- Symmetrizers, including singular ones, form a vector space. -/
def step3SymmetrizerSpace (M : AssemblyMatrix) : Submodule ℂ AssemblyMatrix where
  carrier := {σ | Step3Symmetrizer M σ}
  zero_mem' := by simp [Step3Symmetrizer]
  add_mem' := by
    intro σ τ hσ hτ
    exact ⟨by simpa using congrArg₂ (· + ·) hσ.1 hτ.1,
      by simpa [Matrix.add_mul, Matrix.mul_add] using congrArg₂ (· + ·) hσ.2 hτ.2⟩
  smul_mem' := by
    intro a σ hσ
    exact ⟨by simpa using congrArg (a • ·) hσ.1,
      by simpa [Matrix.smul_mul, Matrix.mul_smul] using congrArg (a • ·) hσ.2⟩

/-- For a fixed member, restriction is linear in the symmetrizer. -/
def step3RestrictionLinear (E : Matrix (Fin 4) (Fin 3) ℂ) (A : AssemblyMatrix) :
    AssemblyMatrix →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun σ := step3Restriction E σ A
  map_add' σ τ := by
    have h : E.transpose * assemblySkewFor (σ + τ) A * E =
        E.transpose * assemblySkewFor σ A * E + E.transpose * assemblySkewFor τ A * E := by
      simp [assemblySkewFor, Matrix.add_mul, Matrix.mul_add, ← sub_add_sub_comm]
    ext i
    cases i using fin3_rec <;> simp [step3Restriction, h]
  map_smul' a σ := by
    have h : E.transpose * assemblySkewFor (a • σ) A * E =
        a • (E.transpose * assemblySkewFor σ A * E) := by
      simp [assemblySkewFor, ← smul_sub]
    ext i
    cases i using fin3_rec <;> simp [step3Restriction, h]

/-- Vanishing two-row minors give rank at most one, also for the zero matrix. -/
theorem step3_rank_le_one_of_minors {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ)
    (hA : ∀ i k j l, A i j * A k l = A i l * A k j) : A.rank ≤ 1 := by
  classical
  by_cases hz : A = 0
  · simp [hz]
  obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! h
    exact hz (by ext i j; exact h i j)
  have he : A = Matrix.vecMulVec (fun k ↦ A k j) (fun l ↦ A i l / A i j) := by
    ext k l
    change A k l = A k j * (A i l / A i j)
    rw [← mul_div_assoc]
    apply (eq_div_iff hij).mpr
    linear_combination hA k i l j
  rw [he]
  exact Matrix.rank_vecMulVec_le _ _

section TwoColumns

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The two columns, as a linear family of three-by-two matrices. -/
def step3TwoColumns (P Q : V →ₗ[ℂ] (Fin 3 → ℂ)) :
    V →ₗ[ℂ] Matrix (Fin 3) (Fin 2) ℂ where
  toFun x i j := ![P x i, Q x i] j
  map_add' x y := by
    ext i j
    change ![P (x + y) i, Q (x + y) i] j =
      ![P x i, Q x i] j + ![P y i, Q y i] j
    cases j using fin2_rec <;> simp
  map_smul' a x := by
    ext i j
    change ![P (a • x) i, Q (a • x) i] j = a * ![P x i, Q x i] j
    cases j using fin2_rec <;> simp

/-- A constant, nonzero kernel vector for the two-column family. -/
def Step3FixedColumns (P Q : V →ₗ[ℂ] (Fin 3 → ℂ)) : Prop :=
  ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧ ∀ x, s • P x + t • Q x = 0

/-- A fixed image line, with independent coefficient functionals. -/
def Step3MovingColumns (P Q : V →ₗ[ℂ] (Fin 3 → ℂ)) : Prop :=
  ∃ S : Fin 3 → ℂ, S ≠ 0 ∧ ∃ p q : V →ₗ[ℂ] ℂ,
    LinearIndependent ℂ ![p, q] ∧ ∀ x, P x = p x • S ∧ Q x = q x • S

/-- Coefficients of a linear map in a fixed nonzero image vector are linear. -/
theorem step3_linear_factor (P : V →ₗ[ℂ] (Fin 3 → ℂ))
    (S : Fin 3 → ℂ) (hS : S ≠ 0) (hP : ∀ x, ∃ a : ℂ, P x = a • S) :
    ∃ p : V →ₗ[ℂ] ℂ, ∀ x, P x = p x • S := by
  obtain ⟨i, hi⟩ : ∃ i, S i ≠ 0 := by
    by_contra! h
    exact hS (funext h)
  refine ⟨(S i)⁻¹ • (LinearMap.proj i).comp P, ?_⟩
  intro x
  obtain ⟨a, ha⟩ := hP x
  have he : ((S i)⁻¹ • (LinearMap.proj i).comp P) x = a := by
    simp [ha, hi, mul_left_comm]
  rw [he]
  exact ha

/-- The fixed/moving dichotomy for rank-at-most-one two-column spaces.
The moving coefficients are independent linear forms, not pointwise choices. -/
theorem step3_two_column_dichotomy (P Q : V →ₗ[ℂ] (Fin 3 → ℂ))
    (h : ∀ x i j, P x i * Q x j = P x j * Q x i) :
    Step3FixedColumns P Q ∨ Step3MovingColumns P Q := by
  classical
  by_cases hf : Step3FixedColumns P Q
  · exact Or.inl hf
  right
  have hL : ∀ C ∈ LinearMap.range (step3TwoColumns P Q), C.rank ≤ 1 := by
    rintro C ⟨x, rfl⟩
    apply step3_rank_le_one_of_minors
    intro i k j l
    cases j using fin2_rec <;> cases l using fin2_rec
    · rfl
    · change P x i * Q x k = Q x i * P x k
      simpa only [mul_comm] using h x i k
    · change Q x i * P x k = P x i * Q x k
      simpa only [mul_comm] using (h x i k).symm
    · rfl
  rcases rank_le_one_space _ hL with ⟨S, hS⟩ | ⟨w, hw⟩
  · have hs : ∀ x, ∃ a b : ℂ, P x = a • S ∧ Q x = b • S := by
      intro x
      obtain ⟨w, he⟩ := hS _ ⟨x, rfl⟩
      refine ⟨w 0, w 1, ?_, ?_⟩
      · ext i
        have hi := congrFun (congrFun he i) 0
        change P x i = S i * w 0 at hi
        simpa [mul_comm] using hi
      · ext i
        have hi := congrFun (congrFun he i) 1
        change Q x i = S i * w 1 at hi
        simpa [mul_comm] using hi
    have hSn : S ≠ 0 := by
      intro hz
      apply hf
      refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
      intro x
      obtain ⟨a, b, hp, _⟩ := hs x
      simp [hp, hz]
    obtain ⟨p, hp⟩ := step3_linear_factor P S hSn (fun x ↦ by
      obtain ⟨a, b, ha, _⟩ := hs x
      exact ⟨a, ha⟩)
    obtain ⟨q, hq⟩ := step3_linear_factor Q S hSn (fun x ↦ by
      obtain ⟨a, b, _, hb⟩ := hs x
      exact ⟨b, hb⟩)
    refine ⟨S, hSn, p, q, ?_, fun x ↦ ⟨hp x, hq x⟩⟩
    apply linearIndependent_fin2.mpr
    constructor
    · change q ≠ 0
      intro hz
      apply hf
      refine ⟨0, 1, Or.inr one_ne_zero, ?_⟩
      intro x
      simp [hq x, hz]
    · intro a ha
      change a • q = p at ha
      apply hf
      refine ⟨1, -a, Or.inl one_ne_zero, ?_⟩
      intro x
      have hx : a * q x = p x := by
        simpa using LinearMap.congr_fun ha x
      rw [hp x, hq x, one_smul, smul_smul, ← add_smul, ← hx]
      simp
  · have hs : ∀ x, ∃ S : Fin 3 → ℂ, P x = w 0 • S ∧ Q x = w 1 • S := by
      intro x
      obtain ⟨S, he⟩ := hw _ ⟨x, rfl⟩
      refine ⟨S, ?_, ?_⟩
      · ext i
        have hi := congrFun (congrFun he i) 0
        change P x i = S i * w 0 at hi
        simpa [mul_comm] using hi
      · ext i
        have hi := congrFun (congrFun he i) 1
        change Q x i = S i * w 1 at hi
        simpa [mul_comm] using hi
    apply (hf ?_).elim
    by_cases hz : w 0 = 0
    · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
      intro x
      obtain ⟨S, hp, _⟩ := hs x
      simp [hp, hz]
    · refine ⟨w 1, -w 0, Or.inr (neg_ne_zero.mpr hz), ?_⟩
      intro x
      obtain ⟨S, hp, hq⟩ := hs x
      rw [hp, hq, smul_smul, smul_smul, ← add_smul]
      simp [mul_comm]

end TwoColumns

/-- Restriction on the whole vector space of symmetrizers of `M`. -/
def step3RestrictionOn (M : AssemblyMatrix) (E : Matrix (Fin 4) (Fin 3) ℂ)
    (A : AssemblyMatrix) : step3SymmetrizerSpace M →ₗ[ℂ] (Fin 3 → ℂ) :=
  (step3RestrictionLinear E A).comp (step3SymmetrizerSpace M).subtype

/-- Test (1) gives precisely the fixed/moving alternatives for the recorded data. -/
theorem step3_restriction_dichotomy {T c ω} (D : Step3RestrictedData T c ω) :
    Step3FixedMember D ∨
      Step3MovingColumns
        (step3RestrictionOn (assemblyCombination T c) D.E (assemblyCombination T D.a))
        (step3RestrictionOn (assemblyCombination T c) D.E (assemblyCombination T D.b)) := by
  rcases step3_two_column_dichotomy
    (step3RestrictionOn (assemblyCombination T c) D.E (assemblyCombination T D.a))
    (step3RestrictionOn (assemblyCombination T c) D.E (assemblyCombination T D.b))
    (fun σ i j ↦ D.test σ.val σ.property i j) with hf | hm
  · obtain ⟨s, t, hn, h⟩ := hf
    exact Or.inl ⟨s, t, hn, fun σ hσ ↦ h ⟨σ, hσ⟩⟩
  · exact Or.inr hm

private lemma mul_step3J4_entry (σ : AssemblyMatrix) (i j : Fin 4) :
    (σ * step3J4) i j = ![0, σ i 0, σ i 1, σ i 2] j := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  cases j using fin4_rec <;> simp [step3J4]

private lemma step3J4_transpose_mul_entry (σ : AssemblyMatrix) (i j : Fin 4) :
    (step3J4.transpose * σ) i j = ![0, σ 0 j, σ 1 j, σ 2 j] i := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  cases i using fin4_rec <;> simp [step3J4]

/-- All symmetrizers of the upper length-four Jordan block, including singular forms. -/
theorem step3J4_symmetrizer_iff (σ : AssemblyMatrix) :
    Step3Symmetrizer step3J4 σ ↔ ∃ a b c d, σ = step3J4Symmetrizer a b c d := by
  constructor
  · rintro ⟨hs, hc⟩
    refine ⟨σ 0 3, σ 1 3, σ 2 3, σ 3 3, ?_⟩
    have hm (i j : Fin 4) : ![0, σ i 0, σ i 1, σ i 2] j = ![0, σ 0 j, σ 1 j, σ 2 j] i := by
      rw [← mul_step3J4_entry, ← step3J4_transpose_mul_entry, hc]
    have h00 : σ 0 0 = 0 := hm 0 1
    have h01 : σ 0 1 = 0 := hm 0 2
    have h02 : σ 0 2 = 0 := hm 0 3
    have h11 : σ 1 1 = 0 := (hm 1 2).trans h02
    have h12 : σ 1 2 = σ 0 3 := hm 1 3
    have h22 : σ 2 2 = σ 1 3 := hm 2 3
    have hsymm (i j : Fin 4) : σ j i = σ i j := congrFun (congrFun hs i) j
    ext i j
    cases i using fin4_rec <;> cases j using fin4_rec
    · exact h00
    · exact h01
    · exact h02
    · rfl
    · exact (hsymm 0 1).trans h01
    · exact h11
    · exact h12
    · rfl
    · exact (hsymm 0 2).trans h02
    · exact (hsymm 1 2).trans h12
    · exact h22
    · rfl
    · exact hsymm 0 3
    · exact hsymm 1 3
    · exact hsymm 2 3
    · rfl
  · rintro ⟨a, b, c, d, rfl⟩
    constructor
    · ext i j
      cases i using fin4_rec <;> cases j using fin4_rec <;> rfl
    · ext i j
      rw [mul_step3J4_entry, step3J4_transpose_mul_entry]
      cases i using fin4_rec <;> cases j using fin4_rec <;> rfl

private lemma mul_step3J4Hyperplane (M : AssemblyMatrix) (i : Fin 4) (j : Fin 3) :
    (M * step3J4Hyperplane) i j = M i j.castSucc := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  cases j using fin3_rec <;> simp [step3J4Hyperplane]

private lemma step3J4Hyperplane_transpose_mul (M : Matrix (Fin 4) (Fin 3) ℂ) (i j : Fin 3) :
    (step3J4Hyperplane.transpose * M) i j = M i.castSucc j := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  cases i using fin3_rec <;> simp [step3J4Hyperplane]

private lemma step3Restriction_j4Hyperplane (σ A : AssemblyMatrix) :
    step3Restriction step3J4Hyperplane σ A =
      ![assemblySkewFor σ A 0 1, assemblySkewFor σ A 0 2, assemblySkewFor σ A 1 2] := by
  simp only [step3Restriction, Matrix.mul_assoc, step3J4Hyperplane_transpose_mul,
    mul_step3J4Hyperplane]
  rfl

private lemma skew_entry (σ A : AssemblyMatrix) (i j : Fin 4) :
    assemblySkewFor σ A i j =
      (σ i 0 * A 0 j + σ i 1 * A 1 j + σ i 2 * A 2 j + σ i 3 * A 3 j) -
      (A 0 i * σ 0 j + A 1 i * σ 1 j + A 2 i * σ 2 j + A 3 i * σ 3 j) := by
  simp only [assemblySkewFor, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_four]

private lemma vec3_eq {α : Type*} {a0 a1 a2 b0 b1 b2 : α}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) :
    ![a0, a1, a2] = ![b0, b1, b2] := by
  rw [h0, h1, h2]

/-- The three restriction coefficients for `J₄`, in the upper Jordan convention. -/
theorem step3J4_restriction (A : AssemblyMatrix) (a b c d : ℂ) :
    step3Restriction step3J4Hyperplane (step3J4Symmetrizer a b c d) A =
      ![a * (A 3 1 - A 2 0) - b * A 3 0,
        a * (A 3 2 - A 1 0) - b * A 2 0 - c * A 3 0,
        a * (A 2 2 - A 1 1) + b * (A 3 2 - A 2 1) - c * A 3 1] := by
  rw [step3Restriction_j4Hyperplane]
  apply vec3_eq
  · rw [skew_entry]
    change (0 * A 0 1 + 0 * A 1 1 + 0 * A 2 1 + a * A 3 1) -
      (A 0 0 * 0 + A 1 0 * 0 + A 2 0 * a + A 3 0 * b) = _
    ring
  · rw [skew_entry]
    change (0 * A 0 2 + 0 * A 1 2 + 0 * A 2 2 + a * A 3 2) -
      (A 0 0 * 0 + A 1 0 * a + A 2 0 * b + A 3 0 * c) = _
    ring
  · rw [skew_entry]
    change (0 * A 0 2 + 0 * A 1 2 + a * A 2 2 + b * A 3 2) -
      (A 0 1 * 0 + A 1 1 * a + A 2 1 * b + A 3 1 * c) = _
    ring

/-- Equation (2), exactly, for the length-four block: all ten parameters are free.
In particular the backward shift cannot be omitted at the restriction stage. -/
theorem step3J4_fixed_family_iff (A : AssemblyMatrix) :
    (∀ σ, Step3Symmetrizer step3J4 σ → step3Restriction step3J4Hyperplane σ A = 0) ↔
      ∃ (v : AssemblyVector) (w : Fin 3 → ℂ) (h₀ h₁ k : ℂ),
        A = step3J4FixedFamily v w h₀ h₁ k := by
  constructor
  · intro h
    have hs (a b c d : ℂ) : Step3Symmetrizer step3J4 (step3J4Symmetrizer a b c d) :=
      (step3J4_symmetrizer_iff _).mpr ⟨a, b, c, d, rfl⟩
    have hA := h _ (hs 1 0 0 0)
    have hB := h _ (hs 0 1 0 0)
    rw [step3J4_restriction] at hA hB
    have hA0 := congrFun hA 0
    have hA1 := congrFun hA 1
    have hA2 := congrFun hA 2
    have hB0 := congrFun hB 0
    have hB1 := congrFun hB 1
    have hB2 := congrFun hB 2
    norm_num at hA0 hA1 hA2 hB0 hB1 hB2
    simp only [sub_eq_zero] at hA0 hA1 hA2 hB2
    refine ⟨A 0, ![A 1 3, A 2 3, A 3 3], A 1 1, A 1 2, A 1 0, ?_⟩
    ext i j
    cases i using fin4_rec <;> cases j using fin4_rec
    all_goals first | rfl | exact hB0 | exact hB1 | exact hA0.trans hB1 | exact hA1 | exact hA2 |
      exact hB2.symm.trans hA1
  · rintro ⟨v, w, h₀, h₁, k, rfl⟩ σ hσ
    obtain ⟨a, b, c, d, rfl⟩ := (step3J4_symmetrizer_iff _).mp hσ
    rw [step3J4_restriction]
    ext i
    cases i using fin3_rec <;> simp [step3J4FixedFamily]

/-- With the symmetrizer fixed, restriction is linear in the pencil member as well. -/
def step3MemberRestrictionLinear (E : Matrix (Fin 4) (Fin 3) ℂ) (σ : AssemblyMatrix) :
    AssemblyMatrix →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun A := step3Restriction E σ A
  map_add' A B := by
    have h : E.transpose * assemblySkewFor σ (A + B) * E =
        E.transpose * assemblySkewFor σ A * E + E.transpose * assemblySkewFor σ B * E := by
      simp [assemblySkewFor, Matrix.add_mul, Matrix.mul_add, ← sub_add_sub_comm]
    ext i
    cases i using fin3_rec <;> simp [step3Restriction, h]
  map_smul' a A := by
    have h : E.transpose * assemblySkewFor σ (a • A) * E =
        a • (E.transpose * assemblySkewFor σ A * E) := by
      simp [assemblySkewFor, ← smul_sub]
    ext i
    cases i using fin3_rec <;> simp [step3Restriction, h]

/-- A fixed column relation is an actual constant pencil member with zero restriction. -/
theorem step3_fixed_member_restriction {T c ω} (D : Step3RestrictedData T c ω)
    (h : Step3FixedMember D) :
    ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧ ∀ σ,
      Step3Symmetrizer (assemblyCombination T c) σ →
        step3Restriction D.E σ
          (s • assemblyCombination T D.a + t • assemblyCombination T D.b) = 0 := by
  obtain ⟨s, t, hn, h⟩ := h
  refine ⟨s, t, hn, ?_⟩
  intro σ hσ
  change step3MemberRestrictionLinear D.E σ
    (s • assemblyCombination T D.a + t • assemblyCombination T D.b) = 0
  rw [map_add, map_smul, map_smul]
  exact h σ hσ

/-- The moving alternative at specified restricted data; no generic descent is implicit. -/
def Step3MovingMember {T c ω} (D : Step3RestrictedData T c ω) : Prop :=
  Step3MovingColumns
    (step3RestrictionOn (assemblyCombination T c) D.E (assemblyCombination T D.a))
    (step3RestrictionOn (assemblyCombination T c) D.E (assemblyCombination T D.b))

/-- The moving member is exactly `q(σ) A - p(σ) B`, with independent coefficients. -/
theorem step3_moving_member_restriction {T c ω} (D : Step3RestrictedData T c ω)
    (h : Step3MovingMember D) :
    ∃ p q : step3SymmetrizerSpace (assemblyCombination T c) →ₗ[ℂ] ℂ,
      LinearIndependent ℂ ![p, q] ∧ ∀ σ,
        step3Restriction D.E σ.val
          (q σ • assemblyCombination T D.a - p σ • assemblyCombination T D.b) = 0 := by
  obtain ⟨S, _, p, q, hpq, h⟩ := h
  refine ⟨p, q, hpq, ?_⟩
  intro σ
  change step3MemberRestrictionLinear D.E σ.val
    (q σ • assemblyCombination T D.a - p σ • assemblyCombination T D.b) = 0
  rw [map_sub, map_smul, map_smul]
  change q σ • step3RestrictionOn (assemblyCombination T c) D.E
      (assemblyCombination T D.a) σ -
    p σ • step3RestrictionOn (assemblyCombination T c) D.E
      (assemblyCombination T D.b) σ = 0
  rw [(h σ).1, (h σ).2, smul_smul, smul_smul, mul_comm, sub_self]

/-- The trace test kills exactly the backward-shift parameter in the length-four case.
Deriving this trace test from cluster persistence is a separate geometric obligation. -/
theorem step3J4_backwardShift_trace (v : AssemblyVector) (w : Fin 3 → ℂ)
    (h₀ h₁ k : ℂ) :
    (step3J4 * step3J4FixedFamily v w h₀ h₁ k).trace = 0 ↔ k = 0 := by
  have he : (step3J4 * step3J4FixedFamily v w h₀ h₁ k).trace = 3 * k := by
    simp [Matrix.trace, Matrix.diag, step3J4, step3J4FixedFamily,
      Matrix.mul_apply, Fin.sum_univ_four]
    ring
  rw [he, mul_eq_zero]
  norm_num

/-- Evaluation of the slice space at a vector; its kernel is the coefficient annihilator. -/
def step3Evaluation (T : Tensor3 ℂ 4 4 4) (e : AssemblyVector) :
    AssemblyVector →ₗ[ℂ] AssemblyVector where
  toFun c := (assemblyCombination T c).mulVec e
  map_add' c d := by
    simp [assemblyCombination, add_smul, Finset.sum_add_distrib, Matrix.add_mulVec]
  map_smul' a c := by
    have he : assemblyCombination T (a • c) = a • assemblyCombination T c := by
      simp [assemblyCombination, Finset.smul_sum, smul_smul]
    rw [he, Matrix.smul_mulVec]
    rfl

/-- A pointwise nonunit hyperplane containing a genuine rank-two root kernel.
No restriction identity for other symmetrizers is part of this predicate. -/
def Step3HyperplaneRoot (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector)
    (ω : AssemblyMatrix) : Prop :=
  ∃ (a ρ : AssemblyVector) (θ : ℂ), ρ ≠ 0 ∧
    Matrix.vecMul ρ (assemblyCombination T c) = θ • ρ ∧
    (assemblySkewFor ω (assemblyCombination T a)).rank = 2 ∧
    ∀ x, (assemblySkewFor ω (assemblyCombination T a)).mulVec x = 0 → ρ ⬝ᵥ x = 0

/-- The orbit hypothesis of the kernel-lines gap, before identifying a pencil fibre. -/
def Step3OrbitKernelInput (T : Tensor3 ℂ 4 4 4)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) : Prop :=
  Step3GeneralOn (ell.ker : Set AssemblyVector) (fun c ↦
    (assemblyCombination T c).rank = 3 ∧ ∃ e : AssemblyVector,
      e ≠ 0 ∧ (assemblyCombination T c).mulVec e = 0 ∧
        Module.finrank ℂ (step3Orbit T e) ≤ 2)

/-- The annihilator lies in the selected plane component, avoiding other components. -/
def Step3KernelAnnihilatorInput (T : Tensor3 ℂ 4 4 4)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) : Prop :=
  Step3GeneralOn (ell.ker : Set AssemblyVector) (fun c ↦
    (assemblyCombination T c).rank = 3 ∧ ∃ e : AssemblyVector,
      e ≠ 0 ∧ (assemblyCombination T c).mulVec e = 0 ∧
        Module.finrank ℂ (step3Orbit T e) ≤ 2 ∧
          LinearMap.ker (step3Evaluation T e) ≤ ell.ker)

/-- Kernel-map fibres contain projective lines inside the selected plane component. -/
def Step3KernelFibreInput (T : Tensor3 ℂ 4 4 4)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) : Prop :=
  Step3GeneralOn (ell.ker : Set AssemblyVector) (fun c ↦
    (assemblyCombination T c).rank = 3 ∧ ∃ e : AssemblyVector,
      e ≠ 0 ∧ (assemblyCombination T c).mulVec e = 0 ∧
        2 ≤ Module.finrank ℂ (LinearMap.ker (step3Evaluation T e)) ∧
          LinearMap.ker (step3Evaluation T e) ≤ ell.ker)

/-- Moving members hold on a specified nonempty basic open. -/
def Step3MovingInput (T : Tensor3 ℂ 4 4 4) : Prop :=
  AssemblyGeneral T (fun c ω ↦ ∃ D : Step3RestrictedData T c ω, Step3MovingMember D)

/-- The two possible determinant factorization types after excluding simple spectrum. -/
def Step3DeterminantCases (T : Tensor3 ℂ 4 4 4) : Prop :=
  (∃ ell, Step3RepeatedFactor T ell) ∨ ∃ Q, Step3Quadratic T Q

/-- The polynomial representing a coefficient functional. -/
def step3LinearPolynomial (ell : AssemblyVector →ₗ[ℂ] ℂ) : MvPolynomial (Fin 4) ℂ :=
  ∑ i, MvPolynomial.C (ell (Pi.single i 1)) * MvPolynomial.X i

theorem step3_linear_polynomial_eval (ell : AssemblyVector →ₗ[ℂ] ℂ)
    (c : AssemblyVector) : MvPolynomial.eval c (step3LinearPolynomial ell) = ell c := by
  classical
  have hs (i : Fin 4) : (Pi.single i 1 : AssemblyVector) =
      fun j ↦ if i = j then 1 else 0 := by
    ext j
    simp only [Pi.single_apply, eq_comm]
  simpa [step3LinearPolynomial, hs, mul_comm] using
    (LinearMap.pi_apply_eq_sum_univ ell c).symm

/-- Substitution of a linear change of coefficient coordinates. -/
def step3PolynomialPullback (f : AssemblyVector →ₗ[ℂ] AssemblyVector)
    (p : MvPolynomial (Fin 4) ℂ) : MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.eval₂ MvPolynomial.C
    (fun i ↦ step3LinearPolynomial ((LinearMap.proj i).comp f)) p

theorem step3_polynomial_pullback_eval (f : AssemblyVector →ₗ[ℂ] AssemblyVector)
    (p : MvPolynomial (Fin 4) ℂ) (c : AssemblyVector) :
    MvPolynomial.eval c (step3PolynomialPullback f p) = MvPolynomial.eval (f c) p := by
  rw [step3PolynomialPullback, ← MvPolynomial.eval_assoc]
  apply congrArg (fun x ↦ MvPolynomial.eval x p)
  funext i
  exact step3_linear_polynomial_eval ((LinearMap.proj i).comp f) c

/-- Coordinates whose first parameter is the selected linear functional. -/
def step3HyperplaneChart (ell : AssemblyVector →ₗ[ℂ] ℂ) :
    AssemblyVector →ₗ[ℂ] AssemblyVector :=
  LinearMap.id + (LinearMap.proj 0 - ell).smulRight (Pi.single 0 1)

/-- The inverse coefficient change. -/
def step3HyperplaneCoordinates (ell : AssemblyVector →ₗ[ℂ] ℂ) :
    AssemblyVector →ₗ[ℂ] AssemblyVector :=
  LinearMap.id + (ell - LinearMap.proj 0).smulRight (Pi.single 0 1)

theorem step3_hyperplane_coordinates (ell : AssemblyVector →ₗ[ℂ] ℂ)
    (hell : ell (Pi.single 0 1) = 1) (c : AssemblyVector) :
    ell (step3HyperplaneChart ell c) = c 0 ∧
      step3HyperplaneChart ell (step3HyperplaneCoordinates ell c) = c ∧
      step3HyperplaneCoordinates ell (step3HyperplaneChart ell c) = c ∧
      step3HyperplaneCoordinates ell c = Fin.cons (ell c) (Fin.tail c) := by
  classical
  have he : (Pi.single 0 (1 : ℂ) : AssemblyVector) 0 = 1 := by simp
  have hc (x : AssemblyVector) :
      step3HyperplaneChart ell x = x + (x 0 - ell x) • Pi.single 0 1 := rfl
  have hd (x : AssemblyVector) :
      step3HyperplaneCoordinates ell x = x + (ell x - x 0) • Pi.single 0 1 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [hc, map_add, map_smul, hell, smul_eq_mul, mul_one]
    ring
  · simp only [hc, hd, map_add, map_smul, hell, Pi.add_apply, Pi.smul_apply, he,
      smul_eq_mul]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [hc, hd, map_add, map_smul, hell, Pi.add_apply, Pi.smul_apply, he,
      smul_eq_mul]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [hd, Pi.add_apply, Pi.smul_apply, he, smul_eq_mul, Fin.cons_zero]
      ring
    · simp [hd, Fin.tail]

/-- Restrict a polynomial to the three free coordinates on the hyperplane. -/
def step3PlaneRestriction (ell : AssemblyVector →ₗ[ℂ] ℂ)
    (p : MvPolynomial (Fin 4) ℂ) : MvPolynomial (Fin 3) ℂ :=
  Polynomial.eval 0
    (MvPolynomial.finSuccEquiv ℂ 3 (step3PolynomialPullback (step3HyperplaneChart ell) p))

/-- The determinant of the slice combination, as an actual polynomial. -/
def step3DeterminantPolynomial (T : Tensor3 ℂ 4 4 4) : MvPolynomial (Fin 4) ℂ :=
  Matrix.det (fun i j ↦ ∑ k, MvPolynomial.C (T k i j) * MvPolynomial.X k)

theorem step3_polynomial_chart_eval (ell : AssemblyVector →ₗ[ℂ] ℂ)
    (hell : ell (Pi.single 0 1) = 1) (p : MvPolynomial (Fin 4) ℂ)
    (c : AssemblyVector) :
    Polynomial.eval₂ (MvPolynomial.eval (Fin.tail c)) (ell c)
      (MvPolynomial.finSuccEquiv ℂ 3
        (step3PolynomialPullback (step3HyperplaneChart ell) p)) =
      MvPolynomial.eval c p := by
  rw [Polynomial.eval₂_eq_eval_map, ← MvPolynomial.eval_eq_eval_mv_eval',
    ← (step3_hyperplane_coordinates ell hell c).2.2.2,
    step3_polynomial_pullback_eval, (step3_hyperplane_coordinates ell hell c).2.1]

theorem step3_plane_restriction_eval (ell : AssemblyVector →ₗ[ℂ] ℂ)
    (p : MvPolynomial (Fin 4) ℂ) (v : Fin 3 → ℂ) :
    MvPolynomial.eval v (step3PlaneRestriction ell p) =
      MvPolynomial.eval (step3HyperplaneChart ell (Fin.cons 0 v)) p := by
  rw [step3PlaneRestriction, MvPolynomial.eval_polynomial_eval_finSuccEquiv]
  simpa +unfoldPartialApp only [map_zero, Fin.cons] using
    step3_polynomial_pullback_eval (step3HyperplaneChart ell) p (Fin.cons 0 v)

/-- Two nonempty polynomial opens on a linear hyperplane meet. -/
theorem step3_hyperplane_open_inter (ell : AssemblyVector →ₗ[ℂ] ℂ)
    (hell : ell (Pi.single 0 1) = 1) (p q : MvPolynomial (Fin 4) ℂ)
    (hp : ∃ c, ell c = 0 ∧ MvPolynomial.eval c p ≠ 0)
    (hq : ∃ c, ell c = 0 ∧ MvPolynomial.eval c q ≠ 0) :
    ∃ c, ell c = 0 ∧ MvPolynomial.eval c (p * q) ≠ 0 := by
  have hn (s : MvPolynomial (Fin 4) ℂ)
      (hs : ∃ c, ell c = 0 ∧ MvPolynomial.eval c s ≠ 0) :
      step3PlaneRestriction ell s ≠ 0 := by
    intro hz
    obtain ⟨c, hc, hs⟩ := hs
    apply hs
    have hw := (step3_hyperplane_coordinates ell hell c).2.1
    rw [(step3_hyperplane_coordinates ell hell c).2.2.2, hc] at hw
    rw [← hw, ← step3_plane_restriction_eval, hz, map_zero]
  obtain ⟨v, hv⟩ : ∃ v : Fin 3 → ℂ, MvPolynomial.eval v
      (step3PlaneRestriction ell p * step3PlaneRestriction ell q) ≠ 0 := by
    by_contra! h
    exact (mul_ne_zero (hn p hp) (hn q hq))
      (MvPolynomial.funext (by simpa only [map_zero] using h))
  refine ⟨step3HyperplaneChart ell (Fin.cons 0 v), ?_, ?_⟩
  · simpa only [Fin.cons_zero] using
      (step3_hyperplane_coordinates ell hell (Fin.cons 0 v)).1
  · simpa only [map_mul, step3_plane_restriction_eval] using hv

theorem step3_determinant_polynomial_eval (T : Tensor3 ℂ 4 4 4)
    (c : AssemblyVector) :
    MvPolynomial.eval c (step3DeterminantPolynomial T) = (assemblyCombination T c).det := by
  let F : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) ℂ) :=
    fun i j ↦ ∑ k, MvPolynomial.C (T k i j) * MvPolynomial.X k
  change (MvPolynomial.eval c) F.det = _
  calc
    _ = ((MvPolynomial.eval c).mapMatrix F).det := (MvPolynomial.eval c).map_det F
    _ = _ := by
      apply congrArg Matrix.det
      ext i j
      change (MvPolynomial.eval c) (∑ k, MvPolynomial.C (T k i j) * MvPolynomial.X k) =
        (assemblyCombination T c) i j
      simp [assemblyCombination, mul_comm]

/-- Removing the maximal power of a hyperplane equation leaves a factor nonzero on it. -/
theorem step3_hyperplane_residual (ell : AssemblyVector →ₗ[ℂ] ℂ)
    (hell : ell (Pi.single 0 1) = 1) (f : MvPolynomial (Fin 4) ℂ)
    (hf : MvPolynomial.eval (Pi.single 0 1) f ≠ 0) :
    ∃ (k : ℕ) (r : MvPolynomial (Fin 4) ℂ),
      (∃ c, ell c = 0 ∧ MvPolynomial.eval c r ≠ 0) ∧
      ∀ c, MvPolynomial.eval c f = ell c ^ k * MvPolynomial.eval c r := by
  classical
  let P := MvPolynomial.finSuccEquiv ℂ 3
    (step3PolynomialPullback (step3HyperplaneChart ell) f)
  have hP : P ≠ 0 := by
    intro hz
    apply hf
    rw [← step3_polynomial_chart_eval ell hell f (Pi.single 0 1)]
    change Polynomial.eval₂ _ _ P = 0
    rw [hz, Polynomial.eval₂_zero]
  obtain ⟨R, hR, hndvd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP 0
  have hR0 : R.eval 0 ≠ 0 := fun hz ↦ hndvd (Polynomial.dvd_iff_isRoot.mpr hz)
  let u : MvPolynomial (Fin 4) ℂ := (MvPolynomial.finSuccEquiv ℂ 3).symm R
  let r := step3PolynomialPullback (step3HyperplaneCoordinates ell) u
  have hr (c : AssemblyVector) : MvPolynomial.eval c r =
      Polynomial.eval₂ (MvPolynomial.eval (Fin.tail c)) (ell c) R := by
    change MvPolynomial.eval c
      (step3PolynomialPullback (step3HyperplaneCoordinates ell) u) = _
    rw [step3_polynomial_pullback_eval,
      (step3_hyperplane_coordinates ell hell c).2.2.2,
      MvPolynomial.eval_eq_eval_mv_eval']
    simp only [u, AlgEquiv.apply_symm_apply, Polynomial.eval_map]
  obtain ⟨v, hv⟩ : ∃ v : Fin 3 → ℂ, MvPolynomial.eval v (R.eval 0) ≠ 0 := by
    by_contra! h
    exact hR0 (MvPolynomial.funext (by simpa only [map_zero] using h))
  refine ⟨P.rootMultiplicity 0, r, ?_, ?_⟩
  · refine ⟨step3HyperplaneChart ell (Fin.cons 0 v), ?_, ?_⟩
    · simpa only [Fin.cons_zero] using
        (step3_hyperplane_coordinates ell hell (Fin.cons 0 v)).1
    · have hu : MvPolynomial.eval v (R.eval 0) = MvPolynomial.eval (Fin.cons 0 v) u := by
        simpa +unfoldPartialApp only [u, AlgEquiv.apply_symm_apply, map_zero, Fin.cons] using
          MvPolynomial.eval_polynomial_eval_finSuccEquiv (x := v) u 0
      change MvPolynomial.eval _
        (step3PolynomialPullback (step3HyperplaneCoordinates ell) u) ≠ 0
      rw [step3_polynomial_pullback_eval,
        (step3_hyperplane_coordinates ell hell (Fin.cons 0 v)).2.2.1]
      exact hu ▸ hv
  · intro c
    calc
      MvPolynomial.eval c f = Polynomial.eval₂ (MvPolynomial.eval (Fin.tail c))
          (ell c) P := (step3_polynomial_chart_eval ell hell f c).symm
      _ = ell c ^ P.rootMultiplicity 0 *
          Polynomial.eval₂ (MvPolynomial.eval (Fin.tail c)) (ell c) R := by
        conv_lhs => rw [hR]
        simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X,
          map_zero, sub_zero]
      _ = _ := by rw [hr c]

/-- A polynomial vanishing on a punctured coefficient line also vanishes at its origin. -/
theorem step3_polynomial_line_zero (p : MvPolynomial (Fin 4) ℂ)
    (c d : AssemblyVector)
    (h : ∀ t : ℂ, t ≠ 0 → MvPolynomial.eval (c + t • d) p = 0) :
    MvPolynomial.eval c p = 0 := by
  let line : Polynomial ℂ := MvPolynomial.eval₂ Polynomial.C
    (fun i ↦ Polynomial.C (c i) + Polynomial.X * Polynomial.C (d i)) p
  have he (t : ℂ) : line.eval t = MvPolynomial.eval (c + t • d) p := by
    dsimp only [line]
    rw [MvPolynomial.polynomial_eval_eval₂]
    have hcomp : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ := by
      ext z
      simp
    rw [hcomp, MvPolynomial.eval₂_id]
    apply congrArg (fun x ↦ MvPolynomial.eval x p)
    funext i
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hline : line = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono
    intro t ht
    change line.eval t = 0
    rw [he]
    exact h t (by simpa using ht)
  simpa [hline] using (he 0).symm

/-- §1: a noncyclic plane is contained in one of the finitely many eigen-hyperplanes.
This obligation is pointwise and does not assert persistence of the selected root. -/
def Gap_Step3NonunitHyperplane : Prop :=
  ∀ T c ω, AssemblyCyclicData T c ω → AssemblyNoncyclicRoot T c ω →
    Step3HyperplaneRoot T c ω

/-- §1: finite choice, polynomial identity descent, and a complement frame.
The resulting test holds for every symmetrizer, including singular ones. -/
def Gap_Step3HyperplanePersistence : Prop :=
  ∀ T, AssemblyStanding T → AssemblyGeneral T (Step3HyperplaneRoot T) →
    Step3RestrictedInput T

/-- §2.1: the annihilator through a general point is contained in this component.
The rank-nullity calculation producing its projective line is proved below. -/
def Gap_Step3AnnihilatorComponent : Prop :=
  ∀ T ell, AssemblyStanding T → Step3RepeatedFactor T ell → Step3OrbitKernelInput T ell →
    Step3KernelAnnihilatorInput T ell

/-- §2.1: the nonconstant rational kernel map, finite adjugate base locus, and
intersection of its fibre lines produce one rank-two base point. -/
def Gap_Step3KernelBasePoint : Prop :=
  ∀ T ell, AssemblyStanding T → Step3RepeatedFactor T ell → Step3KernelFibreInput T ell →
    ∃ b : AssemblyVector, ell b = 0 ∧ (assemblyCombination T b).rank = 2 ∧
      Step3GeneralOn (ell.ker : Set AssemblyVector) (fun c ↦
        (assemblyCombination T c).rank = 3 ∧
          LinearMap.ker (assemblyCombination T c).mulVecLin ≤
            LinearMap.ker (assemblyCombination T b).mulVecLin)

/-- §2: multiplicities of the generic characteristic polynomial equal the
exponents of the homogeneous determinant factors. Includes normalization at `I`. -/
def Gap_Step3DeterminantFactors : Prop :=
  ∀ T, AssemblyStanding T → (∃ c, AssemblyCyclic (assemblyCombination T c)) →
    Step3DeterminantCases T

/-- §2.2, repeated linear factor: equation (2) in all block types, cluster
persistence, the simple-root Schur test, and generic descent to a left or right orbit. -/
def Gap_Step3FixedRepeated : Prop :=
  ∀ T ell, AssemblyStanding T → Step3RepeatedFactor T ell → Step3FixedInput T →
    Step3PlaneInput T

/-- §2.2, irreducible quadratic square: the fixed member gives a second independent
coefficient vector with the same two null vectors on a nonempty quadric open. -/
def Gap_Step3FixedQuadratic : Prop :=
  ∀ T Q, AssemblyStanding T → Step3Quadratic T Q → Step3FixedInput T →
    Step3FixedNullLines T Q

/-- Constructible selection on the complement of the general fixed case.
Negating `Step3FixedInput` alone is never used as a pointwise witness. -/
def Gap_Step3MovingSelection : Prop :=
  ∀ T, AssemblyStanding T → Step3RestrictedInput T → ¬ Step3FixedInput T →
    AssemblyGeneral T (fun c ω ↦ ∃ D : Step3RestrictedData T c ω, ¬ Step3FixedMember D)

/-- §2.3, repeated factor: derive (3), treat a simple moving root by its second
directional derivatives, and descend to the repeated plane, allowing transposition. -/
def Gap_Step3MovingRepeated : Prop :=
  ∀ T ell, AssemblyStanding T → Step3RepeatedFactor T ell → Step3MovingInput T →
    Step3PlaneInput T

/-- §2.3, quadratic square: (3), exclusion of a common eigenline, and conjugating
the two roots give a fixed invariant plane. -/
def Gap_Step3MovingQuadratic : Prop :=
  ∀ T Q, AssemblyStanding T → Step3Quadratic T Q → Step3MovingInput T →
    Step3InvariantPlane T

/-- The coefficient annihilator cannot leave the selected determinant component generically. -/
theorem gap_step3AnnihilatorComponent : Gap_Step3AnnihilatorComponent := by
  intro T ell hT hell hinput
  obtain ⟨q, ⟨c₀, hc₀, hq₀⟩, hq⟩ := hinput
  have hF : MvPolynomial.eval (Pi.single 0 1) (step3DeterminantPolynomial T) ≠ 0 := by
    rw [step3_determinant_polynomial_eval]
    simp [assemblyCombination, Pi.single_apply, hT.1]
  obtain ⟨k, r, hr, hfactor⟩ :=
    step3_hyperplane_residual ell hell.1 (step3DeterminantPolynomial T) hF
  obtain ⟨c₁, hc₁, hqr₁⟩ :=
    step3_hyperplane_open_inter ell hell.1 q r ⟨c₀, hc₀, hq₀⟩ hr
  refine ⟨q * r, ⟨c₁, hc₁, hqr₁⟩, ?_⟩
  intro c hc hne
  rw [map_mul] at hne
  obtain ⟨hqc, hrc⟩ := mul_ne_zero_iff.mp hne
  obtain ⟨hrank, e, he, hker, horbit⟩ := hq c hc hqc
  refine ⟨hrank, e, he, hker, horbit, ?_⟩
  intro d hd
  change ell d = 0
  by_contra hdell
  apply hrc
  apply step3_polynomial_line_zero r c d
  intro t ht
  have hdet : (assemblyCombination T (c + t • d)).det = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨e, he, ?_⟩
    change step3Evaluation T e (c + t • d) = 0
    have hcE : step3Evaluation T e c = 0 := hker
    have hdE : step3Evaluation T e d = 0 := hd
    rw [map_add, map_smul, hcE, hdE, smul_zero, add_zero]
  have hprod := hfactor (c + t • d)
  rw [step3_determinant_polynomial_eval, hdet] at hprod
  apply (mul_eq_zero.mp hprod.symm).resolve_left
  have hc0 : ell c = 0 := hc
  exact pow_ne_zero k (by
    simpa only [map_add, map_smul, hc0, zero_add, smul_eq_mul] using mul_ne_zero ht hdell)

/-- The orbit bound gives an annihilator of dimension at least two by rank-nullity. -/
theorem step3_annihilator_dimension (T : Tensor3 ℂ 4 4 4) (e : AssemblyVector)
    (h : Module.finrank ℂ (step3Orbit T e) ≤ 2) :
    2 ≤ Module.finrank ℂ (LinearMap.ker (step3Evaluation T e)) := by
  have hR : LinearMap.range (step3Evaluation T e) ≤ step3Orbit T e := by
    rintro x ⟨c, rfl⟩
    exact Submodule.subset_span (Set.mem_range_self c)
  have hr := (Submodule.finrank_mono hR).trans h
  have hd := (step3Evaluation T e).finrank_range_add_finrank_ker
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
  omega

/-- The restriction gap splits into pointwise extraction and generic identity descent. -/
theorem gap_step3Restriction_of_hyperplane_subgaps
    (hextract : Gap_Step3NonunitHyperplane) (hpersist : Gap_Step3HyperplanePersistence) :
    Gap_Step3Restriction := by
  intro T hT _ hobs
  apply hpersist T hT
  obtain ⟨q, hq, h⟩ := hobs
  refine ⟨q, hq, ?_⟩
  intro c ω hcw hne
  exact hextract T c ω hcw (h c ω hcw hne)

/-- Fibre-line geometry supplies a rank-two base point; its kernel is the required plane. -/
theorem gap_step3KernelLines_of_fibre_subgaps
    (hcomponent : Gap_Step3AnnihilatorComponent) (hbase : Gap_Step3KernelBasePoint) :
    Gap_Step3KernelLines := by
  intro T ell hT hell hinput
  obtain ⟨q, hq, h⟩ := hcomponent T ell hT hell hinput
  have hfibre : Step3KernelFibreInput T ell := by
    refine ⟨q, hq, ?_⟩
    intro c hc hne
    obtain ⟨hr, e, he, hzero, hd, hann⟩ := h c hc hne
    exact ⟨hr, e, he, hzero, step3_annihilator_dimension T e hd, hann⟩
  obtain ⟨b, _, hb, hgeneral⟩ := hbase T ell hT hell hfibre
  refine ⟨LinearMap.ker (assemblyCombination T b).mulVecLin, ?_, hgeneral⟩
  have hd := (assemblyCombination T b).mulVecLin.finrank_range_add_finrank_ker
  change (assemblyCombination T b).rank +
    Module.finrank ℂ (LinearMap.ker (assemblyCombination T b).mulVecLin) =
      Module.finrank ℂ AssemblyVector at hd
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
  rw [hb] at hd
  exact Nat.add_left_cancel hd

/-- Fixed members reduce separately on a repeated plane and on a quadratic square. -/
theorem gap_step3FixedMember_of_factor_subgaps
    (hfactors : Gap_Step3DeterminantFactors) (hrepeated : Gap_Step3FixedRepeated)
    (hquadratic : Gap_Step3FixedQuadratic) : Gap_Step3FixedMember := by
  intro T hT hfixed
  have hcyc : ∃ c, AssemblyCyclic (assemblyCombination T c) := by
    obtain ⟨q, ⟨c, ω, hc, _⟩, _⟩ := hfixed
    exact ⟨c, hc.1⟩
  rcases hfactors T hT hcyc with ⟨ell, hell⟩ | ⟨Q, hQ⟩
  · exact Or.inl (hrepeated T ell hT hell hfixed)
  · exact Or.inr ⟨Q, hQ, Or.inr (hquadratic T Q hT hQ hfixed)⟩

/-- Generic selection is explicit: only after obtaining a nonempty open of nonfixed
data do we apply the pointwise dichotomy and descend the moving alternative. -/
theorem gap_step3MovingMember_of_factor_subgaps
    (hfactors : Gap_Step3DeterminantFactors) (hselection : Gap_Step3MovingSelection)
    (hrepeated : Gap_Step3MovingRepeated) (hquadratic : Gap_Step3MovingQuadratic) :
    Gap_Step3MovingMember := by
  intro T hT hrestricted hnotfixed
  have hmoving : Step3MovingInput T := by
    obtain ⟨q, hq, h⟩ := hselection T hT hrestricted hnotfixed
    refine ⟨q, hq, ?_⟩
    intro c ω hc hne
    obtain ⟨D, hn⟩ := h c ω hc hne
    exact ⟨D, (step3_restriction_dichotomy D).resolve_left hn⟩
  have hcyc : ∃ c, AssemblyCyclic (assemblyCombination T c) := by
    obtain ⟨q, ⟨c, ω, hc, _⟩, _⟩ := hrestricted
    exact ⟨c, hc.1⟩
  rcases hfactors T hT hcyc with ⟨ell, hell⟩ | ⟨Q, hQ⟩
  · exact Or.inl (hrepeated T ell hT hell hmoving)
  · exact Or.inr ⟨Q, hQ, Or.inl (hquadratic T Q hT hQ hmoving)⟩

end Maxrank444
