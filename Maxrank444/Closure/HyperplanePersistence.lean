module

public import Maxrank444.Closure.NonunitPlane

/-!
# Finite selection and polynomial descent for persistent eigen-hyperplanes

The restriction test is a polynomial identity in the symmetrizer, including
singular symmetrizers. Finite selection must retain a genuine root witness;
vanishing restriction minors alone do not assert skew rank two.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.HyperplanePersistence

open scoped BigOperators

/-- A nonzero complex polynomial has a point where it does not vanish. -/
theorem exists_eval_ne_zero {ι : Type*} (p : MvPolynomial ι ℂ) (hp : p ≠ 0) :
    ∃ x : ι → ℂ, MvPolynomial.eval x p ≠ 0 := by
  contrapose! hp
  exact MvPolynomial.funext (by simpa only [map_zero] using hp)

/-- Polynomial identities descend from any nonempty basic open. -/
theorem eq_zero_of_eval_zero_on_open {ι : Type*}
    (q p : MvPolynomial ι ℂ) (hq : q ≠ 0)
    (h : ∀ x : ι → ℂ, MvPolynomial.eval x q ≠ 0 → MvPolynomial.eval x p = 0) :
    p = 0 := by
  have hprod : q * p = 0 := MvPolynomial.funext (fun x ↦ by
    simp only [map_mul, map_zero]
    by_cases hx : MvPolynomial.eval x q = 0
    · exact mul_eq_zero_of_left hx _
    · exact mul_eq_zero_of_right _ (h x hx))
  exact (mul_eq_zero.mp hprod).resolve_left hq

/-- A finite polynomial cover of a basic open has an identically vanishing
member which is actually witnessed on that open. `W` may include nonvanishing
conditions such as the nonzero-rank test. -/
theorem finite_selection {ι I J : Type*} [Fintype I]
    (q : MvPolynomial ι ℂ) (hq : q ≠ 0)
    (p : I → J → MvPolynomial ι ℂ) (W : I → (ι → ℂ) → Prop)
    (hcover : ∀ x, MvPolynomial.eval x q ≠ 0 → ∃ i, W i x)
    (hzero : ∀ i x, W i x → ∀ j, MvPolynomial.eval x (p i j) = 0) :
    ∃ i, (∀ j, p i j = 0) ∧ ∃ x, MvPolynomial.eval x q ≠ 0 ∧ W i x := by
  classical
  by_contra! h
  let A := {i : I // ∃ x, MvPolynomial.eval x q ≠ 0 ∧ W i x}
  have hbad : ∀ i : A, ∃ j, p i.val j ≠ 0 := by
    intro i
    by_contra! hi
    obtain ⟨x, hx, hw⟩ := i.property
    exact h i.val hi x hx hw
  choose j hj using hbad
  obtain ⟨x, hx⟩ := exists_eval_ne_zero
    (q * ∏ i : A, p i.val (j i))
    (mul_ne_zero hq (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hj i)))
  have hx' : MvPolynomial.eval x q ≠ 0 ∧
      ∀ i : A, MvPolynomial.eval x (p i.val (j i)) ≠ 0 := by
    simpa only [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
      Finset.mem_univ, forall_true_left] using hx
  obtain ⟨i, hi⟩ := hcover x hx'.1
  exact hx'.2 ⟨i, x, hx'.1, hi⟩ (hzero i x hi (j ⟨i, x, hx'.1, hi⟩))

/-- The coordinate polynomial of a linear functional on a finite parameter space. -/
def linearPolynomial {ι : Type*} [Fintype ι] (f : (ι → ℂ) →ₗ[ℂ] ℂ) :
    MvPolynomial ι ℂ := by
  classical
  exact ∑ i, MvPolynomial.C (f (Pi.single i 1)) * MvPolynomial.X i

theorem linearPolynomial_eval {ι : Type*} [Fintype ι]
    (f : (ι → ℂ) →ₗ[ℂ] ℂ) (x : ι → ℂ) :
    MvPolynomial.eval x (linearPolynomial f) = f x := by
  classical
  have hs (i : ι) : (Pi.single i 1 : ι → ℂ) =
      fun j ↦ if i = j then 1 else 0 := by
    ext j
    simp only [Pi.single_apply, eq_comm]
  simpa [linearPolynomial, hs, mul_comm] using
    (LinearMap.pi_apply_eq_sum_univ f x).symm

/-- One restriction entry, as a polynomial in arbitrary linear symmetrizer coordinates. -/
def restrictionPolynomial {ι : Type*} [Fintype ι]
    (σ : (ι → ℂ) →ₗ[ℂ] AssemblyMatrix)
    (E : Matrix (Fin 4) (Fin 3) ℂ) (A : AssemblyMatrix) (i : Fin 3) :
    MvPolynomial ι ℂ :=
  linearPolynomial ((LinearMap.proj i).comp ((step3RestrictionLinear E A).comp σ))

theorem restrictionPolynomial_eval {ι : Type*} [Fintype ι]
    (σ : (ι → ℂ) →ₗ[ℂ] AssemblyMatrix)
    (E : Matrix (Fin 4) (Fin 3) ℂ) (A : AssemblyMatrix) (i : Fin 3) (x : ι → ℂ) :
    MvPolynomial.eval x (restrictionPolynomial σ E A i) =
      step3Restriction E (σ x) A i :=
  linearPolynomial_eval _ x

/-- A two-row minor of the restriction columns. -/
def minorPolynomial {ι : Type*} [Fintype ι]
    (σ : (ι → ℂ) →ₗ[ℂ] AssemblyMatrix)
    (E : Matrix (Fin 4) (Fin 3) ℂ) (A B : AssemblyMatrix) (ij : Fin 3 × Fin 3) :
    MvPolynomial ι ℂ :=
  restrictionPolynomial σ E A ij.1 * restrictionPolynomial σ E B ij.2 -
    restrictionPolynomial σ E A ij.2 * restrictionPolynomial σ E B ij.1

theorem minorPolynomial_eval {ι : Type*} [Fintype ι]
    (σ : (ι → ℂ) →ₗ[ℂ] AssemblyMatrix)
    (E : Matrix (Fin 4) (Fin 3) ℂ) (A B : AssemblyMatrix) (i j : Fin 3) (x : ι → ℂ) :
    MvPolynomial.eval x (minorPolynomial σ E A B (i, j)) =
      step3Restriction E (σ x) A i * step3Restriction E (σ x) B j -
        step3Restriction E (σ x) A j * step3Restriction E (σ x) B i := by
  simp only [minorPolynomial, map_sub, map_mul, restrictionPolynomial_eval]

/-- Identically zero minors give the restriction test on the whole symmetrizer
space, including singular forms. Only surjectivity of the coordinates is used. -/
theorem restrictionTest_of_minorPolynomial_zero {ι : Type*} [Fintype ι]
    (M A B : AssemblyMatrix) (E : Matrix (Fin 4) (Fin 3) ℂ)
    (σ : (ι → ℂ) →ₗ[ℂ] AssemblyMatrix)
    (hσ : ∀ τ, Step3Symmetrizer M τ → ∃ x, σ x = τ)
    (hp : ∀ ij, minorPolynomial σ E A B ij = 0) : Step3RestrictionTest M A B E := by
  intro τ hτ i j
  obtain ⟨x, rfl⟩ := hσ τ hτ
  apply sub_eq_zero.mp
  rw [← minorPolynomial_eval σ E A B i j x, hp, map_zero]

/-- A restriction identity on a nonempty polynomial open holds on every
symmetrizer. Invertibility need only be encoded in the open polynomial. -/
theorem restrictionTest_of_open {ι : Type*} [Fintype ι]
    (M A B : AssemblyMatrix) (E : Matrix (Fin 4) (Fin 3) ℂ)
    (σ : (ι → ℂ) →ₗ[ℂ] AssemblyMatrix)
    (hσ : ∀ τ, Step3Symmetrizer M τ → ∃ x, σ x = τ)
    (q : MvPolynomial ι ℂ) (hq : q ≠ 0)
    (h : ∀ x, MvPolynomial.eval x q ≠ 0 → ∀ i j,
      step3Restriction E (σ x) A i * step3Restriction E (σ x) B j =
        step3Restriction E (σ x) A j * step3Restriction E (σ x) B i) :
    Step3RestrictionTest M A B E := by
  apply restrictionTest_of_minorPolynomial_zero M A B E σ hσ
  intro ij
  apply eq_zero_of_eval_zero_on_open q _ hq
  intro x hx
  rw [minorPolynomial_eval, h x hx, sub_self]

/-- Finite eigen-hyperplane selection in a fixed symmetrizer fibre. The
selected hyperplane satisfies the test for every symmetrizer and retains
an actual witness on the original open, carried by the arbitrary predicate `W`. -/
theorem finite_restriction_selection {ι I : Type*} [Fintype ι] [Fintype I]
    (M A B : AssemblyMatrix) (E : I → Matrix (Fin 4) (Fin 3) ℂ)
    (σ : (ι → ℂ) →ₗ[ℂ] AssemblyMatrix)
    (hσ : ∀ τ, Step3Symmetrizer M τ → ∃ x, σ x = τ)
    (q : MvPolynomial ι ℂ) (hq : q ≠ 0) (W : I → (ι → ℂ) → Prop)
    (hcover : ∀ x, MvPolynomial.eval x q ≠ 0 → ∃ i, W i x)
    (hzero : ∀ i x, W i x → ∀ j k,
      step3Restriction (E i) (σ x) A j * step3Restriction (E i) (σ x) B k =
        step3Restriction (E i) (σ x) A k * step3Restriction (E i) (σ x) B j) :
    ∃ i, Step3RestrictionTest M A B (E i) ∧
      ∃ x, MvPolynomial.eval x q ≠ 0 ∧ W i x := by
  obtain ⟨i, hi, hw⟩ := finite_selection q hq
    (fun i ↦ minorPolynomial σ (E i) A B) W hcover
    (fun i x hx jk ↦ by rw [minorPolynomial_eval, hzero i x hx, sub_self])
  exact ⟨i, restrictionTest_of_minorPolynomial_zero M A B (E i) σ hσ hi, hw⟩

/-- Skew-symmetry exchanges the two arguments of the associated bilinear form. -/
theorem skew_exchange (S : AssemblyMatrix) (hS : S.transpose = -S)
    (x y : AssemblyVector) : x ⬝ᵥ S.mulVec y = -(y ⬝ᵥ S.mulVec x) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS,
    Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]

theorem skew_self (S : AssemblyMatrix) (hS : S.transpose = -S)
    (x : AssemblyVector) : x ⬝ᵥ S.mulVec x = 0 :=
  CharZero.eq_neg_self_iff.mp (skew_exchange S hS x x)

/-- A hyperplane containing the kernel of a rank-two skew form is isotropic.
The proof rules out three independent vectors in the image. -/
theorem isotropic_of_kernel (S : AssemblyMatrix) (hS : S.transpose = -S)
    (hrank : S.rank ≤ 2) (ρ : AssemblyVector) (hρ : ρ ≠ 0)
    (hker : ∀ z, S.mulVec z = 0 → ρ ⬝ᵥ z = 0)
    (x y : AssemblyVector) (hx : ρ ⬝ᵥ x = 0) (hy : ρ ⬝ᵥ y = 0) :
    x ⬝ᵥ S.mulVec y = 0 := by
  classical
  by_contra hxy
  obtain ⟨z, hz⟩ : ∃ z : AssemblyVector, ρ ⬝ᵥ z ≠ 0 := by
    by_contra! h
    exact hρ (dotProduct_eq_zero ρ h)
  let v : Fin 3 → AssemblyVector := ![x, y, z]
  let w : Fin 3 → LinearMap.range S.mulVecLin :=
    fun i ↦ ⟨S.mulVec (v i), v i, rfl⟩
  have hli : LinearIndependent ℂ w := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    have hrel : S.mulVec (g 0 • x + g 1 • y + g 2 • z) = 0 := by
      simpa [w, v, Fin.sum_univ_succ, Matrix.mulVec_add, Matrix.mulVec_smul, add_assoc]
        using congrArg (fun u : LinearMap.range S.mulVecLin ↦ u.val) hg
    have h2 : g 2 = 0 := by
      have hk := hker _ hrel
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hx, hy,
        mul_zero, zero_add] at hk
      exact (mul_eq_zero.mp hk).resolve_right hz
    have hr : g 0 • S.mulVec x + g 1 • S.mulVec y = 0 := by
      simpa only [Matrix.mulVec_add, Matrix.mulVec_smul, h2, zero_smul, add_zero]
        using hrel
    have h1 : g 1 = 0 := by
      have hk := congrArg (fun u ↦ x ⬝ᵥ u) hr
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, skew_self S hS x,
        mul_zero, zero_add, dotProduct_zero] at hk
      exact (mul_eq_zero.mp hk).resolve_right hxy
    have h0 : g 0 = 0 := by
      have hk := congrArg (fun u ↦ y ⬝ᵥ u) hr
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, h1,
        zero_mul, add_zero, dotProduct_zero, skew_exchange S hS y x] at hk
      exact (mul_eq_zero.mp hk).resolve_right (neg_ne_zero.mpr hxy)
    fin_cases i <;> assumption
  have hd := hli.fintype_card_le_finrank
  change 3 ≤ S.rank at hd
  omega

/-- The concrete rank-two root test implies zero restriction on its hyperplane. -/
theorem restriction_zero_of_root (ω A : AssemblyMatrix) (hω : ω.transpose = ω)
    (ρ : AssemblyVector) (hρ : ρ ≠ 0) (E : Matrix (Fin 4) (Fin 3) ℂ)
    (hE : ∀ y, ρ ⬝ᵥ E.mulVec y = 0)
    (hrank : (assemblySkewFor ω A).rank = 2)
    (hker : ∀ x, (assemblySkewFor ω A).mulVec x = 0 → ρ ⬝ᵥ x = 0) :
    step3Restriction E ω A = 0 := by
  have hS : (assemblySkewFor ω A).transpose = -assemblySkewFor ω A := by
    simp [assemblySkewFor, Matrix.transpose_sub, Matrix.transpose_mul, hω]
  have hcol (i : Fin 3) : ρ ⬝ᵥ E.transpose i = 0 := by
    simpa only [Matrix.mulVec_single_one, Matrix.col, Matrix.transpose_apply] using
      hE (Pi.single i 1)
  have hz : E.transpose * assemblySkewFor ω A * E = 0 := by
    ext i j
    rw [Matrix.mul_mul_apply]
    exact isotropic_of_kernel _ hS hrank.le ρ hρ hker _ _ (hcol i) (hcol j)
  simp [step3Restriction, hz]

/-- A nontrivial relation between the two restriction columns kills all minors. -/
theorem minors_of_relation (P Q : Fin 3 → ℂ) (s t : ℂ)
    (hst : s ≠ 0 ∨ t ≠ 0) (h : s • P + t • Q = 0) (i j : Fin 3) :
    P i * Q j = P j * Q i := by
  have hi : s * P i + t * Q i = 0 := congrFun h i
  have hj : s * P j + t * Q j = 0 := congrFun h j
  apply sub_eq_zero.mp
  rcases hst with hs | ht
  · apply (mul_eq_zero.mp (show s * (P i * Q j - P j * Q i) = 0 from by
      linear_combination Q j * hi - Q i * hj)).resolve_left hs
  · apply (mul_eq_zero.mp (show t * (P i * Q j - P j * Q i) = 0 from by
      linear_combination P i * hj - P j * hi)).resolve_left ht

/-- Finite selection with genuine rank-two roots rather than an abstract
minor-vanishing hypothesis. The selected root witness is not discarded. -/
theorem finite_root_selection {ι I : Type*} [Fintype ι] [Fintype I]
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
    ∃ i, Step3RestrictionTest M A B (E i) ∧
      ∃ x, MvPolynomial.eval x q ≠ 0 ∧ ∃ s t : ℂ,
        (s ≠ 0 ∨ t ≠ 0) ∧ (assemblySkewFor (σ x) (s • A + t • B)).rank = 2 ∧
        ∀ z, (assemblySkewFor (σ x) (s • A + t • B)).mulVec z = 0 → ρ i ⬝ᵥ z = 0 := by
  apply finite_restriction_selection M A B E σ hσ q hq _ hcover
  intro i x hx j k
  obtain ⟨s, t, hst, hr, hk⟩ := hx
  have hz := restriction_zero_of_root (σ x) (s • A + t • B) (hsym x)
    (ρ i) (hρ i) (E i) (hE i) hr hk
  change step3MemberRestrictionLinear (E i) (σ x) (s • A + t • B) = 0 at hz
  rw [map_add, map_smul, map_smul] at hz
  exact minors_of_relation _ _ s t hst hz j k

/-- Every nonzero covector has a three-column hyperplane frame. -/
theorem hyperplane_frame (ρ : AssemblyVector) (hρ : ρ ≠ 0) :
    ∃ E : Matrix (Fin 4) (Fin 3) ℂ, ∀ x,
      (∃ y, E.mulVec y = x) ↔ ρ ⬝ᵥ x = 0 := by
  let f : Module.Dual ℂ AssemblyVector := dotProductBilin ℂ ℂ ρ
  have hf : f ≠ 0 := by
    intro hf
    apply hρ
    apply dotProduct_eq_zero
    intro x
    exact DFunLike.congr_fun hf x
  have hd : Module.finrank ℂ f.ker = 3 := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hf
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    omega
  let e : (Fin 3 → ℂ) ≃ₗ[ℂ] f.ker := (Module.finBasisOfFinrankEq ℂ f.ker hd).equivFun.symm
  let g : (Fin 3 → ℂ) →ₗ[ℂ] AssemblyVector := f.ker.subtype.comp e.toLinearMap
  let E := LinearMap.toMatrix' g
  have hE (y : Fin 3 → ℂ) : E.mulVec y = (e y).val := LinearMap.toMatrix'_mulVec g y
  refine ⟨E, fun x ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨y, rfl⟩
    rw [hE]
    exact (e y).property
  · intro hx
    refine ⟨e.symm ⟨x, hx⟩, ?_⟩
    rw [hE, e.apply_symm_apply]

/-- For a fixed cyclic matrix, a genuine obstructed root on a polynomial open
selects one eigen-hyperplane whose restriction test holds for all symmetrizers.
The conclusion also retains a rank-two root on that same hyperplane. -/
theorem eigen_hyperplane_selection {ι : Type*} [Fintype ι]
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
    ∃ (ρ : AssemblyVector) (θ : ℂ) (E : Matrix (Fin 4) (Fin 3) ℂ),
      ρ ≠ 0 ∧ Matrix.vecMul ρ M = θ • ρ ∧
      (∀ z, (∃ y, E.mulVec y = z) ↔ ρ ⬝ᵥ z = 0) ∧
      Step3RestrictionTest M A B E ∧
      ∃ x, MvPolynomial.eval x q ≠ 0 ∧ ∃ s t : ℂ,
        (s ≠ 0 ∨ t ≠ 0) ∧ (assemblySkewFor (σ x) (s • A + t • B)).rank = 2 ∧
        ∀ z, (assemblySkewFor (σ x) (s • A + t • B)).mulVec z = 0 → ρ ⬝ᵥ z = 0 := by
  classical
  let f : Module.End ℂ AssemblyVector := M.vecMulLinear
  choose r hr using fun θ : f.Eigenvalues ↦
    Module.End.HasEigenvalue.exists_hasEigenvector (f := f) (μ := θ.val) θ.property
  choose E hE using fun θ : f.Eigenvalues ↦ hyperplane_frame (r θ) (hr θ).2
  have hc : ∀ x, MvPolynomial.eval x q ≠ 0 → ∃ i : f.Eigenvalues, ∃ s t : ℂ,
      (s ≠ 0 ∨ t ≠ 0) ∧ (assemblySkewFor (σ x) (s • A + t • B)).rank = 2 ∧
      ∀ z, (assemblySkewFor (σ x) (s • A + t • B)).mulVec z = 0 → r i ⬝ᵥ z = 0 := by
    intro x hx
    obtain ⟨s, t, ρ, θ, hst, hρn, hρM, hroot, hker⟩ := hcover x hx
    have ht : f.HasEigenvector θ ρ := ⟨Module.End.mem_eigenspace_iff.mpr hρM, hρn⟩
    let i : f.Eigenvalues := ⟨θ, Module.End.hasEigenvalue_of_hasEigenvector ht⟩
    refine ⟨i, s, t, hst, hroot, ?_⟩
    intro z hz
    exact step3_eigenrow_kernel hv (hr i).apply_eq_smul hρM hρn (hker z hz)
  obtain ⟨i, htest, hw⟩ := finite_root_selection M A B r E (fun i ↦ (hr i).2)
    (fun i y ↦ (hE i _).mp ⟨y, rfl⟩) σ hsym hσ q hq hc
  exact ⟨r i, i.val, E i, (hr i).2, (hr i).apply_eq_smul, hE i, htest, hw⟩

/-- Linear coordinates on the entire symmetrizer space, with no determinant
inverted. These coordinates therefore include singular forms. -/
def symmetrizerCoordinates (M : AssemblyMatrix) :
    (Fin (Module.finrank ℂ (step3SymmetrizerSpace M)) → ℂ) →ₗ[ℂ] AssemblyMatrix :=
  (step3SymmetrizerSpace M).subtype.comp
    (Module.finBasis ℂ (step3SymmetrizerSpace M)).equivFun.symm.toLinearMap

theorem symmetrizerCoordinates_mem (M : AssemblyMatrix)
    (x : Fin (Module.finrank ℂ (step3SymmetrizerSpace M)) → ℂ) :
    Step3Symmetrizer M (symmetrizerCoordinates M x) :=
  ((Module.finBasis ℂ (step3SymmetrizerSpace M)).equivFun.symm x).property

theorem symmetrizerCoordinates_surjective (M τ : AssemblyMatrix)
    (hτ : Step3Symmetrizer M τ) : ∃ x, symmetrizerCoordinates M x = τ := by
  refine ⟨(Module.finBasis ℂ (step3SymmetrizerSpace M)).equivFun ⟨τ, hτ⟩, ?_⟩
  simp [symmetrizerCoordinates]

/-- An entry of a linear matrix family, as a polynomial. -/
def matrixPolynomial {ι : Type*} [Fintype ι]
    (σ : (ι → ℂ) →ₗ[ℂ] AssemblyMatrix) (i j : Fin 4) : MvPolynomial ι ℂ :=
  linearPolynomial ((LinearMap.proj j).comp ((LinearMap.proj i).comp σ))

theorem matrixPolynomial_eval {ι : Type*} [Fintype ι]
    (σ : (ι → ℂ) →ₗ[ℂ] AssemblyMatrix) (i j : Fin 4) (x : ι → ℂ) :
    MvPolynomial.eval x (matrixPolynomial σ i j) = σ x i j :=
  linearPolynomial_eval _ x

/-- Restrict the joint assembly-open polynomial to a fixed coefficient fibre. -/
def fibrePolynomial {ι : Type*} [Fintype ι] (c : AssemblyVector)
    (σ : (ι → ℂ) →ₗ[ℂ] AssemblyMatrix)
    (q : MvPolynomial (Fin 4 ⊕ (Fin 4 × Fin 4)) ℂ) : MvPolynomial ι ℂ :=
  MvPolynomial.eval₂ MvPolynomial.C
    (Sum.elim (fun i ↦ MvPolynomial.C (c i))
      (fun ij ↦ matrixPolynomial σ ij.1 ij.2)) q

theorem fibrePolynomial_eval {ι : Type*} [Fintype ι] (c : AssemblyVector)
    (σ : (ι → ℂ) →ₗ[ℂ] AssemblyMatrix)
    (q : MvPolynomial (Fin 4 ⊕ (Fin 4 × Fin 4)) ℂ) (x : ι → ℂ) :
    MvPolynomial.eval x (fibrePolynomial c σ q) =
      MvPolynomial.eval (Sum.elim c (fun ij ↦ σ x ij.1 ij.2)) q := by
  rw [fibrePolynomial, ← MvPolynomial.eval_assoc]
  apply congrArg (fun y ↦ MvPolynomial.eval y q)
  funext i
  cases i <;> simp [matrixPolynomial_eval]

/-- The determinant of a linear matrix family is a polynomial in its parameters. -/
theorem matrixPolynomial_det_eval {ι : Type*} [Fintype ι]
    (σ : (ι → ℂ) →ₗ[ℂ] AssemblyMatrix) (x : ι → ℂ) :
    MvPolynomial.eval x (Matrix.det (Matrix.of (matrixPolynomial σ))) = (σ x).det := by
  calc
    _ = ((MvPolynomial.eval x).mapMatrix (Matrix.of (matrixPolynomial σ))).det :=
      (MvPolynomial.eval x).map_det _
    _ = (σ x).det := by
      apply congrArg Matrix.det
      ext i j
      exact matrixPolynomial_eval σ i j x

/-- A joint nonempty assembly open restricts to a nonempty polynomial open in
one full symmetrizer fibre. The determinant factor enforces admissibility,
while the coordinate space itself still includes singular symmetrizers. -/
theorem general_fibre (T : Tensor3 ℂ 4 4 4)
    (P : AssemblyVector → AssemblyMatrix → Prop) (h : AssemblyGeneral T P) :
    ∃ c : AssemblyVector, AssemblyCyclic (assemblyCombination T c) ∧
      ∃ p : MvPolynomial (Fin (Module.finrank ℂ
        (step3SymmetrizerSpace (assemblyCombination T c)))) ℂ,
        p ≠ 0 ∧ ∀ x, MvPolynomial.eval x p ≠ 0 →
          AssemblyCyclicData T c (symmetrizerCoordinates (assemblyCombination T c) x) ∧
            P c (symmetrizerCoordinates (assemblyCombination T c) x) := by
  obtain ⟨q, ⟨c, ω, hdata, hq⟩, hP⟩ := h
  let M := assemblyCombination T c
  let σ := symmetrizerCoordinates M
  obtain ⟨x₀, hx₀⟩ := symmetrizerCoordinates_surjective M ω
    ⟨hdata.2.1, hdata.2.2.2⟩
  let p := fibrePolynomial c σ q * Matrix.det (Matrix.of (matrixPolynomial σ))
  have he (x) : MvPolynomial.eval x p =
      MvPolynomial.eval (Sum.elim c (fun ij ↦ σ x ij.1 ij.2)) q * (σ x).det := by
    change MvPolynomial.eval x
      (fibrePolynomial c σ q * Matrix.det (Matrix.of (matrixPolynomial σ))) = _
    rw [map_mul, fibrePolynomial_eval, matrixPolynomial_det_eval]
  refine ⟨c, hdata.1, p, ?_, ?_⟩
  · intro hp
    have hn : MvPolynomial.eval x₀ p ≠ 0 := by
      rw [he, show σ x₀ = ω from hx₀]
      exact mul_ne_zero hq hdata.2.2.1
    exact hn (by rw [hp, map_zero])
  · intro x hx
    rw [he, mul_ne_zero_iff] at hx
    have hσ := symmetrizerCoordinates_mem M x
    have hd : AssemblyCyclicData T c (σ x) := ⟨hdata.1, hσ.1, hx.2, hσ.2⟩
    exact ⟨hd, hP c (σ x) hd hx.1⟩

/-- The coefficient-to-slice map used to transport complement frames. -/
def combinationLinear (T : Tensor3 ℂ 4 4 4) : AssemblyVector →ₗ[ℂ] AssemblyMatrix where
  toFun := assemblyCombination T
  map_add' c d := by
    simp [assemblyCombination, add_smul, Finset.sum_add_distrib]
  map_smul' a c := by
    simp [assemblyCombination, Finset.smul_sum, smul_smul]

theorem combinationLinear_apply (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector) :
    combinationLinear T c = assemblyCombination T c := rfl

/-- The standing small-slice exclusion implies concision in the coefficient mode. -/
theorem combination_injective (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T) :
    Function.Injective (combinationLinear T) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro c hc
  by_contra hn
  apply hT.2.1
  refine ⟨0, c, hn, ?_⟩
  change (assemblyCombination T c).rank ≤ 1
  change assemblyCombination T c = 0 at hc
  simp only [hc, Matrix.rank_zero, zero_le]

/-- A cyclic four-by-four matrix cannot be scalar. -/
theorem cyclic_not_scalar (M : AssemblyMatrix) (hM : AssemblyCyclic M) (t : ℂ) :
    M ≠ t • (1 : AssemblyMatrix) := by
  intro hscalar
  obtain ⟨v, hv⟩ := hM
  have hrel : ∑ i : Fin 4, (![-t, 1, 0, 0] : Fin 4 → ℂ) i •
      (M ^ i.val).mulVec v = 0 := by
    simp [Fin.sum_univ_succ, hscalar, Matrix.smul_mulVec]
  have h := Fintype.linearIndependent_iff.mp hv ![-t, 1, 0, 0] hrel 1
  norm_num at h

/-- Complete `I,M` to a slice-space frame, and express every slice in it. -/
theorem complement_frame (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector)
    (hT : AssemblyStanding T) (hcyc : AssemblyCyclic (assemblyCombination T c)) :
    ∃ a b : AssemblyVector,
      LinearIndependent ℂ ![1, assemblyCombination T c,
        assemblyCombination T a, assemblyCombination T b] ∧
      ∀ r, ∃ α β s t : ℂ, assemblyCombination T r =
        α • 1 + β • assemblyCombination T c +
          s • assemblyCombination T a + t • assemblyCombination T b := by
  classical
  let e₀ : AssemblyVector := Pi.single 0 1
  have he₀ : combinationLinear T e₀ = 1 := by
    change assemblyCombination T (Pi.single 0 1) = 1
    simp [assemblyCombination, Pi.single_apply, hT.1]
  have hpair : LinearIndependent ℂ ![e₀, c] := by
    apply (LinearIndependent.pair_iff' (show e₀ ≠ 0 by
      intro h; have := congrFun h 0; simp [e₀] at this)).mpr
    intro t ht
    apply cyclic_not_scalar _ hcyc t
    rw [← ht]
    change combinationLinear T (t • e₀) = _
    rw [map_smul, he₀]
  have hlt : Submodule.span ℂ (Set.range ![e₀, c]) < ⊤ :=
    Submodule.lt_top_of_finrank_lt_finrank (by rw [finrank_span_eq_card hpair]; simp)
  obtain ⟨a, ha⟩ : ∃ a, a ∉ Submodule.span ℂ (Set.range ![e₀, c]) := by
    by_contra! h
    exact ne_of_lt hlt (Submodule.eq_top_iff'.mpr h)
  let w : Fin 3 → AssemblyVector := Fin.snoc ![e₀, c] a
  have hw : LinearIndependent ℂ w := hpair.finSnoc ha
  have hlt' : Submodule.span ℂ (Set.range w) < ⊤ :=
    Submodule.lt_top_of_finrank_lt_finrank (by rw [finrank_span_eq_card hw]; simp)
  obtain ⟨b, hb⟩ : ∃ b, b ∉ Submodule.span ℂ (Set.range w) := by
    by_contra! h
    exact ne_of_lt hlt' (Submodule.eq_top_iff'.mpr h)
  let u : Fin 4 → AssemblyVector := Fin.snoc w b
  have hu : LinearIndependent ℂ u := hw.finSnoc hb
  have heq : (fun i ↦ combinationLinear T (u i)) =
      ![1, assemblyCombination T c, assemblyCombination T a, assemblyCombination T b] := by
    funext i
    fin_cases i <;> simp [u, w, he₀, combinationLinear_apply]
  have hframe := hu.map' (combinationLinear T)
    (LinearMap.ker_eq_bot.mpr (combination_injective T hT))
  change LinearIndependent ℂ (fun i ↦ combinationLinear T (u i)) at hframe
  rw [heq] at hframe
  refine ⟨a, b, hframe, ?_⟩
  intro r
  let d := basisOfPiSpaceOfLinearIndependent hu
  let z := d.repr r
  refine ⟨z 0, z 1, z 2, z 3, ?_⟩
  have hsum : (∑ i, z i • combinationLinear T (u i)) = combinationLinear T r := by
    simpa only [z, d, map_sum, map_smul, coe_basisOfPiSpaceOfLinearIndependent] using
      congrArg (combinationLinear T) (d.sum_repr r)
  change (∑ i, z i • (fun i ↦ combinationLinear T (u i)) i) = _ at hsum
  rw [heq] at hsum
  simpa [Fin.sum_univ_succ, add_assoc, combinationLinear_apply] using hsum.symm

/-- Removing the commuting `I,M` part preserves the full skew form. -/
theorem skew_remove_commuting (ω M A B : AssemblyMatrix)
    (hM : ω * M = M.transpose * ω) (α β s t : ℂ) :
    assemblySkewFor ω (α • 1 + β • M + s • A + t • B) =
      assemblySkewFor ω (s • A + t • B) := by
  simp only [assemblySkewFor, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, hM]
  module

/-- Transport an arbitrary coefficient root to the chosen complement pencil. -/
theorem root_in_complement (T : Tensor3 ℂ 4 4 4) (c a b : AssemblyVector)
    (ω : AssemblyMatrix) (hdata : AssemblyCyclicData T c ω)
    (hspan : ∀ r, ∃ α β s t : ℂ, assemblyCombination T r =
      α • 1 + β • assemblyCombination T c +
        s • assemblyCombination T a + t • assemblyCombination T b)
    (hroot : Step3HyperplaneRoot T c ω) :
    ∃ (s t : ℂ) (ρ : AssemblyVector) (θ : ℂ), (s ≠ 0 ∨ t ≠ 0) ∧ ρ ≠ 0 ∧
      Matrix.vecMul ρ (assemblyCombination T c) = θ • ρ ∧
      (assemblySkewFor ω (s • assemblyCombination T a + t • assemblyCombination T b)).rank = 2 ∧
      ∀ z, (assemblySkewFor ω
        (s • assemblyCombination T a + t • assemblyCombination T b)).mulVec z = 0 →
          ρ ⬝ᵥ z = 0 := by
  obtain ⟨r, ρ, θ, hρ, hθ, hrank, hker⟩ := hroot
  obtain ⟨α, β, s, t, hr⟩ := hspan r
  have he : assemblySkewFor ω (assemblyCombination T r) =
      assemblySkewFor ω (s • assemblyCombination T a + t • assemblyCombination T b) := by
    rw [hr]
    exact skew_remove_commuting _ _ _ _ hdata.2.2.2 α β s t
  have hst : s ≠ 0 ∨ t ≠ 0 := by
    by_contra! h
    have hz : assemblySkewFor ω (assemblyCombination T r) = 0 := by
      rw [he, h.1, h.2]
      simp [assemblySkewFor]
    rw [hz, Matrix.rank_zero] at hrank
    norm_num at hrank
  refine ⟨s, t, ρ, θ, hst, hρ, hθ, he ▸ hrank, ?_⟩
  intro z hz
  exact hker z (he.symm ▸ hz)

/-- A nonempty obstruction open in one cyclic fibre produces actual restricted
data on that fibre. This is an existence statement, not a joint-open claim. -/
theorem restrictedData_in_fibre (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector)
    (hT : AssemblyStanding T) (hcyc : AssemblyCyclic (assemblyCombination T c))
    (p : MvPolynomial (Fin (Module.finrank ℂ
      (step3SymmetrizerSpace (assemblyCombination T c)))) ℂ) (hp : p ≠ 0)
    (hinput : ∀ x, MvPolynomial.eval x p ≠ 0 →
      AssemblyCyclicData T c (symmetrizerCoordinates (assemblyCombination T c) x) ∧
        Step3HyperplaneRoot T c (symmetrizerCoordinates (assemblyCombination T c) x)) :
    ∃ x, MvPolynomial.eval x p ≠ 0 ∧
      Nonempty (Step3RestrictedData T c (symmetrizerCoordinates (assemblyCombination T c) x)) := by
  obtain ⟨a, b, hframe, hspan⟩ := complement_frame T c hT hcyc
  obtain ⟨v, hv⟩ := hcyc
  let M := assemblyCombination T c
  let σ := symmetrizerCoordinates M
  have hcover (x) (hx : MvPolynomial.eval x p ≠ 0) :=
    root_in_complement T c a b (σ x) (hinput x hx).1 hspan (hinput x hx).2
  obtain ⟨ρ, θ, E, hρ, hθ, hE, htest, x, hx, s, t, hst, hrank, hker⟩ :=
    eigen_hyperplane_selection M (assemblyCombination T a) (assemblyCombination T b)
      v hv σ (fun x ↦ (symmetrizerCoordinates_mem M x).1)
      (symmetrizerCoordinates_surjective M) p hp hcover
  refine ⟨x, hx, ⟨{
    a := a
    b := b
    θ := θ
    ρ := ρ
    E := E
    rho_ne := hρ
    eigenrow := hθ
    hyperplane := hE
    frame := hframe
    test := htest
    root := ⟨s, t, hst, hrank, hker⟩
  }⟩⟩

/-- The full persistence input has a genuine restricted-data point. Establishing
a single joint basic open of such points remains a stronger obligation. -/
theorem exists_restrictedData (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (hroot : AssemblyGeneral T (Step3HyperplaneRoot T)) :
    ∃ c ω, AssemblyCyclicData T c ω ∧ Nonempty (Step3RestrictedData T c ω) := by
  obtain ⟨c, hcyc, p, hp, hinput⟩ := general_fibre T (Step3HyperplaneRoot T) hroot
  obtain ⟨x, hx, hD⟩ := restrictedData_in_fibre T c hT hcyc p hp hinput
  exact ⟨c, symmetrizerCoordinates (assemblyCombination T c) x, (hinput x hx).1, hD⟩

end Maxrank444.HyperplanePersistence
