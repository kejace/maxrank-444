module

public import Maxrank444.Main
public import Mathlib.Tactic.Ring

/-!
# Persistent noncyclic kernel planes: a conditional case tree

The interfaces follow §§6–8 of `docs/paper/maxrank444.tex` and §§1–4 of
`docs/research/step3_final_closure.md`. In particular a single obstructed plane is
never used in place of persistence for general cyclic matrices and symmetrizers.
The gap definitions below are propositions, used only as hypotheses.

The fixed/moving reductions include variation of the cyclic matrix and factorization
of the determinant. The fixed-kernel-plane lemma and the subsequent normal-form
construction are separate obligations. Quadratic forms are represented by symmetric
matrices; rank three or four ensures irreducibility of their homogeneous quadrics.
-/

@[expose] public section

noncomputable section

namespace Maxrank444

open scoped BigOperators

abbrev Step3Vector2 := Fin 2 → ℂ
abbrev Step3Matrix2 := Matrix (Fin 2) (Fin 2) ℂ

/-- A nonempty basic open in the specified locus of slice coefficients. -/
def Step3GeneralOn (S : Set AssemblyVector) (P : AssemblyVector → Prop) : Prop :=
  ∃ q : MvPolynomial (Fin 4) ℂ,
    (∃ c ∈ S, MvPolynomial.eval c q ≠ 0) ∧
      ∀ c ∈ S, MvPolynomial.eval c q ≠ 0 → P c

/-- Symmetrizers include singular forms, so restriction tests are polynomial identities. -/
def Step3Symmetrizer (M σ : AssemblyMatrix) : Prop :=
  σ.transpose = σ ∧ σ * M = M.transpose * σ

/-- The three independent entries of the restriction of a skew form to a hyperplane. -/
def step3Restriction (E : Matrix (Fin 4) (Fin 3) ℂ) (σ A : AssemblyMatrix) :
    Fin 3 → ℂ :=
  let S := E.transpose * assemblySkewFor σ A * E
  ![S 0 1, S 0 2, S 1 2]

/-- Test (1): the two columns have rank at most one, for every symmetrizer. -/
def Step3RestrictionTest (M A B : AssemblyMatrix)
    (E : Matrix (Fin 4) (Fin 3) ℂ) : Prop :=
  ∀ σ, Step3Symmetrizer M σ → ∀ i j,
    step3Restriction E σ A i * step3Restriction E σ B j =
      step3Restriction E σ A j * step3Restriction E σ B i

/-- Data at a general cyclic matrix: a genuine eigen-hyperplane, a complement of
`I,M`, test (1), and a nonzero rank-two root with kernel in that hyperplane. -/
structure Step3RestrictedData (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector)
    (ω : AssemblyMatrix) where
  a : AssemblyVector
  b : AssemblyVector
  θ : ℂ
  ρ : AssemblyVector
  E : Matrix (Fin 4) (Fin 3) ℂ
  rho_ne : ρ ≠ 0
  eigenrow : Matrix.vecMul ρ (assemblyCombination T c) = θ • ρ
  hyperplane : ∀ x, (∃ y, E.mulVec y = x) ↔ ρ ⬝ᵥ x = 0
  frame : LinearIndependent ℂ
    ![1, assemblyCombination T c, assemblyCombination T a, assemblyCombination T b]
  test : Step3RestrictionTest (assemblyCombination T c)
    (assemblyCombination T a) (assemblyCombination T b) E
  root : ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧
    (assemblySkewFor ω (s • assemblyCombination T a + t • assemblyCombination T b)).rank = 2 ∧
    ∀ x, (assemblySkewFor ω
      (s • assemblyCombination T a + t • assemblyCombination T b)).mulVec x = 0 →
        ρ ⬝ᵥ x = 0

/-- A constant kernel of the two-column restriction map, as in (2). -/
def Step3FixedMember {T c ω} (D : Step3RestrictedData T c ω) : Prop :=
  ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧ ∀ σ,
    Step3Symmetrizer (assemblyCombination T c) σ →
      s • step3Restriction D.E σ (assemblyCombination T D.a) +
        t • step3Restriction D.E σ (assemblyCombination T D.b) = 0

def Step3RestrictedInput (T : Tensor3 ℂ 4 4 4) : Prop :=
  AssemblyGeneral T (fun c ω ↦ Nonempty (Step3RestrictedData T c ω))

def Step3FixedInput (T : Tensor3 ℂ 4 4 4) : Prop :=
  AssemblyGeneral T (fun c ω ↦ ∃ D : Step3RestrictedData T c ω, Step3FixedMember D)

/-- The determinant polynomial and the selected repeated linear factor. -/
def Step3RepeatedFactor (T : Tensor3 ℂ 4 4 4)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) : Prop :=
  ell (Pi.single 0 1) = 1 ∧ ∃ Q : AssemblyMatrix, ∀ c,
    (assemblyCombination T c).det = (ell c) ^ 2 * (c ⬝ᵥ Q.mulVec c)

/-- The orbit of a vector under the slice space, using the shared contraction. -/
def step3Orbit (T : Tensor3 ℂ 4 4 4) (e : AssemblyVector) : Submodule ℂ AssemblyVector :=
  Submodule.span ℂ (Set.range (fun c ↦ (assemblyCombination T c).mulVec e))

/-- Hypothesis of `lem:lines`, after an explicitly recorded change of coordinates
which can include transposition. No fixed kernel plane has yet been assumed. -/
def Step3PlaneInput (T : Tensor3 ℂ 4 4 4) : Prop :=
  ∃ U : Tensor3 ℂ 4 4 4, AssemblyReducesTo T U ∧ AssemblyStanding U ∧
    ∃ ell : AssemblyVector →ₗ[ℂ] ℂ, Step3RepeatedFactor U ell ∧
      Step3GeneralOn (ell.ker : Set AssemblyVector) (fun c ↦
        (assemblyCombination U c).rank = 3 ∧ ∃ e : AssemblyVector,
          e ≠ 0 ∧ (assemblyCombination U c).mulVec e = 0 ∧
            Module.finrank ℂ (step3Orbit U e) ≤ 2)

/-- The geometric conclusion of `lem:lines`. Nonconstancy of the kernel map is
forced by the standing exclusions in the gap using this predicate. -/
def Step3KernelPlane (T : Tensor3 ℂ 4 4 4)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (K : Submodule ℂ AssemblyVector) : Prop :=
  Module.finrank ℂ K = 2 ∧ Step3GeneralOn (ell.ker : Set AssemblyVector) (fun c ↦
    (assemblyCombination T c).rank = 3 ∧
      LinearMap.ker (assemblyCombination T c).mulVecLin ≤ K)

/-- The normal form (4), with `p₁,p₂,z` indexed by `0,1,2`. -/
def step3RepeatedB (P : Fin 3 → Step3Matrix2) (h r : Fin 3 → Step3Vector2)
    (u : Fin 3) : AssemblyMatrix :=
  !![0, 0, P u 0 0, P u 0 1;
     0, 0, P u 1 0, P u 1 1;
     if u = 0 then 1 else 0, if u = 1 then 1 else 0, h u 0, h u 1;
     0, 0, r u 0, r u 1]

def step3RepeatedTensor (P : Fin 3 → Step3Matrix2) (h r : Fin 3 → Step3Vector2) :
    Tensor3 ℂ 4 4 4 :=
  ![1, step3RepeatedB P h r 0, step3RepeatedB P h r 1, step3RepeatedB P h r 2]

/-- Exact constraints (4)–(5); the general-rank condition rules out degeneracies. -/
def Step3RepeatedConditions (P : Fin 3 → Step3Matrix2) (h r : Fin 3 → Step3Vector2) :
    Prop :=
  (step3RepeatedB P h r 2).rank = 2 ∧ r ≠ 0 ∧
    Step3GeneralOn {c | c 0 = 0} (fun c ↦
      (assemblyCombination (step3RepeatedTensor P h r) c).rank = 3) ∧
    ∀ x : Fin 3 → ℂ,
      let A := ∑ u, x u • P u
      let v := ∑ u, x u • r u
      (x 0 * A 0 0 + x 1 * A 1 0) * v 1 =
        (x 0 * A 0 1 + x 1 * A 1 1) * v 0

def step3RowDimension (r : Fin 3 → Step3Vector2) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ (Set.range r))

/-- `det|W = Q²`, with the rank of the quadratic recorded rather than presumed. -/
def Step3Quadratic (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix) : Prop :=
  Q.transpose = Q ∧ (Q.rank = 3 ∨ Q.rank = 4) ∧
    ∀ c, (assemblyCombination T c).det = (c ⬝ᵥ Q.mulVec c) ^ 2

def Step3InvariantPlane (T : Tensor3 ℂ 4 4 4) : Prop :=
  ∃ K : Submodule ℂ AssemblyVector, Module.finrank ℂ K = 2 ∧
    ∀ c x, x ∈ K → (assemblyCombination T c).mulVec x ∈ K

/-- A general point of the quadric lies on a line with both null vectors fixed.
The independent coefficient vectors give an actual projective line in `W`. -/
def Step3FixedNullLines (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix) : Prop :=
  Step3GeneralOn {c | c ⬝ᵥ Q.mulVec c = 0} (fun c ↦
    (assemblyCombination T c).rank = 3 ∧ ∃ d e l : AssemblyVector,
      LinearIndependent ℂ ![c, d] ∧ e ≠ 0 ∧ l ≠ 0 ∧
        (assemblyCombination T c).mulVec e = 0 ∧
        Matrix.vecMul l (assemblyCombination T c) = 0 ∧
        (assemblyCombination T d).mulVec e = 0 ∧
        Matrix.vecMul l (assemblyCombination T d) = 0)

def Step3GeometricCases (T : Tensor3 ℂ 4 4 4) : Prop :=
  Step3PlaneInput T ∨ ∃ Q : AssemblyMatrix, Step3Quadratic T Q ∧
    (Step3InvariantPlane T ∨ Step3FixedNullLines T Q)

/-- §6.1: finite choice of the nonunit hyperplane, restriction test (1), and its
nonzero-rank test. Includes the required nonempty open in `(M,ω)`. -/
def Gap_Step3Restriction : Prop :=
  ∀ T, AssemblyStanding T → (∃ c, AssemblyCyclic (assemblyCombination T c)) →
    AssemblyGeneral T (AssemblyNoncyclicRoot T) → Step3RestrictedInput T

/-- §6.2 `lem:lines`, including its transpose version by applying it after transposition. -/
def Gap_Step3KernelLines : Prop :=
  ∀ T ell, AssemblyStanding T → Step3RepeatedFactor T ell →
    Step3GeneralOn (ell.ker : Set AssemblyVector) (fun c ↦
      (assemblyCombination T c).rank = 3 ∧ ∃ e : AssemblyVector,
        e ≠ 0 ∧ (assemblyCombination T c).mulVec e = 0 ∧
          Module.finrank ℂ (step3Orbit T e) ≤ 2) →
    ∃ K, Step3KernelPlane T ell K

/-- §6.3: solve (2), remove the backward-shift coefficient by cluster persistence,
and handle simple θ by `r₁pₙ = 0`. Factorization and generic descent are included. -/
def Gap_Step3FixedMember : Prop :=
  ∀ T, AssemblyStanding T → Step3FixedInput T → Step3GeometricCases T

/-- §6.4: on the complement of the persistent fixed case, construct the moving
member, prove (3), and vary `M`. Includes generic descent of this alternative;
negating a general fixed case is not treated as a pointwise moving witness. -/
def Gap_Step3MovingMember : Prop :=
  ∀ T, AssemblyStanding T → Step3RestrictedInput T → ¬ Step3FixedInput T →
    Step3GeometricCases T

/-- §7 before the row split: common image of `B|K`, exclusion of `b ∈ K`,
choice of `(K,b,c)` and `(p₁,p₂,z)`, and derivation of (5). -/
def Gap_Step3RepeatedNormalForm : Prop :=
  ∀ T ell K, AssemblyStanding T → Step3RepeatedFactor T ell → Step3KernelPlane T ell K →
    ∃ P h r, AssemblyReducesTo T (step3RepeatedTensor P h r) ∧
      Step3RepeatedConditions P h r

/-- §7.1: independent rows; choose the four free terms so the residual pencil
has a square-free determinant, then supply four exact pencil terms. -/
def Gap_Step3RepeatedRowsTwo : Prop :=
  ∀ T P h r, AssemblyStanding T → AssemblyReducesTo T (step3RepeatedTensor P h r) →
    Step3RepeatedConditions P h r → step3RowDimension r = 2 → HasRankLe T 8

/-- §7.2: rows in a line, including both `τz ≠ 0` and `τz = 0` and the
multilinearity/Gauss argument in the latter case. -/
def Gap_Step3RepeatedRowsLine : Prop :=
  ∀ T P h r, AssemblyStanding T → AssemblyReducesTo T (step3RepeatedTensor P h r) →
    Step3RepeatedConditions P h r → step3RowDimension r ≤ 1 → HasRankLe T 8

/-- §8.1, rank three: the radical is a rank-two corner-block member; complete
the block construction, whose rational linear-system certificate is in `TStarCert`. -/
def Gap_Step3QuadraticInvariantThree : Prop :=
  ∀ T Q, AssemblyStanding T → Step3Quadratic T Q → Q.rank = 3 →
    Step3InvariantPlane T → HasRankLe T 8

/-- §8.1, rank four: each ruling line has a rank-two point, contradicting total
isotropy unless the excluded diagonalizable pencil already exists. -/
def Gap_Step3QuadraticInvariantFour : Prop :=
  ∀ T Q, AssemblyStanding T → Step3Quadratic T Q → Q.rank = 4 →
    Step3InvariantPlane T → HasRankLe T 8

/-- §8.2, rank three: the common vertex yields a kernel plane; the minors
identity `∧²(X|K) = Q(X)∧²(I|K)` yields invariance. -/
def Gap_Step3QuadraticNullThree : Prop :=
  ∀ T Q, AssemblyStanding T → Step3Quadratic T Q → Q.rank = 3 →
    Step3FixedNullLines T Q → Step3InvariantPlane T

/-- §8.2, rank four: opposite ruling of rank-two points, both nonvanishing
tests (9), the rank-one split of `C`, and the exact four-plus-four construction. -/
def Gap_Step3QuadraticNullFour : Prop :=
  ∀ T Q, AssemblyStanding T → Step3Quadratic T Q → Q.rank = 4 →
    Step3FixedNullLines T Q → HasRankLe T 8

/-- Rank transport along the shared, explicitly invertible assembly reduction. -/
theorem step3_hasRankLe_of_reducesTo {T U : Tensor3 ℂ 4 4 4} {r : ℕ}
    (h : AssemblyReducesTo T U) (hU : HasRankLe U r) : HasRankLe T r := by
  obtain ⟨P, Q, R, m, rfl⟩ := h
  have h := hasRankLe_mul_right Q.val (hasRankLe_mul_left P.val
    (hasRankLe_slice_map R.val hU))
  fin_cases m
  · exact h
  · exact hasRankLe_modeA h
  · exact hasRankLe_modeA (hasRankLe_modeA h)
  · exact hasRankLe_modeB h
  · exact hasRankLe_modeA (hasRankLe_modeB h)
  · exact hasRankLe_modeA (hasRankLe_modeA (hasRankLe_modeB h))

theorem step3_rowDimension_le_two (r : Fin 3 → Step3Vector2) : step3RowDimension r ≤ 2 := by
  simpa [step3RowDimension] using
    (Submodule.finrank_le (Submodule.span ℂ (Set.range r)))

/-- The actual paper case analysis: fixed/moving, repeated/quadratic, row
dimension, invariant/fixed-null, and quadratic rank. No case tag assumes rank eight. -/
theorem gap_step3NoncyclicPlanes_of_subgaps
    (hrestrict : Gap_Step3Restriction) (hlines : Gap_Step3KernelLines)
    (hfixed : Gap_Step3FixedMember) (hmoving : Gap_Step3MovingMember)
    (hnormal : Gap_Step3RepeatedNormalForm)
    (hrows : Gap_Step3RepeatedRowsTwo) (hrowline : Gap_Step3RepeatedRowsLine)
    (hinv3 : Gap_Step3QuadraticInvariantThree) (hinv4 : Gap_Step3QuadraticInvariantFour)
    (hnull3 : Gap_Step3QuadraticNullThree) (hnull4 : Gap_Step3QuadraticNullFour) :
    Gap_Step3NoncyclicPlanes := by
  classical
  intro T hT hcyc hobs
  have hr := hrestrict T hT hcyc hobs
  have hg : Step3GeometricCases T := by
    by_cases hf : Step3FixedInput T
    · exact hfixed T hT hf
    · exact hmoving T hT hr hf
  obtain hp | ⟨Q, hQ, hcases⟩ := hg
  · obtain ⟨U, hTU, hU, ell, hell, hgeneral⟩ := hp
    obtain ⟨K, hK⟩ := hlines U ell hU hell hgeneral
    obtain ⟨P, h, r, hred, hcond⟩ := hnormal U ell K hU hell hK
    apply step3_hasRankLe_of_reducesTo hTU
    by_cases hd : step3RowDimension r ≤ 1
    · exact hrowline U P h r hU hred hcond hd
    · have hd' : step3RowDimension r = 2 := by
        have := step3_rowDimension_le_two r
        omega
      exact hrows U P h r hU hred hcond hd'
  · obtain hinv | hnull := hcases
    · obtain h3 | h4 := hQ.2.1
      · exact hinv3 T Q hT hQ h3 hinv
      · exact hinv4 T Q hT hQ h4 hinv
    · obtain h3 | h4 := hQ.2.1
      · exact hinv3 T Q hT hQ h3 (hnull3 T Q hT hQ h3 hnull)
      · exact hnull4 T Q hT hQ h4 hnull

/-- Equation (7), with `J⁻¹a = (a₁,-a₀)`. This is an identity over any
commutative ring; no genericity or nonvanishing assumption is needed. -/
theorem step3_repeated_quartic {K : Type*} [CommRing K]
    (a₀ a₁ α β δ ξ η g₀ g₁ r₀ r₁ : K) :
    (Matrix.det !![a₀, 0, -α, 0; a₁, α, 0, 0;
      ξ, g₀, g₁, β; η, r₀, r₁, δ]) =
      α * (α * (ξ * δ - η * β) - δ * (g₀ * a₁ - g₁ * a₀) +
        β * (r₀ * a₁ - r₁ * a₀)) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]
  ring

/-- The full expansion in the scale of the four free entries. Its `s²` term
is (8), with `Cᵢ = δ uᵢ - rᵢ v`; this fixes the sign of that formula as well. -/
theorem step3_residual_scale_expansion {K : Type*} [CommRing K]
    (s ξ η β δ a₀ a₁ g₀ g₁ r₀ r₁ u₀ u₁ v₀ v₁ z₀ z₁ : K) :
    (Matrix.det !![s * a₀, u₀, v₀, z₀; s * a₁, u₁, v₁, z₁;
      ξ, s * g₀, s * g₁, β; η, r₀, r₁, δ]) =
      s ^ 2 * (g₁ * (a₀ * (δ * u₁ - r₀ * z₁) -
        a₁ * (δ * u₀ - r₀ * z₀)) -
        g₀ * (a₀ * (δ * v₁ - r₁ * z₁) - a₁ * (δ * v₀ - r₁ * z₀))) +
      s * (β * (r₀ * (a₀ * v₁ - a₁ * v₀) - r₁ * (a₀ * u₁ - a₁ * u₀)) +
        η * (g₁ * (u₀ * z₁ - u₁ * z₀) - g₀ * (v₀ * z₁ - v₁ * z₀))) +
      ξ * (δ * (u₀ * v₁ - u₁ * v₀) - r₁ * (u₀ * z₁ - u₁ * z₀) +
        r₀ * (v₀ * z₁ - v₁ * z₀)) - η * β * (u₀ * v₁ - u₁ * v₀) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]
  ring

/-- The persistent-obstruction example (§5 of the closure note), with slices
ordered `t,p,q,z` and the original row and column order of the displayed matrix. -/
def step3ExampleSlices : Tensor3 ℤ 4 4 4 :=
  ![1,
    !![0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0; 1, 0, 0, 0],
    !![0, 0, -1, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 1, 0, 0],
    !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 1; 0, 0, 0, 1]]

def step3ExampleTensor (K : Type*) [Ring K] : Tensor3 K 4 4 4 :=
  fun k i j ↦ (step3ExampleSlices k i j : K)

/-- Four free terms followed by four terms from the rational residual pencil.
The latter has quotient eigenvalues `0, 3/8, 1/2, 1`. -/
def step3ExampleLeft : Fin 8 → Fin 4 → ℚ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 1],
    ![-1, 0, 1, 3 / 2], ![2, 0, 4, 0], ![-2, -4 / 3, 0, 0], ![2, 0, -1, 0]]

def step3ExampleRight : Fin 8 → Fin 4 → ℚ :=
  ![![1, 0, 0, -1], ![0, 1, -1, 0], ![1, 0, 0, -3 / 2], ![0, 1, 0, -1],
    ![0, 0, 0, 1], ![0, 0, 3 / 8, 1 / 4], ![0, 0, 1 / 2, 0], ![0, 0, 1, -1]]

def step3ExampleCoeff : Fin 8 → Fin 4 → ℚ :=
  ![![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0],
    ![2 / 3, 1, 2 / 3, 2 / 3], ![2 / 15, -2 / 5, -4 / 15, 8 / 15],
    ![-3 / 2, -3 / 2, 0, 0], ![-4 / 5, -3 / 5, -2 / 5, -1 / 5]]

/-- All 64 entries of an actual eight-term decomposition, checked by the kernel. -/
theorem step3Example_decomposition :
    ∀ k i j : Fin 4, step3ExampleTensor ℚ k i j =
      ∑ l : Fin 8, step3ExampleLeft l i * step3ExampleRight l j * step3ExampleCoeff l k := by
  unfold step3ExampleTensor
  decide +kernel

/-- Upper nilpotent Jordan convention, as in the restriction table, type `M₁`. -/
def step3J4 : AssemblyMatrix :=
  !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0]

def step3J4Symmetrizer (a b c d : ℂ) : AssemblyMatrix :=
  !![0, 0, 0, a; 0, 0, a, b; 0, a, b, c; a, b, c, d]

/-- Delete coordinate four, not coordinate one, in the upper Jordan convention. -/
def step3J4Hyperplane : Matrix (Fin 4) (Fin 3) ℂ :=
  !![1, 0, 0; 0, 1, 0; 0, 0, 1; 0, 0, 0]

/-- Ten independent parameters for (2) at a length-four block. The first row
and last column are free, and `c` is the backward-shift coefficient. -/
def step3J4FixedFamily (v : AssemblyVector) (w : Fin 3 → ℂ) (h₀ h₁ c : ℂ) :
    AssemblyMatrix :=
  !![v 0, v 1, v 2, v 3; c, h₀, h₁, w 0; 0, c, h₀, w 1; 0, 0, c, w 2]

end Maxrank444
