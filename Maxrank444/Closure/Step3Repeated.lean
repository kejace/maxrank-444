module

public import Maxrank444.Closure.Step3Noncyclic
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Tactic.LinearCombination

/-!
# The repeated-plane construction

The four free terms and the residual pencil are those of §3 of
`docs/research/step3_final_closure.md` (paper §7). All remaining obligations
are explicit propositions; none is used without a hypothesis.
-/

@[expose] public section

noncomputable section

namespace Maxrank444

open scoped BigOperators

@[elab_as_elim]
private lemma fin2_rec {motive : Fin 2 → Prop} (h0 : motive 0) (h1 : motive 1) : ∀ i, motive i := by
  rintro ⟨_ | _ | n, hn⟩; exacts [h0, h1, by omega]

@[elab_as_elim]
private lemma fin4_rec {motive : Fin 4 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2)
    (h3 : motive 3) : ∀ i, motive i := by
  rintro ⟨_ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, by omega]

/-- The pencil (6), evaluated at `w = (ξ,η)`. The two free matrices encode
the arbitrary linear forms `a` and `g`. -/
def step3RepeatedResidual (P : Fin 3 → Step3Matrix2) (h r : Fin 3 → Step3Vector2)
    (a g : Step3Matrix2) (w : Step3Vector2) : AssemblyMatrix :=
  !![a 0 ⬝ᵥ w, P 0 0 ⬝ᵥ w, P 1 0 ⬝ᵥ w, P 2 0 ⬝ᵥ w;
     a 1 ⬝ᵥ w, P 0 1 ⬝ᵥ w, P 1 1 ⬝ᵥ w, P 2 1 ⬝ᵥ w;
     w 0, g 0 ⬝ᵥ w, g 1 ⬝ᵥ w, h 2 ⬝ᵥ w;
     w 1, r 0 ⬝ᵥ w, r 1 ⬝ᵥ w, r 2 ⬝ᵥ w]

/-- The two slices of (6) in the standard coordinates on `U`. -/
def step3RepeatedPencil (P : Fin 3 → Step3Matrix2) (h r : Fin 3 → Step3Vector2)
    (a g : Step3Matrix2) : Tensor3 ℂ 4 4 2 :=
  fun j ↦ step3RepeatedResidual P h r a g (Pi.single j 1)

/-- Four terms covering `K`, with the free linear forms included in their
right factors. The last two forms absorb the original row `h`. -/
def step3RepeatedFreeRight (h : Fin 3 → Step3Vector2) (a g : Step3Matrix2) :
    Fin 4 → AssemblyVector :=
  ![![1, 0, -a 0 0, -a 0 1], ![0, 1, -a 1 0, -a 1 1],
    ![1, 0, h 0 0 - g 0 0, h 0 1 - g 0 1],
    ![0, 1, h 1 0 - g 1 0, h 1 1 - g 1 1]]

def step3RepeatedFreeLeft : Fin 4 → AssemblyVector :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 1, 0]]

def step3RepeatedFreeCoeff : Fin 4 → AssemblyVector :=
  ![![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]]

def step3RepeatedFree (h : Fin 3 → Step3Vector2) (a g : Step3Matrix2) :
    Tensor3 ℂ 4 4 4 :=
  fun k i j ↦ ∑ l : Fin 4,
    step3RepeatedFreeLeft l i * step3RepeatedFreeRight h a g l j *
      step3RepeatedFreeCoeff l k

/-- The four freely adjustable terms are exact rank-one tensors. -/
theorem step3RepeatedFree_rank (h : Fin 3 → Step3Vector2) (a g : Step3Matrix2) :
    HasRankLe (step3RepeatedFree h a g) 4 := by
  exact ⟨step3RepeatedFreeLeft, step3RepeatedFreeRight h a g,
    step3RepeatedFreeCoeff, fun _ _ _ ↦ rfl⟩

/-- Include the two residual columns as columns three and four. -/
def step3RepeatedInclusion : Matrix (Fin 2) (Fin 4) ℂ :=
  !![0, 0, 1, 0; 0, 0, 0, 1]

def step3RepeatedRemainder (P : Fin 3 → Step3Matrix2) (h r : Fin 3 → Step3Vector2)
    (a g : Step3Matrix2) : Tensor3 ℂ 4 4 4 :=
  fun k ↦ modeB (step3RepeatedPencil P h r a g) k * step3RepeatedInclusion

private lemma dot_single_one (v : Step3Vector2) (u : Fin 2) :
    v ⬝ᵥ Pi.single u 1 = v u := by
  rw [dotProduct, Fin.sum_univ_two]
  cases u using fin2_rec <;> simp

private lemma dot2_eq (v w : Step3Vector2) : v ⬝ᵥ w = w 0 * v 0 + w 1 * v 1 := by
  rw [dotProduct, Fin.sum_univ_two]; ring

private lemma step3RepeatedPencil_eq (P : Fin 3 → Step3Matrix2) (h r : Fin 3 → Step3Vector2)
    (a g : Step3Matrix2) (u : Fin 2) :
    step3RepeatedPencil P h r a g u =
      !![a 0 u, P 0 0 u, P 1 0 u, P 2 0 u;
         a 1 u, P 0 1 u, P 1 1 u, P 2 1 u;
         ![1, 0] u, g 0 u, g 1 u, h 2 u;
         ![0, 1] u, r 0 u, r 1 u, r 2 u] := by
  simp only [step3RepeatedPencil, step3RepeatedResidual, dot_single_one]
  cases u using fin2_rec <;> simp

private lemma mat4_one_eq :
    (1 : AssemblyMatrix) = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
  ext i j
  cases i using fin4_rec <;> cases j using fin4_rec <;> simp

private lemma mul_step3RepeatedInclusion (M : Matrix (Fin 4) (Fin 2) ℂ) (i j : Fin 4) :
    (M * step3RepeatedInclusion) i j = ![0, 0, M i 0, M i 1] j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  cases j using fin4_rec <;> simp [step3RepeatedInclusion]

private lemma step3RepeatedFree_entry (h : Fin 3 → Step3Vector2) (a g : Step3Matrix2)
    (k i j : Fin 4) :
    step3RepeatedFree h a g k i j =
      ![![![1, 0, -a 0 0, -a 0 1], ![0, 1, -a 1 0, -a 1 1], 0, 0],
        ![0, 0, ![1, 0, h 0 0 - g 0 0, h 0 1 - g 0 1], 0],
        ![0, 0, ![0, 1, h 1 0 - g 1 0, h 1 1 - g 1 1], 0],
        0] k i j := by
  rw [step3RepeatedFree, Fin.sum_univ_four]
  cases k using fin4_rec <;> cases i using fin4_rec <;>
    simp [step3RepeatedFreeLeft, step3RepeatedFreeRight, step3RepeatedFreeCoeff]

private lemma mat4_row_add {a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ℂ}
    (h0 : a0 = b0 + c0) (h1 : a1 = b1 + c1) (h2 : a2 = b2 + c2) (h3 : a3 = b3 + c3)
    (j : Fin 4) : ![a0, a1, a2, a3] j = ![b0, b1, b2, b3] j + ![c0, c1, c2, c3] j := by
  cases j using fin4_rec <;> assumption

/-- The four free terms plus the embedded residual pencil recover every entry
of the original tensor. This identity imposes no conditions on `P,h,r,a,g`. -/
theorem step3Repeated_split (P : Fin 3 → Step3Matrix2) (h r : Fin 3 → Step3Vector2)
    (a g : Step3Matrix2) :
    step3RepeatedTensor P h r = step3RepeatedFree h a g +
      step3RepeatedRemainder P h r a g := by
  ext k i j
  change step3RepeatedTensor P h r k i j =
    step3RepeatedFree h a g k i j +
      (modeB (step3RepeatedPencil P h r a g) k * step3RepeatedInclusion) i j
  rw [step3RepeatedFree_entry, mul_step3RepeatedInclusion]
  simp only [modeB, step3RepeatedPencil_eq, step3RepeatedTensor, mat4_one_eq]
  cases k using fin4_rec
  · cases i using fin4_rec
    · exact mat4_row_add (add_zero 1).symm (add_zero 0).symm
        (neg_add_cancel (a 0 0)).symm (neg_add_cancel (a 0 1)).symm j
    · exact mat4_row_add (add_zero 0).symm (add_zero 1).symm
        (neg_add_cancel (a 1 0)).symm (neg_add_cancel (a 1 1)).symm j
    · exact (zero_add (![0, 0, 1, 0] j)).symm
    · exact (zero_add (![0, 0, 0, 1] j)).symm
  · cases i using fin4_rec
    · exact (zero_add (![0, 0, P 0 0 0, P 0 0 1] j)).symm
    · exact (zero_add (![0, 0, P 0 1 0, P 0 1 1] j)).symm
    · exact mat4_row_add (add_zero 1).symm (add_zero 0).symm
        (sub_add_cancel (h 0 0) (g 0 0)).symm (sub_add_cancel (h 0 1) (g 0 1)).symm j
    · exact (zero_add (![0, 0, r 0 0, r 0 1] j)).symm
  · cases i using fin4_rec
    · exact (zero_add (![0, 0, P 1 0 0, P 1 0 1] j)).symm
    · exact (zero_add (![0, 0, P 1 1 0, P 1 1 1] j)).symm
    · exact mat4_row_add (add_zero 0).symm (add_zero 1).symm
        (sub_add_cancel (h 1 0) (g 1 0)).symm (sub_add_cancel (h 1 1) (g 1 1)).symm j
    · exact (zero_add (![0, 0, r 1 0, r 1 1] j)).symm
  · cases i using fin4_rec
    · exact (zero_add (![0, 0, P 2 0 0, P 2 0 1] j)).symm
    · exact (zero_add (![0, 0, P 2 1 0, P 2 1 1] j)).symm
    · exact (zero_add (![0, 0, h 2 0, h 2 1] j)).symm
    · exact (zero_add (![0, 0, r 2 0, r 2 1] j)).symm

/-- The exact open condition needed on (6): after an invertible change of its
two parameters, one member is invertible and the adjugate quotient is separable. -/
def Step3RepeatedSpectral (P : Fin 3 → Step3Matrix2) (h r : Fin 3 → Step3Vector2) :
    Prop :=
  ∃ (a g : Step3Matrix2) (S : Step3Matrix2ˣ),
    (step3RepeatedResidual P h r a g (S.val 1)).det ≠ 0 ∧
      ((step3RepeatedResidual P h r a g (S.val 1)).adjugate *
        step3RepeatedResidual P h r a g (S.val 0)).charpoly.Separable

/-- The algebraic end game of §3: an exact spectral witness supplies four
residual terms and therefore an eight-term decomposition of the normal form. -/
theorem step3Repeated_hasRankLe_eight (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2) (hs : Step3RepeatedSpectral P h r) :
    HasRankLe (step3RepeatedTensor P h r) 8 := by
  obtain ⟨a, g, S, hC, hsep⟩ := hs
  have hlin (w : Step3Vector2) : step3RepeatedResidual P h r a g w =
      ∑ j : Fin 2, w j • step3RepeatedPencil P h r a g j := by
    ext i k
    rw [Fin.sum_univ_two]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, step3RepeatedPencil_eq,
      step3RepeatedResidual, dot2_eq]
    cases i using fin4_rec <;> cases k using fin4_rec <;> first | rfl | simp
  have hforward : HasRankLe
      (fun k : Fin 2 ↦ step3RepeatedResidual P h r a g (S.val k)) 4 := by
    convert hasRankLe_pencil_of_separable_adjugate _ _ hC hsep using 1
    funext k
    cases k using fin2_rec <;> rfl
  have hback := hasRankLe_slice_map S.inv hforward
  have heq : (fun k : Fin 2 ↦ ∑ l : Fin 2,
      S.inv k l • step3RepeatedResidual P h r a g (S.val l)) =
        step3RepeatedPencil P h r a g := by
    funext k
    simp_rw [hlin, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, ← Matrix.mul_apply]
    simp only [S.inv_val, Matrix.one_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [heq] at hback
  have hrem := hasRankLe_mul_right step3RepeatedInclusion (hasRankLe_modeB hback)
  rw [step3Repeated_split P h r a g]
  exact hasRankLe_add (step3RepeatedFree_rank h a g) hrem

/-- The linear quotient in `(pᵀP) = ℓr` in the two-row case. -/
def Step3RepeatedRowRelation (P : Fin 3 → Step3Matrix2) (r : Fin 3 → Step3Vector2)
    (ell : Fin 3 → ℂ) : Prop :=
  ∀ x : Fin 3 → ℂ,
    let A := ∑ u, x u • P u
    let v := ∑ u, x u • r u
    ∀ j, x 0 * A 0 j + x 1 * A 1 j = (∑ u, x u * ell u) * v j

/-- Coprime linear rows divide the quadratic row in (5). This is just the
homogeneous polynomial divisibility step, without any tensor-rank conclusion. -/
def Gap_Step3RepeatedRowRelation : Prop :=
  ∀ (P : Fin 3 → Step3Matrix2) (r : Fin 3 → Step3Vector2),
    step3RowDimension r = 2 →
    (∀ x : Fin 3 → ℂ,
      let A := ∑ u, x u • P u
      let v := ∑ u, x u • r u
      (x 0 * A 0 0 + x 1 * A 1 0) * v 1 =
        (x 0 * A 0 1 + x 1 * A 1 1) * v 0) →
    ∃ ell, Step3RepeatedRowRelation P r ell

/-- §3.1, `ℓz ≠ 0`: choose the two quadratic leading factors with disjoint
simple zeros and specialize the scale to an exact spectral witness. -/
def Gap_Step3RepeatedTwoNonzeroZ : Prop :=
  ∀ T P h r ell, AssemblyStanding T →
    AssemblyReducesTo T (step3RepeatedTensor P h r) → Step3RepeatedConditions P h r →
    step3RowDimension r = 2 → Step3RepeatedRowRelation P r ell → ell 2 ≠ 0 →
    Step3RepeatedSpectral P h r

/-- §3.1, `ℓz = 0`: perform the shear and use (7), including the proportional
`α,δ` case, to choose an exact spectral witness. -/
def Gap_Step3RepeatedTwoZeroZ : Prop :=
  ∀ T P h r ell, AssemblyStanding T →
    AssemblyReducesTo T (step3RepeatedTensor P h r) → Step3RepeatedConditions P h r →
    step3RowDimension r = 2 → Step3RepeatedRowRelation P r ell → ell 2 = 0 →
    Step3RepeatedSpectral P h r

/-- §3.2, `τz ≠ 0`, expressed before a change of basis on `U`. The explicit
factorization of the rows removes the dimension argument from this obligation. -/
def Gap_Step3RepeatedLineNonzeroZ : Prop :=
  ∀ T P h r (tau : Fin 3 → ℂ) (v : Step3Vector2), AssemblyStanding T →
    AssemblyReducesTo T (step3RepeatedTensor P h r) → Step3RepeatedConditions P h r →
    tau ≠ 0 → v ≠ 0 → (∀ u, r u = tau u • v) → r 2 ≠ 0 →
    Step3RepeatedSpectral P h r

/-- §3.2, `τz = 0`: the no-common-zero test and the multilinearity/Gauss
argument must supply an exact spectral witness, rather than a numerical test. -/
def Gap_Step3RepeatedLineZeroZ : Prop :=
  ∀ T P h r (tau : Fin 3 → ℂ) (v : Step3Vector2), AssemblyStanding T →
    AssemblyReducesTo T (step3RepeatedTensor P h r) → Step3RepeatedConditions P h r →
    tau ≠ 0 → v ≠ 0 → (∀ u, r u = tau u • v) → r 2 = 0 →
    Step3RepeatedSpectral P h r

/-- The common image of all restrictions of the repeated plane to `K`.
The image generator lies outside `K`, as required for the basis `(K,b,c)`. -/
def Step3RepeatedCommonImage (T : Tensor3 ℂ 4 4 4)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (K : Submodule ℂ AssemblyVector) : Prop :=
  ∃ b : AssemblyVector, b ∉ K ∧ ∀ c, ell c = 0 →
    ∀ x ∈ K, (assemblyCombination T c).mulVec x ∈ Submodule.span ℂ {b}

/-- Polynomial continuation of `rank(B|K) ≤ 1`, the rank-one-space dichotomy,
and exclusion of a common eigenline. No coordinate choice is included. -/
def Gap_Step3RepeatedCommonImage : Prop :=
  ∀ T ell K, AssemblyStanding T → Step3RepeatedFactor T ell → Step3KernelPlane T ell K →
    Step3RepeatedCommonImage T ell K

/-- Raw coordinate data, before deriving (5), the nonzero last row, or the
rank of `Bz`. The linear characteristic coefficient records the double root. -/
def Step3RepeatedCoordinateData (T : Tensor3 ℂ 4 4 4) : Prop :=
  ∃ P h r, AssemblyReducesTo T (step3RepeatedTensor P h r) ∧
    ¬ AssemblySmallSlice (step3RepeatedTensor P h r) ∧
    Step3GeneralOn {c | c 0 = 0} (fun c ↦
      (assemblyCombination (step3RepeatedTensor P h r) c).rank = 3) ∧
    ∀ x : Fin 3 → ℂ,
      (assemblyCombination (step3RepeatedTensor P h r) (Fin.cons 0 x)).charpoly.coeff 1 = 0

/-- Choose `(K,b,c)` and `(p₁,p₂,z)` and transport the exclusions, the rank-three
open, and the double root. The algebraic constraints are derived separately. -/
def Gap_Step3RepeatedCoordinates : Prop :=
  ∀ T ell K, AssemblyStanding T → Step3RepeatedFactor T ell → Step3KernelPlane T ell K →
    Step3RepeatedCommonImage T ell K → Step3RepeatedCoordinateData T

/-- The two-row parent reduces to polynomial divisibility and the two `ℓz` cases;
all rank transport and the four-plus-four construction are proved. -/
theorem gap_step3RepeatedRowsTwo_of_residual_subgaps
    (hrel : Gap_Step3RepeatedRowRelation) (hzero : Gap_Step3RepeatedTwoZeroZ)
    (hnonzero : Gap_Step3RepeatedTwoNonzeroZ) : Gap_Step3RepeatedRowsTwo := by
  intro T P h r hT hred hcond hd
  obtain ⟨ell, hell⟩ := hrel P r hd hcond.2.2.2
  have hs : Step3RepeatedSpectral P h r := by
    by_cases hz : ell 2 = 0
    · exact hzero T P h r ell hT hred hcond hd hell hz
    · exact hnonzero T P h r ell hT hred hcond hd hell hz
  exact step3_hasRankLe_of_reducesTo hred (step3Repeated_hasRankLe_eight P h r hs)

/-- A nonzero row family of dimension at most one has the explicit form
`rᵤ = τᵤv`, with both the scalar family and the row direction nonzero. -/
theorem step3Repeated_rowsLine_factor (r : Fin 3 → Step3Vector2) (hr : r ≠ 0)
    (hd : step3RowDimension r ≤ 1) :
    ∃ (tau : Fin 3 → ℂ) (v : Step3Vector2),
      tau ≠ 0 ∧ v ≠ 0 ∧ ∀ u, r u = tau u • v := by
  classical
  obtain ⟨u, hu⟩ := Function.ne_iff.mp hr
  let W := Submodule.span ℂ (Set.range r)
  have hmem (j : Fin 3) : r j ∈ W := Submodule.subset_span ⟨j, rfl⟩
  have hW : W ≠ ⊥ := by
    intro hz
    have hm := hmem u
    rw [hz] at hm
    apply hu
    simpa using hm
  have hdim : Module.finrank ℂ W = 1 :=
    Nat.le_antisymm hd (Submodule.one_le_finrank_iff.mpr hW)
  have hspan : W = Submodule.span ℂ {r u} :=
    eq_span_singleton_of_mem_of_finrank_eq_one hdim (hmem u) hu
  have hscalar (j : Fin 3) : ∃ c : ℂ, r j = c • r u := by
    have hm := hmem j
    rw [hspan] at hm
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
    exact ⟨c, hc.symm⟩
  choose tau htau using hscalar
  refine ⟨tau, r u, ?_, hu, htau⟩
  intro hz
  apply hr
  funext j
  simpa [hz] using htau j

/-- The one-row parent reduces to the two `τz` cases. Row factorization,
the zero/nonzero split, the residual decomposition, and rank transport are proved. -/
theorem gap_step3RepeatedRowsLine_of_residual_subgaps
    (hzero : Gap_Step3RepeatedLineZeroZ) (hnonzero : Gap_Step3RepeatedLineNonzeroZ) :
    Gap_Step3RepeatedRowsLine := by
  intro T P h r hT hred hcond hd
  obtain ⟨tau, v, htau, hv, hr⟩ := step3Repeated_rowsLine_factor r hcond.2.1 hd
  have hs : Step3RepeatedSpectral P h r := by
    by_cases hz : r 2 = 0
    · exact hzero T P h r tau v hT hred hcond htau hv hr hz
    · exact hnonzero T P h r tau v hT hred hcond htau hv hr hz
  exact step3_hasRankLe_of_reducesTo hred (step3Repeated_hasRankLe_eight P h r hs)

/-- A zero last row would give a rank-one contraction in the row mode. -/
theorem step3Repeated_row_ne_zero (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2)
    (hsmall : ¬ AssemblySmallSlice (step3RepeatedTensor P h r)) : r ≠ 0 := by
  classical
  intro hr
  apply hsmall
  refine ⟨1, Pi.single 3 1, by simp, ?_⟩
  have he : assemblyCombination (assemblyView 1 (step3RepeatedTensor P h r))
      (Pi.single 3 1) = Matrix.vecMulVec (Pi.single 3 1) (Pi.single 0 1) := by
    have hcomb : assemblyCombination (assemblyView 1 (step3RepeatedTensor P h r))
        (Pi.single 3 1) = assemblyView 1 (step3RepeatedTensor P h r) 3 := by
      simp [assemblyCombination, Pi.single_apply]
    rw [hcomb]
    ext j k
    change step3RepeatedTensor P h r k 3 j =
      (Pi.single 3 (1 : ℂ) : AssemblyVector) j * (Pi.single 0 (1 : ℂ) : AssemblyVector) k
    cases k using fin4_rec <;> cases j using fin4_rec <;>
      simp [step3RepeatedTensor, step3RepeatedB, hr]
  rw [he]
  exact Matrix.rank_vecMulVec_le _ _

/-- `Bz` kills the first two coordinate vectors, so its rank is at most two;
the small-slice exclusion supplies the opposite inequality. -/
theorem step3Repeated_z_rank (P : Fin 3 → Step3Matrix2) (h r : Fin 3 → Step3Vector2)
    (hsmall : ¬ AssemblySmallSlice (step3RepeatedTensor P h r)) :
    (step3RepeatedB P h r 2).rank = 2 := by
  classical
  let C : Matrix (Fin 4) (Fin 2) ℂ :=
    fun i j ↦ ![step3RepeatedB P h r 2 i 2, step3RepeatedB P h r 2 i 3] j
  have hfactor : step3RepeatedB P h r 2 = C * step3RepeatedInclusion := by
    ext i j
    rw [mul_step3RepeatedInclusion]
    cases i using fin4_rec <;> cases j using fin4_rec <;> simp [C, step3RepeatedB]
  have hle : (step3RepeatedB P h r 2).rank ≤ 2 := by
    rw [hfactor]
    exact (Matrix.rank_mul_le_left _ _).trans (by simpa using Matrix.rank_le_card_width C)
  have hnot : ¬ (step3RepeatedB P h r 2).rank ≤ 1 := by
    intro hrank
    apply hsmall
    refine ⟨0, Pi.single 3 1, by simp, ?_⟩
    simpa [assemblyCombination, assemblyView, Pi.single_apply, step3RepeatedTensor] using hrank
  omega

/-- The coefficient of the spectral parameter is exactly the wedge in (5).
In particular the double-root constraint implies (5) without choosing null vectors. -/
theorem step3Repeated_block_charpoly_coeff_one (A : Step3Matrix2)
    (v r : Step3Vector2) (p q : ℂ) :
    ( !![0, 0, A 0 0, A 0 1;
         0, 0, A 1 0, A 1 1;
         p, q, v 0, v 1;
         0, 0, r 0, r 1] : AssemblyMatrix).charpoly.coeff 1 =
      (p * A 0 0 + q * A 1 0) * r 1 - (p * A 0 1 + q * A 1 1) * r 0 := by
  let X : Polynomial ℂ := Polynomial.X
  let C := Polynomial.C (R := ℂ)
  let Q : Polynomial ℂ :=
    X * ((X - C (v 0)) * (X - C (r 1)) - C (v 1) * C (r 0)) -
      C (A 1 0) * C q * (X - C (r 1)) - C (A 1 1) * C q * C (r 0) -
      C (A 0 0) * C p * (X - C (r 1)) - C (A 0 1) * C p * C (r 0)
  have hchar : ( !![0, 0, A 0 0, A 0 1;
         0, 0, A 1 0, A 1 1;
         p, q, v 0, v 1;
         0, 0, r 0, r 1] : AssemblyMatrix).charpoly = X * Q := by
    rw [Matrix.charpoly, ← Matrix.det_transpose, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.charmatrix, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, X]
    dsimp only [Q]
    generalize Polynomial.X - Polynomial.C (v 0) = P0, Polynomial.X - Polynomial.C (r 1) = P1
    ring
  rw [hchar, Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero]
  simp only [Q, X, C, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    zero_mul, zero_sub]
  ring

/-- All the constraints (4)–(5) follow from raw coordinates, the standing
small-slice exclusion, the rank-three open, and the double-root coefficient. -/
theorem step3RepeatedConditions_of_coordinates (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2)
    (hsmall : ¬ AssemblySmallSlice (step3RepeatedTensor P h r))
    (hgeneral : Step3GeneralOn {c | c 0 = 0} (fun c ↦
      (assemblyCombination (step3RepeatedTensor P h r) c).rank = 3))
    (hcoeff : ∀ x : Fin 3 → ℂ,
      (assemblyCombination (step3RepeatedTensor P h r) (Fin.cons 0 x)).charpoly.coeff 1 = 0) :
    Step3RepeatedConditions P h r := by
  refine ⟨step3Repeated_z_rank P h r hsmall, step3Repeated_row_ne_zero P h r hsmall,
    hgeneral, ?_⟩
  intro x
  let A : Step3Matrix2 := ∑ u, x u • P u
  let v : Step3Vector2 := ∑ u, x u • r u
  let s : Step3Vector2 := ∑ u, x u • h u
  have hcomb : assemblyCombination (step3RepeatedTensor P h r) (Fin.cons 0 x) =
      ∑ u : Fin 3, x u • step3RepeatedB P h r u := by
    rw [assemblyCombination, Fin.sum_univ_succ]
    simp [step3RepeatedTensor, Fin.sum_univ_three]
  have he : assemblyCombination (step3RepeatedTensor P h r) (Fin.cons 0 x) =
      !![0, 0, A 0 0, A 0 1;
         0, 0, A 1 0, A 1 1;
         x 0, x 1, s 0, s 1;
         0, 0, v 0, v 1] := by
    rw [hcomb]
    ext i j
    cases i using fin4_rec <;> cases j using fin4_rec <;>
      simp [A, v, s, step3RepeatedB, Fin.sum_univ_three]
  have hc := hcoeff x
  rw [he, step3Repeated_block_charpoly_coeff_one] at hc
  exact sub_eq_zero.mp hc

/-- The normal-form parent needs only the geometric common-image argument and
coordinate construction. Its rank, nonzero-row, and wedge constraints are proved. -/
theorem gap_step3RepeatedNormalForm_of_subgaps
    (himage : Gap_Step3RepeatedCommonImage) (hcoordinates : Gap_Step3RepeatedCoordinates) :
    Gap_Step3RepeatedNormalForm := by
  intro T ell K hT hfactor hK
  obtain ⟨P, h, r, hred, hsmall, hgeneral, hcoeff⟩ :=
    hcoordinates T ell K hT hfactor hK (himage T ell K hT hfactor hK)
  exact ⟨P, h, r, hred, step3RepeatedConditions_of_coordinates P h r hsmall hgeneral hcoeff⟩

private theorem step3Repeated_wedge_polarization {V : Type*}
    [AddCommGroup V] [Module ℂ V]
    (B : V →ₗ[ℂ] V →ₗ[ℂ] Step3Vector2) (R : V →ₗ[ℂ] Step3Vector2)
    (hw : ∀ x, B x x 0 * R x 1 = B x x 1 * R x 0) (x y : V) :
    (B x y 0 + B y x 0) * R y 1 + B y y 0 * R x 1 =
      (B x y 1 + B y x 1) * R y 0 + B y y 1 * R x 0 := by
  have hp := hw (x + y)
  have hm := hw (x - y)
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
    Pi.add_apply, Pi.sub_apply] at hp hm
  linear_combination (hp + hm) / 2 - hw x

private theorem step3Repeated_quadratic_factor {V : Type*}
    [AddCommGroup V] [Module ℂ V]
    (B : V →ₗ[ℂ] V →ₗ[ℂ] Step3Vector2) (R : V →ₗ[ℂ] Step3Vector2)
    (hR : Function.Surjective R)
    (hw : ∀ x, B x x 0 * R x 1 = B x x 1 * R x 0) :
    ∃ ell : V →ₗ[ℂ] ℂ, ∀ x j, B x x j = ell x * R x j := by
  obtain ⟨e, he⟩ := hR ![1, 0]
  obtain ⟨f, hf⟩ := hR ![0, 1]
  let ell : V →ₗ[ℂ] ℂ :=
    (LinearMap.proj 0).comp (B.flip e + B e) -
      (B e e 0) • ((LinearMap.proj 0).comp R)
  have hell (x : V) : ell x = B x e 0 + B e x 0 - B e e 0 * R x 0 := rfl
  have he1 : B e e 1 = 0 := by simpa [he] using (hw e).symm
  have hf0 : B f f 0 = 0 := by simpa [hf] using hw f
  have h1 (x : V) : B x x 1 = ell x * R x 1 := by
    have hp := step3Repeated_wedge_polarization B R hw e x
    have hq := step3Repeated_wedge_polarization B R hw x e
    simp [he, he1] at hp hq
    rw [hell]
    linear_combination -hp + hq * R x 0
  refine ⟨ell, fun x j ↦ ?_⟩
  cases j using fin2_rec
  · have hp := step3Repeated_wedge_polarization B R hw f x
    have hq := step3Repeated_wedge_polarization B R hw x f
    simp [hf, hf0, h1 f] at hp hq
    have hm := h1 (x + f)
    simp only [map_add, LinearMap.add_apply, Pi.add_apply] at hm
    rw [h1 x, h1 f] at hm
    simp [hf] at hm
    linear_combination hp + hm * R x 0 - hq * R x 1
  · exact h1 x

/-- The coprime-row quotient is linear, obtained by polarizing the wedge identity. -/
theorem gap_step3RepeatedRowRelation : Gap_Step3RepeatedRowRelation := by
  intro P r hd hw
  let A := Fintype.linearCombination ℂ P
  let R := Fintype.linearCombination ℂ r
  have htop : Submodule.span ℂ (Set.range r) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by simpa [step3RowDimension] using hd)
  have hR : Function.Surjective R :=
    (span_range_eq_top_iff_surjective_fintypeLinearCombination ℂ r).mp htop
  let B : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] Step3Vector2 :=
    (LinearMap.proj 0).smulRight ((LinearMap.proj 0).comp A) +
      (LinearMap.proj 1).smulRight ((LinearMap.proj 1).comp A)
  obtain ⟨ell, hell⟩ := step3Repeated_quadratic_factor B R hR (fun x ↦ hw x)
  refine ⟨fun u ↦ ell (Pi.single u 1), ?_⟩
  intro x
  dsimp only
  intro j
  have hx : x = ∑ u : Fin 3, x u • Pi.single u (1 : ℂ) := by
    ext u
    simp [Pi.single_apply, mul_ite]
  have hel : ell x = ∑ u : Fin 3, x u * ell (Pi.single u 1) := by
    conv_lhs => rw [hx]
    simp only [map_sum, map_smul, smul_eq_mul]
  change B x x j = (∑ u : Fin 3, x u * ell (Pi.single u 1)) * R x j
  rw [← hel]
  exact hell x j

end Maxrank444
