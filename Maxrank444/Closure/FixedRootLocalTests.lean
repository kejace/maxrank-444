module

public import Maxrank444.Closure.Step1Pfaffian
public import Maxrank444.Closure.MovingRootSkewRank
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.Topology.GDelta.Basic

/-!
# Local fixed-root lift tests

The local equations are those of §6 of `step1_omega_pfaffian.md`.
Part B of the audit requires invariance of both planes and annihilation
for every nonsingular symmetrizer, rather than just the current form.

The invariant-plane and finite-cover steps are proved here. The finiteness
of the actual affine lift locus and selection of a generic alternative as
the cyclic matrix varies are not proved by these local lemmas.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step1Closure.FixedRootLocalTests

open scoped BigOperators Matrix

/-- The skew kernel at a rank-two root has dimension two. -/
theorem kernel_finrank_two (S : AssemblyMatrix) (hS : S.rank = 2) :
    Module.finrank ℂ (LinearMap.ker S.mulVecLin) = 2 := by
  have hd := S.mulVecLin.finrank_range_add_finrank_ker
  change S.rank + Module.finrank ℂ (LinearMap.ker S.mulVecLin) =
    Module.finrank ℂ AssemblyVector at hd
  exact Nat.add_left_cancel (show 2 + Module.finrank ℂ (LinearMap.ker S.mulVecLin) =
    2 + 2 from by simpa only [hS, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] using hd)

/-- An annihilator equation is linear in the entries of the form. -/
def pairingLinear (B : AssemblyMatrix) (x y : AssemblyVector) :
    AssemblyMatrix →ₗ[ℂ] ℂ where
  toFun ω := x ⬝ᵥ (ω * B).mulVec y
  map_add' ω ρ := by
    simp only [Matrix.add_mul, Matrix.add_mulVec, dotProduct_add]
  map_smul' a ω := by
    simp only [Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul,
      RingHom.id_apply, smul_eq_mul]

/-- The annihilator tests extend to singular symmetrizers, including `ω*M`.
This is needed before testing invariance of either plane. -/
theorem annihilator_continuation (M ω₀ B : AssemblyMatrix)
    (hs₀ : ω₀.transpose = ω₀) (hd₀ : ω₀.det ≠ 0)
    (hm₀ : ω₀ * M = M.transpose * ω₀)
    (x y : AssemblyVector)
    (h : ∀ ω : AssemblyMatrix, ω.transpose = ω → ω.det ≠ 0 →
      ω * M = M.transpose * ω → x ⬝ᵥ (ω * B).mulVec y = 0)
    (ρ : AssemblyMatrix) (hsρ : ρ.transpose = ρ) (hmρ : ρ * M = M.transpose * ρ) :
    x ⬝ᵥ (ρ * B).mulVec y = 0 := by
  exact (MovingRootSkewRank.linearPolynomial_eval (pairingLinear B x y) ρ).symm.trans
    (MovingRootSkewRank.polynomial_continuation M ω₀ hs₀ hd₀ hm₀
      (MovingRootSkewRank.linearPolynomial (pairingLinear B x y))
      (fun ω hs hd hm ↦
        (MovingRootSkewRank.linearPolynomial_eval (pairingLinear B x y) ω).trans
          (h ω hs hd hm)) ρ hsρ hmρ)

/-- A finite cover by linear kernel conditions has one identically zero test.
This is the finite-union step in (11), once the finite list of lifts is known. -/
theorem finite_linear_cover {ι V : Type*} {W : ι → Type*} [Finite ι]
    [AddCommGroup V] [Module ℂ V] [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (f : (i : ι) → V →ₗ[ℂ] W i) (h : ∀ x, ∃ i, f i x = 0) : ∃ i, f i = 0 := by
  classical
  by_contra! hn
  exact (Submodule.exists_forall_notMem_of_forall_ne_top
    (fun i ↦ LinearMap.ker (f i))
    (fun i ht ↦ hn i (LinearMap.ker_eq_top.mp ht))).elim
    (fun x hx ↦ (h x).elim (fun i hi ↦ hx i hi))

/-- Once the image annihilates the kernel, its dimension identifies it with
the orthogonal plane. No condition at any other form is used here. -/
theorem range_eq_orthogonal (ω B : AssemblyMatrix) (hdet : ω.det ≠ 0)
    (hB : B.rank = 2)
    (horth : ∀ x : AssemblyVector, B.mulVec x = 0 → ∀ y,
      x ⬝ᵥ (ω * B).mulVec y = 0) :
    LinearMap.range B.mulVecLin = ω.toBilin'.orthogonal (LinearMap.ker B.mulVecLin) := by
  apply Submodule.eq_of_le_of_finrank_eq
  · exact fun z ⟨y, hy⟩ x hx ↦
      (congrArg (fun v ↦ ω.toBilin' x v) hy).symm.trans
        ((Matrix.toBilin'_apply' ω x (B.mulVec y)).trans
          ((congrArg (fun v ↦ x ⬝ᵥ v) (Matrix.mulVec_mulVec y ω B)).trans
            (horth x hx y)))
  · change B.rank = _
    simpa only [LinearMap.BilinForm.finrank_orthogonal
      (Matrix.nondegenerate_of_det_ne_zero hdet).toBilin', kernel_finrank_two B hB,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Nat.reduceSub] using hB

/-- Taking the orthogonal complement of the image recovers the kernel. -/
theorem kernel_eq_orthogonal_range (ω B : AssemblyMatrix)
    (hsym : ω.transpose = ω) (hdet : ω.det ≠ 0) (hB : B.rank = 2)
    (horth : ∀ x : AssemblyVector, B.mulVec x = 0 → ∀ y,
      x ⬝ᵥ (ω * B).mulVec y = 0) :
    LinearMap.ker B.mulVecLin = ω.toBilin'.orthogonal (LinearMap.range B.mulVecLin) := by
  rw [range_eq_orthogonal ω B hdet hB horth]
  exact (LinearMap.BilinForm.orthogonal_orthogonal
    (Matrix.nondegenerate_of_det_ne_zero hdet).toBilin'
    ((Matrix.isSymm_toBilin'_iff_isSymm (M := ω)).mpr hsym).isRefl
    (LinearMap.ker B.mulVecLin)).symm

/-- Moving `M` across the symmetric pairing uses exactly its symmetrizer equation. -/
theorem selfadjoint_pairing (M ω : AssemblyMatrix)
    (hM : ω * M = M.transpose * ω) (x y : AssemblyVector) :
    M.mulVec x ⬝ᵥ ω.mulVec y = x ⬝ᵥ ω.mulVec (M.mulVec y) :=
  calc
    _ = x ⬝ᵥ (M.transpose * ω).mulVec y := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
    _ = x ⬝ᵥ (ω * M).mulVec y :=
      congrArg (fun N : AssemblyMatrix ↦ x ⬝ᵥ N.mulVec y) hM.symm
    _ = _ := congrArg (fun v : AssemblyVector ↦ x ⬝ᵥ v)
      (Matrix.mulVec_mulVec y ω M).symm

/-- Two annihilator tests suffice for invariance of the image plane. -/
theorem image_invariant_of_two_tests (M ω B : AssemblyMatrix)
    (hdet : ω.det ≠ 0) (hB : B.rank = 2)
    (horth : ∀ x : AssemblyVector, B.mulVec x = 0 → ∀ y,
      x ⬝ᵥ (ω * B).mulVec y = 0)
    (hshift : ∀ x : AssemblyVector, B.mulVec x = 0 → ∀ y,
      x ⬝ᵥ (ω * M * B).mulVec y = 0) :
    ∀ y : AssemblyVector, ∃ z, M.mulVec (B.mulVec y) = B.mulVec z := by
  intro y
  exact (show M.mulVec (B.mulVec y) ∈ LinearMap.range B.mulVecLin from
    (range_eq_orthogonal ω B hdet hB horth).symm ▸
      (show M.mulVec (B.mulVec y) ∈
        ω.toBilin'.orthogonal (LinearMap.ker B.mulVecLin) from fun x hx ↦ by
          simpa only [Matrix.toBilin'_apply', Matrix.mulVec_mulVec, Matrix.mul_assoc] using
            hshift x hx y)).elim (fun z hz ↦ ⟨z, hz.symm⟩)

/-- Invariance of the orthogonal image forces invariance of the kernel. -/
theorem kernel_invariant_of_two_tests (M ω B : AssemblyMatrix)
    (hsym : ω.transpose = ω) (hdet : ω.det ≠ 0)
    (hM : ω * M = M.transpose * ω) (hB : B.rank = 2)
    (horth : ∀ x : AssemblyVector, B.mulVec x = 0 → ∀ y,
      x ⬝ᵥ (ω * B).mulVec y = 0)
    (hshift : ∀ x : AssemblyVector, B.mulVec x = 0 → ∀ y,
      x ⬝ᵥ (ω * M * B).mulVec y = 0) :
    ∀ x : AssemblyVector, B.mulVec x = 0 → B.mulVec (M.mulVec x) = 0 := by
  intro x hx
  change M.mulVec x ∈ LinearMap.ker B.mulVecLin
  rw [kernel_eq_orthogonal_range ω B hsym hdet hB horth]
  rintro z ⟨y, rfl⟩
  rw [((Matrix.isSymm_toBilin'_iff_isSymm (M := ω)).mpr hsym).eq]
  simp only [Matrix.toBilin'_apply', Matrix.mulVecLin_apply]
  rw [selfadjoint_pairing M ω hM]
  exact (image_invariant_of_two_tests M ω B hdet hB horth hshift y).elim
    (fun v hv ↦ (congrArg (fun z : AssemblyVector ↦ x ⬝ᵥ ω.mulVec z) hv).trans
      ((congrArg (fun z : AssemblyVector ↦ x ⬝ᵥ z)
        (Matrix.mulVec_mulVec v ω B)).trans (horth x hx v)))

/-- The shifted form is a symmetric symmetrizer even when it is singular. -/
theorem shifted_symmetrizer (M ω : AssemblyMatrix) (hsym : ω.transpose = ω)
    (hM : ω * M = M.transpose * ω) :
    (ω * M).transpose = ω * M ∧ (ω * M) * M = M.transpose * (ω * M) :=
  ⟨by simpa only [Matrix.transpose_mul, hsym] using hM.symm,
    (congrArg (fun N : AssemblyMatrix ↦ N * M) hM).trans (Matrix.mul_assoc _ _ _)⟩

/-- A rank-two slice whose kernel annihilates its image for every nonsingular
symmetrizer satisfies all the invariant-lift conditions in (12)--(13). -/
theorem invariantLiftAt_of_all_annihilators (T : Tensor3 ℂ 4 4 4)
    (c b : AssemblyVector) (ω : AssemblyMatrix) (hc : AssemblyCyclicData T c ω)
    (hb : (assemblyCombination T b).rank = 2)
    (h : ∀ ρ : AssemblyMatrix, AssemblyCyclicData T c ρ →
      ∀ x : AssemblyVector, (assemblyCombination T b).mulVec x = 0 →
        ∀ y : AssemblyVector, x ⬝ᵥ (ρ * assemblyCombination T b).mulVec y = 0) :
    InvariantLiftAt T c b := by
  let M := assemblyCombination T c
  let B := assemblyCombination T b
  have horth : ∀ x : AssemblyVector, B.mulVec x = 0 → ∀ y : AssemblyVector,
      x ⬝ᵥ (ω * B).mulVec y = 0 := h ω hc
  have hshift : ∀ x : AssemblyVector, B.mulVec x = 0 → ∀ y : AssemblyVector,
      x ⬝ᵥ (ω * M * B).mulVec y = 0 := fun x hx y ↦
    annihilator_continuation M ω B hc.2.1 hc.2.2.1 hc.2.2.2 x y
      (fun ρ hs hd hm ↦ h ρ ⟨hc.1, hs, hd, hm⟩ x hx y) (ω * M)
      (shifted_symmetrizer M ω hc.2.1 hc.2.2.2).1
      (shifted_symmetrizer M ω hc.2.1 hc.2.2.2).2
  exact ⟨hb, kernel_invariant_of_two_tests M ω B hc.2.1 hc.2.2.1 hc.2.2.2
    hb horth hshift, image_invariant_of_two_tests M ω B hc.2.2.1 hb horth hshift, h⟩

/-- Bundle all kernel-image pairings as one linear map in the form. -/
def annihilatorLinear (B : AssemblyMatrix) :
    AssemblyMatrix →ₗ[ℂ] (LinearMap.ker B.mulVecLin → AssemblyVector → ℂ) :=
  LinearMap.pi fun x ↦ LinearMap.pi fun y ↦ pairingLinear B x.val y

theorem annihilatorLinear_eq_zero (B ω : AssemblyMatrix) :
    annihilatorLinear B ω = 0 ↔
      ∀ x : AssemblyVector, B.mulVec x = 0 → ∀ y : AssemblyVector,
        x ⬝ᵥ (ω * B).mulVec y = 0 :=
  ⟨fun h x hx y ↦ congrFun (congrFun h ⟨x, hx⟩) y,
    fun h ↦ funext fun x ↦ funext fun y ↦ h x.val x.property y⟩

/-- A finite list of lifts covering a vector space of forms has one lift
whose image annihilates its kernel throughout that space. The finiteness
of the list is an explicit input, not an inference from pointwise choices. -/
theorem finite_annihilator_cover {ι : Type*} [Finite ι]
    (S : Submodule ℂ AssemblyMatrix) (B : ι → AssemblyMatrix)
    (hcover : ∀ ω ∈ S, ∃ i, ∀ x : AssemblyVector, (B i).mulVec x = 0 →
      ∀ y : AssemblyVector, x ⬝ᵥ (ω * B i).mulVec y = 0) :
    ∃ i, ∀ ω ∈ S, ∀ x : AssemblyVector, (B i).mulVec x = 0 →
      ∀ y : AssemblyVector, x ⬝ᵥ (ω * B i).mulVec y = 0 := by
  obtain ⟨i, hi⟩ := finite_linear_cover
    (fun i ↦ (annihilatorLinear (B i)).comp S.subtype)
    (fun ω ↦ (hcover ω.val ω.property).elim (fun i hi ↦
      ⟨i, funext fun x ↦ funext fun y ↦ hi x.val x.property y⟩))
  exact ⟨i, fun ω hω x hx y ↦
    congrFun (congrFun (LinearMap.congr_fun hi ⟨ω, hω⟩) ⟨x, hx⟩) y⟩

/-- A finite collection of proper subspaces cannot cover a nonempty open
set. This version works on an open of nonsingular forms without requiring
the pointwise choices to extend to every singular form. -/
theorem finite_submodule_cover_on_open {ι V : Type*} [Finite ι]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℂ V] [T2Space V] [FiniteDimensional ℂ V]
    (p : ι → Submodule ℂ V) (U : Set V) (hU : IsOpen U) (hne : U.Nonempty)
    (hcover : ∀ x ∈ U, ∃ i, x ∈ p i) : ∃ i, p i = ⊤ := by
  classical
  by_contra! hp
  have hi (i : ι) : interior (p i : Set V) = ∅ :=
    Classical.byContradiction fun hn ↦ hp i
      ((p i).eq_top_of_nonempty_interior' (Set.nonempty_iff_ne_empty.mpr hn))
  have hnd : IsNowhereDense (⋃ i, (p i : Set V)) :=
    IsNowhereDense.iUnion fun i ↦
      (p i).isClosed_of_finiteDimensional.isNowhereDense_iff.mpr (hi i)
  have hnu : IsNowhereDense U :=
    hnd.mono fun x hx ↦ Set.mem_iUnion.mpr (hcover x hx)
  exact hne.ne_empty (Set.eq_empty_of_subset_empty
    (hnu ▸ (hU.subset_interior_iff.mpr subset_closure)))

/-- The finite-list argument also works when the cover is known only on
a nonempty open subset of the chosen linear space of forms. -/
theorem finite_annihilator_cover_on_open {ι : Type*} [Finite ι]
    (S : Submodule ℂ AssemblyMatrix) (B : ι → AssemblyMatrix)
    (U : Set S) (hU : IsOpen U) (hne : U.Nonempty)
    (hcover : ∀ ω ∈ U, ∃ i, ∀ x : AssemblyVector, (B i).mulVec x = 0 →
      ∀ y : AssemblyVector, x ⬝ᵥ (ω.val * B i).mulVec y = 0) :
    ∃ i, ∀ ω ∈ S, ∀ x : AssemblyVector, (B i).mulVec x = 0 →
      ∀ y : AssemblyVector, x ⬝ᵥ (ω * B i).mulVec y = 0 := by
  let f (i : ι) : S →ₗ[ℂ] (LinearMap.ker (B i).mulVecLin → AssemblyVector → ℂ) :=
    (annihilatorLinear (B i)).comp S.subtype
  have hcover' : ∀ ρ ∈ U, ∃ i, ρ ∈ LinearMap.ker (f i) := by
    intro ρ hρ
    obtain ⟨i, hi⟩ := hcover ρ hρ
    refine ⟨i, ?_⟩
    change annihilatorLinear (B i) ρ.val = 0
    exact (annihilatorLinear_eq_zero (B i) ρ.val).mpr hi
  obtain ⟨i, hi⟩ := finite_submodule_cover_on_open (fun i ↦ LinearMap.ker (f i))
    U hU hne hcover'
  have hz : f i = 0 := LinearMap.ker_eq_top.mp hi
  exact ⟨i, fun ρ hρ ↦ (annihilatorLinear_eq_zero (B i) ρ).mp
    (LinearMap.congr_fun hz ⟨ρ, hρ⟩)⟩

/-- The local fixed-root conclusion from a finite list of rank-two slices
covering a nonempty open of a linear form space. In particular the selected
lift is uniform in the symmetrizer, not a new choice at each form. -/
theorem invariantLiftAt_of_finite_cover_on_open {ι : Type*} [Finite ι]
    (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector) (ω : AssemblyMatrix)
    (hc : AssemblyCyclicData T c ω) (b : ι → AssemblyVector)
    (hb : ∀ i, (assemblyCombination T (b i)).rank = 2)
    (S : Submodule ℂ AssemblyMatrix)
    (hfull : ∀ ρ : AssemblyMatrix, AssemblyCyclicData T c ρ → ρ ∈ S)
    (U : Set S) (hU : IsOpen U) (hne : U.Nonempty)
    (hcover : ∀ ρ ∈ U, ∃ i,
      ∀ x : AssemblyVector, (assemblyCombination T (b i)).mulVec x = 0 →
        ∀ y : AssemblyVector, x ⬝ᵥ (ρ.val * assemblyCombination T (b i)).mulVec y = 0) :
    ∃ i, InvariantLiftAt T c (b i) := by
  obtain ⟨i, hi⟩ := finite_annihilator_cover_on_open S
    (fun i ↦ assemblyCombination T (b i)) U hU hne hcover
  exact ⟨i, invariantLiftAt_of_all_annihilators T c (b i) ω hc (hb i)
    (fun ρ hρ ↦ hi ρ (hfull ρ hρ))⟩

end Maxrank444.Step1Closure.FixedRootLocalTests
