module

public import Maxrank444.Main
public import Maxrank444.UpperBound.Step1Pfaffian
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Step 1: Pfaffian closure and its outstanding reductions

The interfaces are those of `Maxrank444.Main`. The mathematical source is
`docs/research/step1_omega_pfaffian.md`, with patches P1–P7 in the two audits.
Unfinished reductions are propositions marked `etale_gap`, used only as hypotheses.
In particular, the zero-Pfaffian component classification is not inferred from the
pointwise Pfaffian identities, and the boundary of the rank-one parametrization is
not treated as a space of actual rank-one corrections.
-/

@[expose] public section

noncomputable section

namespace Maxrank444

open scoped BigOperators Matrix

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
open LinearMap (BilinForm)

namespace Step1Closure

open UpperBound.Step1Pfaffian

/-- The quantifier in Lemma `lem:zero`: one cyclic member, and vanishing for every
nonsingular symmetrizer of that member and every slice combination. -/
def PfaffianZero (T : Tensor3 ℂ 4 4 4) : Prop :=
  ∃ c, AssemblyCyclic (assemblyCombination T c) ∧
    ∀ ω a, AssemblyCyclicData T c ω →
      assemblyPfaffian (assemblySkewFor ω (assemblyCombination T a)) = 0

/-- Commutant cores for the block lengths `3,1`, `2,2`, and `2,1,1`.
The length-four case is deliberately absent: its multiplication bound is seven. -/
def blockCore (kind : Fin 3) (a b c d : ℂ) : AssemblyMatrix :=
  ![!![a, b, c, 0; 0, a, b, 0; 0, 0, a, 0; 0, 0, 0, d],
    !![a, b, 0, 0; 0, a, 0, 0; 0, 0, c, d; 0, 0, 0, c],
    !![a, b, 0, 0; 0, a, 0, 0; 0, 0, c, 0; 0, 0, 0, d]] kind

/-- Exact six-term certificates for the three nonlocal commutants in §2.3.
For `3,1` the first five terms interpolate at `0,1,-1,2,-2`. For the other
two types they are supported matrix units (with one zero padding term for `2,1,1`). -/
theorem hasRankLe_blockCore (kind : Fin 3) (a b c d : AssemblyVector) :
    HasRankLe (fun k ↦ blockCore kind (a k) (b k) (c k) (d k)) 6 := by
  cases kind using fin3_rec
  · refine ⟨![![-5 / 4, 0, 1, 0], ![2 / 3, 2 / 3, 0, 0],
      ![2 / 3, -2 / 3, 0, 0], ![-1 / 24, -1 / 12, 0, 0],
      ![-1 / 24, 1 / 12, 0, 0], ![0, 0, 0, 1]],
      ![![0, 0, 1, 0], ![1, 1, 1, 0], ![1, -1, 1, 0],
        ![4, 2, 1, 0], ![4, -2, 1, 0], ![0, 0, 0, 1]],
      ![a, fun k ↦ a k + b k + c k, fun k ↦ a k - b k + c k,
        fun k ↦ a k + 2 * b k + 4 * c k, fun k ↦ a k - 2 * b k + 4 * c k, d], ?_⟩
    intro k i j
    cases i using fin4_rec <;> cases j using fin4_rec <;> norm_num [blockCore, Fin.sum_univ_succ] <;> ring
  · refine ⟨![![1, 0, 0, 0], ![0, 1, 0, 0], ![1, 0, 0, 0],
      ![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, 1, 0]],
      ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 1, 0, 0],
        ![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, 0, 1]], ![a, a, b, c, c, d], ?_⟩
    intro k i j
    cases i using fin4_rec <;> cases j using fin4_rec <;> simp [blockCore, Fin.sum_univ_succ]
  · refine ⟨![![1, 0, 0, 0], ![0, 1, 0, 0], ![1, 0, 0, 0],
      ![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, 0, 0]],
      ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 1, 0, 0],
        ![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, 0, 0]], ![a, a, b, c, d, 0], ?_⟩
    intro k i j
    cases i using fin4_rec <;> cases j using fin4_rec <;> simp [blockCore, Fin.sum_univ_succ]

/-- The genuine-sum branch of §2.3, after supplying an exact six-term core.
This is a statement about actual decompositions, with no closure or limiting operation. -/
def SixPlusTwo (T : Tensor3 ℂ 4 4 4) : Prop :=
  ∃ (C : Tensor3 ℂ 4 4 4) (u v x y a b : AssemblyVector),
    HasRankLe C 6 ∧ T = C + rankOne u v a + rankOne x y b

/-- The exact `6 + 2` end of the genuine-sum branch of Lemma `lem:zero`. -/
theorem hasRankLe_of_sixPlusTwo {T : Tensor3 ℂ 4 4 4} (h : SixPlusTwo T) :
    HasRankLe T 8 := by
  obtain ⟨C, u, v, x, y, a, b, hC, rfl⟩ := h
  exact hasRankLe_add (hasRankLe_add hC (hasRankLe_rankOne u v a))
    (hasRankLe_rankOne x y b)

/-- A linear component `L_λ` has a common right eigenline, which contracts to a
matrix of rank at most one in the column mode. This argument covers all four types. -/
theorem smallSlice_of_right_eigenvector (T : Tensor3 ℂ 4 4 4)
    (v : AssemblyVector) (hv : v ≠ 0) (a : AssemblyVector)
    (h : ∀ k, (T k).mulVec v = a k • v) : AssemblySmallSlice T := by
  refine ⟨2, v, hv, ?_⟩
  have he : assemblyCombination (assemblyView 2 T) v = Matrix.vecMulVec v a := by
    ext i k
    have hk := congrFun (h k) i
    simpa [assemblyCombination, assemblyView, modeB, Matrix.vecMulVec,
      Matrix.mulVec, dotProduct, mul_comm] using hk
  rw [he]
  exact Matrix.rank_vecMulVec_le v a

/-- The dual contraction used for the other linear-component and boundary exits. -/
theorem smallSlice_of_left_eigenvector (T : Tensor3 ℂ 4 4 4)
    (v : AssemblyVector) (hv : v ≠ 0) (a : AssemblyVector)
    (h : ∀ k, Matrix.vecMul v (T k) = a k • v) : AssemblySmallSlice T := by
  refine ⟨1, v, hv, ?_⟩
  have he : assemblyCombination (assemblyView 1 T) v = Matrix.vecMulVec v a := by
    ext j k
    have hk := congrFun (h k) j
    simpa [assemblyCombination, assemblyView, modeA, Matrix.vecMulVec,
      Matrix.vecMul, dotProduct, mul_comm] using hk
  rw [he]
  exact Matrix.rank_vecMulVec_le v a

/-- The hyperplane description of the nonlinear component `𝒫` in §2.2.
It includes its boundary: no rank-one parametrization is asserted here. -/
def HyperplaneComponent (M A : AssemblyMatrix) : Prop :=
  ∃ E : Submodule ℂ AssemblyVector, Module.finrank ℂ E = 3 ∧
    ∀ ω : AssemblyMatrix, ω.transpose = ω → ω * M = M.transpose * ω →
      ∀ x ∈ E, ∀ y ∈ E, x ⬝ᵥ (assemblySkewFor ω A).mulVec y = 0

/-- Containment of the whole slice space in `𝒫`, at a specified cyclic member. -/
def HyperplaneSpace (T : Tensor3 ℂ 4 4 4) : Prop :=
  ∃ c, AssemblyCyclic (assemblyCombination T c) ∧
    ∀ a, HyperplaneComponent (assemblyCombination T c) (assemblyCombination T a)

private theorem exists_covector_ker_eq (E : Submodule ℂ AssemblyVector)
    (hdim : Module.finrank ℂ E = 3) :
    ∃ v : AssemblyVector, v ≠ 0 ∧ LinearMap.ker (dotProductEquiv ℂ (Fin 4) v) = E := by
  have hE : E ≠ ⊤ := by
    intro h
    rw [h, finrank_top, Module.finrank_pi] at hdim
    norm_num at hdim
  have hann : E.dualAnnihilator ≠ ⊥ := by
    simpa using hE
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hann
  let v := (dotProductEquiv ℂ (Fin 4)).symm f
  have hv : v ≠ 0 := by
    simpa [v] using hf0
  refine ⟨v, hv, ?_⟩
  rw [show dotProductEquiv ℂ (Fin 4) v = f from
    (dotProductEquiv ℂ (Fin 4)).apply_symm_apply f]
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · intro x hx
    exact (Submodule.mem_dualAnnihilator f).mp hf x hx
  · have h := Module.Dual.finrank_ker_add_one_of_ne_zero hf0
    simp only [Module.finrank_pi, Fintype.card_fin] at h
    omega

private theorem ker_isotropic_iff_three (f : AssemblyVector →ₗ[ℂ] ℂ) (hf : f ≠ 0)
    (B : BilinForm ℂ AssemblyVector) (hB : B.IsAlt) :
    (∀ x, f x = 0 → ∀ y, f y = 0 → B x y = 0) ↔
      ∀ x y z, f x * B y z - f y * B x z + f z * B x y = 0 := by
  obtain ⟨u, hu⟩ := LinearMap.surjective hf (1 : ℂ)
  constructor
  · intro h x y z
    have hk (w : AssemblyVector) : f (w - f w • u) = 0 := by simp [hu]
    have hi (v w : AssemblyVector) := h _ (hk v) _ (hk w)
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, hB.self_eq_zero u, mul_zero, sub_zero] at hi
    linear_combination f x * hi y z - f y * hi x z + f z * hi x y -
      f x * f z * hB.neg_eq y u
  · intro h x hx y hy
    simpa [hu, hx, hy] using h u x y

private theorem hyperplaneComponent_iff_covector (M A : AssemblyMatrix) :
    HyperplaneComponent M A ↔
      ∃ v : AssemblyVector, v ≠ 0 ∧
        ∀ ω : AssemblyMatrix, ω.transpose = ω → ω * M = M.transpose * ω →
          ∀ x y z : AssemblyVector,
            (v ⬝ᵥ x) * (y ⬝ᵥ (assemblySkewFor ω A).mulVec z) -
              (v ⬝ᵥ y) * (x ⬝ᵥ (assemblySkewFor ω A).mulVec z) +
              (v ⬝ᵥ z) * (x ⬝ᵥ (assemblySkewFor ω A).mulVec y) = 0 := by
  have halt (ω : AssemblyMatrix) (hω : ω.transpose = ω) :
      (assemblySkewFor ω A).toBilin'.IsAlt := by
    have hs : (assemblySkewFor ω A).transpose = -assemblySkewFor ω A :=
      Ω_transpose ω A hω
    have hskew (x y : AssemblyVector) :
        x ⬝ᵥ (assemblySkewFor ω A).mulVec y =
          -(y ⬝ᵥ (assemblySkewFor ω A).mulVec x) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs,
        Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
    intro x
    rw [Matrix.toBilin'_apply']
    exact CharZero.eq_neg_self_iff.mp (hskew x x)
  constructor
  · rintro ⟨E, hdim, hE⟩
    obtain ⟨v, hv, he⟩ := exists_covector_ker_eq E hdim
    have hf : dotProductEquiv ℂ (Fin 4) v ≠ 0 := by simpa using hv
    refine ⟨v, hv, fun ω hω hM ↦ ?_⟩
    have hi : ∀ x, dotProductEquiv ℂ (Fin 4) v x = 0 →
        ∀ y, dotProductEquiv ℂ (Fin 4) v y = 0 →
          (assemblySkewFor ω A).toBilin' x y = 0 := by
      intro x hx y hy
      have hxE : x ∈ E := by rw [← he]; exact hx
      have hyE : y ∈ E := by rw [← he]; exact hy
      simpa only [Matrix.toBilin'_apply'] using hE ω hω hM x hxE y hyE
    have ht := (ker_isotropic_iff_three (dotProductEquiv ℂ (Fin 4) v) hf
      (assemblySkewFor ω A).toBilin' (halt ω hω)).mp hi
    simpa [dotProductEquiv, Matrix.toBilin'_apply'] using ht
  · rintro ⟨v, hv, h⟩
    have hf : dotProductEquiv ℂ (Fin 4) v ≠ 0 := by simpa using hv
    refine ⟨LinearMap.ker (dotProductEquiv ℂ (Fin 4) v), ?_, ?_⟩
    · have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hf
      rw [Module.finrank_pi, Fintype.card_fin] at hd
      exact Nat.add_right_cancel hd
    · intro ω hω hM x hx y hy
      have ht : ∀ x y z, dotProductEquiv ℂ (Fin 4) v x *
            (assemblySkewFor ω A).toBilin' y z -
          dotProductEquiv ℂ (Fin 4) v y * (assemblySkewFor ω A).toBilin' x z +
          dotProductEquiv ℂ (Fin 4) v z * (assemblySkewFor ω A).toBilin' x y = 0 := by
        simpa [dotProductEquiv, Matrix.toBilin'_apply'] using h ω hω hM
      simpa only [Matrix.toBilin'_apply'] using
        (ker_isotropic_iff_three (dotProductEquiv ℂ (Fin 4) v) hf
          (assemblySkewFor ω A).toBilin' (halt ω hω)).mpr ht x hx y hy

private theorem isClosed_hyperplaneComponent (M : AssemblyMatrix) :
    IsClosed {A : AssemblyMatrix | HyperplaneComponent M A} := by
  let S := Metric.sphere (0 : AssemblyVector) 1
  let C : Set (AssemblyMatrix × S) := {p |
    ∀ ω : AssemblyMatrix, ω.transpose = ω → ω * M = M.transpose * ω →
      ∀ x y z : AssemblyVector,
        (p.2.val ⬝ᵥ x) * (y ⬝ᵥ (assemblySkewFor ω p.1).mulVec z) -
          (p.2.val ⬝ᵥ y) * (x ⬝ᵥ (assemblySkewFor ω p.1).mulVec z) +
          (p.2.val ⬝ᵥ z) * (x ⬝ᵥ (assemblySkewFor ω p.1).mulVec y) = 0}
  have hC : IsClosed C := by
    dsimp only [C]
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun ω ↦ isClosed_iInter fun _hω ↦
      isClosed_iInter fun _hM ↦ isClosed_iInter fun x ↦
      isClosed_iInter fun y ↦ isClosed_iInter fun z ↦ ?_
    apply isClosed_eq _ continuous_const
    have hv : Continuous (fun p : AssemblyMatrix × S ↦ p.2.val) :=
      continuous_subtype_val.comp continuous_snd
    have hs : Continuous (fun p : AssemblyMatrix × S ↦ assemblySkewFor ω p.1) := by
      unfold assemblySkewFor
      fun_prop
    have hb (u v : AssemblyVector) : Continuous
        (fun p : AssemblyMatrix × S ↦ u ⬝ᵥ (assemblySkewFor ω p.1).mulVec v) := by
      apply Continuous.dotProduct continuous_const
      apply continuous_pi
      intro i
      convert ((continuous_apply i).comp hs).dotProduct (continuous_const (y := v))
        using 1; rfl
    exact (((hv.dotProduct continuous_const).mul (hb y z)).sub
      ((hv.dotProduct continuous_const).mul (hb x z))).add
        ((hv.dotProduct continuous_const).mul (hb x y))
  have he : {A : AssemblyMatrix | HyperplaneComponent M A} = Prod.fst '' C := by
    ext A
    constructor
    · intro hA
      obtain ⟨v, hv, h⟩ := (hyperplaneComponent_iff_covector M A).mp hA
      let t : ℂ := (‖v‖ : ℂ)⁻¹
      let w : AssemblyVector := t • v
      have hw : w ∈ S := by
        change w ∈ Metric.sphere (0 : AssemblyVector) 1
        rw [Metric.mem_sphere, dist_zero_right]
        exact norm_smul_inv_norm (𝕜 := ℂ) hv
      refine ⟨(A, ⟨w, hw⟩), ?_, rfl⟩
      intro ω hω hM x y z
      change (w ⬝ᵥ x) * (y ⬝ᵥ (assemblySkewFor ω A).mulVec z) -
        (w ⬝ᵥ y) * (x ⬝ᵥ (assemblySkewFor ω A).mulVec z) +
        (w ⬝ᵥ z) * (x ⬝ᵥ (assemblySkewFor ω A).mulVec y) = 0
      simp only [w, smul_dotProduct, smul_eq_mul]
      linear_combination t * h ω hω hM x y z
    · rintro ⟨⟨A, v⟩, h, rfl⟩
      apply (hyperplaneComponent_iff_covector M A).mpr
      refine ⟨v.val, ?_, h⟩
      intro hv
      have hn := v.property
      change v.val ∈ Metric.sphere (0 : AssemblyVector) 1 at hn
      simp [hv] at hn
  rw [he]
  exact isClosedMap_fst_of_compactSpace C hC

private theorem dense_avoid_proper_submodules (n : ℕ)
    (W : Fin n → Submodule ℂ AssemblyVector) (hW : ∀ i, W i ≠ ⊤) :
    Dense {x : AssemblyVector | ∀ i, x ∉ W i} := by
  classical
  have hd (i : Fin n) : Dense (W i : Set AssemblyVector)ᶜ := by
    apply interior_eq_empty_iff_dense_compl.mp
    by_contra hi
    exact hW i ((W i).eq_top_of_nonempty_interior'
      (Set.nonempty_iff_ne_empty.mpr hi))
  have hfin (s : Finset (Fin n)) :
      Dense {x : AssemblyVector | ∀ i ∈ s, x ∉ W i} := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s _hi ih =>
      have he : {x : AssemblyVector | ∀ j ∈ insert i s, x ∉ W j} =
          (W i : Set AssemblyVector)ᶜ ∩ {x | ∀ j ∈ s, x ∉ W j} := by
        ext x
        simp
      rw [he]
      exact (hd i).inter_of_isOpen_left ih (W i).isClosed_of_finiteDimensional.isOpen_compl
  simpa using hfin Finset.univ

/-- Concrete normal-form data for the surviving nonlinear zero-Pfaffian case. -/
def BlockCoreCorrections (T : Tensor3 ℂ 4 4 4) : Prop :=
  ∃ (kind : Fin 3) (P Q : AssemblyMatrixˣ) (a b c d u v x y r s : AssemblyVector),
    T = (fun k ↦ P.val * blockCore kind (a k) (b k) (c k) (d k) * Q.val) +
      rankOne u v r + rankOne x y s

/-- The unproved component theorem (2), including containment of a linear space
in one component. Linear components are recorded by their common eigenline. -/
def Gap_ZeroLocusComponents : Prop :=
  ∀ T : Tensor3 ℂ 4 4 4, PfaffianZero T →
    (∃ v a : AssemblyVector, v ≠ 0 ∧
      (∀ k, (T k).mulVec v = a k • v)) ∨
    (∃ v a : AssemblyVector, v ≠ 0 ∧
      (∀ k, Matrix.vecMul v (T k) = a k • v)) ∨ HyperplaneSpace T

/-- The remaining rank construction in §2.3. This includes the exceptional
hyperplanes (3), their exact spectral splitting, and the length-four exception.
For the other genuine sums the required core is the `6,6,5` multiplication bound. -/
def Gap_ZeroHyperplaneRank : Prop :=
  ∀ T : Tensor3 ℂ 4 4 4, AssemblyStanding T → HyperplaneSpace T → BlockCoreCorrections T

/-- Lemma `lem:zero`, conditional only on its component theorem and nonlinear
rank construction. The common-eigenline branches use the standing exclusion,
so this statement does not assume the separate `MaxRank443Gap`. -/
theorem pfaffianZero_hasRankLe
    (hcomponents : Gap_ZeroLocusComponents) (hhyperplane : Gap_ZeroHyperplaneRank)
    (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T) (hzero : PfaffianZero T) :
    HasRankLe T 8 := by
  rcases hcomponents T hzero with ⟨v, a, hv, h⟩ | ⟨v, a, hv, h⟩ | h
  · exact (hT.2.1 (smallSlice_of_right_eigenvector T v hv a h)).elim
  · exact (hT.2.1 (smallSlice_of_left_eigenvector T v hv a h)).elim
  · obtain ⟨kind, P, Q, a, b, c, d, u, v, x, y, r, s, he⟩ := hhyperplane T hT h
    exact hasRankLe_of_sixPlusTwo
      ⟨_, u, v, x, y, r, s,
        hasRankLe_mul_right Q.val (hasRankLe_mul_left P.val
          (hasRankLe_blockCore kind a b c d)), he⟩

/-- The coordinate change used in (5) transports the skew form by congruence. -/
theorem skew_congruence (ω A R : AssemblyMatrix) (hω : ω.transpose = ω) :
    assemblySkew (R.transpose * ω * A * R) =
      R.transpose * assemblySkewFor ω A * R := by
  simp only [assemblySkew, assemblySkewFor, Matrix.transpose_mul,
    Matrix.transpose_transpose, hω, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

/-- Equation (7), stated as annihilation of the specified plane. -/
def AffineLift (M A : AssemblyMatrix) (K : Submodule ℂ AssemblyVector) : Prop :=
  ∃ α β : ℂ, ∀ x ∈ K, (A - (α • 1 + β • M)).mulVec x = 0

/-- The image condition in `lem:coef` follows from the skew-kernel condition;
it is not an extra hypothesis in equation (7). -/
theorem affineLift_iff_orthogonalLift (ω M A : AssemblyMatrix)
    (K : Submodule ℂ AssemblyVector) (hω : ω.transpose = ω)
    (hM : ω * M = M.transpose * ω)
    (hK : ∀ x ∈ K, (assemblySkewFor ω A).mulVec x = 0) :
    AffineLift M A K ↔
      ∃ α β : ℂ, ∃ B : AssemblyMatrix,
        A = α • 1 + β • M + B ∧ (∀ x ∈ K, B.mulVec x = 0) ∧
          ∀ x ∈ K, ∀ y : AssemblyVector, x ⬝ᵥ (ω * B).mulVec y = 0 := by
  constructor
  · rintro ⟨α, β, hB⟩
    let B := A - (α • 1 + β • M)
    have he : B + (α • 1 + β • M) = A := sub_add_cancel _ _
    have hs : assemblySkewFor ω B = assemblySkewFor ω A := by
      change Ω ω B = Ω ω A
      rw [← Ω_add_affine ω M B hM α β, he]
    refine ⟨α, β, B, ?_, hB, ?_⟩
    · dsimp [B]
      abel
    · intro x hx y
      have hxS := hK x hx
      rw [← hs, assemblySkewFor, Matrix.sub_mulVec, sub_eq_zero] at hxS
      have hl : Matrix.vecMul x (ω * B) = 0 := by
        rw [← Matrix.mulVec_transpose, Matrix.transpose_mul, hω, ← hxS,
          ← Matrix.mulVec_mulVec, hB x hx, Matrix.mulVec_zero]
      rw [Matrix.dotProduct_mulVec, hl, zero_dotProduct]
  · rintro ⟨α, β, B, hA, hB, _⟩
    refine ⟨α, β, ?_⟩
    intro x hx
    rw [hA, add_sub_cancel_left]
    exact hB x hx

/-- The reverse coefficient calculation in resolvent coordinates. The diagonal
parts cancel, and the two surviving sums are the two isotropy equations. -/
theorem bCoefficient_zero_of_affine_action (B Z : AssemblyMatrix)
    (d e p k : AssemblyVector) (α β : ℂ) (hp : ∀ i, p i ≠ 0)
    (hpB : (B - B.transpose).mulVec p = 0)
    (hkB : (B - B.transpose).mulVec k = 0)
    (hBp : ∀ i, (B.mulVec p) i =
      α * d i * p i + β * (e i * p i + ∑ j, p j))
    (hBk : ∀ i, (B.mulVec k) i =
      α * d i * k i + β * (e i * k i + ∑ j, k j))
    (hpZ : p ⬝ᵥ Z.mulVec p = 0) (hkZ : k ⬝ᵥ Z.mulVec p = 0) :
    bCoefficient B Z p k = 0 := by
  rw [bCoefficient_sum B Z p k hp,
    vecMul_eq_of_skew_kernel B p hpB, vecMul_eq_of_skew_kernel B k hkB]
  calc
    (∑ i, ((B.mulVec k) i * p i - (B.mulVec p) i * k i) * (Z.mulVec p) i) =
        β * ∑ i, ((∑ j, k j) * p i - (∑ j, p j) * k i) * (Z.mulVec p) i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hBp, hBk]
      ring
    _ = β * ((∑ j, k j) * (p ⬝ᵥ Z.mulVec p) -
        (∑ j, p j) * (k ⬝ᵥ Z.mulVec p)) := by
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum,
        dotProduct]
    _ = 0 := by rw [hpZ, hkZ]; ring

/-- Spectral-coordinate formulation of (6), before affine normalization of `p`.
The vector `Zp` ranges over the annihilator of the transformed plane. Only this
vector enters `b`; no transversality or particular choice of `D` is hidden here. -/
def CoefficientVanishes (M ω A : AssemblyMatrix)
    (K : Submodule ℂ AssemblyVector) : Prop :=
  ∀ (R : AssemblyMatrixˣ) (d e : AssemblyVector), AssemblyC2Coordinates M ω R d e →
    ∀ p k : AssemblyVector, (∀ i, p i ≠ 0) → R.val.mulVec p ∈ K → R.val.mulVec k ∈ K →
      let B := R.val.transpose * ω * A * R.val
      (assemblySkew B).mulVec p = 0 → (assemblySkew B).mulVec k = 0 →
      ∀ Z : AssemblyMatrix, p ⬝ᵥ Z.mulVec p = 0 → k ⬝ᵥ Z.mulVec p = 0 →
        bCoefficient B Z p k = 0

/-- The reverse implication of `lem:coef`, for all admissible spectral data. -/
theorem coefficientVanishes_of_affineLift (M ω A : AssemblyMatrix)
    (K : Submodule ℂ AssemblyVector) (h : AffineLift M A K) :
    CoefficientVanishes M ω A K := by
  obtain ⟨α, β, h⟩ := h
  intro R d e hR p k hp hxp hxk B hpB hkB Z hpZ hkZ
  have ha (v : AssemblyVector) (hv : R.val.mulVec v ∈ K) (i : Fin 4) :
      (B.mulVec v) i = α * d i * v i + β * (e i * v i + ∑ j, v j) := by
    have hvA : A.mulVec (R.val.mulVec v) =
        α • R.val.mulVec v + β • M.mulVec (R.val.mulVec v) := by
      simpa only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, sub_eq_zero] using h (R.val.mulVec v) hv
    have hAv : B.mulVec v =
        α • (Matrix.diagonal d).mulVec v +
          β • (Matrix.diagonal e + assemblyOnes).mulVec v := by
      calc
        B.mulVec v =
            (R.val.transpose * ω).mulVec (A.mulVec (R.val.mulVec v)) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = (R.val.transpose * ω).mulVec
            (α • R.val.mulVec v + β • M.mulVec (R.val.mulVec v)) := by rw [hvA]
        _ = α • (Matrix.diagonal d).mulVec v +
            β • (Matrix.diagonal e + assemblyOnes).mulVec v := by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
            Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            hR.1, hR.2.1]
    have hones : (assemblyOnes.mulVec v) i = ∑ j, v j := by
      simp [assemblyOnes, Matrix.mulVec, dotProduct]
    rw [hAv]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_mulVec,
      Matrix.mulVec_diagonal, hones, mul_assoc]
  exact bCoefficient_zero_of_affine_action B Z d e p k α β hp hpB hkB
    (ha p hxp) (ha k hxk) hpZ hkZ

/-- The forward elimination in §§4.1–4.2 remains open: admissible spectral
frames, identities (8)–(9), the exclusion of `h ≠ 0`, and the exterior-square
calculation must give the affine restriction (7). The reverse direction and
the orthogonal-image condition are proved above. -/
def Gap_CoefficientElimination : Prop :=
  ∀ (M ω A : AssemblyMatrix) (K : Submodule ℂ AssemblyVector),
    AssemblyCyclic M → ω.transpose = ω → ω.det ≠ 0 → ω * M = M.transpose * ω →
    Module.finrank ℂ K = 2 →
    (∀ x ∈ K, (assemblySkewFor ω A).mulVec x = 0) →
    CoefficientVanishes M ω A K → AffineLift M A K

/-- Lemma `lem:coef`, conditional only on its forward spectral elimination.
The right-hand side is exactly `A ∈ ⟨I,M⟩ + {B : BK = 0, im B ⊂ Kᗮ}`. -/
theorem coefficientLemma (helim : Gap_CoefficientElimination)
    (M ω A : AssemblyMatrix) (K : Submodule ℂ AssemblyVector)
    (hcyclic : AssemblyCyclic M) (hω : ω.transpose = ω) (hdet : ω.det ≠ 0)
    (hM : ω * M = M.transpose * ω) (hdim : Module.finrank ℂ K = 2)
    (hK : ∀ x ∈ K, (assemblySkewFor ω A).mulVec x = 0) :
    CoefficientVanishes M ω A K ↔
      ∃ α β : ℂ, ∃ B : AssemblyMatrix,
        A = α • 1 + β • M + B ∧ (∀ x ∈ K, B.mulVec x = 0) ∧
          ∀ x ∈ K, ∀ y : AssemblyVector, x ⬝ᵥ (ω * B).mulVec y = 0 := by
  constructor
  · intro hb
    exact (affineLift_iff_orthogonalLift ω M A K hω hM hK).mp
      (helim M ω A K hcyclic hω hdet hM hdim hK hb)
  · intro hB
    exact coefficientVanishes_of_affineLift M ω A K
      ((affineLift_iff_orthogonalLift ω M A K hω hM hK).mpr hB)

/-- The nonvanishing of `c = -kᵀS₂y` in audit B §4.3.
No complement or formal series is needed: the equation for `y` already forces
the kernel plane to be isotropic for the invertible transverse form. -/
theorem quadraticCoefficient_ne_zero (S₀ S₂ : AssemblyMatrix)
    (hS₀ : S₀.transpose = -S₀) (hS₂ : S₂.transpose = -S₂) (hdet : S₂.det ≠ 0)
    (p k y : AssemblyVector) (hli : LinearIndependent ℂ ![p, k])
    (hp : S₀.mulVec p = 0) (hk : S₀.mulVec k = 0)
    (hy : S₀.mulVec y = S₂.mulVec p) : -(k ⬝ᵥ S₂.mulVec y) ≠ 0 := by
  have hskew (S : AssemblyMatrix) (hS : S.transpose = -S) (v w : AssemblyVector) :
      v ⬝ᵥ S.mulVec w = -(w ⬝ᵥ S.mulVec v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS, Matrix.neg_mulVec,
      neg_dotProduct, dotProduct_comm]
  have hself (S : AssemblyMatrix) (hS : S.transpose = -S) (v : AssemblyVector) :
      v ⬝ᵥ S.mulVec v = 0 := CharZero.eq_neg_self_iff.mp (hskew S hS v v)
  let K : Submodule ℂ AssemblyVector := Submodule.span ℂ {p, k}
  have hdim : Module.finrank ℂ K = 2 := by
    change Module.finrank ℂ (Submodule.span ℂ {p, k}) = 2
    rw [← Matrix.range_cons_cons_empty p k ![]]
    exact finrank_span_eq_card hli
  have hkp : k ⬝ᵥ S₂.mulVec p = 0 := by
    rw [← hy, hskew S₀ hS₀ k y, hk, dotProduct_zero, neg_zero]
  have hpk : p ⬝ᵥ S₂.mulVec k = 0 := by
    rw [hskew S₂ hS₂ p k, hkp, neg_zero]
  have hpp := hself S₂ hS₂ p
  have hkk := hself S₂ hS₂ k
  have hiso : ∀ v ∈ K, ∀ w ∈ K, v ⬝ᵥ S₂.mulVec w = 0 := by
    intro v hv w hw
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hv
    obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hw
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, smul_dotProduct,
      dotProduct_add, dotProduct_smul, smul_eq_mul, hpp, hpk, hkp, hkk,
      mul_zero, add_zero]
  have hnd : S₂.toBilin'.Nondegenerate :=
    (Matrix.nondegenerate_of_det_ne_zero hdet).toBilin'
  have horth : S₂.toBilin'.orthogonal K = K := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · intro v hv w hw
      rw [Matrix.toBilin'_apply']
      exact hiso w hw v hv
    · rw [BilinForm.finrank_orthogonal hnd K]
      simp [hdim]
  intro hc
  have hky : k ⬝ᵥ S₂.mulVec y = 0 := neg_eq_zero.mp hc
  have hpy : p ⬝ᵥ S₂.mulVec y = 0 := by
    rw [hskew S₂ hS₂ p y, ← hy, hself S₀ hS₀ y, neg_zero]
  have hyO : y ∈ S₂.toBilin'.orthogonal K := by
    intro v hv
    rw [Matrix.toBilin'_apply']
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hv
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hpy, hky, mul_zero, add_zero]
  have hyK : y ∈ K := by rwa [horth] at hyO
  obtain ⟨a, b, hyrep⟩ := Submodule.mem_span_pair.mp hyK
  have hyzero : S₀.mulVec y = 0 := by
    rw [← hyrep, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hp, hk]
    simp
  have hpne : p ≠ 0 := LinearIndependent.ne_zero (0 : Fin 2) hli
  exact hpne (Matrix.eq_zero_of_mulVec_eq_zero hdet (hy.symm.trans hyzero))

/-- The simple-root branch, with the same exact witnesses as `AssemblyGoodPfaffian`. -/
def SimpleRoot (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector) (ω : AssemblyMatrix) : Prop :=
  ∃ a d : AssemblyVector,
    let M := assemblyCombination T c
    let A := assemblyCombination T a
    let D := assemblyCombination T d
    let S := assemblySkewFor ω A
    let H := assemblySkewFor ω D
    LinearIndependent ℂ ![1, M, A, D] ∧ S.rank = 2 ∧ assemblyPfaffian S = 0 ∧
      assemblyPfaffian H ≠ 0 ∧ assemblyPfaffianLinear S H ≠ 0

/-- A genuinely moving double root: the square has two independent linear
coefficients on the symmetrizer space, and is nonzero at the specified form. -/
def MovingDoubleRoot (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector)
    (ω : AssemblyMatrix) : Prop :=
  ∃ (a d : AssemblyVector) (l₁ l₂ : AssemblyMatrix →ₗ[ℂ] ℂ),
    LinearIndependent ℂ ![1, assemblyCombination T c,
      assemblyCombination T a, assemblyCombination T d] ∧
    (l₁ ω ≠ 0 ∨ l₂ ω ≠ 0) ∧
    (∃ ρ τ : AssemblyMatrix, AssemblyCyclicData T c ρ ∧ AssemblyCyclicData T c τ ∧
      l₁ ρ * l₂ τ - l₁ τ * l₂ ρ ≠ 0) ∧
    ∀ ρ : AssemblyMatrix, AssemblyCyclicData T c ρ → ∀ s t : ℂ,
      assemblyPfaffian (assemblySkewFor ρ
        (s • assemblyCombination T a + t • assemblyCombination T d)) =
          (s * l₁ ρ + t * l₂ ρ) ^ 2

/-- A fixed double root modulo `I,M`, allowing the commuting (skew-rank-zero)
exception. The transverse direction has nonzero Pfaffian at the current form. -/
def FixedDoubleRoot (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector)
    (ω : AssemblyMatrix) : Prop :=
  ∃ a d : AssemblyVector,
    LinearIndependent ℂ ![1, assemblyCombination T c,
      assemblyCombination T a, assemblyCombination T d] ∧
    assemblyPfaffian (assemblySkewFor ω (assemblyCombination T d)) ≠ 0 ∧
    ∀ ρ : AssemblyMatrix, AssemblyCyclicData T c ρ →
      assemblyPfaffian (assemblySkewFor ρ (assemblyCombination T a)) = 0 ∧
      assemblyPfaffianLinear (assemblySkewFor ρ (assemblyCombination T a))
        (assemblySkewFor ρ (assemblyCombination T d)) = 0

/-- The exceptional commuting member is independent of `I,M` as required in §6.1. -/
def CommutingMember (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector)
    (_ω : AssemblyMatrix) : Prop :=
  ∃ a : AssemblyVector,
    LinearIndependent ℂ ![1, assemblyCombination T c, assemblyCombination T a] ∧
      assemblyCombination T c * assemblyCombination T a =
        assemblyCombination T a * assemblyCombination T c

/-- The rational family used in §6.2, with an explicit common denominator and
nonempty domain. Both invariant planes and their annihilator relation are stated
in the original coordinates. The family depends on `M`, not on the symmetrizer. -/
def RankTwoLiftFamily (T : Tensor3 ℂ 4 4 4) : Prop :=
  ∃ (r : MvPolynomial (Fin 4) ℂ) (a : Fin 4 → MvPolynomial (Fin 4) ℂ),
    (∃ c : AssemblyVector, AssemblyCyclic (assemblyCombination T c) ∧
      MvPolynomial.eval c r ≠ 0) ∧
    ∀ c : AssemblyVector, AssemblyCyclic (assemblyCombination T c) →
      MvPolynomial.eval c r ≠ 0 →
      let M := assemblyCombination T c
      let B := assemblyCombination T (fun i ↦ MvPolynomial.eval c (a i) /
        MvPolynomial.eval c r)
      B.rank = 2 ∧
        (∀ x : AssemblyVector, B.mulVec x = 0 → B.mulVec (M.mulVec x) = 0) ∧
        (∀ x : AssemblyVector, ∃ y : AssemblyVector, M.mulVec (B.mulVec x) = B.mulVec y) ∧
        ∀ ω : AssemblyMatrix, AssemblyCyclicData T c ω →
          ∀ x : AssemblyVector, B.mulVec x = 0 →
            ∀ y : AssemblyVector, x ⬝ᵥ (ω * B).mulVec y = 0

/-- The explicit spanning case in §6.2 Four. Independence is unnecessary for its
rank bound: membership in the span of four rank-at-most-two matrices suffices. -/
def RankTwoSpanning (T : Tensor3 ℂ 4 4 4) : Prop :=
  ∃ B : Tensor3 ℂ 4 4 4, (∀ k, (B k).rank ≤ 2) ∧
    ∀ k, T k ∈ Submodule.span ℂ (Set.range B)

/-- Eight exact terms from four rank-at-most-two spanning matrices. -/
theorem hasRankLe_of_rankTwoSpanning {T : Tensor3 ℂ 4 4 4}
    (h : RankTwoSpanning T) : HasRankLe T 8 := by
  classical
  have hbound : ∀ (p : ℕ) (U : Tensor3 ℂ 4 4 p),
      (∀ k, (U k).rank ≤ 2) → HasRankLe U (p * 2) := by
    intro p
    induction p with
    | zero =>
      intro U _
      exact ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun k ↦ Fin.elim0 k⟩
    | succ p ih =>
      intro U hU
      exact hasRankLe_mono
        (hasRankLe_of_last_slice U
          (ih (fun k ↦ U k.castSucc) (fun k ↦ hU k.castSucc)))
        (by simpa only [Nat.succ_mul] using
          Nat.add_le_add_left (hU (Fin.last p)) (p * 2))
  obtain ⟨B, hB, hspan⟩ := h
  choose R hR using fun k ↦ (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hspan k)
  have he : T = fun k ↦ ∑ j, R k j • B j := funext fun k ↦ (hR k).symm
  rw [he]
  exact hasRankLe_slice_map R (hbound 4 B hB)

/-- The generic classification in §3. Its burden includes rational choices of
symmetrizer coordinates, the degree restriction on the square factor, and the
coefficient identities ruling out moving roots except for lengths `4` and `2,2`.
Each output includes the polynomial witness required by `AssemblyGeneral`. -/
def Gap_RootClassification : Prop :=
  ∀ T : Tensor3 ℂ 4 4 4, AssemblyStanding T →
    (∃ c, AssemblyCyclic (assemblyCombination T c)) → ¬ PfaffianZero T →
    AssemblyGeneral T (SimpleRoot T) ∨ AssemblyGeneral T (MovingDoubleRoot T) ∨
      AssemblyGeneral T (FixedDoubleRoot T)

/-- §5: rank-zero exclusion, finiteness of rank-two lifts (10), and the moving
root hyperplane argument must supply (C1′) on a nonempty basic open. This is
conditional on the isolated forward coefficient lemma, rather than assuming it. -/
def Gap_MovingDoubleRoots : Prop :=
  Gap_CoefficientElimination →
    ∀ T : Tensor3 ℂ 4 4 4, AssemblyStanding T →
      (∃ c, AssemblyCyclic (assemblyCombination T c)) →
      AssemblyGeneral T (MovingDoubleRoot T) → AssemblyGeneral T (AssemblyGoodPfaffian T)

/-- The fixed-root tests and rational selection at the beginning of §6.
The two persistent exceptions are separated from their subsequent rank proofs. -/
def Gap_FixedRootDichotomy : Prop :=
  Gap_CoefficientElimination →
    ∀ T : Tensor3 ℂ 4 4 4, AssemblyStanding T →
      (∃ c, AssemblyCyclic (assemblyCombination T c)) →
      AssemblyGeneral T (FixedDoubleRoot T) →
      AssemblyGeneral T (AssemblyGoodPfaffian T) ∨
        AssemblyGeneral T (CommutingMember T) ∨ RankTwoLiftFamily T

/-- §6.1: the commutator on `∧²(W/⟨I⟩)`, a central member, and its eigenstructure.
The common-eigenline exits are proved above; the block construction remains here. -/
def Gap_CommutingPersistence : Prop :=
  ∀ T : Tensor3 ℂ 4 4 4, AssemblyStanding T →
    (∃ c, AssemblyCyclic (assemblyCombination T c)) →
    AssemblyGeneral T (CommutingMember T) → HasRankLe T 8

/-- The remaining §6.2 cases after the certified rank-two spanning exit.
This includes the secant/adjugate argument and the block case, with audit patches
P6 (pencil equivalence) and P7 (generic rank at most two versus three). -/
def Gap_RankTwoPersistence : Prop :=
  ∀ T : Tensor3 ℂ 4 4 4, AssemblyStanding T → RankTwoLiftFamily T →
    ¬ RankTwoSpanning T → HasRankLe T 8

/-! ## Smaller obligations for the outstanding reductions -/

/-- Equality in the symmetric square, tested by two arbitrary covectors. -/
def SymmetricRelation (p k u v : AssemblyVector) : Prop :=
  ∀ f g : AssemblyVector →ₗ[ℂ] ℂ,
    f p * g u + f u * g p = f k * g v + f v * g k

/-- The last coefficient comparison in §4.2 is elementary once the symmetric-square
identity and two separating covectors have been supplied. -/
theorem scalar_pair_of_symmetricRelation (p k u v : AssemblyVector)
    (f g : AssemblyVector →ₗ[ℂ] ℂ)
    (hfp : f p = 1) (hfk : f k = 0) (hgp : g p = 0) (hgk : g k = 1)
    (h : SymmetricRelation p k u v) : ∃ α : ℂ, u = α • k ∧ v = α • p := by
  have hfu : f u = 0 := by
    have hh := h f f
    rw [hfp, hfk] at hh
    linear_combination hh / 2
  have hgv : g v = 0 := by
    have hh := h g g
    rw [hgp, hgk] at hh
    linear_combination -hh / 2
  have hgu : g u = f v := by
    simpa [hfp, hfk, hgp, hgk] using h f g
  refine ⟨f v, ?_, ?_⟩
  · apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro l
    have hh := h f l
    simpa only [map_sub, map_smul, smul_eq_mul] using sub_eq_zero.mpr
      (show l u = f v * l k by simpa [hfp, hfk, hfu] using hh)
  · apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro l
    have hh := h g l
    have he : l v = f v * l p := by
      simpa [hgp, hgk, hgv, hgu] using hh.symm
    simpa [map_sub, map_smul] using sub_eq_zero.mpr he

/-- The exterior-square conclusion at the end of §4.2, before extracting the
common scalar. The scalar multiplying `M` is uniform on the entire plane. -/
def PlaneSymmetricRelation (M A : AssemblyMatrix) (K : Submodule ℂ AssemblyVector) : Prop :=
  ∃ β : ℂ, ∀ x ∈ K, ∀ y ∈ K,
    SymmetricRelation x y ((A - β • M).mulVec y) ((A - β • M).mulVec x)

/-- Extracting the common scalar from the symmetric-square identity requires
neither a spectral frame nor any hypothesis on the symmetrizer. -/
theorem affineLift_of_planeSymmetricRelation (M A : AssemblyMatrix)
    (K : Submodule ℂ AssemblyVector) (hdim : Module.finrank ℂ K = 2)
    (h : PlaneSymmetricRelation M A K) : AffineLift M A K := by
  classical
  obtain ⟨β, h⟩ := h
  let b := Module.finBasisOfFinrankEq ℂ K hdim
  obtain ⟨f, hf⟩ := (b.coord 0).exists_extend
  obtain ⟨g, hg⟩ := (b.coord 1).exists_extend
  have hfp : f (b 0) = 1 := by simpa using LinearMap.congr_fun hf (b 0)
  have hfk : f (b 1) = 0 := by simpa using LinearMap.congr_fun hf (b 1)
  have hgp : g (b 0) = 0 := by simpa using LinearMap.congr_fun hg (b 0)
  have hgk : g (b 1) = 1 := by simpa using LinearMap.congr_fun hg (b 1)
  obtain ⟨α, hu, hv⟩ := scalar_pair_of_symmetricRelation
    (b 0) (b 1) _ _ f g hfp hfk hgp hgk (h _ (b 0).property _ (b 1).property)
  have hlin : (Matrix.toLin' (A - β • M)).comp K.subtype = α • K.subtype := by
    apply b.ext
    intro i
    cases i using fin2_rec
    · exact hv
    · exact hu
  refine ⟨α, β, fun x hx ↦ ?_⟩
  have ha : (A - β • M).mulVec x = α • x := LinearMap.congr_fun hlin ⟨x, hx⟩
  calc
    (A - (α • 1 + β • M)).mulVec x = (A - β • M).mulVec x - α • x := by
      simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      abel
    _ = 0 := by rw [ha, sub_self]

/-- The vanishing of `πH` in §4.2, in an explicit quartic cyclic algebra model. -/
def CyclicProductBalanced (M A : AssemblyMatrix) (K : Submodule ℂ AssemblyVector) : Prop :=
  ∃ (m : Polynomial ℂ) (e : AssemblyVector ≃ₗ[ℂ] UpperBound.Step2Cyclic.D m),
    m.Monic ∧ m.natDegree = 4 ∧
    (∀ x, e (M.mulVec x) = AdjoinRoot.root m * e x) ∧
    ∀ x ∈ K, ∀ y ∈ K, e x * e (A.mulVec y) = e y * e (A.mulVec x)

/-- Identities (8)–(9) and the degree-one and degree-two annihilator cases
must eliminate the multiplication component `h = πH`. -/
def Gap_CoefficientProductElimination : Prop :=
  ∀ (M ω A : AssemblyMatrix) (K : Submodule ℂ AssemblyVector),
    AssemblyCyclic M → ω.transpose = ω → ω.det ≠ 0 → ω * M = M.transpose * ω →
    Module.finrank ℂ K = 2 → (∀ x ∈ K, (assemblySkewFor ω A).mulVec x = 0) →
    CoefficientVanishes M ω A K → CyclicProductBalanced M A K

/-- After `πH = 0`, injectivity of `∂` and contraction by the annihilator of `K`
must put its preimage in `∧²K`. The final scalar comparison is already proved. -/
def Gap_CoefficientExteriorReduction : Prop :=
  ∀ (M ω A : AssemblyMatrix) (K : Submodule ℂ AssemblyVector),
    AssemblyCyclic M → ω.transpose = ω → ω.det ≠ 0 → ω * M = M.transpose * ω →
    Module.finrank ℂ K = 2 → (∀ x ∈ K, (assemblySkewFor ω A).mulVec x = 0) →
    CoefficientVanishes M ω A K → CyclicProductBalanced M A K →
    PlaneSymmetricRelation M A K

/-- The original coefficient gap follows from its multiplication and exterior parts. -/
theorem gap_coefficientElimination_of_product_and_exterior
    (hproduct : Gap_CoefficientProductElimination)
    (hexterior : Gap_CoefficientExteriorReduction) : Gap_CoefficientElimination := by
  intro M ω A K hcyclic hω hdet hM hdim hK hb
  exact affineLift_of_planeSymmetricRelation M A K hdim
    (hexterior M ω A K hcyclic hω hdet hM hdim hK hb
      (hproduct M ω A K hcyclic hω hdet hM hdim hK hb))

/-- Two genuine rank-one corrections to commuting maps, completing `I,M` to
the slice space. This records actual sums, rather than points in their closure. -/
def CommutantPair (T : Tensor3 ℂ 4 4 4) : Prop :=
  ∃ (c a d : AssemblyVector) (H J : AssemblyMatrix) (u v x y : AssemblyVector),
    AssemblyCyclic (assemblyCombination T c) ∧
    LinearIndependent ℂ ![1, assemblyCombination T c,
      assemblyCombination T a, assemblyCombination T d] ∧
    assemblyCombination T c * H = H * assemblyCombination T c ∧
    assemblyCombination T c * J = J * assemblyCombination T c ∧
    assemblyCombination T a = H + Matrix.vecMulVec u v ∧
    assemblyCombination T d = J + Matrix.vecMulVec x y

/-- The exceptional hyperplanes and the length-four obstruction in §2.3 must
be eliminated before choosing two genuine corrections. -/
def Gap_HyperplanePairReduction : Prop :=
  ∀ T : Tensor3 ℂ 4 4 4, AssemblyStanding T → HyperplaneSpace T → CommutantPair T

/-- Simultaneous commutant coordinates and reconstruction of the four slices
remain after the genuine pair has been chosen. -/
def Gap_CommutantPairCorrections : Prop :=
  ∀ T : Tensor3 ℂ 4 4 4, AssemblyStanding T → HyperplaneSpace T →
    CommutantPair T → BlockCoreCorrections T

theorem gap_zeroHyperplaneRank_of_pair_reduction (hpair : Gap_HyperplanePairReduction)
    (hcore : Gap_CommutantPairCorrections) : Gap_ZeroHyperplaneRank := by
  intro T hT hspace
  exact hcore T hT hspace (hpair T hT hspace)

/-- A rank-two double root at the current symmetrizer, before testing `b`. -/
def RankTwoDoubleRoot (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector)
    (ω : AssemblyMatrix) : Prop :=
  ∃ a d : AssemblyVector,
    LinearIndependent ℂ ![1, assemblyCombination T c,
      assemblyCombination T a, assemblyCombination T d] ∧
    (assemblySkewFor ω (assemblyCombination T a)).rank = 2 ∧
    assemblyPfaffian (assemblySkewFor ω (assemblyCombination T a)) = 0 ∧
    assemblyPfaffian (assemblySkewFor ω (assemblyCombination T d)) ≠ 0 ∧
    assemblyPfaffianLinear (assemblySkewFor ω (assemblyCombination T a))
      (assemblySkewFor ω (assemblyCombination T d)) = 0

/-- The rank-zero exclusion in §5, with an explicit basic open. -/
def Gap_MovingRootSkewRank : Prop :=
  ∀ T : Tensor3 ℂ 4 4 4, AssemblyStanding T →
    (∃ c, AssemblyCyclic (assemblyCombination T c)) →
    AssemblyGeneral T (MovingDoubleRoot T) →
    AssemblyGeneral T (fun c ω ↦ MovingDoubleRoot T c ω ∧ RankTwoDoubleRoot T c ω)

/-- Finiteness (10), the hyperplane incidence argument (11), and the common
eigenline contradiction must produce the coefficient test at a double root. -/
def Gap_MovingRootCoefficientTest : Prop :=
  Gap_CoefficientElimination →
    ∀ T : Tensor3 ℂ 4 4 4, AssemblyStanding T →
      (∃ c, AssemblyCyclic (assemblyCombination T c)) →
      AssemblyGeneral T (fun c ω ↦ MovingDoubleRoot T c ω ∧ RankTwoDoubleRoot T c ω) →
      AssemblyGeneral T (fun c ω ↦ ∃ a d : AssemblyVector,
        LinearIndependent ℂ ![1, assemblyCombination T c,
          assemblyCombination T a, assemblyCombination T d] ∧
        (assemblySkewFor ω (assemblyCombination T a)).rank = 2 ∧
        assemblyPfaffian (assemblySkewFor ω (assemblyCombination T a)) = 0 ∧
        assemblyPfaffian (assemblySkewFor ω (assemblyCombination T d)) ≠ 0 ∧
        assemblyPfaffianLinear (assemblySkewFor ω (assemblyCombination T a))
          (assemblySkewFor ω (assemblyCombination T d)) = 0 ∧
        AssemblyCoefficientTest (assemblyCombination T c) ω
          (assemblyCombination T a) (assemblyCombination T d))

theorem gap_movingDoubleRoots_of_skew_rank_and_test (hrank : Gap_MovingRootSkewRank)
    (htest : Gap_MovingRootCoefficientTest) : Gap_MovingDoubleRoots := by
  intro hcoef T hT hcyclic hmoving
  obtain ⟨q, hq, h⟩ := htest hcoef T hT hcyclic (hrank T hT hcyclic hmoving)
  refine ⟨q, hq, fun c ω hc hnonzero ↦ ?_⟩
  obtain ⟨a, d, hli, hr, hpf, hD, hlinear, hb⟩ := h c ω hc hnonzero
  exact ⟨a, d, hli, hr, hpf, hD, Or.inr ⟨hlinear, hb⟩⟩

/-- Identically zero discriminant on the symmetrizer space for one complementary
pair, with a transverse direction nonzero at the specified form. -/
def RepeatedPfaffian (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector)
    (ω : AssemblyMatrix) : Prop :=
  ∃ a d : AssemblyVector,
    LinearIndependent ℂ ![1, assemblyCombination T c,
      assemblyCombination T a, assemblyCombination T d] ∧
    assemblyPfaffian (assemblySkewFor ω (assemblyCombination T d)) ≠ 0 ∧
    ∀ ρ : AssemblyMatrix, AssemblyCyclicData T c ρ →
      assemblyPfaffianLinear (assemblySkewFor ρ (assemblyCombination T a))
          (assemblySkewFor ρ (assemblyCombination T d)) ^ 2 =
        4 * assemblyPfaffian (assemblySkewFor ρ (assemblyCombination T a)) *
          assemblyPfaffian (assemblySkewFor ρ (assemblyCombination T d))

/-- Rational complementary frames and the discriminant test, before factoring
the repeated quadratic. Each alternative supplies its own nonempty basic open. -/
def Gap_PfaffianDiscriminantStrata : Prop :=
  ∀ T : Tensor3 ℂ 4 4 4, AssemblyStanding T →
    (∃ c, AssemblyCyclic (assemblyCombination T c)) → ¬ PfaffianZero T →
    AssemblyGeneral T (SimpleRoot T) ∨ AssemblyGeneral T (RepeatedPfaffian T)

/-- The homogeneous degree restriction on the primitive square factor in §3,
including a uniform basic open for its fixed or moving alternative. -/
def Gap_RepeatedPfaffianFactorization : Prop :=
  ∀ T : Tensor3 ℂ 4 4 4, AssemblyStanding T →
    (∃ c, AssemblyCyclic (assemblyCombination T c)) →
    AssemblyGeneral T (RepeatedPfaffian T) →
    AssemblyGeneral T (MovingDoubleRoot T) ∨ AssemblyGeneral T (FixedDoubleRoot T)

theorem gap_rootClassification_of_discriminant_and_factorization
    (hstrata : Gap_PfaffianDiscriminantStrata)
    (hfactor : Gap_RepeatedPfaffianFactorization) : Gap_RootClassification := by
  intro T hT hcyclic hzero
  rcases hstrata T hT hcyclic hzero with hsimple | hrepeated
  · exact Or.inl hsimple
  · exact Or.inr (hfactor T hT hcyclic hrepeated)

/-- The pointwise component classification in §2.2. There are at most four
linear pieces, indexed by right eigenlines of the specified cyclic matrix. -/
def Gap_ZeroComponentCover : Prop :=
  ∀ M : AssemblyMatrix, AssemblyCyclic M →
    ∃ (n : ℕ) (v : Fin n → AssemblyVector), n ≤ 4 ∧ (∀ i, v i ≠ 0) ∧
      (∀ i, ∃ μ : ℂ, M.mulVec (v i) = μ • v i) ∧
      ∀ A : AssemblyMatrix,
        (∀ ω : AssemblyMatrix, ω.transpose = ω → ω.det ≠ 0 →
          ω * M = M.transpose * ω → assemblyPfaffian (assemblySkewFor ω A) = 0) →
        (∃ (i : Fin n) (μ : ℂ), A.mulVec (v i) = μ • v i) ∨ HyperplaneComponent M A

/-- The finite-union step is separate from the pointwise classification.
It includes closedness of the hyperplane incidence image, including its boundary. -/
def Gap_ZeroComponentLinearContainment : Prop :=
  ∀ (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector) (n : ℕ) (v : Fin n → AssemblyVector),
    AssemblyCyclic (assemblyCombination T c) → (∀ i, v i ≠ 0) →
    (∀ a : AssemblyVector,
      (∃ (i : Fin n) (μ : ℂ), (assemblyCombination T a).mulVec (v i) = μ • v i) ∨
        HyperplaneComponent (assemblyCombination T c) (assemblyCombination T a)) →
    (∃ (i : Fin n) (α : AssemblyVector), ∀ k, (T k).mulVec (v i) = α k • v i) ∨
      ∀ a, HyperplaneComponent (assemblyCombination T c) (assemblyCombination T a)

/-- A finite collection of proper eigenline subspaces has dense complement; the
hyperplane incidence condition is closed, including its boundary. -/
theorem gap_zeroComponentLinearContainment : Gap_ZeroComponentLinearContainment := by
  classical
  intro T c n v _hc _hv hpoint
  by_cases heig : ∃ (i : Fin n) (α : AssemblyVector),
      ∀ k, (T k).mulVec (v i) = α k • v i
  · exact Or.inl heig
  right
  let F (i : Fin n) : AssemblyVector →ₗ[ℂ] AssemblyVector :=
    { toFun := fun a ↦ (assemblyCombination T a).mulVec (v i)
      map_add' := by
        intro a b
        simp [assemblyCombination, add_smul, Finset.sum_add_distrib, Matrix.add_mulVec]
      map_smul' := by
        intro z a
        simp only [assemblyCombination, Pi.smul_apply, smul_eq_mul]
        rw [← Matrix.smul_mulVec, Finset.smul_sum]
        simp only [smul_smul, RingHom.id_apply] }
  let W (i : Fin n) : Submodule ℂ AssemblyVector :=
    (Submodule.span ℂ {v i}).comap (F i)
  have hmem (i : Fin n) (a : AssemblyVector) : a ∈ W i ↔
      ∃ μ : ℂ, (assemblyCombination T a).mulVec (v i) = μ • v i := by
    change (assemblyCombination T a).mulVec (v i) ∈ Submodule.span ℂ {v i} ↔ _
    constructor
    · intro ha
      obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp ha
      exact ⟨μ, hμ.symm⟩
    · rintro ⟨μ, hμ⟩
      exact Submodule.mem_span_singleton.mpr ⟨μ, hμ.symm⟩
  have hW (i : Fin n) : W i ≠ ⊤ := by
    intro hi
    have hk (k : Fin 4) : ∃ μ : ℂ, (T k).mulVec (v i) = μ • v i := by
      have ha : Pi.single k 1 ∈ W i := by rw [hi]; trivial
      obtain ⟨μ, hμ⟩ := (hmem i _).mp ha
      exact ⟨μ, by simpa [assemblyCombination] using hμ⟩
    choose α hα using hk
    exact heig ⟨i, α, hα⟩
  have hd := dense_avoid_proper_submodules n W hW
  have hcont : Continuous (assemblyCombination T) := by
    unfold assemblyCombination
    fun_prop
  have hvalid (b : AssemblyVector) (hb : ∀ i, b ∉ W i) :
      HyperplaneComponent (assemblyCombination T c) (assemblyCombination T b) := by
    rcases hpoint b with ⟨i, μ, hμ⟩ | hhyperplane
    · exact (hb i ((hmem i b).mpr ⟨μ, hμ⟩)).elim
    · exact hhyperplane
  have hclosed : IsClosed {b : AssemblyVector |
      HyperplaneComponent (assemblyCombination T c) (assemblyCombination T b)} :=
    (isClosed_hyperplaneComponent (assemblyCombination T c)).preimage hcont
  intro a
  exact hd.induction (fun b hb ↦ hvalid b (Set.mem_ofPred.mp hb)) hclosed a

theorem gap_zeroLocusComponents_of_cover_and_containment (hcover : Gap_ZeroComponentCover)
    (hcontain : Gap_ZeroComponentLinearContainment) : Gap_ZeroLocusComponents := by
  intro T hzero
  obtain ⟨c, hc, hzero⟩ := hzero
  obtain ⟨n, v, _hn, hv, _heigen, hcover⟩ := hcover (assemblyCombination T c) hc
  have hpoint (a : AssemblyVector) :
      (∃ (i : Fin n) (μ : ℂ), (assemblyCombination T a).mulVec (v i) = μ • v i) ∨
        HyperplaneComponent (assemblyCombination T c) (assemblyCombination T a) := by
    apply hcover
    intro ω hω hdet hM
    exact hzero ω a ⟨hc, hω, hdet, hM⟩
  rcases hcontain T c n v hc hv hpoint with ⟨i, α, hα⟩ | hspace
  · exact Or.inl ⟨v i, α, hv i, hα⟩
  · exact Or.inr (Or.inr ⟨c, hc, hspace⟩)

/-- A specified rank-two member satisfying the invariant-plane and annihilator
conditions of (12)–(13), before making its coefficients rational in `c`. -/
def InvariantLiftAt (T : Tensor3 ℂ 4 4 4) (c b : AssemblyVector) : Prop :=
  let M := assemblyCombination T c
  let B := assemblyCombination T b
  B.rank = 2 ∧
    (∀ x : AssemblyVector, B.mulVec x = 0 → B.mulVec (M.mulVec x) = 0) ∧
    (∀ x : AssemblyVector, ∃ y : AssemblyVector, M.mulVec (B.mulVec x) = B.mulVec y) ∧
    ∀ ω : AssemblyMatrix, AssemblyCyclicData T c ω →
      ∀ x : AssemblyVector, B.mulVec x = 0 →
        ∀ y : AssemblyVector, x ⬝ᵥ (ω * B).mulVec y = 0

/-- The fixed-root tests in §6, including passage from pointwise tests to a
single generic alternative, but without rational selection of the lifts. -/
def Gap_FixedRootLocalTests : Prop :=
  Gap_CoefficientElimination →
    ∀ T : Tensor3 ℂ 4 4 4, AssemblyStanding T →
      (∃ c, AssemblyCyclic (assemblyCombination T c)) →
      AssemblyGeneral T (FixedDoubleRoot T) →
      AssemblyGeneral T (AssemblyGoodPfaffian T) ∨
        AssemblyGeneral T (CommutingMember T) ∨
          AssemblyGeneral T (fun c _ ↦ ∃ b, InvariantLiftAt T c b)

/-- Gaussian elimination, uniqueness of the affine correction, and constancy
over symmetrizer coordinates must give the explicit common denominator. -/
def Gap_FixedLiftRationalSelection : Prop :=
  ∀ T : Tensor3 ℂ 4 4 4, AssemblyStanding T →
    (∃ c, AssemblyCyclic (assemblyCombination T c)) →
    AssemblyGeneral T (FixedDoubleRoot T) →
    AssemblyGeneral T (fun c _ ↦ ∃ b, InvariantLiftAt T c b) → RankTwoLiftFamily T

theorem gap_fixedRootDichotomy_of_tests_and_selection (htests : Gap_FixedRootLocalTests)
    (hselect : Gap_FixedLiftRationalSelection) : Gap_FixedRootDichotomy := by
  intro hcoef T hT hcyclic hfixed
  rcases htests hcoef T hT hcyclic hfixed with hgood | hcommuting | hlifts
  · exact Or.inl hgood
  · exact Or.inr (Or.inl hcommuting)
  · exact Or.inr (Or.inr (hselect T hT hcyclic hfixed hlifts))

/-- Upper triangular two-by-two blocks in the fixed coordinate order. -/
def blockUpper (X Y Z : Matrix (Fin 2) (Fin 2) ℂ) : AssemblyMatrix :=
  !![X 0 0, X 0 1, Y 0 0, Y 0 1; X 1 0, X 1 1, Y 1 0, Y 1 1;
    0, 0, Z 0 0, Z 0 1; 0, 0, Z 1 0, Z 1 1]

/-- The exact input to Lemma `lem:block`. The characteristic-polynomial
identity is required for every slice combination, not only the four slices. -/
def EqualCharpolyBlocks (T : Tensor3 ℂ 4 4 4) : Prop :=
  ∃ (P : AssemblyMatrixˣ) (X Y Z : Tensor3 ℂ 2 2 4)
      (b : AssemblyVector) (H : Matrix (Fin 2) (Fin 2) ℂ),
    IsUnit H.det ∧ (∀ k, T k = P.val * blockUpper (X k) (Y k) (Z k) * P.inv) ∧
    assemblyCombination T b = P.val * blockUpper 0 H 0 * P.inv ∧
    ∀ a : AssemblyVector, (∑ k, a k • X k).charpoly = (∑ k, a k • Z k).charpoly

/-- The remaining reduction from Lemma `lem:block` to its six-plus-two
certificate; the finite inverse certificate itself is already in `TStarCert`. -/
def Gap_EqualCharpolyBlockRank : Prop :=
  ∀ T : Tensor3 ℂ 4 4 4, AssemblyStanding T → EqualCharpolyBlocks T → HasRankLe T 8

/-- A nonscalar member of the slice space commuting with the entire space. -/
def CentralMember (T : Tensor3 ℂ 4 4 4) : Prop :=
  ∃ b : AssemblyVector, (∀ μ : ℂ, assemblyCombination T b ≠ μ • 1) ∧
    ∀ k, assemblyCombination T b * T k = T k * assemblyCombination T b

/-- The kernel of the commutator on `∧²(W/⟨I⟩)` must contain `h ∧ (W/⟨I⟩)`
for a nonzero `h`; this is the first paragraph of §6.1. -/
def Gap_CommutingCentralReduction : Prop :=
  ∀ T : Tensor3 ℂ 4 4 4, AssemblyStanding T →
    (∃ c, AssemblyCyclic (assemblyCombination T c)) →
    AssemblyGeneral T (CommutingMember T) → CentralMember T

/-- The eigenstructure of the central member leaves only the `2,2` blocks
after excluding common eigenlines and a diagonalizable pencil. -/
def Gap_CentralMemberBlockReduction : Prop :=
  ∀ T : Tensor3 ℂ 4 4 4, AssemblyStanding T → CentralMember T →
    AssemblySmallSlice T ∨ EqualCharpolyBlocks T

theorem gap_commutingPersistence_of_central_and_blocks
    (hcentral : Gap_CommutingCentralReduction) (hstructure : Gap_CentralMemberBlockReduction)
    (hblocks : Gap_EqualCharpolyBlockRank) : Gap_CommutingPersistence := by
  intro T hT hcyclic hcommuting
  rcases hstructure T hT (hcentral T hT hcyclic hcommuting) with hsmall | hblock
  · exact (hT.2.1 hsmall).elim
  · exact hblocks T hT hblock

/-- Complementary invariant planes, in the coordinates of §6.2 One. -/
def BlockDiagonalForm (T : Tensor3 ℂ 4 4 4) : Prop :=
  ∃ (P : AssemblyMatrixˣ) (X Z : Tensor3 ℂ 2 2 4),
    ∀ k, T k = P.val * blockUpper (X k) 0 (Z k) * P.inv

/-- The eight supported matrix units give actual exact terms in the
complementary-plane case; no spectral or generic argument is required. -/
theorem hasRankLe_of_blockDiagonalForm {T : Tensor3 ℂ 4 4 4}
    (h : BlockDiagonalForm T) : HasRankLe T 8 := by
  obtain ⟨P, X, Z, hT⟩ := h
  have hcore : HasRankLe (fun k ↦ blockUpper (X k) 0 (Z k)) 8 := by
    refine ⟨![![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 1, 0, 0],
        ![0, 0, 1, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, 0, 1]],
      ![![1, 0, 0, 0], ![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0],
        ![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 1]],
      ![fun k ↦ X k 0 0, fun k ↦ X k 0 1, fun k ↦ X k 1 0, fun k ↦ X k 1 1,
        fun k ↦ Z k 0 0, fun k ↦ Z k 0 1, fun k ↦ Z k 1 0, fun k ↦ Z k 1 1], ?_⟩
    intro k i j
    cases i using fin4_rec <;> cases j using fin4_rec <;> simp [blockUpper, Fin.sum_univ_succ]
  have he : T = fun k ↦ P.val * blockUpper (X k) 0 (Z k) * P.inv := funext hT
  rw [he]
  exact hasRankLe_mul_right P.inv (hasRankLe_mul_left P.val hcore)

/-- The witnesses of `RankTwoLiftFamily`, with the pointwise conditions factored out. -/
def LiftFamilyData (T : Tensor3 ℂ 4 4 4) (r : MvPolynomial (Fin 4) ℂ)
    (a : Fin 4 → MvPolynomial (Fin 4) ℂ) : Prop :=
  (∃ c : AssemblyVector, AssemblyCyclic (assemblyCombination T c) ∧
    MvPolynomial.eval c r ≠ 0) ∧
  ∀ c : AssemblyVector, AssemblyCyclic (assemblyCombination T c) →
    MvPolynomial.eval c r ≠ 0 →
    InvariantLiftAt T c (fun i ↦ MvPolynomial.eval c (a i) / MvPolynomial.eval c r)

/-- The span `H` of the actual rational lifts on their specified nonempty domain. -/
def liftFamilySpan (T : Tensor3 ℂ 4 4 4) (r : MvPolynomial (Fin 4) ℂ)
    (a : Fin 4 → MvPolynomial (Fin 4) ℂ) : Submodule ℂ AssemblyMatrix :=
  Submodule.span ℂ {B | ∃ c : AssemblyVector,
    AssemblyCyclic (assemblyCombination T c) ∧ MvPolynomial.eval c r ≠ 0 ∧
      B = assemblyCombination T (fun i ↦ MvPolynomial.eval c (a i) / MvPolynomial.eval c r)}

/-- §6.2 Three and Four: the secant/adjugate argument must give a small slice
when the already certified four-generator spanning case has been excluded. -/
def Gap_LiftSpanHighDimension : Prop :=
  ∀ (T : Tensor3 ℂ 4 4 4) r a, AssemblyStanding T → LiftFamilyData T r a →
    ¬ RankTwoSpanning T → 3 ≤ Module.finrank ℂ (liftFamilySpan T r a) → AssemblySmallSlice T

/-- §6.2 One and Two: continuation of the invariant planes leaves a common
eigenline, complementary planes, or the equal-characteristic-polynomial blocks. -/
def Gap_LiftSpanLowDimension : Prop :=
  ∀ (T : Tensor3 ℂ 4 4 4) r a, AssemblyStanding T → LiftFamilyData T r a →
    Module.finrank ℂ (liftFamilySpan T r a) ≤ 2 →
    AssemblySmallSlice T ∨ BlockDiagonalForm T ∨ EqualCharpolyBlocks T

theorem gap_rankTwoPersistence_of_span_cases (hhigh : Gap_LiftSpanHighDimension)
    (hlow : Gap_LiftSpanLowDimension) (hblocks : Gap_EqualCharpolyBlockRank) :
    Gap_RankTwoPersistence := by
  classical
  intro T hT hfamily hspan
  obtain ⟨r, a, hnonempty, hfamily⟩ := hfamily
  have hdata : LiftFamilyData T r a := ⟨hnonempty, hfamily⟩
  by_cases hdim : Module.finrank ℂ (liftFamilySpan T r a) ≤ 2
  · rcases hlow T r a hT hdata hdim with hsmall | hdiagonal | hblock
    · exact (hT.2.1 hsmall).elim
    · exact hasRankLe_of_blockDiagonalForm hdiagonal
    · exact hblocks T hT hblock
  · exact (hT.2.1 (hhigh T r a hT hdata hspan
      (Nat.succ_le_iff.mpr (lt_of_not_ge hdim)))).elim

end Step1Closure

/-- Step 1 assembled from the eight explicitly isolated remaining reductions.
This is conditional: no component theorem, spectral elimination, or generic
persistence argument is asserted without its corresponding hypothesis. -/
theorem gap_step1Pfaffian
    (hcomponents : Step1Closure.Gap_ZeroLocusComponents)
    (hhyperplane : Step1Closure.Gap_ZeroHyperplaneRank)
    (hcoef : Step1Closure.Gap_CoefficientElimination)
    (hclassification : Step1Closure.Gap_RootClassification)
    (hmoving : Step1Closure.Gap_MovingDoubleRoots)
    (hfixed : Step1Closure.Gap_FixedRootDichotomy)
    (hcommuting : Step1Closure.Gap_CommutingPersistence)
    (hrankTwo : Step1Closure.Gap_RankTwoPersistence) : Gap_Step1Pfaffian := by
  classical
  intro T hT hcyclic
  by_cases hzero : Step1Closure.PfaffianZero T
  · exact Or.inl (Step1Closure.pfaffianZero_hasRankLe hcomponents hhyperplane T hT hzero)
  · rcases hclassification T hT hcyclic hzero with hsimple | hmove | hfix
    · obtain ⟨q, hq, hs⟩ := hsimple
      refine Or.inr ⟨q, hq, ?_⟩
      intro c ω hc hnonzero
      obtain ⟨a, d, hli, hrank, hpf, hD, hlinear⟩ := hs c ω hc hnonzero
      exact ⟨a, d, hli, hrank, hpf, hD, Or.inl hlinear⟩
    · exact Or.inr (hmoving hcoef T hT hcyclic hmove)
    · rcases hfixed hcoef T hT hcyclic hfix with hgood | hcomm | hfamily
      · exact Or.inr hgood
      · exact Or.inl (hcommuting T hT hcyclic hcomm)
      · by_cases hspan : Step1Closure.RankTwoSpanning T
        · exact Or.inl (Step1Closure.hasRankLe_of_rankTwoSpanning hspan)
        · exact Or.inl (hrankTwo T hT hfamily hspan)

end Maxrank444
