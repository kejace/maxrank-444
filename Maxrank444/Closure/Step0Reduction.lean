module

public import Maxrank444.Main
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Steps of the all-derogatory reduction

This file follows `docs/research/step0_audit.md`. Unfinished ingredients are named
propositions, used only as hypotheses of the conditional assembly at the end.
-/

@[expose] public section

noncomputable section

namespace Maxrank444

open scoped BigOperators
open Matrix

@[elab_as_elim]
private lemma fin2_rec {motive : Fin 2 → Prop} (h0 : motive 0) (h1 : motive 1) :
    ∀ i, motive i := by
  rintro ⟨_ | _ | n, hn⟩; exacts [h0, h1, by omega]

@[elab_as_elim]
private lemma fin3_rec {motive : Fin 3 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2) :
    ∀ i, motive i := by
  rintro ⟨_ | _ | _ | n, hn⟩; exacts [h0, h1, h2, by omega]

@[elab_as_elim]
private lemma fin4_rec {motive : Fin 4 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2)
    (h3 : motive 3) : ∀ i, motive i := by
  rintro ⟨_ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, by omega]

@[elab_as_elim]
private lemma fin6_rec {motive : Fin 6 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2)
    (h3 : motive 3) (h4 : motive 4) (h5 : motive 5) : ∀ i, motive i := by
  rintro ⟨_ | _ | _ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, h4, h5, by omega]

private lemma vec3_0 {α} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl
private lemma vec3_1 {α} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
private lemma vec3_2 {α} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

private lemma vec4_0 {α} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
private lemma vec4_1 {α} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
private lemma vec4_2 {α} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
private lemma vec4_3 {α} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

private lemma cons4_0 {α} (a : α) (y : Fin 3 → α) : (Fin.cons a y : Fin 4 → α) 0 = a := rfl
private lemma cons4_1 {α} (a : α) (y : Fin 3 → α) : (Fin.cons a y : Fin 4 → α) 1 = y 0 := rfl
private lemma cons4_2 {α} (a : α) (y : Fin 3 → α) : (Fin.cons a y : Fin 4 → α) 2 = y 1 := rfl
private lemma cons4_3 {α} (a : α) (y : Fin 3 → α) : (Fin.cons a y : Fin 4 → α) 3 = y 2 := rfl

/-- Contraction as a linear map on the slice coefficients. -/
def step0Combination (T : Tensor3 ℂ 4 4 4) : AssemblyVector →ₗ[ℂ] AssemblyMatrix where
  toFun := assemblyCombination T
  map_add' c d := by simp [assemblyCombination, add_smul, Finset.sum_add_distrib]
  map_smul' a c := by simp [assemblyCombination, Finset.smul_sum, smul_smul]

/-- A standard coefficient vector selects the corresponding frontal slice. -/
theorem step0Combination_single (T : Tensor3 ℂ 4 4 4) (k : Fin 4) :
    step0Combination T (Pi.single k 1) = T k := by
  classical
  change assemblyCombination T (Pi.single k 1) = T k
  simp only [assemblyCombination, Pi.single_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Audit Lemma 1, in coefficient coordinates. This is the unproved generic-eigenvalue
argument, including polynomiality, linearity, and specialization to every member. -/
def Gap_Step0LinearShift : Prop :=
  ∀ T : Tensor3 ℂ 4 4 4, T 0 = 1 → ¬ AssemblyDiagonalizablePencil T →
    (¬ ∃ c, AssemblyCyclic (assemblyCombination T c)) →
    ∃ θ : AssemblyVector →ₗ[ℂ] ℂ, θ (Pi.single 0 1) = 1 ∧
      ∀ c, (assemblyCombination T c - θ c • (1 : AssemblyMatrix)).rank ≤ 2

/-- The pointwise Jordan-theoretic part of audit Lemma 1(a): a noncyclic
four-dimensional operator has an eigenspace of dimension at least two. -/
def Gap_Step0PointwiseShift : Prop :=
  ∀ A : AssemblyMatrix, ¬ AssemblyCyclic A →
    ∃ a : ℂ, (A - a • (1 : AssemblyMatrix)).rank ≤ 2

/-- Two different scalar shifts of rank at most two would give the excluded
diagonalizable pencil. This is the pointwise part of Lemma 1(c). -/
def Gap_Step0ShiftUniqueness : Prop :=
  ∀ T : Tensor3 ℂ 4 4 4, T 0 = 1 → ¬ AssemblyDiagonalizablePencil T →
    ∀ (c : AssemblyVector) (a b : ℂ),
      (assemblyCombination T c - a • (1 : AssemblyMatrix)).rank ≤ 2 →
      (assemblyCombination T c - b • (1 : AssemblyMatrix)).rank ≤ 2 → a = b

/-- The remaining generic argument in Lemma 1: any pointwise choice of the
distinguished eigenvalue is additive. Homogeneity and normalization are proved
from uniqueness below, so they are not part of this gap. -/
def Gap_Step0ShiftAdditivity : Prop :=
  ∀ T : Tensor3 ℂ 4 4 4, T 0 = 1 → ¬ AssemblyDiagonalizablePencil T →
    (¬ ∃ c, AssemblyCyclic (assemblyCombination T c)) →
    ∀ f : AssemblyVector → ℂ,
      (∀ c, (assemblyCombination T c - f c • (1 : AssemblyMatrix)).rank ≤ 2) →
      ∀ c d, f (c + d) = f c + f d

/-- Pointwise existence, uniqueness, and additivity suffice: uniqueness supplies
homogeneity, including scalar zero, and the value on the identity slice. -/
theorem gap_step0LinearShift_of_pointwise_uniqueness_additivity
    (hexists : Gap_Step0PointwiseShift) (hunique : Gap_Step0ShiftUniqueness)
    (hadd : Gap_Step0ShiftAdditivity) : Gap_Step0LinearShift := by
  classical
  intro T hT hdiag hnoncyclic
  have he (c : AssemblyVector) :
      ∃ a : ℂ, (assemblyCombination T c - a • (1 : AssemblyMatrix)).rank ≤ 2 :=
    hexists _ (fun h ↦ hnoncyclic ⟨c, h⟩)
  choose f hf using he
  have hhom (a : ℂ) (c : AssemblyVector) : f (a • c) = a * f c := by
    apply hunique T hT hdiag (a • c) _ _ (hf _)
    have heq : assemblyCombination T (a • c) - (a * f c) • (1 : AssemblyMatrix) =
        a • (assemblyCombination T c - f c • (1 : AssemblyMatrix)) := by
      change step0Combination T (a • c) - _ = a • (step0Combination T c - _)
      rw [map_smul, smul_sub, smul_smul]
    rw [heq]
    by_cases ha : a = 0
    · simp [ha, Matrix.rank_zero]
    · rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero ha)]
      exact hf c
  let θ : AssemblyVector →ₗ[ℂ] ℂ :=
    { toFun := f
      map_add' := hadd T hT hdiag hnoncyclic f hf
      map_smul' := fun a c ↦ by
        simpa only [RingHom.id_apply, smul_eq_mul] using hhom a c }
  refine ⟨θ, ?_, hf⟩
  change f (Pi.single 0 1) = 1
  apply hunique T hT hdiag (Pi.single 0 1) _ _ (hf _)
  have hsingle := step0Combination_single T 0
  change assemblyCombination T (Pi.single 0 1) = T 0 at hsingle
  rw [hsingle, hT, one_smul, sub_self, Matrix.rank_zero]
  omega

/-- A common left eigenvector directly contracts the row mode to an outer product.
Thus the row change of basis in `common_left_eigenvector_rank_one_row` is unnecessary
for the assembly's invariant small-slice predicate. -/
theorem step0SmallSlice_of_left_eigenvector (T : Tensor3 ℂ 4 4 4)
    (w : AssemblyVector) (hw : w ≠ 0) (a : AssemblyVector)
    (h : ∀ k, Matrix.vecMul w (T k) = a k • w) : AssemblySmallSlice T := by
  refine ⟨1, w, hw, ?_⟩
  have he : assemblyCombination (assemblyView 1 T) w = Matrix.vecMulVec w a := by
    ext j k
    have hk := congrFun (h k) j
    simpa [assemblyCombination, assemblyView, modeA, Matrix.vecMulVec,
      Matrix.vecMul, dotProduct, mul_comm] using hk
  rw [he]
  exact Matrix.rank_vecMulVec_le w a

/-- The column-mode counterpart of the preceding contraction. -/
theorem step0SmallSlice_of_right_eigenvector (T : Tensor3 ℂ 4 4 4)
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

/-- The standing small-slice exclusion implies independence of the four frontal slices. -/
theorem step0Combination_injective (T : Tensor3 ℂ 4 4 4)
    (hsmall : ¬ AssemblySmallSlice T) : Function.Injective (step0Combination T) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro c hc
  by_contra hcz
  apply hsmall
  refine ⟨0, c, hcz, ?_⟩
  change (assemblyCombination T c).rank ≤ 1
  change assemblyCombination T c = 0 at hc
  rw [hc, Matrix.rank_zero]
  omega

/-- Include the three nonscalar slice coordinates with scalar coordinate zero. -/
def step0Tail : (Fin 3 → ℂ) →ₗ[ℂ] AssemblyVector where
  toFun x := Fin.cons 0 x
  map_add' x y := by ext i; exact Fin.cases (by simp) (fun j ↦ by simp) i
  map_smul' a x := by ext i; exact Fin.cases (by simp) (fun j ↦ by simp) i

/-- The low-rank part supplied by Lemma 1; its range is the space `L` in the audit. -/
def step0CenteredFamily (T : Tensor3 ℂ 4 4 4) (θ : AssemblyVector →ₗ[ℂ] ℂ) :
    (Fin 3 → ℂ) →ₗ[ℂ] AssemblyMatrix :=
  (step0Combination T).comp step0Tail - (θ.comp step0Tail).smulRight 1

/-- Subtracting the scalar part is exactly a shear of the slice coordinates. -/
theorem step0CenteredFamily_combination (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (θ : AssemblyVector →ₗ[ℂ] ℂ) (x : Fin 3 → ℂ) :
    step0CenteredFamily T θ x =
      assemblyCombination T (Fin.cons (-θ (step0Tail x)) x) := by
  change assemblyCombination T (Fin.cons 0 x) - θ (step0Tail x) • 1 = _
  simp only [assemblyCombination, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    hT, zero_smul, zero_add, neg_smul]
  abel

/-- Concision and Lemma 1 give a three-dimensional space of matrices of rank at most two.
No generic-point specialization is used in this elementary step. -/
theorem step0CenteredFamily_properties (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (hsmall : ¬ AssemblySmallSlice T) (θ : AssemblyVector →ₗ[ℂ] ℂ)
    (hr : ∀ c, (assemblyCombination T c - θ c • (1 : AssemblyMatrix)).rank ≤ 2) :
    Function.Injective (step0CenteredFamily T θ) ∧
      Module.finrank ℂ (LinearMap.range (step0CenteredFamily T θ)) = 3 ∧
      ∀ A ∈ LinearMap.range (step0CenteredFamily T θ), A.rank ≤ 2 := by
  have hi : Function.Injective (step0CenteredFamily T θ) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hc : step0Combination T (Fin.cons (-θ (step0Tail x)) x) =
        step0Combination T 0 := by
      change assemblyCombination T (Fin.cons (-θ (step0Tail x)) x) = _
      rw [← step0CenteredFamily_combination T hT, hx, map_zero]
    have hz := step0Combination_injective T hsmall hc
    ext j
    exact congrFun hz j.succ
  refine ⟨hi, ?_, ?_⟩
  · simpa using LinearMap.finrank_range_of_inj hi
  · rintro A ⟨x, rfl⟩
    exact hr (step0Tail x)

/-- The three generators of the centered space are the scalar-subtracted slices. -/
theorem step0CenteredFamily_single (T : Tensor3 ℂ 4 4 4)
    (θ : AssemblyVector →ₗ[ℂ] ℂ) (k : Fin 3) :
    step0CenteredFamily T θ (Pi.single k 1) =
      T k.succ - θ (Pi.single k.succ 1) • (1 : AssemblyMatrix) := by
  have he : step0Tail (Pi.single k 1) = Pi.single k.succ 1 := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [step0Tail]
    · simp [step0Tail, Pi.single_apply]
  change step0Combination T (step0Tail (Pi.single k 1)) -
    θ (step0Tail (Pi.single k 1)) • 1 = _
  rw [he, step0Combination_single]

/-- Common left kernels eliminate the image-compression and padded-skew branches. -/
theorem step0SmallSlice_of_centered_left_kernel (T : Tensor3 ℂ 4 4 4)
    (hT : T 0 = 1) (θ : AssemblyVector →ₗ[ℂ] ℂ)
    (w : AssemblyVector) (hw : w ≠ 0)
    (h : ∀ x, Matrix.vecMul w (step0CenteredFamily T θ x) = 0) :
    AssemblySmallSlice T := by
  apply step0SmallSlice_of_left_eigenvector T w hw
    (Fin.cons 1 (fun k ↦ θ (Pi.single k.succ 1)))
  intro k
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · simp [hT]
  · have hj := h (Pi.single j 1)
    rw [step0CenteredFamily_single, Matrix.vecMul_sub, Matrix.vecMul_smul,
      Matrix.vecMul_one] at hj
    exact sub_eq_zero.mp hj

/-- Common right kernels eliminate the kernel-compression branch. -/
theorem step0SmallSlice_of_centered_right_kernel (T : Tensor3 ℂ 4 4 4)
    (hT : T 0 = 1) (θ : AssemblyVector →ₗ[ℂ] ℂ)
    (v : AssemblyVector) (hv : v ≠ 0)
    (h : ∀ x, (step0CenteredFamily T θ x).mulVec v = 0) :
    AssemblySmallSlice T := by
  apply step0SmallSlice_of_right_eigenvector T v hv
    (Fin.cons 1 (fun k ↦ θ (Pi.single k.succ 1)))
  intro k
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · simp [hT]
  · have hj := h (Pi.single j 1)
    rw [step0CenteredFamily_single, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec] at hj
    exact sub_eq_zero.mp hj

private theorem step0_pairing_proportional (v f : AssemblyVector) (hv : v ≠ 0)
    (h : ∀ y, v ⬝ᵥ y = 0 → f ⬝ᵥ y = 0) : ∃ a : ℂ, f = a • v := by
  obtain ⟨r, hr⟩ : ∃ r, v r ≠ 0 := Function.ne_iff.mp hv
  refine ⟨f r / v r, ?_⟩
  ext j
  have hy : v ⬝ᵥ (Pi.single j 1 - (v j / v r) • Pi.single r 1) = 0 := by
    simp [dotProduct_sub, dotProduct_smul, dotProduct_single, hr]
  have hf := h _ hy
  simp [dotProduct_sub, dotProduct_smul, dotProduct_single] at hf
  change f j = f r / v r * v j
  field_simp
  field_simp at hf
  linear_combination hf

/-- Incident `(1,1)` compression has a common left eigenvector, hence a small slice.
The compression is imposed only on the centered family, preserving the identity slice. -/
theorem step0SmallSlice_of_incident_compression (T : Tensor3 ℂ 4 4 4)
    (hT : T 0 = 1) (θ : AssemblyVector →ₗ[ℂ] ℂ)
    (u v : AssemblyVector) (hv : v ≠ 0) (hvu : v ⬝ᵥ u = 0)
    (h : ∀ x y, v ⬝ᵥ y = 0 →
      ∃ c : ℂ, (step0CenteredFamily T θ x).mulVec y = c • u) :
    AssemblySmallSlice T := by
  have he : ∀ k, ∃ a : ℂ, Matrix.vecMul v (T k) = a • v := by
    intro k
    apply step0_pairing_proportional v _ hv
    intro y hy
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · simpa [hT] using hy
    · obtain ⟨c, hc⟩ := h (Pi.single j 1) y hy
      have hz : v ⬝ᵥ (step0CenteredFamily T θ (Pi.single j 1)).mulVec y = 0 := by
        rw [hc, dotProduct_smul, hvu, smul_zero]
      rw [step0CenteredFamily_single, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, hy, smul_zero, sub_zero] at hz
      simpa only [Matrix.dotProduct_mulVec] using hz
  choose a ha using he
  exact step0SmallSlice_of_left_eigenvector T v hv a ha

/-- Audit Lemma P: pointwise dependence with a surjective two-dimensional linear map
forces one constant of proportionality, including on its kernel. -/
theorem step0_parallel_linear_maps {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f g : V →ₗ[ℂ] (Fin 2 → ℂ)) (hg : Function.Surjective g)
    (h : ∀ x, f x 0 * g x 1 = f x 1 * g x 0) : ∃ a : ℂ, f = a • g := by
  obtain ⟨p, hp⟩ := hg ![1, 0]
  obtain ⟨q, hq⟩ := hg ![0, 1]
  have hp1 : f p 1 = 0 := by simpa [hp] using (h p).symm
  have hq0 : f q 0 = 0 := by simpa [hq] using h q
  have ha : f p 0 = f q 1 := by
    simpa [map_add, hp, hq, hp1, hq0] using h (p + q)
  refine ⟨f p 0, ?_⟩
  ext x i
  change f x i = f p 0 * g x i
  have hx := h x
  have hxp := h (x + p)
  have hxq := h (x + q)
  simp [map_add, hp, hq, hp1, hq0, ← ha] at hxp hxq
  cases i using fin2_rec
  · change f x 0 = f p 0 * g x 0
    have h1 : f x 0 * g x 1 + f x 0 = f x 1 * g x 0 + f p 0 * g x 0 := by
      simpa only [mul_add, mul_one, add_mul, one_mul] using hxq
    rw [hx] at h1
    exact add_left_cancel h1
  · change f x 1 = f p 0 * g x 1
    have h1 : f x 0 * g x 1 + f p 0 * g x 1 = f x 1 * g x 0 + f x 1 := by
      simpa only [mul_add, mul_one, add_mul, one_mul] using hxp
    rw [hx] at h1
    exact (add_left_cancel h1).symm

/-- A bordering minor of the pencil `t (I₂ ⊕ 0) + B` in audit §4.2. -/
def step0CompressionMinor (B : Matrix (Fin 2) (Fin 2) ℂ) (β γ : Fin 2 → ℂ)
    (z t : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![t + B 0 0, B 0 1, β 0; B 1 0, t + B 1 1, β 1; γ 0, γ 1, z]

/-- The three coefficients yield exactly the audit's minor conditions M1–M3. -/
theorem step0CompressionMinor_det (B : Matrix (Fin 2) (Fin 2) ℂ)
    (β γ : Fin 2 → ℂ) (z t : ℂ) :
    (step0CompressionMinor B β γ z t).det =
      z * t ^ 2 + (z * (B 0 0 + B 1 1) - γ ⬝ᵥ β) * t + z * B.det -
        γ ⬝ᵥ B.adjugate.mulVec β := by
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  simp only [Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  dsimp [step0CompressionMinor, vec3_0, vec3_1, vec3_2]
  ring

/-- M1–M3 follow from the rank bound, without a generic specialization or division
by a parameter: three exact evaluations determine the quadratic minor. -/
theorem step0CompressionMinor_conditions (B : Matrix (Fin 2) (Fin 2) ℂ)
    (β γ : Fin 2 → ℂ) (z : ℂ)
    (hr : ∀ t, (step0CompressionMinor B β γ z t).rank ≤ 2) :
    z = 0 ∧ γ ⬝ᵥ β = 0 ∧ γ ⬝ᵥ B.adjugate.mulVec β = 0 := by
  have hd (t : ℂ) : (step0CompressionMinor B β γ z t).det = 0 := by
    by_contra hdet
    have hfull := Matrix.rank_of_det_ne_zero hdet
    have hbound := hr t
    simp only [Fintype.card_fin] at hfull
    omega
  have h0 := hd 0
  have h1 := hd 1
  have hm := hd (-1)
  rw [step0CompressionMinor_det] at h0 h1 hm
  have hz : z = 0 := by
    have h2z : (2 : ℂ) * z = 0 := by
      have : z * 1 ^ 2 + (z * (B 0 0 + B 1 1) - γ ⬝ᵥ β) * 1 + z * B.det - γ ⬝ᵥ B.adjugate.mulVec β +
          (z * (-1) ^ 2 + (z * (B 0 0 + B 1 1) - γ ⬝ᵥ β) * (-1) + z * B.det - γ ⬝ᵥ B.adjugate.mulVec β) -
          2 * (z * 0 ^ 2 + (z * (B 0 0 + B 1 1) - γ ⬝ᵥ β) * 0 + z * B.det - γ ⬝ᵥ B.adjugate.mulVec β) = 0 := by
        rw [h1, hm, h0, add_zero, mul_zero, sub_zero]
      simp only [one_pow, neg_one_sq, zero_pow two_ne_zero, mul_one, mul_neg_one, mul_zero,
        zero_add, add_zero, two_mul] at this
      rw [two_mul, ← this]; abel
    exact (mul_eq_zero.mp h2z).resolve_left two_ne_zero
  have hadj : γ ⬝ᵥ B.adjugate.mulVec β = 0 := by
    simpa only [hz, zero_mul, mul_zero, zero_add, zero_sub, neg_eq_zero] using h0
  refine ⟨hz, ?_, hadj⟩
  simpa only [hz, hadj, zero_mul, zero_add, zero_sub, mul_one, add_zero, sub_zero,
    neg_eq_zero] using h1

/-- The consequence of audit Theorem C needed here. The `(2,0)` and padded-skew
cases have a common left kernel; `(0,2)` has a common right kernel. Thus their finer
normal forms need not be included in this interface. Lemma R1 is already available
as `rank_le_one_space`; Lemma P and M1–M3 are proved above. The remaining case
analysis of Theorem C is still open. -/
def Gap_Step0RankTwoClassification : Prop :=
  ∀ L : Submodule ℂ AssemblyMatrix, Module.finrank ℂ L = 3 →
    (∀ A ∈ L, A.rank ≤ 2) →
    (∃ w : AssemblyVector, w ≠ 0 ∧ ∀ A ∈ L, Matrix.vecMul w A = 0) ∨
    (∃ v : AssemblyVector, v ≠ 0 ∧ ∀ A ∈ L, A.mulVec v = 0) ∨
    ∃ u v : AssemblyVector, u ≠ 0 ∧ v ≠ 0 ∧
      ∀ A ∈ L, ∀ y, v ⬝ᵥ y = 0 → ∃ c : ℂ, A.mulVec y = c • u

/-- The invariant version of audit Theorem C, case (i): the upper-right blocks
have a common image line after normalizing a rank-two member `A`. -/
def Step0FixedKernelImage (L : Submodule ℂ AssemblyMatrix) (A : AssemblyMatrix) : Prop :=
  ∃ u : AssemblyVector, u ≠ 0 ∧
    ∀ B ∈ L, ∀ y, A.mulVec y = 0 → ∃ c : ℂ, B.mulVec y = c • u

/-- The fixed-image case of Theorem C, with a rank-two member already selected.
The rank-at-most-one branch is handled independently below. -/
def Gap_Step0RankTwoFixedKernelImage : Prop :=
  ∀ L : Submodule ℂ AssemblyMatrix, Module.finrank ℂ L = 3 →
    (∀ B ∈ L, B.rank ≤ 2) → ∀ A ∈ L, A.rank = 2 → Step0FixedKernelImage L A →
    (∃ w : AssemblyVector, w ≠ 0 ∧ ∀ B ∈ L, Matrix.vecMul w B = 0) ∨
    (∃ v : AssemblyVector, v ≠ 0 ∧ ∀ B ∈ L, B.mulVec v = 0) ∨
    ∃ u v : AssemblyVector, u ≠ 0 ∧ v ≠ 0 ∧
      ∀ B ∈ L, ∀ y, v ⬝ᵥ y = 0 → ∃ c : ℂ, B.mulVec y = c • u

/-- The varying-image case of Theorem C. Only the common left kernel supplied
by the padded three-by-three support is needed; identifying the skew form is unnecessary. -/
def Gap_Step0RankTwoVaryingKernelImage : Prop :=
  ∀ L : Submodule ℂ AssemblyMatrix, Module.finrank ℂ L = 3 →
    (∀ B ∈ L, B.rank ≤ 2) → ∀ A ∈ L, A.rank = 2 → ¬ Step0FixedKernelImage L A →
    ∃ w : AssemblyVector, w ≠ 0 ∧ ∀ B ∈ L, Matrix.vecMul w B = 0

/-- The rank-at-most-one branch of Theorem C already has a common left or right
kernel; it needs neither a rank-two normal form nor a classification gap. -/
theorem step0_common_kernel_of_rank_le_one (L : Submodule ℂ AssemblyMatrix)
    (hL : ∀ A ∈ L, A.rank ≤ 1) :
    (∃ w : AssemblyVector, w ≠ 0 ∧ ∀ A ∈ L, Matrix.vecMul w A = 0) ∨
    (∃ v : AssemblyVector, v ≠ 0 ∧ ∀ A ∈ L, A.mulVec v = 0) := by
  have horth (s : AssemblyVector) : ∃ w : AssemblyVector, w ≠ 0 ∧ w ⬝ᵥ s = 0 := by
    by_cases h : s 0 = 0
    · refine ⟨Pi.single 0 1, by simp, ?_⟩
      simp [dotProduct, Fin.sum_univ_succ, h]
    · refine ⟨![-s 1, s 0, 0, 0], ?_, ?_⟩
      · intro hz
        apply h
        simpa using congrFun hz 1
      · simp [dotProduct, Fin.sum_univ_succ]; ring
  rcases rank_le_one_space L hL with ⟨s, hs⟩ | ⟨w, hw⟩
  · obtain ⟨v, hv, hvs⟩ := horth s
    refine Or.inl ⟨v, hv, ?_⟩
    intro A hA
    obtain ⟨a, rfl⟩ := hs A hA
    rw [Matrix.vecMul_vecMulVec, hvs, zero_smul]
  · obtain ⟨v, hv, hvw⟩ := horth w
    refine Or.inr ⟨v, hv, ?_⟩
    intro A hA
    obtain ⟨a, rfl⟩ := hw A hA
    rw [Matrix.vecMulVec_mulVec, dotProduct_comm, hvw]
    simp

/-- Theorem C reduces to its two rank-two cases. The lower-rank branch is
unconditional, and the fixed/varying-image dichotomy is exhaustive. -/
theorem gap_step0RankTwoClassification_of_fixed_varying
    (hfixed : Gap_Step0RankTwoFixedKernelImage)
    (hvarying : Gap_Step0RankTwoVaryingKernelImage) : Gap_Step0RankTwoClassification := by
  classical
  intro L hdim hr
  by_cases hlow : ∀ A ∈ L, A.rank ≤ 1
  · rcases step0_common_kernel_of_rank_le_one L hlow with hleft | hright
    · exact Or.inl hleft
    · exact Or.inr (Or.inl hright)
  · push Not at hlow
    obtain ⟨A, hA, hArank⟩ := hlow
    have htwo : A.rank = 2 := by have := hr A hA; omega
    by_cases hfix : Step0FixedKernelImage L A
    · exact hfixed L hdim hr A hA htwo hfix
    · exact Or.inl (hvarying L hdim hr A hA htwo hfix)

/-- The coordinate step of audit §6.2: choose a basis adapted to `ℂu ⊕ ker vᵀ`,
extract the two three-by-three off-diagonal maps, exclude their singular branches
using small slices, and normalize the row map. No spectral or discriminant claim
is included: this asks only for the arrow coordinates and their actual units. -/
def Gap_Step0NonincidentArrow : Prop :=
  ∀ (T : Tensor3 ℂ 4 4 4) (θ : AssemblyVector →ₗ[ℂ] ℂ) (u v : AssemblyVector),
    T 0 = 1 → ¬ AssemblySmallSlice T → v ⬝ᵥ u ≠ 0 →
    (∀ x y, v ⬝ᵥ y = 0 →
      ∃ c : ℂ, (step0CenteredFamily T θ x).mulVec y = c • u) →
    ∃ (ell : Fin 3 → ℂ) (C : Matrix (Fin 3) (Fin 3) ℂ),
      C.det ≠ 0 ∧ AssemblyReducesTo T (derogatoryTensor ell C)

/-- The unnormalized off-diagonal maps in audit §6.2. -/
def step0BlockArrow (ell : Fin 3 → ℂ) (R C : Matrix (Fin 3) (Fin 3) ℂ)
    (x : Fin 3 → ℂ) : AssemblyMatrix :=
  !![ell ⬝ᵥ x, R.mulVec x 0, R.mulVec x 1, R.mulVec x 2;
    C.mulVec x 0, 0, 0, 0; C.mulVec x 1, 0, 0, 0; C.mulVec x 2, 0, 0, 0]

/-- A similarity adapted to the nonincident line and hyperplane, before changing
the three nonscalar slice coordinates. -/
def Step0ArrowCoordinates (T : Tensor3 ℂ 4 4 4) (θ : AssemblyVector →ₗ[ℂ] ℂ)
    (P : AssemblyMatrixˣ) (ell : Fin 3 → ℂ) (R C : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  ∀ x, P.inv * step0CenteredFamily T θ x * P.val = step0BlockArrow ell R C x

/-- Only the adapted basis construction; neither off-diagonal map is assumed invertible. -/
def Gap_Step0CompressionCoordinates : Prop :=
  ∀ (T : Tensor3 ℂ 4 4 4) (θ : AssemblyVector →ₗ[ℂ] ℂ) (u v : AssemblyVector),
    v ⬝ᵥ u ≠ 0 →
    (∀ x y, v ⬝ᵥ y = 0 →
      ∃ c : ℂ, (step0CenteredFamily T θ x).mulVec y = c • u) →
    ∃ (P : AssemblyMatrixˣ) (ell : Fin 3 → ℂ) (R C : Matrix (Fin 3) (Fin 3) ℂ),
      Step0ArrowCoordinates T θ P ell R C

/-- The two singular-map branches in §6.2 must give a small slice. -/
def Gap_Step0OffDiagonalRegularity : Prop :=
  ∀ (T : Tensor3 ℂ 4 4 4) (θ : AssemblyVector →ₗ[ℂ] ℂ)
    (P : AssemblyMatrixˣ) (ell : Fin 3 → ℂ) (R C : Matrix (Fin 3) (Fin 3) ℂ),
    T 0 = 1 → ¬ AssemblySmallSlice T → Step0ArrowCoordinates T θ P ell R C →
    R.det ≠ 0 ∧ C.det ≠ 0

/-- Only the shear, the invertible row-map substitution, and the recorded units;
all geometric and singular-map questions have already been discharged. -/
def Gap_Step0NormalizeArrowCoordinates : Prop :=
  ∀ (T : Tensor3 ℂ 4 4 4) (θ : AssemblyVector →ₗ[ℂ] ℂ)
    (P : AssemblyMatrixˣ) (ell : Fin 3 → ℂ) (R C : Matrix (Fin 3) (Fin 3) ℂ),
    T 0 = 1 → Step0ArrowCoordinates T θ P ell R C → R.det ≠ 0 → C.det ≠ 0 →
    ∃ (ell' : Fin 3 → ℂ) (C' : Matrix (Fin 3) (Fin 3) ℂ),
      C'.det ≠ 0 ∧ AssemblyReducesTo T (derogatoryTensor ell' C')

/-- Normalize the row map by an invertible substitution of the three tail coordinates. -/
theorem step0BlockArrow_normalize (ell : Fin 3 → ℂ)
    (R C : Matrix (Fin 3) (Fin 3) ℂ) (hR : IsUnit R.det) (x : Fin 3 → ℂ) :
    step0BlockArrow ell R C x =
      derogatoryArrow (R⁻¹.transpose.mulVec ell) (C * R⁻¹) 0 (R.mulVec x) := by
  have hinv : R⁻¹.mulVec (R.mulVec x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hR, Matrix.one_mulVec]
  have hell : R⁻¹.transpose.mulVec ell ⬝ᵥ R.mulVec x = ell ⬝ᵥ x := by
    rw [dotProduct_comm, Matrix.dotProduct_transpose_mulVec, hinv]
  have hC : (C * R⁻¹).mulVec (R.mulVec x) = C.mulVec x := by
    rw [← Matrix.mulVec_mulVec, hinv]
  simp only [step0BlockArrow, derogatoryArrow, hell, hC, zero_add]

/-- The displayed arrow matrix agrees with its head-and-tail block description. -/
theorem step0BlockArrow_shape (ell : Fin 3 → ℂ) (R C : Matrix (Fin 3) (Fin 3) ℂ)
    (x : Fin 3 → ℂ) :
    step0BlockArrow ell R C x =
      Matrix.of (Fin.cons (Fin.cons (ell ⬝ᵥ x) (R.mulVec x))
        (fun i ↦ Fin.cons (C.mulVec x i) (0 : Fin 3 → ℂ))) := by
  ext i j
  cases i using fin4_rec <;> cases j using fin4_rec <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- The shear in the scalar coordinate does not change the tail determinant. -/
theorem step0_slice_frame_det (a : Fin 3 → ℂ) (R : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix.det (Fin.cons (Fin.cons 1 (0 : Fin 3 → ℂ))
      (fun k ↦ Fin.cons (a k) (fun j ↦ R j k)) : AssemblyMatrix) = R.det := by
  rw [Matrix.det_succ_row_zero (n := 3), Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, one_mul,
    Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  exact Matrix.det_transpose R

/-- A nonincident line and hyperplane admit a simultaneous adapted column basis. -/
theorem step0_compression_basis (u v : AssemblyVector) (hvu : v ⬝ᵥ u ≠ 0) :
    ∃ P : AssemblyMatrixˣ, P.val.col 0 = u ∧
      ∀ j : Fin 3, v ⬝ᵥ P.val.col j.succ = 0 := by
  classical
  let f : AssemblyVector →ₗ[ℂ] ℂ := dotProductBilin ℂ ℂ v
  obtain ⟨n, b, i, hu, hf⟩ := exists_basis_of_pairing_ne_zero (f := f) (v := u) hvu
  let b₀ := Pi.basisFun ℂ (Fin 4)
  let e₀ := b.indexEquiv b₀
  let e := e₀.trans (Equiv.swap (e₀ i) 0)
  let b' := b.reindex e
  have hei : e i = 0 := by simp [e]
  have he0 : e.symm 0 = i := by
    apply e.injective
    simp [hei]
  have hb0 : b' 0 = u := by
    simpa only [b', Module.Basis.reindex_apply, he0] using hu.symm
  have hb (j : Fin 3) : v ⬝ᵥ b' j.succ = 0 := by
    have hne : e.symm j.succ ≠ i := by
      intro h
      have hz := congrArg e h
      exact Fin.succ_ne_zero j (by simpa only [Equiv.apply_symm_apply, hei] using hz)
    have h := congrArg (fun g : AssemblyVector →ₗ[ℂ] ℂ ↦ g (b' j.succ)) hf
    simpa [f, b', Module.Basis.coord_apply, hne, Ne.symm hne] using h
  let P : AssemblyMatrixˣ :=
    ⟨b₀.toMatrix b', b'.toMatrix b₀,
      b₀.toMatrix_mul_toMatrix_flip b', b'.toMatrix_mul_toMatrix_flip b₀⟩
  have hcol (k : Fin 4) : P.val.col k = b' k := by
    ext r
    change (Pi.basisFun ℂ (Fin 4)).repr (b' k) r = b' k r
    simp
  refine ⟨P, (hcol 0).trans hb0, ?_⟩
  intro j
  rw [hcol]
  exact hb j

set_option backward.isDefEq.respectTransparency false in
/-- Compression in a basis adapted to the nonincident line has arrow coordinates. -/
theorem gap_step0CompressionCoordinates : Gap_Step0CompressionCoordinates := by
  classical
  intro T θ u v hvu hcomp
  obtain ⟨P, hPu, hPv⟩ := step0_compression_basis u v hvu
  let M : (Fin 3 → ℂ) →ₗ[ℂ] AssemblyMatrix :=
    { toFun x := P.inv * step0CenteredFamily T θ x * P.val
      map_add' x y := by rw [map_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' a x := by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl }
  have hPu' : P.inv.mulVec u = Pi.single 0 1 := by
    rw [← hPu, ← Matrix.mulVec_single_one, Matrix.mulVec_mulVec,
      P.inv_val, Matrix.one_mulVec]
  have hzero (x : Fin 3 → ℂ) (i j : Fin 3) : M x i.succ j.succ = 0 := by
    obtain ⟨c, hc⟩ := hcomp x (P.val.col j.succ) (hPv j)
    have hcol : (M x).mulVec (Pi.single j.succ 1) = c • Pi.single 0 1 := by
      change (P.inv * step0CenteredFamily T θ x * P.val).mulVec _ = _
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one,
        hc, Matrix.mulVec_smul, hPu']
    simpa [Matrix.mulVec_single_one, Matrix.col_apply] using congrFun hcol i.succ
  let ell : Fin 3 → ℂ := fun k ↦ M (Pi.single k 1) 0 0
  let R : Matrix (Fin 3) (Fin 3) ℂ := fun i k ↦ M (Pi.single k 1) 0 i.succ
  let C : Matrix (Fin 3) (Fin 3) ℂ := fun i k ↦ M (Pi.single k 1) i.succ 0
  have hlinear (x : Fin 3 → ℂ) : M x = ∑ k, x k • M (Pi.single k 1) := by
    calc
      M x = M (∑ k, x k • Pi.single k 1) := by
        congr 1
        ext i
        simp [Pi.single_apply]
      _ = _ := by simp only [map_sum, map_smul]
  have hentry (x : Fin 3 → ℂ) (i j : Fin 4) :
      M x i j = ∑ k, x k * M (Pi.single k 1) i j := by
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
      congrFun (congrFun (hlinear x) i) j
  refine ⟨P, ell, R, C, ?_⟩
  intro x
  change M x = step0BlockArrow ell R C x
  rw [step0BlockArrow_shape]
  ext i j
  refine Fin.cases ?_ (fun a ↦ ?_) i
  · refine Fin.cases ?_ (fun b ↦ ?_) j
    · change M x 0 0 = ell ⬝ᵥ x
      simpa only [ell, dotProduct, mul_comm] using hentry x 0 0
    · change M x 0 b.succ = R.mulVec x b
      simpa only [R, Matrix.mulVec, dotProduct, mul_comm] using hentry x 0 b.succ
  · refine Fin.cases ?_ (fun b ↦ ?_) j
    · change M x a.succ 0 = C.mulVec x a
      simpa only [C, Matrix.mulVec, dotProduct, mul_comm] using hentry x a.succ 0
    · exact hzero x a b

/-- The normalized arrow tensor is related to the original tensor by explicit units. -/
theorem gap_step0NormalizeArrowCoordinates : Gap_Step0NormalizeArrowCoordinates := by
  intro T θ P ell R C hT hcoords hR hC
  let ell' := R⁻¹.transpose.mulVec ell
  let C' := C * R⁻¹
  let F : AssemblyMatrix := Fin.cons (Fin.cons 1 (0 : Fin 3 → ℂ))
    (fun k ↦ Fin.cons (θ (Pi.single k.succ 1)) (fun j ↦ R j k))
  have hRu : IsUnit R.det := isUnit_iff_ne_zero.mpr hR
  have hF : IsUnit F.det := by
    rw [step0_slice_frame_det]
    exact hRu
  let Fu := F.nonsingInvUnit hF
  refine ⟨ell', C', ?_, P, P⁻¹, Fu, 0, ?_⟩
  · simpa only [C', Matrix.det_mul] using
      mul_ne_zero hC (Matrix.isUnit_nonsing_inv_det R hRu).ne_zero
  · change T = fun k ↦ P.val * (∑ l, F k l • derogatoryTensor ell' C' l) * P.inv
    funext k
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · simp [F, Fin.sum_univ_succ, derogatoryTensor, hT]
    · have h := congrArg (fun M : AssemblyMatrix ↦ P.val * M * P.inv)
        (hcoords (Pi.single j 1))
      simp only [← Matrix.mul_assoc, P.val_inv, Matrix.one_mul] at h
      rw [Matrix.mul_assoc, P.val_inv, Matrix.mul_one,
        step0CenteredFamily_single] at h
      rw [step0BlockArrow_normalize ell R C hRu] at h
      have htail :
          (∑ l : Fin 3, R l j • derogatoryTensor ell' C' l.succ) =
            derogatoryArrow ell' C' 0 (R.mulVec (Pi.single j 1)) := by
        simpa only [zero_smul, zero_add, Matrix.mulVec_single_one, Matrix.col_apply] using
          derogatoryArrow_combination ell' C' 0 (R.mulVec (Pi.single j 1))
      rw [Fin.sum_univ_succ]
      change T j.succ = P.val *
        (θ (Pi.single j.succ 1) • derogatoryTensor ell' C' 0 +
          ∑ l : Fin 3, R l j • derogatoryTensor ell' C' l.succ) * P.inv
      rw [htail]
      change T j.succ = P.val *
        (θ (Pi.single j.succ 1) • 1 + derogatoryArrow ell' C' 0
          (R.mulVec (Pi.single j 1))) * P.inv
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, P.val_inv]
      exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

/-- The nonincident coordinate gap splits into an adapted similarity, exclusion
of singular off-diagonal maps, and normalization with explicit units. -/
theorem gap_step0NonincidentArrow_of_coordinates_regularity_normalization
    (hcoordinates : Gap_Step0CompressionCoordinates)
    (hregularity : Gap_Step0OffDiagonalRegularity)
    (hnormalization : Gap_Step0NormalizeArrowCoordinates) : Gap_Step0NonincidentArrow := by
  intro T θ u v hT hsmall hvu hcomp
  obtain ⟨P, ell, R, C, hcoords⟩ := hcoordinates T θ u v hvu hcomp
  obtain ⟨hR, hC⟩ := hregularity T θ P ell R C hT hsmall hcoords
  exact hnormalization T θ P ell R C hT hcoords hR hC

/-- Either singular off-diagonal map supplies a common centered kernel vector.
Transporting that vector through the similarity gives an excluded small slice. -/
theorem gap_step0OffDiagonalRegularity : Gap_Step0OffDiagonalRegularity := by
  intro T θ P ell R C hT hsmall hcoords
  have htail (y : Fin 3 → ℂ) (hy : y ≠ 0) :
      (Fin.cons (0 : ℂ) y : AssemblyVector) ≠ 0 := by
    intro hz
    apply hy
    ext j
    exact congrFun hz j.succ
  constructor
  · intro hR
    obtain ⟨y, hy, hRy⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hR
    let z : AssemblyVector := Fin.cons 0 y
    have hz : z ≠ 0 := htail y hy
    have hP : Function.Injective P.val.mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr P.isUnit
    have hPinv : Function.Injective P.inv.mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr (P⁻¹).isUnit
    have hv : P.val.mulVec z ≠ 0 := by
      intro h
      exact hz (hP (by simpa only [Matrix.mulVec_zero] using h))
    apply hsmall
    apply step0SmallSlice_of_centered_right_kernel T hT θ (P.val.mulVec z) hv
    intro x
    have hdot : (R.mulVec x) ⬝ᵥ y = 0 := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, hRy, zero_dotProduct]
    have hblock : (step0BlockArrow ell R C x).mulVec z = 0 := by
      have hform : (step0BlockArrow ell R C x).mulVec z =
          Pi.single 0 ((R.mulVec x) ⬝ᵥ y) := by
        ext i
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        cases i using fin4_rec <;>
          simp [step0BlockArrow, z, dotProduct, Fin.sum_univ_three, cons4_2, cons4_3]
      simpa only [hdot, Pi.single_zero] using hform
    have hk := congrArg (fun M : AssemblyMatrix ↦ M.mulVec z) (hcoords x)
    rw [hblock] at hk
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hk
    apply hPinv
    simpa only [Matrix.mulVec_zero] using hk
  · intro hC
    obtain ⟨y, hy, hCy⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hC
    let z : AssemblyVector := Fin.cons 0 y
    have hz : z ≠ 0 := htail y hy
    have hP : Function.Injective (fun w ↦ Matrix.vecMul w P.val) :=
      Matrix.vecMul_injective_iff_isUnit.mpr P.isUnit
    have hPinv : Function.Injective (fun w ↦ Matrix.vecMul w P.inv) :=
      Matrix.vecMul_injective_iff_isUnit.mpr (P⁻¹).isUnit
    have hw : Matrix.vecMul z P.inv ≠ 0 := by
      intro h
      exact hz (hPinv (by simpa only [Matrix.zero_vecMul] using h))
    apply hsmall
    apply step0SmallSlice_of_centered_left_kernel T hT θ (Matrix.vecMul z P.inv) hw
    intro x
    have hdot : y ⬝ᵥ C.mulVec x = 0 := by
      rw [Matrix.dotProduct_mulVec, hCy, zero_dotProduct]
    have hblock : Matrix.vecMul z (step0BlockArrow ell R C x) = 0 := by
      have hform : Matrix.vecMul z (step0BlockArrow ell R C x) =
          Pi.single 0 (y ⬝ᵥ C.mulVec x) := by
        ext i
        rw [Matrix.vecMul, dotProduct, Fin.sum_univ_four]
        cases i using fin4_rec <;>
          simp [step0BlockArrow, z, dotProduct, Fin.sum_univ_three, cons4_2, cons4_3]
      simpa only [hdot, Pi.single_zero] using hform
    have hk := congrArg (fun M : AssemblyMatrix ↦ Matrix.vecMul z M) (hcoords x)
    rw [hblock] at hk
    rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul] at hk
    apply hP
    simpa only [Matrix.zero_vecMul] using hk

/-- The remaining finite spectral step: two distinct nonzero roots give a
diagonalizable arrow matrix with a two-dimensional zero eigenspace, and a slice
frame together with the given reduction gives the assembly's pencil witness.
The nonvanishing of the quadratic term is essential (audit patch G3). -/
def Gap_Step0ArrowPencil : Prop :=
  ∀ (T : Tensor3 ℂ 4 4 4) (ell : Fin 3 → ℂ) (C : Matrix (Fin 3) (Fin 3) ℂ)
    (x : Fin 3 → ℂ), AssemblyReducesTo T (derogatoryTensor ell C) →
    x ⬝ᵥ C.mulVec x ≠ 0 → (ell ⬝ᵥ x) ^ 2 + 4 * (x ⬝ᵥ C.mulVec x) ≠ 0 →
    AssemblyDiagonalizablePencil T

/-- Semisimplicity over ℂ supplies the concrete similarity used by the assembly. -/
theorem step0_diagonal_factors_of_semisimple (A : AssemblyMatrix)
    (hA : Module.End.IsSemisimple A.toLin') :
    ∃ (S : AssemblyMatrix) (d : AssemblyVector),
      IsUnit S.det ∧ A = S * Matrix.diagonal d * S⁻¹ := by
  classical
  let f : Module.End ℂ AssemblyVector := A.toLin'
  let s : Set AssemblyVector := {v | ∃ μ : ℂ, v ∈ f.eigenspace μ}
  have hs : ⊤ ≤ Submodule.span ℂ s := by
    rw [← hA.iSup_eigenspace_eq_top]
    exact iSup_le fun μ ↦ fun v hv ↦ Submodule.subset_span ⟨μ, hv⟩
  let b := Module.Basis.ofSpan hs
  let ι := (linearIndepOn_empty ℂ (@id AssemblyVector)).extend (Set.empty_subset s)
  have : Fintype ι := FiniteDimensional.fintypeBasisIndex b
  have hcard : Fintype.card ι = Fintype.card (Fin 4) := by
    rw [← Module.finrank_eq_card_basis b]
    simp
  let e := Fintype.equivOfCardEq hcard
  let b' := b.reindex e
  have he (i : Fin 4) : ∃ μ : ℂ, f (b' i) = μ • b' i := by
    obtain ⟨μ, hμ⟩ := Module.Basis.ofSpan_subset hs (Set.mem_range_self (e.symm i))
    exact ⟨μ, Module.End.mem_eigenspace_iff.mp (by simpa [b', b] using hμ)⟩
  choose d hd using he
  let b₀ := Pi.basisFun ℂ (Fin 4)
  let S := b₀.toMatrix b'
  let V := b'.toMatrix b₀
  have hSV : S * V = 1 := b₀.toMatrix_mul_toMatrix_flip b'
  have hdet : IsUnit S.det := by
    apply isUnit_iff_ne_zero.mpr
    have h := congrArg Matrix.det hSV
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact left_ne_zero_of_mul_eq_one h
  refine ⟨S, d, hdet, ?_⟩
  have hAS : A * S = S * Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal]
    have hij := congrFun (hd j) i
    simpa [S, b₀, Module.Basis.toMatrix_apply, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm, f] using hij
  calc
    A = A * (S * V) := by rw [hSV, Matrix.mul_one]
    _ = S * Matrix.diagonal d * S⁻¹ := by
      rw [← Matrix.mul_assoc, hAS, Matrix.inv_eq_right_inv hSV]

/-- Two distinct shifts of rank at most two give complementary eigenspaces. -/
theorem step0_diagonal_factors_of_two_shifts (A : AssemblyMatrix) (a b : ℂ)
    (hab : a ≠ b) (ha : (A - a • (1 : AssemblyMatrix)).rank ≤ 2)
    (hb : (A - b • (1 : AssemblyMatrix)).rank ≤ 2) :
    ∃ (S : AssemblyMatrix) (d : AssemblyVector),
      IsUnit S.det ∧ A = S * Matrix.diagonal d * S⁻¹ := by
  let f : Module.End ℂ AssemblyVector := A.toLin'
  have he (t : ℂ) : f.eigenspace t = LinearMap.ker (A - t • 1).mulVecLin := by
    ext y
    rw [Module.End.mem_eigenspace_iff, LinearMap.mem_ker]
    change A.mulVec y = t • y ↔ (A - t • 1).mulVec y = 0
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
  have hdim (t : ℂ) (ht : (A - t • (1 : AssemblyMatrix)).rank ≤ 2) :
      2 ≤ Module.finrank ℂ (f.eigenspace t) := by
    have h : (A - t • 1).rank + Module.finrank ℂ (f.eigenspace t) = 4 := by
      rw [he t]
      simpa only [Matrix.rank, Module.finrank_pi, Fintype.card_fin] using
        (A - t • 1).mulVecLin.finrank_range_add_finrank_ker
    omega
  have htop : f.eigenspace a ⊔ f.eigenspace b = ⊤ := by
    apply Submodule.eq_top_of_disjoint
    · have hda := hdim a ha
      have hdb := hdim b hb
      simpa only [Module.finrank_pi, Fintype.card_fin] using
        (show 4 ≤ Module.finrank ℂ (f.eigenspace a) +
        Module.finrank ℂ (f.eigenspace b) by omega)
    · exact f.eigenspaces_iSupIndep.pairwiseDisjoint hab
  have hcomm : Commute (f - a • 1) (f - b • 1) := by
    have h := (Commute.all (Polynomial.X - Polynomial.C a)
      (Polynomial.X - Polynomial.C b)).map (Polynomial.aeval f).toRingHom
    change Commute (Polynomial.aeval f (Polynomial.X - Polynomial.C a))
      (Polynomial.aeval f (Polynomial.X - Polynomial.C b)) at h
    simpa only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one] using h
  have hprod : (f - a • 1) * (f - b • 1) = 0 := by
    apply LinearMap.ker_eq_top.mp
    apply top_unique
    rw [← htop]
    apply sup_le
    · intro y hy
      have hy0 : (f - a • 1) y = 0 := by
        change f y - a • y = 0
        exact sub_eq_zero.mpr (Module.End.mem_eigenspace_iff.mp hy)
      rw [hcomm.eq]
      change (f - b • 1) ((f - a • 1) y) = 0
      rw [hy0, map_zero]
    · intro y hy
      have hy0 : (f - b • 1) y = 0 := by
        change f y - b • y = 0
        exact sub_eq_zero.mpr (Module.End.mem_eigenspace_iff.mp hy)
      change (f - a • 1) ((f - b • 1) y) = 0
      rw [hy0, map_zero]
  let p : Polynomial ℂ := (Polynomial.X - Polynomial.C a) *
    (Polynomial.X - Polynomial.C b)
  have hp : p.Separable := by
    have hi : Function.Injective (![a, b] : Fin 2 → ℂ) := by
      intro i j
      cases i using fin2_rec <;> cases j using fin2_rec <;> simp [hab, Ne.symm hab]
    simpa only [Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.prod_univ_zero, mul_one] using Polynomial.separable_prod_X_sub_C_iff.mpr hi
  have hann : Polynomial.aeval f p = 0 := by
    simpa only [p, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one] using hprod
  exact step0_diagonal_factors_of_semisimple A
    (Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp.squarefree hann)

private lemma vecMulVec_mul_vecMulVec (a b c d : AssemblyVector) :
    Matrix.vecMulVec a b * Matrix.vecMulVec c d = (b ⬝ᵥ c) • Matrix.vecMulVec a d := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, dotProduct]
  calc
    ∑ k, a i * b k * (c k * d j) = ∑ k, (b k * c k) * (a i * d j) := by
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (∑ k, b k * c k) * (a i * d j) := (Finset.sum_mul _ _ _).symm

/-- The arrow matrix has a cubic annihilator, even though its characteristic
polynomial has a double zero root. -/
theorem step0_arrow_cubic (ell : Fin 3 → ℂ) (C : Matrix (Fin 3) (Fin 3) ℂ)
    (x : Fin 3 → ℂ) :
    let A := derogatoryArrow ell C 0 x
    A ^ 3 = (ell ⬝ᵥ x) • A ^ 2 + (x ⬝ᵥ C.mulVec x) • A := by
  intro A
  set a : ℂ := ell ⬝ᵥ x
  set q : ℂ := x ⬝ᵥ C.mulVec x
  let e : AssemblyVector := ![1, 0, 0, 0]
  let u : AssemblyVector := Fin.cons 0 (C.mulVec x)
  let v : AssemblyVector := Fin.cons 0 x
  have hA : A = a • Matrix.vecMulVec e e + Matrix.vecMulVec e v + Matrix.vecMulVec u e := by
    ext i j
    cases i using fin4_rec <;> cases j using fin4_rec <;>
      dsimp [A, a, derogatoryArrow, Matrix.vecMulVec, e, u, v,
        vec4_0, vec4_1, vec4_2, vec4_3, cons4_0, cons4_1, cons4_2, cons4_3] <;>
      simp only [zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add]
  have hee : e ⬝ᵥ e = 1 := by simp [e, dotProduct, Fin.sum_univ_four]
  have heu : e ⬝ᵥ u = 0 := by simp [e, u, dotProduct, Fin.sum_univ_four]
  have hve : v ⬝ᵥ e = 0 := by simp [e, v, dotProduct, Fin.sum_univ_four]
  have hvu : v ⬝ᵥ u = q := by
    simp [v, u, q, dotProduct, Fin.sum_univ_succ]
  have hA2 : A ^ 2 = a • A + q • Matrix.vecMulVec e e + Matrix.vecMulVec u v := by
    rw [pow_two]
    conv_lhs => rw [hA]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      vecMulVec_mul_vecMulVec, hee, heu, hve, hvu, one_smul, zero_smul,
      smul_zero, add_zero, zero_add]
    rw [hA]
    simp only [smul_add, smul_smul]
    abel
  have hrest : (q • Matrix.vecMulVec e e + Matrix.vecMulVec u v) * A = q • A := by
    conv_lhs => rw [hA]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      vecMulVec_mul_vecMulVec, hee, heu, hve, hvu, one_smul, zero_smul,
      smul_zero, add_zero, zero_add]
    rw [hA]
    simp only [smul_add, smul_smul, mul_comm q a]
  calc
    A ^ 3 = A ^ 2 * A := pow_succ A 2
    _ = (a • A + (q • Matrix.vecMulVec e e + Matrix.vecMulVec u v)) * A := by
      rw [hA2, add_assoc]
    _ = a • A ^ 2 + q • A := by
      rw [Matrix.add_mul, Matrix.smul_mul, hrest, pow_two]

/-- Exactly the two nonvanishing tests in the arrow gap make its cubic separable. -/
theorem step0_cubic_separable (a q : ℂ) (hq : q ≠ 0) (hd : a ^ 2 + 4 * q ≠ 0) :
    (Polynomial.X ^ 3 - Polynomial.C a * Polynomial.X ^ 2 -
      Polynomial.C q * Polynomial.X : Polynomial ℂ).Separable := by
  classical
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (a ^ 2 + 4 * q) (by decide : 0 < 2)
  let b := (a + s) / 2
  let c := (a - s) / 2
  have hsum : b + c = a := by
    dsimp [b, c]
    rw [← add_div, add_add_sub_cancel, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero]
  have hmul : b * c = -q := by
    dsimp [b, c]
    rw [div_mul_div_comm, ← sq_sub_sq, hs]
    have h4 : (2 : ℂ) * 2 = 4 := by norm_num
    rw [h4, sub_add_cancel_left, neg_div, mul_div_cancel_left₀ _ (by norm_num : (4 : ℂ) ≠ 0)]
  have hb : b ≠ 0 := by
    intro h
    apply hq
    simpa [h] using hmul
  have hc : c ≠ 0 := by
    intro h
    apply hq
    simpa [h] using hmul
  have hbc : b ≠ c := by
    intro h
    have h' : a + s = a - s := (div_left_inj₀ (two_ne_zero (α := ℂ))).mp h
    have hz : s = 0 := CharZero.eq_neg_self_iff.mp (add_left_cancel (by rwa [sub_eq_add_neg] at h'))
    exact hd (by simpa [hz] using hs.symm)
  let r : Fin 3 → ℂ := ![0, b, c]
  have hr : Function.Injective r := by
    intro i j hij
    cases i using fin3_rec <;> cases j using fin3_rec <;> simp_all [r]
  have hpq : (Polynomial.X - Polynomial.C b) * (Polynomial.X - Polynomial.C c) =
      Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X - Polynomial.C q := by
    calc
      _ = Polynomial.X ^ 2 - Polynomial.C (b + c) * Polynomial.X +
          Polynomial.C (b * c) := by rw [map_add, map_mul]; ring
      _ = _ := by rw [hsum, hmul, map_neg, ← sub_eq_add_neg]
  have hp : (∏ i, (Polynomial.X - Polynomial.C (r i))) =
      Polynomial.X ^ 3 - Polynomial.C a * Polynomial.X ^ 2 -
        Polynomial.C q * Polynomial.X := by
    simp only [r, Fin.prod_univ_three, vec3_0, vec3_1, vec3_2, map_zero, sub_zero]
    rw [mul_assoc, hpq]
    simp only [mul_sub, mul_left_comm Polynomial.X (Polynomial.C _),
      mul_comm Polynomial.X (Polynomial.C q), ← pow_succ', ← pow_two]
  rw [← hp]
  exact Polynomial.separable_prod_X_sub_C_iff.mpr hr

/-- The arrow matrix is diagonalizable when both tests hold; no separability of
its characteristic polynomial, which has a repeated zero root, is asserted. -/
theorem step0_arrow_diagonal_factors (ell : Fin 3 → ℂ)
    (C : Matrix (Fin 3) (Fin 3) ℂ) (x : Fin 3 → ℂ)
    (hq : x ⬝ᵥ C.mulVec x ≠ 0)
    (hd : (ell ⬝ᵥ x) ^ 2 + 4 * (x ⬝ᵥ C.mulVec x) ≠ 0) :
    ∃ (S : AssemblyMatrix) (d : AssemblyVector), IsUnit S.det ∧
      derogatoryArrow ell C 0 x = S * Matrix.diagonal d * S⁻¹ := by
  let A := derogatoryArrow ell C 0 x
  let p : Polynomial ℂ := Polynomial.X ^ 3 -
    Polynomial.C (ell ⬝ᵥ x) * Polynomial.X ^ 2 -
    Polynomial.C (x ⬝ᵥ C.mulVec x) * Polynomial.X
  have hp : p.Separable := step0_cubic_separable _ _ hq hd
  have hann : Polynomial.aeval A p = 0 := by
    simp only [p, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
    rw [step0_arrow_cubic]
    abel
  apply step0_diagonal_factors_of_semisimple
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp.squarefree
  change Polynomial.aeval (Matrix.toLinAlgEquiv' A) p = 0
  rw [Polynomial.aeval_algHom_apply, hann, map_zero]

/-- Extend a nonzero tail coefficient vector to an invertible slice frame that
fixes the scalar coordinate. -/
theorem step0_tail_frame (x : Fin 3 → ℂ) (hx : x ≠ 0) :
    ∃ F : AssemblyMatrixˣ, F.val 0 = (1 : AssemblyMatrix) 0 ∧
      F.val 1 = Fin.cons 0 x := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
  let c : AssemblyVector := Fin.cons 0 x
  let F₀ : AssemblyMatrix := Matrix.updateRow 1 j.succ c
  let e := Equiv.swap j.succ (1 : Fin 4)
  let F : AssemblyMatrix := F₀.submatrix e id
  have hsum : (∑ k, c k • (1 : AssemblyMatrix) k) = c := by
    ext i
    simp [Matrix.one_apply]
  have hdet : F₀.det = x j := by
    simpa only [hsum, Matrix.det_one, smul_eq_mul, mul_one, c, Fin.cons_succ] using
      Matrix.det_updateRow_sum (1 : AssemblyMatrix) j.succ c
  have hF : IsUnit F.det := by
    change IsUnit (F₀.submatrix e id).det
    rw [Matrix.det_permute]
    exact ((e.sign.isUnit).map (Int.castRingHom ℂ)).mul
      (isUnit_iff_ne_zero.mpr (hdet ▸ hj))
  obtain ⟨Fu, hFu⟩ := (Matrix.isUnit_iff_isUnit_det F).mpr hF
  have he0 : e 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j).symm (by decide)
  have hrow0 : Fu.val 0 = (1 : AssemblyMatrix) 0 := by
    rw [hFu]
    ext l
    change F₀ (e 0) l = _
    rw [he0]
    exact congrFun (Matrix.updateRow_ne (Fin.succ_ne_zero j).symm) l
  have hrow1 : Fu.val 1 = c := by
    rw [hFu]
    change F₀ (e 1) = c
    rw [Equiv.swap_apply_right]
    exact Matrix.updateRow_self
  exact ⟨Fu, hrow0, hrow1⟩

/-- Make a diagonalizable tail combination the second slice and transport the
inverse slice change through the recorded reduction, including its factor permutation. -/
theorem step0_pencil_of_reduced_tail (T U : Tensor3 ℂ 4 4 4)
    (hred : AssemblyReducesTo T U) (hU : U 0 = 1) (x : Fin 3 → ℂ) (hx : x ≠ 0)
    (S : AssemblyMatrix) (d : AssemblyVector) (hS : IsUnit S.det)
    (hd : assemblyCombination U (Fin.cons 0 x) = S * Matrix.diagonal d * S⁻¹) :
    AssemblyDiagonalizablePencil T := by
  classical
  obtain ⟨F, hrow0, hrow1⟩ := step0_tail_frame x hx
  let V : Tensor3 ℂ 4 4 4 := fun k ↦ ∑ l, F.val k l • U l
  have hV0 : V 0 = 1 := by
    change (∑ l, F.val 0 l • U l) = 1
    rw [hrow0]
    simp [Matrix.one_apply, hU]
  have hV1 : V 1 = S * Matrix.diagonal d * S⁻¹ := by
    change (∑ l, F.val 1 l • U l) = _
    rw [hrow1]
    exact hd
  obtain ⟨P, Q, R, m, hT⟩ := hred
  refine ⟨V, ⟨P, Q, R * F⁻¹, m, ?_⟩, hV0, S, d, hS, hV1⟩
  refine hT.trans (congrArg (assemblyPermute m) ?_)
  funext k
  apply congrArg (fun M : AssemblyMatrix ↦ P.val * M * Q.val)
  symm
  change (∑ l, (R.val * F.inv) k l • (∑ j, F.val l j • U j)) = _
  have hcomp (H J : AssemblyMatrix) :
      (∑ l, H k l • (∑ j, J l j • U j)) = ∑ j, (H * J) k j • U j := by
    simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    exact Finset.sum_comm
  rw [hcomp, Matrix.mul_assoc, F.inv_val, Matrix.mul_one]

/-- A pair of distinct low-rank shifts produces an excluded diagonalizable tail pencil. -/
theorem gap_step0ShiftUniqueness : Gap_Step0ShiftUniqueness := by
  classical
  intro T hT hdiag c a b ha hb
  by_contra hab
  have hforce (r z : ℂ)
      (hr : (r • (1 : AssemblyMatrix) - z • (1 : AssemblyMatrix)).rank ≤ 2) : r = z := by
    by_contra hn
    rw [← sub_smul, Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr hn)), Matrix.rank_one] at hr
    norm_num at hr
  let x : Fin 3 → ℂ := fun j ↦ c j.succ
  have hx : x ≠ 0 := by
    intro hx
    have hc (j : Fin 3) : c j.succ = 0 := congrFun hx j
    have hA : assemblyCombination T c = c 0 • (1 : AssemblyMatrix) := by
      simp only [assemblyCombination, Fin.sum_univ_succ, hc, zero_smul,
        Finset.sum_const_zero, add_zero, hT]
    rw [hA] at ha hb
    exact hab ((hforce _ _ ha).symm.trans (hforce _ _ hb))
  obtain ⟨S, d, hS, hd⟩ :=
    step0_diagonal_factors_of_two_shifts (assemblyCombination T c) a b hab ha hb
  have hsplit : assemblyCombination T c =
      c 0 • (1 : AssemblyMatrix) + assemblyCombination T (Fin.cons 0 x) := by
    simp only [assemblyCombination, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      zero_smul, zero_add, hT, x]
  have hscalar : Matrix.diagonal (fun _ : Fin 4 ↦ c 0) = c 0 • (1 : AssemblyMatrix) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have htail : assemblyCombination T (Fin.cons 0 x) =
      S * Matrix.diagonal (fun i ↦ d i - c 0) * S⁻¹ := by
    have he : Matrix.diagonal (fun i ↦ d i - c 0) =
        Matrix.diagonal d - Matrix.diagonal (fun _ : Fin 4 ↦ c 0) :=
      (Matrix.diagonal_sub _ _).symm
    rw [he, Matrix.mul_sub, Matrix.sub_mul, hscalar, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_nonsing_inv _ hS, ← hd, hsplit]
    abel
  apply hdiag
  apply step0_pencil_of_reduced_tail T T
    ⟨1, 1, 1, 0, by simp [assemblyPermute, Matrix.one_apply]⟩ hT x hx S
    (fun i ↦ d i - c 0) hS
  exact htail

/-- The finite spectral and slice-frame steps close the arrow-pencil gap
unconditionally, including its nonzero quadratic-term hypothesis. -/
theorem gap_step0ArrowPencil : Gap_Step0ArrowPencil := by
  intro T ell C x hred hq hd
  have hx : x ≠ 0 := by
    intro hz
    exact hq (by simp [hz])
  obtain ⟨S, d, hS, hA⟩ := step0_arrow_diagonal_factors ell C x hq hd
  apply step0_pencil_of_reduced_tail T (derogatoryTensor ell C) hred rfl x hx S d hS
  calc
    assemblyCombination (derogatoryTensor ell C) (Fin.cons 0 x) =
        derogatoryArrow ell C 0 x := by
      simpa only [assemblyCombination, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        using derogatoryArrow_combination ell C 0 x
    _ = _ := hA

/-- All classification branches except nonincident compression contradict the
standing small-slice exclusion. This implication is independent of Lemma 1. -/
theorem step0_nonincident_compression_of_classification
    (hclassification : Gap_Step0RankTwoClassification)
    (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1) (hsmall : ¬ AssemblySmallSlice T)
    (θ : AssemblyVector →ₗ[ℂ] ℂ)
    (hr : ∀ c, (assemblyCombination T c - θ c • (1 : AssemblyMatrix)).rank ≤ 2) :
    ∃ u v : AssemblyVector, v ⬝ᵥ u ≠ 0 ∧
      ∀ x y, v ⬝ᵥ y = 0 →
        ∃ c : ℂ, (step0CenteredFamily T θ x).mulVec y = c • u := by
  obtain ⟨_, hdim, hrange⟩ := step0CenteredFamily_properties T hT hsmall θ hr
  rcases hclassification (LinearMap.range (step0CenteredFamily T θ)) hdim hrange with
    ⟨w, hw, hker⟩ | ⟨v, hv, hker⟩ | ⟨u, v, _, hv, hcomp⟩
  · exact (hsmall (step0SmallSlice_of_centered_left_kernel T hT θ w hw
      (fun x ↦ hker _ ⟨x, rfl⟩))).elim
  · exact (hsmall (step0SmallSlice_of_centered_right_kernel T hT θ v hv
      (fun x ↦ hker _ ⟨x, rfl⟩))).elim
  · have hc : ∀ x y, v ⬝ᵥ y = 0 →
        ∃ c : ℂ, (step0CenteredFamily T θ x).mulVec y = c • u :=
      fun x y hy ↦ hcomp _ ⟨x, rfl⟩ y hy
    have hnonincident : v ⬝ᵥ u ≠ 0 := by
      intro hinc
      exact hsmall (step0SmallSlice_of_incident_compression T hT θ u v hv hinc hc)
    exact ⟨u, v, hnonincident, hc⟩

/-- Audit patch G3: an invertible odd-sized matrix cannot have identically zero
quadratic form, since polarization would make it skew-symmetric. -/
theorem step0_quadratic_nonzero (C : Matrix (Fin 3) (Fin 3) ℂ) (hC : C.det ≠ 0) :
    ∃ x : Fin 3 → ℂ, x ⬝ᵥ C.mulVec x ≠ 0 := by
  by_contra! h
  have hsym := derogatory_discriminant_symmetric (0 : Fin 3 → ℂ) C
    (by intro x; simp [h x])
  have hskew : C.transpose = -C := by
    ext i j
    have hij : C i j + C j i = 0 := by
      simpa using congrFun (congrFun hsym i) j
    change C j i = -C i j
    linear_combination hij
  exact hC (skew_three_det_zero C hskew)

/-- If the discriminant is nonzero somewhere, both spectral nonvanishing tests
hold at one point. This uses polynomial extensionality over the infinite field ℂ;
separate witnesses are not silently identified. -/
theorem step0_arrow_simultaneous_nonzero (ell : Fin 3 → ℂ)
    (C : Matrix (Fin 3) (Fin 3) ℂ) (hC : C.det ≠ 0)
    (hd : ∃ y, (ell ⬝ᵥ y) ^ 2 + 4 * (y ⬝ᵥ C.mulVec y) ≠ 0) :
    ∃ x, x ⬝ᵥ C.mulVec x ≠ 0 ∧
      (ell ⬝ᵥ x) ^ 2 + 4 * (x ⬝ᵥ C.mulVec x) ≠ 0 := by
  let q : MvPolynomial (Fin 3) ℂ :=
    ∑ i, MvPolynomial.X i * ∑ j, MvPolynomial.C (C i j) * MvPolynomial.X j
  let l : MvPolynomial (Fin 3) ℂ :=
    ∑ i, MvPolynomial.C (ell i) * MvPolynomial.X i
  let d : MvPolynomial (Fin 3) ℂ := l ^ 2 + 4 * q
  have hqeval (x : Fin 3 → ℂ) : MvPolynomial.eval x q = x ⬝ᵥ C.mulVec x := by
    simp [q, dotProduct, Matrix.mulVec]
  have hdeval (x : Fin 3 → ℂ) :
      MvPolynomial.eval x d = (ell ⬝ᵥ x) ^ 2 + 4 * (x ⬝ᵥ C.mulVec x) := by
    simp [d, l, hqeval, dotProduct]
  have hqne : q ≠ 0 := by
    intro hq
    obtain ⟨x, hx⟩ := step0_quadratic_nonzero C hC
    exact hx (by simpa [hq] using (hqeval x).symm)
  have hdne : d ≠ 0 := by
    intro hz
    obtain ⟨y, hy⟩ := hd
    exact hy (by simpa [hz] using (hdeval y).symm)
  have hprod : q * d ≠ 0 := mul_ne_zero hqne hdne
  obtain ⟨x, hx⟩ : ∃ x : Fin 3 → ℂ, MvPolynomial.eval x (q * d) ≠ 0 := by
    by_contra! h
    apply hprod
    apply MvPolynomial.funext
    intro x
    simpa only [map_zero] using h x
  rw [map_mul, hqeval, hdeval] at hx
  exact ⟨x, (mul_ne_zero_iff.mp hx).1, (mul_ne_zero_iff.mp hx).2⟩

/-- The corrected discriminant argument, conditional only on the explicit spectral
pencil step. In particular, it includes the missing odd-skew exclusion from G3. -/
theorem step0_arrow_discriminant_zero (hpencil : Gap_Step0ArrowPencil)
    (T : Tensor3 ℂ 4 4 4) (ell : Fin 3 → ℂ) (C : Matrix (Fin 3) (Fin 3) ℂ)
    (hC : C.det ≠ 0) (hred : AssemblyReducesTo T (derogatoryTensor ell C))
    (hdiag : ¬ AssemblyDiagonalizablePencil T) :
    ∀ x, (ell ⬝ᵥ x) ^ 2 + 4 * (x ⬝ᵥ C.mulVec x) = 0 := by
  by_contra! hd
  obtain ⟨x, hq, hdisc⟩ := step0_arrow_simultaneous_nonzero ell C hC hd
  exact hdiag (hpencil T ell C x hred hq hdisc)

/-- Conditional assembly of the exact `Gap_Step0Reduction` interface. None of the
four remaining sub-gaps is asserted as a theorem. Theorem C is isolated from both
the generic-eigenvalue argument and the subsequent coordinate and spectral steps. -/
theorem gap_step0Reduction_of_subgaps (hlinear : Gap_Step0LinearShift)
    (hclassification : Gap_Step0RankTwoClassification)
    (harrow : Gap_Step0NonincidentArrow) (hpencil : Gap_Step0ArrowPencil) :
    Gap_Step0Reduction := by
  intro T hstanding hnoncyclic
  obtain ⟨hT, hsmall, hdiag⟩ := hstanding
  obtain ⟨θ, _, hr⟩ := hlinear T hT hdiag hnoncyclic
  obtain ⟨u, v, hvu, hcomp⟩ :=
    step0_nonincident_compression_of_classification hclassification T hT hsmall θ hr
  obtain ⟨ell, C, hC, hred⟩ := harrow T θ u v hT hsmall hvu hcomp
  exact ⟨ell, C, hC, step0_arrow_discriminant_zero hpencil T ell C hC hred hdiag, hred⟩

/-- The Step 0 interface now depends only on seven smaller claims. The spectral
arrow step, both singular-map exclusions, and the rank-at-most-one branch are proved. -/
theorem gap_step0Reduction_of_refined_subgaps
    (hpointwise : Gap_Step0PointwiseShift) (hunique : Gap_Step0ShiftUniqueness)
    (hadditive : Gap_Step0ShiftAdditivity)
    (hcoordinates : Gap_Step0CompressionCoordinates)
    (hnormalization : Gap_Step0NormalizeArrowCoordinates)
    (hfixed : Gap_Step0RankTwoFixedKernelImage)
    (hvarying : Gap_Step0RankTwoVaryingKernelImage) : Gap_Step0Reduction :=
  gap_step0Reduction_of_subgaps
    (gap_step0LinearShift_of_pointwise_uniqueness_additivity hpointwise hunique hadditive)
    (gap_step0RankTwoClassification_of_fixed_varying hfixed hvarying)
    (gap_step0NonincidentArrow_of_coordinates_regularity_normalization
      hcoordinates gap_step0OffDiagonalRegularity hnormalization)
    gap_step0ArrowPencil

/-- Transport the certified rank through exactly the units and factor permutation
recorded by the assembly relation. -/
theorem step0_hasRankLe_of_reducesTo {T U : Tensor3 ℂ 4 4 4} {r : ℕ}
    (h : AssemblyReducesTo T U) (hU : HasRankLe U r) : HasRankLe T r := by
  obtain ⟨P, Q, R, m, rfl⟩ := h
  have ht := hasRankLe_mul_right Q.val
    (hasRankLe_mul_left P.val (hasRankLe_slice_map R.val hU))
  cases m using fin6_rec
  · exact ht
  · exact hasRankLe_modeA ht
  · exact hasRankLe_modeA (hasRankLe_modeA ht)
  · exact hasRankLe_modeB ht
  · exact hasRankLe_modeA (hasRankLe_modeB ht)
  · exact hasRankLe_modeA (hasRankLe_modeA (hasRankLe_modeB ht))

/-- The existing exact eight-term certificate completes the all-derogatory rank
bound once the four structural sub-gaps are supplied. -/
theorem step0_hasRankLe_eight_of_subgaps (hlinear : Gap_Step0LinearShift)
    (hclassification : Gap_Step0RankTwoClassification)
    (harrow : Gap_Step0NonincidentArrow) (hpencil : Gap_Step0ArrowPencil)
    (T : Tensor3 ℂ 4 4 4) (hstanding : AssemblyStanding T)
    (hnoncyclic : ¬ ∃ c, AssemblyCyclic (assemblyCombination T c)) : HasRankLe T 8 := by
  obtain ⟨ell, C, hC, hd, hred⟩ :=
    gap_step0Reduction_of_subgaps hlinear hclassification harrow hpencil T hstanding hnoncyclic
  exact step0_hasRankLe_of_reducesTo hred (derogatoryTensor_hasRankLe_eight ell C hC hd)

end Maxrank444
