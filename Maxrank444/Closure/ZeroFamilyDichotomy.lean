module

public import Maxrank444.Closure.ZeroComponentCover

/-!
# Whole families of zero-Pfaffian skew forms

The family argument in §2.2 of `docs/research/step1_omega_pfaffian.md`
(see also the independent audit, Part A §3). All helpers live in the
`ZeroFamilyDichotomy` namespace.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step1Closure.ZeroFamilyDichotomy

open scoped BigOperators Matrix
open UpperBound.Step1Pfaffian ZeroComponentCover

/-- A linear space cannot be the union of two proper linear kernels. -/
theorem linear_product_dichotomy {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f g : V →ₗ[ℂ] ℂ) (h : ∀ x, f x * g x = 0) : f = 0 ∨ g = 0 := by
  classical
  by_cases hf : f = 0
  · exact Or.inl hf
  right
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! hn
    exact hf (LinearMap.ext hn)
  have hgx : g x = 0 := (mul_eq_zero.mp (h x)).resolve_left hx
  apply LinearMap.ext
  intro y
  change g y = 0
  by_cases hfy : f y = 0
  · have hh := h (x + y)
    simpa only [map_add, hfy, hgx, add_zero, zero_add, mul_eq_zero,
      false_or, hx] using hh
  · exact (mul_eq_zero.mp (h y)).resolve_left hfy

/-- Matrix congruence, as a linear map on the space of forms. -/
def congruence (P : AssemblyMatrix) : AssemblyMatrix →ₗ[ℂ] AssemblyMatrix where
  toFun S := P.transpose * S * P
  map_add' S T := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c S := by simp

theorem congruence_skew (P S : AssemblyMatrix) (hS : S.transpose = -S) :
    (congruence P S).transpose = -congruence P S := by
  simp [congruence, Matrix.transpose_mul, hS, Matrix.mul_assoc]

/-- Congruence acts on each covector of a decomposable form. -/
theorem congruence_wedge (P : AssemblyMatrix) (u v : AssemblyVector) :
    congruence P (wedge u v) = wedge (P.transpose.mulVec u) (P.transpose.mulVec v) := by
  ext i j
  simp only [congruence, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply,
    Matrix.transpose_apply, wedge, Matrix.mulVec, dotProduct]
  simp only [Finset.sum_mul, Finset.mul_sum, sub_mul, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring

theorem congruence_pfaffian_zero (P S : AssemblyMatrix)
    (hS : S.transpose = -S) (hp : assemblyPfaffian S = 0) :
    assemblyPfaffian (congruence P S) = 0 := by
  obtain ⟨u, v, rfl⟩ := exists_wedge S hS hp
  rw [congruence_wedge]
  exact pfaffian_wedge _ _

/-- The two conclusions concern the entire family, with one fixed witness. -/
def Alternative {ι : Type*} (F : ι → AssemblyMatrix) : Prop :=
  (∃ u : AssemblyVector, u ≠ 0 ∧ ∀ x, ∃ v, F x = wedge u v) ∨
    ∃ k : AssemblyVector, k ≠ 0 ∧ ∀ x, (F x).mulVec k = 0

theorem skew_ext (S T : AssemblyMatrix) (hS : S.transpose = -S)
    (hT : T.transpose = -T)
    (h01 : S 0 1 = T 0 1) (h02 : S 0 2 = T 0 2) (h03 : S 0 3 = T 0 3)
    (h12 : S 1 2 = T 1 2) (h13 : S 1 3 = T 1 3) (h23 : S 2 3 = T 2 3) :
    S = T := by
  have hs (i j : Fin 4) : S j i = -S i j := congrFun (congrFun hS i) j
  have ht (i j : Fin 4) : T j i = -T i j := congrFun (congrFun hT i) j
  have ds (i : Fin 4) : S i i = 0 := CharZero.eq_neg_self_iff.mp (hs i i)
  have dt (i : Fin 4) : T i i = 0 := CharZero.eq_neg_self_iff.mp (ht i i)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.reduceFinMk, ds, dt, hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3,
      hs 2 3, ht 0 1, ht 0 2, ht 0 3, ht 1 2, ht 1 3, ht 2 3,
      h01, h02, h03, h12, h13, h23]

/-- Evaluation at a matrix entry is linear in the family parameter. -/
def entry {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F : V →ₗ[ℂ] AssemblyMatrix) (i j : Fin 4) : V →ₗ[ℂ] ℂ where
  toFun x := F x i j
  map_add' x y := by simp
  map_smul' c x := by simp

/-- The rank-one 2×2 chart: the cross block of a family with entry `(2,3)`
zero has a fixed row or a fixed column direction. -/
theorem chart_pivot {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F : V →ₗ[ℂ] AssemblyMatrix)
    (hsk : ∀ x, (F x).transpose = -F x)
    (hpf : ∀ x, assemblyPfaffian (F x) = 0)
    (h23 : ∀ x, F x 2 3 = 0) (x₀ : V) (hx₀ : F x₀ 0 2 ≠ 0) :
    Alternative F := by
  let a := entry F 0 2
  let b := entry F 0 3
  let c := entry F 1 2
  let d := entry F 1 3
  let s := a x₀
  have hs : s ≠ 0 := hx₀
  have hd (x : V) : a x * d x - b x * c x = 0 := by
    have hp := hpf x
    change F x 0 1 * F x 2 3 - F x 0 2 * F x 1 3 + F x 0 3 * F x 1 2 = 0 at hp
    rw [h23 x] at hp
    change F x 0 2 * F x 1 3 - F x 0 3 * F x 1 2 = 0
    linear_combination -hp
  have hp (x : V) : s * d x + a x * d x₀ - b x₀ * c x - b x * c x₀ = 0 := by
    have hh := hd (x₀ + x)
    simp only [map_add] at hh
    linear_combination hh - hd x₀ - hd x
  let f : V →ₗ[ℂ] ℂ := s • b - b x₀ • a
  let g : V →ₗ[ℂ] ℂ := s • c - c x₀ • a
  have hfg (x : V) : f x * g x = 0 := by
    change (s * b x - b x₀ * a x) * (s * c x - c x₀ * a x) = 0
    linear_combination s * a x * hp x - s ^ 2 * hd x - (a x) ^ 2 * hd x₀
  rcases linear_product_dichotomy f g hfg with hf | hg
  · right
    refine ⟨![0, 0, -b x₀, s], ?_, ?_⟩
    · intro hz
      exact hs (congrFun hz 3)
    · intro x
      have hb : s * b x - b x₀ * a x = 0 := LinearMap.congr_fun hf x
      have he : s * d x = b x₀ * c x := by
        apply mul_left_cancel₀ hs
        linear_combination s * hp x + c x₀ * hb - a x * hd x₀
      have ht (i j : Fin 4) : F x j i = -F x i j := congrFun (congrFun (hsk x) i) j
      have hz (i : Fin 4) : F x i i = 0 := CharZero.eq_neg_self_iff.mp (ht i i)
      ext i
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hz, ht 2 3, h23,
          ← show a x = F x 0 2 from rfl, ← show b x = F x 0 3 from rfl,
          ← show c x = F x 1 2 from rfl, ← show d x = F x 1 3 from rfl] <;>
        first | linear_combination hb | linear_combination he
  · left
    refine ⟨![s, c x₀, 0, 0], ?_, ?_⟩
    · intro hz
      exact hs (congrFun hz 0)
    · intro x
      have hc : s * c x - c x₀ * a x = 0 := LinearMap.congr_fun hg x
      have he : s * d x = c x₀ * b x := by
        apply mul_left_cancel₀ hs
        linear_combination s * hp x + b x₀ * hc - a x * hd x₀
      dsimp [a, b, c, d, entry] at hc he
      refine ⟨![0, F x 0 1 / s, a x / s, b x / s], ?_⟩
      apply skew_ext _ _ (hsk x) (wedge_transpose _ _)
      all_goals simp [wedge, a, b, c, entry, h23]
      all_goals field_simp
      all_goals first | linear_combination hc | linear_combination he

/-- Both alternatives descend through an invertible change of coordinates. -/
theorem alternative_of_congruence {ι : Type*} (F : ι → AssemblyMatrix)
    (P : AssemblyMatrix) (hP : IsUnit P)
    (h : Alternative (fun x ↦ congruence P (F x))) : Alternative F := by
  have hPt : IsUnit P.transpose := (Matrix.isUnit_transpose P).mpr hP
  have hinj : Function.Injective (congruence P) := by
    intro S T he
    exact hPt.mul_left_cancel (hP.mul_right_cancel he)
  rcases h with ⟨u, hu, hf⟩ | ⟨k, hk, hf⟩
  · obtain ⟨u', hu'⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hPt u
    left
    refine ⟨u', ?_, ?_⟩
    · intro hz
      exact hu (by simpa [hz] using hu'.symm)
    · intro x
      obtain ⟨v, hv⟩ := hf x
      obtain ⟨v', hv'⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hPt v
      refine ⟨v', hinj ?_⟩
      rw [congruence_wedge, hu', hv']
      exact hv
  · right
    refine ⟨P.mulVec k, ?_, ?_⟩
    · intro hz
      apply hk
      apply Matrix.mulVec_injective_iff_isUnit.mpr hP
      simpa using hz
    · intro x
      apply (Matrix.mulVec_injective_iff_isUnit.mpr hPt :
        Function.Injective P.transpose.mulVec)
      rw [Matrix.mulVec_zero]
      have hh : (P.transpose * F x * P).mulVec k = 0 := hf x
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hh
      exact hh

/-- A simultaneous permutation of the indices, linear in the family parameter. -/
def reindex {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F : V →ₗ[ℂ] AssemblyMatrix) (e : Fin 4 ≃ Fin 4) : V →ₗ[ℂ] AssemblyMatrix where
  toFun x := (F x).submatrix e e
  map_add' x y := by ext i j; simp
  map_smul' c x := by ext i j; simp

theorem alternative_of_reindex {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F : V →ₗ[ℂ] AssemblyMatrix) (e : Fin 4 ≃ Fin 4)
    (h : Alternative (reindex F e)) : Alternative F := by
  rcases h with ⟨u, hu, hf⟩ | ⟨k, hk, hf⟩
  · left
    refine ⟨u ∘ e.symm, ?_, ?_⟩
    · intro hz
      apply hu
      ext i
      simpa using congrFun hz (e i)
    · intro x
      obtain ⟨v, hv⟩ := hf x
      refine ⟨v ∘ e.symm, ?_⟩
      ext i j
      simpa [reindex, wedge] using congrFun (congrFun hv (e.symm i)) (e.symm j)
  · right
    refine ⟨k ∘ e.symm, ?_, ?_⟩
    · intro hz
      apply hk
      ext i
      simpa using congrFun hz (e i)
    · intro x
      have hh := hf x
      change ((F x).submatrix e e).mulVec k = 0 at hh
      rw [Matrix.submatrix_mulVec_equiv] at hh
      ext i
      simpa using congrFun hh (e.symm i)

theorem chart_pivot_reindex {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F : V →ₗ[ℂ] AssemblyMatrix)
    (hsk : ∀ x, (F x).transpose = -F x)
    (hpf : ∀ x, assemblyPfaffian (F x) = 0)
    (e : Fin 4 ≃ Fin 4) (h23 : ∀ x, F x (e 2) (e 3) = 0)
    (x₀ : V) (hx₀ : F x₀ (e 0) (e 2) ≠ 0) : Alternative F := by
  apply alternative_of_reindex F e
  apply chart_pivot (reindex F e) ?_ ?_ h23 x₀ hx₀
  · intro x
    ext i j
    exact congrFun (congrFun (hsk x) (e i)) (e j)
  · intro x
    exact pfaffian_zero_submatrix _ (hsk x) (hpf x) e

/-- No cross-block pivot is assumed: all four possibilities, and the family
supported on a single coordinate plane, are included. -/
theorem chart {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F : V →ₗ[ℂ] AssemblyMatrix)
    (hsk : ∀ x, (F x).transpose = -F x)
    (hpf : ∀ x, assemblyPfaffian (F x) = 0)
    (h23 : ∀ x, F x 2 3 = 0) : Alternative F := by
  classical
  by_cases ha : ∃ x, F x 0 2 ≠ 0
  · obtain ⟨x, hx⟩ := ha
    exact chart_pivot F hsk hpf h23 x hx
  push Not at ha
  by_cases hb : ∃ x, F x 0 3 ≠ 0
  · obtain ⟨x, hx⟩ := hb
    apply chart_pivot_reindex F hsk hpf (Equiv.swap 2 3) ?_ x ?_
    · intro y
      have ht := congrFun (congrFun (hsk y) 2) 3
      simpa [Equiv.swap_apply_def, h23 y] using ht
    · simpa [Equiv.swap_apply_def] using hx
  push Not at hb
  by_cases hc : ∃ x, F x 1 2 ≠ 0
  · obtain ⟨x, hx⟩ := hc
    apply chart_pivot_reindex F hsk hpf (Equiv.swap 0 1) ?_ x ?_
    · simpa [Equiv.swap_apply_def] using h23
    · simpa [Equiv.swap_apply_def] using hx
  push Not at hc
  by_cases hd : ∃ x, F x 1 3 ≠ 0
  · obtain ⟨x, hx⟩ := hd
    apply chart_pivot_reindex F hsk hpf ((Equiv.swap 0 1).trans (Equiv.swap 2 3)) ?_ x ?_
    · intro y
      have ht := congrFun (congrFun (hsk y) 2) 3
      simpa [Equiv.swap_apply_def, h23 y] using ht
    · simpa [Equiv.swap_apply_def] using hx
  push Not at hd
  left
  refine ⟨![1, 0, 0, 0], ?_, ?_⟩
  · intro hz
    have hh := congrFun hz 0
    norm_num at hh
  · intro x
    refine ⟨![0, F x 0 1, 0, 0], ?_⟩
    apply skew_ext _ _ (hsk x) (wedge_transpose _ _)
    all_goals simp [wedge, ha, hb, hc, hd, h23]

/-- An elementary change of coordinates with determinant one. -/
def shear (a b c d : ℂ) : AssemblyMatrix :=
  !![1, 0, a, b; 0, 1, c, d; 0, 0, 1, 0; 0, 0, 0, 1]

theorem shear_isUnit (a b c d : ℂ) : IsUnit (shear a b c d) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  have ht : (shear a b c d).IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [shear]
  rw [Matrix.det_of_isUpperTriangular ht]
  norm_num [shear, Fin.prod_univ_succ]

/-- A nonzero entry provides an exact elementary normalization. The divisions
are only by the explicitly nonzero pivot. -/
theorem shear_normalize (S : AssemblyMatrix) (hsk : S.transpose = -S)
    (hpf : assemblyPfaffian S = 0) (hs : S 0 1 ≠ 0) :
    congruence (shear (S 1 2 / S 0 1) (S 1 3 / S 0 1)
      (-(S 0 2 / S 0 1)) (-(S 0 3 / S 0 1))) S =
        wedge ![0, S 0 1, 0, 0] ![-1, 0, 0, 0] := by
  let P := shear (S 1 2 / S 0 1) (S 1 3 / S 0 1)
    (-(S 0 2 / S 0 1)) (-(S 0 3 / S 0 1))
  have ht (i j : Fin 4) : S j i = -S i j := congrFun (congrFun hsk i) j
  have hd (i : Fin 4) : S i i = 0 := CharZero.eq_neg_self_iff.mp (ht i i)
  have hu : P.transpose.mulVec (fun i ↦ S 0 i) = ![0, S 0 1, 0, 0] := by
    ext i
    fin_cases i <;> simp [P, shear, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hd]
    all_goals field_simp [hs]
    all_goals ring
  have hv : P.transpose.mulVec (fun i ↦ S 1 i / S 0 1) = ![-1, 0, 0, 0] := by
    ext i
    fin_cases i <;>
      simp [P, shear, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hd, ht 0 1, hs]
  calc
    congruence P S = congruence P
        (wedge (fun i ↦ S 0 i) (fun i ↦ S 1 i / S 0 1)) :=
      congrArg (congruence P) (eq_wedge_of_entry_ne_zero S hsk hpf hs)
    _ = _ := by rw [congruence_wedge, hu, hv]

theorem family_of_entry_ne_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F : V →ₗ[ℂ] AssemblyMatrix)
    (hsk : ∀ x, (F x).transpose = -F x)
    (hpf : ∀ x, assemblyPfaffian (F x) = 0)
    (x₀ : V) (hx₀ : F x₀ 0 1 ≠ 0) : Alternative F := by
  let S := F x₀
  let P := shear (S 1 2 / S 0 1) (S 1 3 / S 0 1)
    (-(S 0 2 / S 0 1)) (-(S 0 3 / S 0 1))
  let G := (congruence P).comp F
  have hGsk (x : V) : (G x).transpose = -G x :=
    congruence_skew P (F x) (hsk x)
  have hGpf (x : V) : assemblyPfaffian (G x) = 0 :=
    congruence_pfaffian_zero P (F x) (hsk x) (hpf x)
  have hn : G x₀ = wedge ![0, S 0 1, 0, 0] ![-1, 0, 0, 0] :=
    shear_normalize S (hsk x₀) (hpf x₀) hx₀
  apply alternative_of_congruence F P (shear_isUnit _ _ _ _)
  change Alternative G
  apply chart G hGsk hGpf
  intro x
  have hp : pf4Polar (G x₀) (G x) = 0 :=
    polar_eq_zero _ _ (hGpf x₀) (hGpf x) (by
      rw [← map_add]
      exact hGpf (x₀ + x))
  rw [hn] at hp
  have hh : S 0 1 * G x 2 3 = 0 := by simpa [pf4Polar, wedge] using hp
  exact (mul_eq_zero.mp hh).resolve_left hx₀

/-- A nonzero skew form has a nonzero `(0,1)` entry after a permutation. -/
theorem exists_entry_permutation (S : AssemblyMatrix) (hsk : S.transpose = -S)
    (hS : S ≠ 0) : ∃ e : Fin 4 ≃ Fin 4, S (e 0) (e 1) ≠ 0 := by
  classical
  obtain ⟨p, q, hpq⟩ : ∃ p q, S p q ≠ 0 := by
    by_contra! h
    exact hS (by ext i j; exact h i j)
  have hne : p ≠ q := by
    intro he
    subst q
    exact hpq (CharZero.eq_neg_self_iff.mp (congrFun (congrFun hsk p) p))
  let e₀ := Equiv.swap (0 : Fin 4) p
  let r := e₀.symm q
  have hr : r ≠ 0 := by
    intro he
    apply hne
    calc
      p = e₀ 0 := (Equiv.swap_apply_left 0 p).symm
      _ = e₀ r := congrArg e₀ he.symm
      _ = q := e₀.apply_symm_apply q
  let e := (Equiv.swap (1 : Fin 4) r).trans e₀
  have he₀ : e 0 = p := by
    change e₀ (Equiv.swap 1 r 0) = p
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hr)]
    exact Equiv.swap_apply_left 0 p
  have he₁ : e 1 = q := by
    change e₀ (Equiv.swap 1 r 1) = q
    rw [Equiv.swap_apply_left]
    exact e₀.apply_symm_apply q
  exact ⟨e, by simpa only [he₀, he₁] using hpq⟩

/-- A linear family of skew forms of zero Pfaffian has a common nonzero
covector factor or a common nonzero kernel vector. No dimension, injectivity,
or nonzero-member hypothesis is imposed on the parameter space. -/
theorem linear_family_dichotomy {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F : V →ₗ[ℂ] AssemblyMatrix)
    (hsk : ∀ x, (F x).transpose = -F x)
    (hpf : ∀ x, assemblyPfaffian (F x) = 0) : Alternative F := by
  classical
  by_cases hz : ∀ x, F x = 0
  · exact chart F hsk hpf (fun x ↦ by simp [hz x])
  obtain ⟨x, hx⟩ := not_forall.mp hz
  obtain ⟨e, he⟩ := exists_entry_permutation (F x) (hsk x) hx
  apply alternative_of_reindex F e
  apply family_of_entry_ne_zero (reindex F e) ?_ ?_ x he
  · intro y
    ext i j
    exact congrFun (congrFun (hsk y) (e i)) (e j)
  · intro y
    exact pfaffian_zero_submatrix _ (hsk y) (hpf y) e

/-- The same statement for a linear subspace of matrices. -/
theorem submodule_dichotomy (L : Submodule ℂ AssemblyMatrix)
    (hsk : ∀ S ∈ L, S.transpose = -S)
    (hpf : ∀ S ∈ L, assemblyPfaffian S = 0) :
    (∃ u : AssemblyVector, u ≠ 0 ∧ ∀ S ∈ L, ∃ v, S = wedge u v) ∨
      ∃ k : AssemblyVector, k ≠ 0 ∧ ∀ S ∈ L, S.mulVec k = 0 := by
  rcases linear_family_dichotomy L.subtype
      (fun S ↦ hsk S.val S.property) (fun S ↦ hpf S.val S.property) with
    ⟨u, hu, hf⟩ | ⟨k, hk, hf⟩
  · exact Or.inl ⟨u, hu, fun S hS ↦ hf ⟨S, hS⟩⟩
  · exact Or.inr ⟨k, hk, fun S hS ↦ hf ⟨S, hS⟩⟩

/-- The common witnesses are uniform over all symmetrizers, including singular
ones. Cyclicity is not needed for this purely linear-algebraic step. -/
theorem symmetrizer_family_dichotomy (M A : AssemblyMatrix)
    (hpf : ∀ ω : AssemblyMatrix, ω.transpose = ω → ω * M = M.transpose * ω →
      assemblyPfaffian (assemblySkewFor ω A) = 0) :
    (∃ u : AssemblyVector, u ≠ 0 ∧
      ∀ ω : AssemblyMatrix, ω.transpose = ω → ω * M = M.transpose * ω →
        ∃ v, assemblySkewFor ω A = wedge u v) ∨
    ∃ k : AssemblyVector, k ≠ 0 ∧
      ∀ ω : AssemblyMatrix, ω.transpose = ω → ω * M = M.transpose * ω →
        (assemblySkewFor ω A).mulVec k = 0 := by
  let W : Submodule ℂ AssemblyMatrix :=
    { carrier := {ω | ω.transpose = ω ∧ ω * M = M.transpose * ω}
      zero_mem' := by simp
      add_mem' := by
        rintro ω τ ⟨hω, hMω⟩ ⟨hτ, hMτ⟩
        exact ⟨by simp [Matrix.transpose_add, hω, hτ],
          by simp [Matrix.add_mul, Matrix.mul_add, hMω, hMτ]⟩
      smul_mem' := by
        rintro c ω ⟨hω, hMω⟩
        exact ⟨by simp [hω], by simp [hMω]⟩ }
  let F : W →ₗ[ℂ] AssemblyMatrix :=
    { toFun ω := assemblySkewFor ω.val A
      map_add' := by
        intro ω τ
        change assemblySkewFor (ω.val + τ.val) A =
          assemblySkewFor ω.val A + assemblySkewFor τ.val A
        simp only [assemblySkewFor, Matrix.add_mul, Matrix.mul_add]
        abel
      map_smul' := by
        intro c ω
        change assemblySkewFor (c • ω.val) A = c • assemblySkewFor ω.val A
        simp [assemblySkewFor, smul_sub] }
  have hFsk (ω : W) : (F ω).transpose = -F ω :=
    Ω_transpose ω.val A ω.property.1
  have hFpf (ω : W) : assemblyPfaffian (F ω) = 0 :=
    hpf ω.val ω.property.1 ω.property.2
  rcases linear_family_dichotomy F hFsk hFpf with ⟨u, hu, hf⟩ | ⟨k, hk, hf⟩
  · exact Or.inl ⟨u, hu, fun ω hω hM ↦ hf ⟨ω, hω, hM⟩⟩
  · exact Or.inr ⟨k, hk, fun ω hω hM ↦ hf ⟨ω, hω, hM⟩⟩

/-- This is the part of the component cover preceding the cyclic-ideal
classification: the common-factor branch already gives its hyperplane piece. -/
theorem hyperplane_or_common_kernel (M A : AssemblyMatrix)
    (hpf : ∀ ω : AssemblyMatrix, ω.transpose = ω → ω * M = M.transpose * ω →
      assemblyPfaffian (assemblySkewFor ω A) = 0) :
    HyperplaneComponent M A ∨
      ∃ k : AssemblyVector, k ≠ 0 ∧
        ∀ ω : AssemblyMatrix, ω.transpose = ω → ω * M = M.transpose * ω →
          (assemblySkewFor ω A).mulVec k = 0 := by
  rcases symmetrizer_family_dichotomy M A hpf with ⟨u, hu, hf⟩ | hk
  · exact Or.inl (hyperplaneComponent_of_common_factor M A u hu hf)
  · exact Or.inr hk

/-- The hypothesis appearing in `Gap_ZeroComponentCover` suffices as soon as
one nonsingular symmetrizer is supplied. The common kernel is still uniform
over singular as well as nonsingular symmetrizers. -/
theorem hyperplane_or_common_kernel_of_nonsingular (M A ω₀ : AssemblyMatrix)
    (hω₀ : ω₀.transpose = ω₀) (hdet₀ : ω₀.det ≠ 0)
    (hM₀ : ω₀ * M = M.transpose * ω₀)
    (hpf : ∀ ω : AssemblyMatrix, ω.transpose = ω → ω.det ≠ 0 →
      ω * M = M.transpose * ω → assemblyPfaffian (assemblySkewFor ω A) = 0) :
    HyperplaneComponent M A ∨
      ∃ k : AssemblyVector, k ≠ 0 ∧
        ∀ ω : AssemblyMatrix, ω.transpose = ω → ω * M = M.transpose * ω →
          (assemblySkewFor ω A).mulVec k = 0 :=
  hyperplane_or_common_kernel M A
    (pfaffian_zero_of_nonsingular M A ω₀ hω₀ hdet₀ hM₀ hpf)

end Maxrank444.Step1Closure.ZeroFamilyDichotomy
