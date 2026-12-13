module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Basic.Complex.Basic

/-!
# The product-plane lemma for moving roots

The algebraic step after (11) in §5 of `step1_omega_pfaffian.md`.
The finite-ideal argument works without reducedness or separability.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.MovingProductEigenline

open Polynomial Module

variable {F : Type*} [Field F]

/-- A nonzero one-variable polynomial quotient has only finitely many ideals.
The injection records the monic generator of the inverse image ideal. -/
theorem finite_ideals (m : F[X]) (hm : m ≠ 0) : Finite (Ideal (AdjoinRoot m)) := by
  classical
  let pre (I : Ideal (AdjoinRoot m)) := I.comap (AdjoinRoot.mk m)
  let g (I : Ideal (AdjoinRoot m)) := Submodule.IsPrincipal.generator (pre I)
  have hd (I) : g I ∣ m := by
    apply (Submodule.IsPrincipal.mem_iff_generator_dvd (pre I)).mp
    change AdjoinRoot.mk m m ∈ I
    rw [AdjoinRoot.mk_self]
    exact I.zero_mem
  have hg (I) : g I ≠ 0 := ne_zero_of_dvd_ne_zero hm (hd I)
  let f : Ideal (AdjoinRoot m) → {p : F[X] // p.Monic ∧ p ∣ m} :=
    fun I ↦ ⟨normalize (g I), monic_normalize (hg I),
      (normalize_associated (g I)).dvd_iff_dvd_left.mpr (hd I)⟩
  let := Polynomial.fintypeSubtypeMonicDvd m hm
  apply Finite.of_injective f
  intro I J h
  apply Ideal.comap_injective_of_surjective (AdjoinRoot.mk m) AdjoinRoot.mk_surjective
  have hn : normalize (g I) = normalize (g J) := congrArg Subtype.val h
  have ha : Associated (g I) (g J) :=
    (normalize_associated (g I)).symm.trans
      (hn ▸ normalize_associated (g J))
  exact (Ideal.span_singleton_generator (pre I)).symm.trans
    ((Ideal.span_singleton_eq_span_singleton.mpr ha).trans
      (Ideal.span_singleton_generator (pre J)))

section Algebra

variable {A : Type*} [CommRing A] [Algebra F A]

/-- A subspace covered by finitely many subspaces lies in one of them. -/
theorem le_one_of_finite_cover [Infinite F] {ι : Type*} [Finite ι]
    (U : Submodule F A) (P : ι → Submodule F A)
    (hcover : ∀ u ∈ U, ∃ i, u ∈ P i) : ∃ i, U ≤ P i := by
  by_contra! h
  have hp (i) : (P i).comap U.subtype ≠ ⊤ := by
    intro he
    apply h i
    intro u hu
    exact (show (⟨u, hu⟩ : U) ∈ (P i).comap U.subtype from
      he ▸ Submodule.mem_top)
  obtain ⟨u, hu⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun i ↦ (P i).comap U.subtype) hp
  obtain ⟨i, hi⟩ := hcover u u.property
  exact hu i hi

/-- Multiplying an arbitrary subspace by an ideal gives an ideal. -/
def productIdeal (K : Submodule F A) (I : Ideal A) : Ideal A where
  carrier := K * I.restrictScalars F
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  smul_mem' r x hx := by
    change r * x ∈ K * I.restrictScalars F
    refine Submodule.mul_induction_on hx (fun k hk u hu ↦ ?_) (fun x y ihx ihy ↦ ?_)
    · rw [mul_left_comm]
      exact Submodule.mul_mem_mul hk (I.mul_mem_left r hu)
    · rw [mul_add]
      exact Submodule.add_mem _ ihx ihy

@[simp] theorem productIdeal_restrictScalars (K : Submodule F A) (I : Ideal A) :
    (productIdeal K I).restrictScalars F = K * I.restrictScalars F := rfl

variable [FiniteDimensional F A]

/-- Rank-nullity on a subspace, expressed in the ambient space. -/
theorem finrank_map_add_inf_ker (f : A →ₗ[F] A) (K : Submodule F A) :
    finrank F (K.map f) + finrank F (K ⊓ f.ker : Submodule F A) = finrank F K := by
  have h := f.rank_map_add_rank_inf_ker K
  repeat rw [← finrank_eq_rank] at h
  exact_mod_cast h

/-- If all elements of a plane generate ideals of dimension at most two,
the plane itself is an ideal. Finiteness excludes switching between ideals. -/
theorem plane_is_ideal_of_mul_rank_le_two [Infinite F] [Finite (Ideal A)]
    (U : Submodule F A) (hU : finrank F U = 2)
    (hsmall : ∀ u ∈ U, finrank F (LinearMap.range (LinearMap.mul F A u)) ≤ 2) :
    ∃ I : Ideal A, I.restrictScalars F = U := by
  let S := {I : Ideal A // finrank F (I.restrictScalars F) ≤ 2}
  have hcover : ∀ u ∈ U, ∃ I : S, u ∈ I.val.restrictScalars F := by
    intro u hu
    refine ⟨⟨Ideal.span {u}, ?_⟩, ?_⟩
    · rw [← Ideal.range_mul A (R := F)]
      exact hsmall u hu
    · exact Ideal.subset_span (Set.mem_singleton u)
  obtain ⟨I, hi⟩ := le_one_of_finite_cover U (fun I : S ↦ I.val.restrictScalars F) hcover
  exact ⟨I.val, (Submodule.eq_of_le_of_finrank_le hi (by rw [hU]; exact I.property)).symm⟩

/-- A product of dimension at most one prevents a plane from containing
an element whose multiplication map has rank four. -/
theorem mul_rank_le_three (hA : finrank F A = 4)
    (K U : Submodule F A) (hK : finrank F K = 2)
    (hprod : finrank F (K * U) ≤ 1) (u : A) (hu : u ∈ U) :
    finrank F (LinearMap.range (LinearMap.mul F A u)) ≤ 3 := by
  let f := LinearMap.mul F A u
  have hmap : K.map f ≤ K * U := by
    rintro y ⟨k, hk, rfl⟩
    change u * k ∈ K * U
    exact (mul_comm k u) ▸ (Submodule.mul_mem_mul hk hu)
  have hr := (Submodule.finrank_mono hmap).trans hprod
  have hn := finrank_map_add_inf_ker f K
  have hi := Submodule.finrank_mono (show K ⊓ f.ker ≤ f.ker from inf_le_right)
  have hall := f.finrank_range_add_finrank_ker
  change finrank F f.range ≤ 3
  omega

/-- The finite-ideal shortcut supplies a rank-three multiplier in `U`. -/
theorem exists_mul_rank_three [Infinite F] [Finite (Ideal A)]
    (hA : finrank F A = 4) (K U : Submodule F A)
    (hK : finrank F K = 2) (hU : finrank F U = 2)
    (hprod : finrank F (K * U) ≤ 1)
    (hnot : ¬ ∃ I : Ideal A, I.restrictScalars F = K * U) :
    ∃ u ∈ U, finrank F (LinearMap.range (LinearMap.mul F A u)) = 3 := by
  by_contra! hn
  have hsmall (u : A) (hu : u ∈ U) :
      finrank F (LinearMap.range (LinearMap.mul F A u)) ≤ 2 := by
    have hle := mul_rank_le_three hA K U hK hprod u hu
    have hne := hn u hu
    omega
  obtain ⟨I, hI⟩ := plane_is_ideal_of_mul_rank_le_two U hU hsmall
  exact hnot ⟨productIdeal K I, by rw [productIdeal_restrictScalars, hI]⟩

/-- Rank-nullity forces the entire one-dimensional kernel into the plane. -/
theorem rank_three_kernel_line (hA : finrank F A = 4) (f : A →ₗ[F] A)
    (K : Submodule F A) (hK : finrank F K = 2)
    (hrank : finrank F f.range = 3) (himage : finrank F (K.map f) ≤ 1) :
    finrank F f.ker = 1 ∧ f.ker ≤ K := by
  have hker : finrank F f.ker = 1 := by
    have := f.finrank_range_add_finrank_ker
    omega
  have hn := finrank_map_add_inf_ker f K
  have he : (K ⊓ f.ker : Submodule F A) = f.ker :=
    Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
  refine ⟨hker, fun x hx ↦ ?_⟩
  have hx' : x ∈ K ⊓ f.ker := he.symm ▸ hx
  exact hx'.1

/-- The kernel line of a rank-three multiplication map is an eigenline
for multiplication by every element of the commutative algebra. -/
theorem eigenvector_of_mul_rank_three (hA : finrank F A = 4)
    (K U : Submodule F A) (hK : finrank F K = 2)
    (hprod : finrank F (K * U) ≤ 1) (u : A) (hu : u ∈ U)
    (hrank : finrank F (LinearMap.range (LinearMap.mul F A u)) = 3) (z : A) :
    ∃ (μ : F) (v : A), v ∈ K ∧ v ≠ 0 ∧ z * v = μ • v := by
  let f := LinearMap.mul F A u
  have hmap : K.map f ≤ K * U := by
    rintro y ⟨k, hk, rfl⟩
    change u * k ∈ K * U
    exact (mul_comm k u) ▸ (Submodule.mul_mem_mul hk hu)
  obtain ⟨hdim, hle⟩ := rank_three_kernel_line hA f K hK hrank
    ((Submodule.finrank_mono hmap).trans hprod)
  obtain ⟨v, hv, hv₀⟩ := f.ker.ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp hdim.ge)
  have hz : z * v ∈ f.ker := by
    change u * (z * v) = 0
    rw [mul_left_comm u z v, show u * v = 0 from hv, mul_zero]
  obtain ⟨μ, hμ⟩ := exists_smul_eq_of_finrank_eq_one hdim
    (x := (⟨v, hv⟩ : f.ker))
    (by intro he; exact hv₀ (congrArg Subtype.val he)) (⟨z * v, hz⟩ : f.ker)
  exact ⟨μ, v, hle hv, hv₀, (congrArg Subtype.val hμ).symm⟩

/-- Product planes with a nonideal product line contain an eigenvector
for each multiplication operator. -/
theorem eigenvector_of_product_not_ideal [Infinite F] [Finite (Ideal A)]
    (hA : finrank F A = 4) (K U : Submodule F A)
    (hK : finrank F K = 2) (hU : finrank F U = 2)
    (hprod : finrank F (K * U) ≤ 1)
    (hnot : ¬ ∃ I : Ideal A, I.restrictScalars F = K * U) (z : A) :
    ∃ (μ : F) (v : A), v ∈ K ∧ v ≠ 0 ∧ z * v = μ • v := by
  obtain ⟨u, hu, hrank⟩ := exists_mul_rank_three hA K U hK hU hprod hnot
  exact eigenvector_of_mul_rank_three hA K U hK hprod u hu hrank z

end Algebra

/-- The algebra lemma after (11) in §5: two planes in a complex quartic
cyclic algebra whose product is a nonideal line force an eigenvector of
multiplication by `z` in `K`. Here submodule multiplication is the span
of the pairwise products. No squarefreeness assumption is imposed on `m`. -/
theorem quartic_product_contains_eigenvector (m : ℂ[X]) (hm : m.Monic)
    (hdegree : m.natDegree = 4) (K U : Submodule ℂ (AdjoinRoot m))
    (hK : finrank ℂ K = 2) (hU : finrank ℂ U = 2)
    (hprod : finrank ℂ (K * U) = 1)
    (hnot : ¬ ∃ I : Ideal (AdjoinRoot m), I.restrictScalars ℂ = K * U) :
    ∃ (μ : ℂ) (v : AdjoinRoot m),
      v ∈ K ∧ v ≠ 0 ∧ AdjoinRoot.root m * v = μ • v := by
  let := hm.finite_adjoinRoot
  let := finite_ideals m hm.ne_zero
  have hdim : finrank ℂ (AdjoinRoot m) = 4 :=
    (AdjoinRoot.powerBasis hm.ne_zero).finrank.trans hdegree
  exact eigenvector_of_product_not_ideal hdim K U hK hU hprod.le hnot
    (AdjoinRoot.root m)

end Maxrank444.MovingProductEigenline
