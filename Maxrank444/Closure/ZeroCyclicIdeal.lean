module

public import Maxrank444.Closure.ZeroComponentCover

/-!
# Cyclic ideals in the common skew-kernel branch

The algebraic kernel argument of §2.2 of `step1_omega_pfaffian.md`,
checked in `step1_audit_partA.md`. An exact multiplication correction is
provided on the generator chart. The full two-dimensional case factors
the skew family through `Ann(k)⁎` and uses two forms with a common kernel,
so it needs no genericity or density hypothesis.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step1Closure.ZeroCyclicIdeal

open scoped BigOperators Matrix

section Algebra

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

/-- Subtracting multiplication by `A 1` normalizes the common-kernel
identity to a map into `Ann(k)` which kills `k`. -/
theorem normalized_kernel (A : R →ₗ[K] R) (k : R)
    (hk : ∀ y, k * A y = y * A k) :
    (A - LinearMap.mulLeft K (A 1)) k = 0 ∧
      ∀ y, k * (A - LinearMap.mulLeft K (A 1)) y = 0 := by
  have he : A k = k * A 1 := by simpa using (hk 1).symm
  constructor
  · simp [he, mul_comm]
  · intro y
    change k * (A y - A 1 * y) = 0
    rw [mul_sub, hk y, he]
    ring

/-- Rank-nullity computes the annihilator dimension without any reducedness
assumption on the cyclic algebra. -/
theorem annihilator_finrank [FiniteDimensional K R] (k : R) :
    Module.finrank K (LinearMap.range (LinearMap.mulLeft K k)) +
      Module.finrank K (LinearMap.ker (LinearMap.mulLeft K k)) =
        Module.finrank K R :=
  (LinearMap.mulLeft K k).finrank_range_add_finrank_ker

/-- A generator of a plane ideal cannot span a nonzero ideal line.
This is the obstruction used in the `dim(kR) = 2` argument. -/
theorem generator_line_contains_no_ideal [FiniteDimensional K R] (w h : R)
    (hd : Module.finrank K (LinearMap.range (LinearMap.mulLeft K w)) = 2)
    (hh : ∀ y, h * y ∈ Submodule.span K {w}) : h = 0 := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hh 1)
  have he : h = c • w := by simpa using hc.symm
  by_cases hz : c = 0
  · simp [hz] at he
    exact he
  have hle : LinearMap.range (LinearMap.mulLeft K w) ≤ Submodule.span K {w} := by
    rintro x ⟨y, rfl⟩
    have hm := hh y
    rw [he, smul_mul_assoc] at hm
    have hin := (Submodule.span K {w}).smul_mem c⁻¹ hm
    simpa [smul_smul, inv_mul_cancel₀ hz] using hin
  have hd' := Submodule.finrank_mono hle
  have hl : Module.finrank K (Submodule.span K {w}) ≤ 1 := by
    simpa using (finrank_span_le_card ({w} : Set R))
  omega

/-- Multiplication followed by a row, with its multiplier restricted to a
specified subspace. -/
def multiplicationRows (J : Submodule K R) (ℓ : R →ₗ[K] K) :
    J →ₗ[K] (R →ₗ[K] K) where
  toFun h := ℓ.comp (LinearMap.mulLeft K h.val)
  map_add' h h' := by ext y; simp [add_mul]
  map_smul' c h := by ext y; simp

@[simp] theorem multiplicationRows_apply (J : Submodule K R)
    (ℓ : R →ₗ[K] K) (h : J) (y : R) :
    multiplicationRows J ℓ h y = ℓ (h.val * y) := rfl

/-- The injectivity step in §2.2. The intersection of `ker ℓ` with
`Ann(k)` is the line of a generator of a plane ideal. -/
theorem multiplicationRows_injective [FiniteDimensional K R] (k w : R)
    (ℓ : R →ₗ[K] K)
    (hd : Module.finrank K (LinearMap.range (LinearMap.mulLeft K w)) = 2)
    (hline : ∀ x, k * x = 0 → ℓ x = 0 → x ∈ Submodule.span K {w}) :
    Function.Injective (multiplicationRows (LinearMap.ker (LinearMap.mulLeft K k)) ℓ) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro h hh
  apply Subtype.ext
  apply generator_line_contains_no_ideal w h.val hd
  intro y
  apply hline
  · rw [← mul_assoc, show k * h.val = 0 from h.property, zero_mul]
  · exact congrArg (fun f : R →ₗ[K] K ↦ f y) hh

/-- The injective map in the plane-ideal case is onto the rows annihilating
`kR`: both spaces have dimension two. -/
theorem exists_multiplication_row [FiniteDimensional K R] (k w : R)
    (ℓ f : R →ₗ[K] K) (hdR : Module.finrank K R = 4)
    (hdk : Module.finrank K (LinearMap.range (LinearMap.mulLeft K k)) = 2)
    (hdw : Module.finrank K (LinearMap.range (LinearMap.mulLeft K w)) = 2)
    (hline : ∀ x, k * x = 0 → ℓ x = 0 → x ∈ Submodule.span K {w})
    (hf : ∀ y, f (k * y) = 0) :
    ∃ h : R, k * h = 0 ∧ ∀ y, ℓ (h * y) = f y := by
  let J := LinearMap.ker (LinearMap.mulLeft K k)
  let I := LinearMap.range (LinearMap.mulLeft K k)
  have hrows (h : J) : multiplicationRows J ℓ h ∈ I.dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro x ⟨y, rfl⟩
    change ℓ (h.val * (k * y)) = 0
    have he : h.val * (k * y) = (k * h.val) * y := by ring
    rw [he, show k * h.val = 0 from h.property, zero_mul, map_zero]
  let F := multiplicationRows J ℓ
  have hinj : Function.Injective F := multiplicationRows_injective k w ℓ hdw hline
  have hdim : Module.finrank K J = Module.finrank K I.dualAnnihilator := by
    have h₁ := annihilator_finrank (K := K) k
    have h₂ := Subspace.finrank_add_finrank_dualAnnihilator_eq I
    change Module.finrank K I + Module.finrank K J = _ at h₁
    change Module.finrank K I = 2 at hdk
    omega
  have hrange : F.range = I.dualAnnihilator := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro g ⟨h, rfl⟩
      exact hrows h
    · exact (LinearMap.finrank_range_of_inj hinj).trans hdim
  have hfm : f ∈ I.dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro x ⟨y, rfl⟩
    exact hf y
  obtain ⟨h, hh⟩ := hrange.symm ▸ hfm
  exact ⟨h.val, h.property, fun y ↦ congrArg (fun g : R →ₗ[K] K ↦ g y) hh⟩

/-- A row on the ambient algebra can cut a prescribed line out of a plane.
Thus the row required in the plane-ideal argument is constructed, not assumed. -/
theorem exists_row_cutting_plane [FiniteDimensional K R]
    (J : Submodule K R) (hdJ : Module.finrank K J = 2)
    (w : R) (hw : w ∈ J) (hw0 : w ≠ 0) :
    ∃ ℓ : R →ₗ[K] K, ℓ w = 0 ∧
      ∀ x ∈ J, ℓ x = 0 → x ∈ Submodule.span K {w} := by
  let v : J := ⟨w, hw⟩
  have hv : v ≠ 0 := fun h ↦ hw0 (congrArg Subtype.val h)
  let S : Submodule K J := Submodule.span K {v}
  have hdS : Module.finrank K S = 1 := finrank_span_singleton hv
  have hS : S ≠ ⊤ := by
    intro he
    have hd := congrArg (fun T : Submodule K J ↦ Module.finrank K T) he
    rw [hdS, finrank_top, hdJ] at hd
    omega
  have hann : S.dualAnnihilator ≠ ⊥ := by simpa using hS
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hann
  have hfv : f v = 0 := (Submodule.mem_dualAnnihilator f).mp hf v
    (Submodule.mem_span_singleton_self v)
  have hker : S = f.ker := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr hfv
    · have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hf0
      omega
  refine ⟨Subspace.dualLift J f, ?_, ?_⟩
  · exact (Subspace.dualLift_of_mem hw).trans hfv
  · intro x hx hℓ
    have hfx : f (⟨x, hx⟩ : J) = 0 := (Subspace.dualLift_of_mem hx).symm.trans hℓ
    have hxS : (⟨x, hx⟩ : J) ∈ S := hker.symm ▸ hfx
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hxS
    exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩

/-- The exact correction on the open part of the `dim(kR) = 2` case.
Here `w` generates `Ann(k)` and `D(kR)` lies on its line. The conclusion
is stronger than a rank bound: it specifies the line containing the residual.
No genericity or closure operation occurs in this statement. -/
theorem planeIdeal_exact_correction [FiniteDimensional K R]
    (k w : R) (D : R →ₗ[K] R) (hdR : Module.finrank K R = 4)
    (hdk : Module.finrank K (LinearMap.range (LinearMap.mulLeft K k)) = 2)
    (hw : LinearMap.range (LinearMap.mulLeft K w) =
      LinearMap.ker (LinearMap.mulLeft K k))
    (hD : ∀ y, k * D y = 0)
    (hDI : ∀ y, D (k * y) ∈ Submodule.span K {w}) :
    ∃ h : R, k * h = 0 ∧
      LinearMap.range (D - LinearMap.mulLeft K h) ≤ Submodule.span K {w} := by
  let J := LinearMap.ker (LinearMap.mulLeft K k)
  have hdJ : Module.finrank K J = 2 := by
    have hd := annihilator_finrank (K := K) k
    change Module.finrank K _ + Module.finrank K J = _ at hd
    omega
  have hdw : Module.finrank K (LinearMap.range (LinearMap.mulLeft K w)) = 2 := by
    rw [hw]
    exact hdJ
  have hw0 : w ≠ 0 := by
    intro hz
    rw [hz, LinearMap.mulLeft_zero_eq_zero, LinearMap.range_zero, finrank_bot] at hdw
    omega
  have hwJ : w ∈ J := by
    change w ∈ LinearMap.ker (LinearMap.mulLeft K k)
    rw [← hw]
    exact ⟨1, by simp⟩
  obtain ⟨ℓ, hℓw, hℓ⟩ := exists_row_cutting_plane J hdJ w hwJ hw0
  have hf (y : R) : (ℓ.comp D) (k * y) = 0 := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hDI y)
    change ℓ (D (k * y)) = 0
    rw [← hc, map_smul, hℓw, smul_zero]
  obtain ⟨h, hkh, hh⟩ := exists_multiplication_row k w ℓ (ℓ.comp D) hdR hdk hdw
    (fun x hx ↦ hℓ x hx) hf
  refine ⟨h, hkh, ?_⟩
  rintro x ⟨y, rfl⟩
  apply hℓ
  · change k * (D y - h * y) = 0
    rw [mul_sub, hD y, ← mul_assoc, hkh, zero_mul, sub_self]
  · change ℓ (D y - h * y) = 0
    rw [map_sub, hh y, LinearMap.comp_apply, sub_self]

/-- The large-principal-ideal cases need only rank-nullity, not a choice of
generator for the annihilator. -/
theorem normalized_rank_le_one_of_large_ideal [FiniteDimensional K R]
    (A : R →ₗ[K] R) (k : R) (hdR : Module.finrank K R = 4)
    (hdk : 3 ≤ Module.finrank K (LinearMap.range (LinearMap.mulLeft K k)))
    (hk : ∀ y, k * A y = y * A k) :
    Module.finrank K (LinearMap.range (A - LinearMap.mulLeft K (A 1))) ≤ 1 := by
  have hle : LinearMap.range (A - LinearMap.mulLeft K (A 1)) ≤
      LinearMap.ker (LinearMap.mulLeft K k) := by
    rintro y ⟨x, rfl⟩
    exact (normalized_kernel A k hk).2 x
  have hr := Submodule.finrank_mono hle
  have hd := annihilator_finrank (K := K) k
  omega

/-- A nonzero generator of a one-dimensional principal ideal is an
eigenvector of every multiplication map. -/
theorem eigenvector_of_ideal_line [FiniteDimensional K R] (k : R) (hk : k ≠ 0)
    (hd : Module.finrank K (LinearMap.range (LinearMap.mulLeft K k)) = 1)
    (z : R) : ∃ c : K, z * k = c • k := by
  let I := LinearMap.range (LinearMap.mulLeft K k)
  have hkI : k ∈ I := ⟨1, by simp⟩
  have hzI : z * k ∈ I := ⟨z, mul_comm k z⟩
  have hkn : (⟨k, hkI⟩ : I) ≠ 0 := fun h ↦ hk (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hd hkn (⟨z * k, hzI⟩ : I)
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-- The small-principal-ideal case gives the simultaneous eigenline which
indexes the linear pieces of `Gap_ZeroComponentCover`. -/
theorem common_eigenline_of_ideal_line [FiniteDimensional K R]
    (A : R →ₗ[K] R) (z k : R) (hk0 : k ≠ 0)
    (hd : Module.finrank K (LinearMap.range (LinearMap.mulLeft K k)) = 1)
    (hk : ∀ y, k * A y = y * A k) :
    ∃ μ a : K, z * k = μ • k ∧ A k = a • k := by
  obtain ⟨μ, hμ⟩ := eigenvector_of_ideal_line k hk0 hd z
  obtain ⟨a, ha⟩ := eigenvector_of_ideal_line k hk0 hd (A 1)
  refine ⟨μ, a, hμ, ?_⟩
  calc
    A k = k * A 1 := by simpa using (hk 1).symm
    _ = A 1 * k := mul_comm _ _
    _ = a • k := ha

/-- The scalar skew family in the cyclic algebra, linear in the functional.
Forms are recorded by their values; no basis or symmetrizer is chosen. -/
def productSkewRows (A : R →ₗ[K] R) :
    (R →ₗ[K] K) →ₗ[K] (R → R → K) where
  toFun φ x y := φ (x * A y - y * A x)
  map_add' φ ψ := by ext x y; simp
  map_smul' c φ := by ext x y; simp

@[simp] theorem productSkewRows_apply (A : R →ₗ[K] R) (φ : R →ₗ[K] K) (x y : R) :
    productSkewRows A φ x y = φ (x * A y - y * A x) := rfl

/-- Normalization by multiplication does not alter the scalar skew family. -/
theorem productSkewRows_normalized (A : R →ₗ[K] R) :
    productSkewRows (A - LinearMap.mulLeft K (A 1)) = productSkewRows A := by
  ext φ x y
  change φ (x * (A y - A 1 * y) - y * (A x - A 1 * x)) =
    φ (x * A y - y * A x)
  congr 1
  ring

/-- An annihilator bounds the dimension of the *whole* scalar skew family.
This is stronger than the pointwise Pfaffian vanishing: the family factors
through the dual of `Ann(k)`. -/
theorem productSkewRows_finrank_le_annihilator [FiniteDimensional K R]
    (D : R →ₗ[K] R) (k : R) (hD : ∀ y, k * D y = 0) :
    Module.finrank K (productSkewRows D).range ≤
      Module.finrank K (LinearMap.ker (LinearMap.mulLeft K k)) := by
  let J := LinearMap.ker (LinearMap.mulLeft K k)
  have hle : J.dualAnnihilator ≤ (productSkewRows D).ker := by
    intro φ hφ
    funext x y
    apply (Submodule.mem_dualAnnihilator φ).mp hφ
    change k * (x * D y - y * D x) = 0
    calc
      k * (x * D y - y * D x) = x * (k * D y) - y * (k * D x) := by ring
      _ = 0 := by rw [hD y, hD x, mul_zero, mul_zero, sub_self]
  have hm : Module.finrank K J.dualAnnihilator ≤
      Module.finrank K (productSkewRows D).ker := Submodule.finrank_mono hle
  have h₁ : Module.finrank K (productSkewRows D).range +
      Module.finrank K (productSkewRows D).ker = Module.finrank K (R →ₗ[K] K) :=
    LinearMap.finrank_range_add_finrank_ker (K := K)
      (V := R →ₗ[K] K) (V₂ := R → R → K) (productSkewRows D)
  have h₂ := Subspace.finrank_add_finrank_dualAnnihilator_eq J
  rw [Subspace.dual_finrank_eq] at h₁
  change Module.finrank K (productSkewRows D).range ≤ Module.finrank K J
  omega

/-- For `dim(kR) = 2` the normalized skew family has dimension at most two.
This estimate includes nongeneric `D`, without a density argument. -/
theorem productSkewRows_finrank_le_two [FiniteDimensional K R]
    (A : R →ₗ[K] R) (k : R) (hdR : Module.finrank K R = 4)
    (hdk : Module.finrank K (LinearMap.range (LinearMap.mulLeft K k)) = 2)
    (hk : ∀ y, k * A y = y * A k) :
    Module.finrank K (productSkewRows A).range ≤ 2 := by
  have h := productSkewRows_finrank_le_annihilator
    (A - LinearMap.mulLeft K (A 1)) k (normalized_kernel A k hk).2
  rw [productSkewRows_normalized] at h
  have hd := annihilator_finrank (K := K) k
  omega

/-- The skew family factors through the dual of the annihilator, as an exact
identity of maps, rather than merely an inequality of dimensions. -/
theorem productSkewRows_lift_restrict (D : R →ₗ[K] R) (k : R)
    (hD : ∀ y, k * D y = 0) (φ : R →ₗ[K] K) :
    productSkewRows D (Subspace.dualLift (LinearMap.ker (LinearMap.mulLeft K k))
      ((LinearMap.ker (LinearMap.mulLeft K k)).dualRestrict φ)) = productSkewRows D φ := by
  ext r s
  have hm : r * D s - s * D r ∈ LinearMap.ker (LinearMap.mulLeft K k) := by
    change k * (r * D s - s * D r) = 0
    calc
      k * (r * D s - s * D r) = r * (k * D s) - s * (k * D r) := by ring
      _ = 0 := by rw [hD s, hD r, mul_zero, mul_zero, sub_self]
  simp only [productSkewRows_apply]
  rw [Subspace.dualLift_of_mem hm]
  rfl

/-- In dimension four a map of rank at most one kills a hyperplane, including
the zero-map case. -/
theorem exists_hyperplane_le_ker [FiniteDimensional K R] (S : R →ₗ[K] R)
    (hdR : Module.finrank K R = 4) (hr : Module.finrank K S.range ≤ 1) :
    ∃ E : Submodule K R, Module.finrank K E = 3 ∧ E ≤ S.ker := by
  classical
  by_cases hS : S = 0
  · have hpos : 0 < Module.finrank K (R →ₗ[K] K) := by
      rw [Subspace.dual_finrank_eq, hdR]
      norm_num
    have : Nontrivial (R →ₗ[K] K) := Module.finrank_pos_iff.mp hpos
    obtain ⟨f, hf⟩ := exists_ne (0 : R →ₗ[K] K)
    refine ⟨f.ker, ?_, ?_⟩
    · have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hf
      omega
    · rw [hS, LinearMap.ker_zero]
      exact le_top
  · have hR : S.range ≠ ⊥ := fun h ↦ hS (LinearMap.range_eq_bot.mp h)
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hR
    have hpos : 0 < Module.finrank K S.range :=
      Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨u, hu⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩
    refine ⟨S.ker, ?_, le_rfl⟩
    have hd := S.finrank_range_add_finrank_ker
    omega

/-- An exact multiplication-plus-rank-one correction produces an actual
product-isotropic hyperplane. No passage to a closure is used. -/
theorem product_hyperplane_of_rank_one_correction [FiniteDimensional K R]
    (A : R →ₗ[K] R) (h : R) (hdR : Module.finrank K R = 4)
    (hr : Module.finrank K (A - LinearMap.mulLeft K h).range ≤ 1) :
    ∃ E : Submodule K R, Module.finrank K E = 3 ∧
      ∀ x ∈ E, ∀ y ∈ E, x * A y = y * A x := by
  obtain ⟨E, hdE, hE⟩ := exists_hyperplane_le_ker (A - LinearMap.mulLeft K h) hdR hr
  refine ⟨E, hdE, ?_⟩
  intro x hx y hy
  have hx' : A x - h * x = 0 := hE hx
  have hy' : A y - h * y = 0 := hE hy
  rw [sub_eq_zero.mp hx', sub_eq_zero.mp hy']
  ring

/-- The `r ≥ 3` branch, with its hyperplane fully constructed in the algebra. -/
theorem largeIdeal_product_hyperplane [FiniteDimensional K R]
    (A : R →ₗ[K] R) (k : R) (hdR : Module.finrank K R = 4)
    (hdk : 3 ≤ Module.finrank K (LinearMap.range (LinearMap.mulLeft K k)))
    (hk : ∀ y, k * A y = y * A k) :
    ∃ E : Submodule K R, Module.finrank K E = 3 ∧
      ∀ x ∈ E, ∀ y ∈ E, x * A y = y * A x :=
  product_hyperplane_of_rank_one_correction A (A 1) hdR
    (normalized_rank_le_one_of_large_ideal A k hdR hdk hk)

/-- The open generator case for `r = 2`, with an actual hyperplane witness. -/
theorem planeIdeal_product_hyperplane [FiniteDimensional K R]
    (k w : R) (D : R →ₗ[K] R) (hdR : Module.finrank K R = 4)
    (hdk : Module.finrank K (LinearMap.range (LinearMap.mulLeft K k)) = 2)
    (hw : LinearMap.range (LinearMap.mulLeft K w) =
      LinearMap.ker (LinearMap.mulLeft K k))
    (hD : ∀ y, k * D y = 0)
    (hDI : ∀ y, D (k * y) ∈ Submodule.span K {w}) :
    ∃ E : Submodule K R, Module.finrank K E = 3 ∧
      ∀ x ∈ E, ∀ y ∈ E, x * D y = y * D x := by
  obtain ⟨h, _hkh, hres⟩ := planeIdeal_exact_correction k w D hdR hdk hw hD hDI
  apply product_hyperplane_of_rank_one_correction D h hdR
  have hr := Submodule.finrank_mono hres
  have hw' : Module.finrank K (Submodule.span K {w}) ≤ 1 := by
    simpa using (finrank_span_le_card ({w} : Set R))
  omega

end Algebra

section TwoForms

open ZeroComponentCover

theorem wedge_independent (u v : AssemblyVector) (h : wedge u v ≠ 0) :
    LinearIndependent ℂ ![u, v] := by
  apply linearIndependent_fin2.mpr
  change v ≠ 0 ∧ ∀ c : ℂ, c • v ≠ u
  constructor
  · intro hv
    apply h
    ext i j
    simp [wedge, hv]
  · intro c hc
    apply h
    rw [← hc]
    ext i j
    simp only [wedge, Pi.smul_apply, smul_eq_mul, Matrix.zero_apply]
    ring

theorem wedge_support_finrank (u v : AssemblyVector) (h : wedge u v ≠ 0) :
    Module.finrank ℂ (Submodule.span ℂ {u, v}) = 2 := by
  have hd := finrank_span_eq_card (wedge_independent u v h)
  have he : Set.range ![u, v] = {u, v} := by ext w; simp [or_comm]
  rw [he] at hd
  simpa only [Fintype.card_fin] using hd

theorem wedge_factor_of_mem_span (u v w : AssemblyVector) (hw0 : w ≠ 0)
    (hw : w ∈ Submodule.span ℂ {u, v}) : ∃ z, wedge u v = wedge w z := by
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hw
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      intro hz
      apply hw0
      rw [← hab, ha, hz]
      simp
    refine ⟨(-b⁻¹) • u, ?_⟩
    rw [← hab, ha, zero_smul, zero_add]
    ext i j
    simp only [wedge, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  · refine ⟨a⁻¹ • v, ?_⟩
    rw [← hab]
    ext i j
    simp only [wedge, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring

theorem wedge_support_annihilates_kernel (u v k : AssemblyVector)
    (hne : wedge u v ≠ 0) (hk : (wedge u v).mulVec k = 0) :
    u ⬝ᵥ k = 0 ∧ v ⬝ᵥ k = 0 := by
  have he : (v ⬝ᵥ k) • u = (u ⬝ᵥ k) • v :=
    sub_eq_zero.mp (by simpa only [wedge_mulVec] using hk)
  have hz := (wedge_independent u v hne).eq_zero_of_pair' he
  exact ⟨hz.2, hz.1⟩

theorem factor_skew_with_kernel (S : AssemblyMatrix) (hS : S.transpose = -S)
    (k : AssemblyVector) (hk : k ≠ 0) (hSk : S.mulVec k = 0) :
    ∃ u : AssemblyVector, u ≠ 0 ∧ ∃ v, S = wedge u v := by
  by_cases hz : S = 0
  · refine ⟨![1, 0, 0, 0], ?_, 0, ?_⟩
    · intro he
      have h := congrFun he 0
      norm_num at h
    · rw [hz]
      ext i j
      simp [wedge]
  have hd := Matrix.exists_mulVec_eq_zero_iff.mp ⟨k, hk, hSk⟩
  rw [UpperBound.Step1Pfaffian.det_eq_pf4_sq S hS] at hd
  obtain ⟨u, v, he⟩ := exists_wedge S hS (eq_zero_of_pow_eq_zero hd)
  refine ⟨u, ?_, v, he⟩
  intro hu
  apply hz
  rw [he, hu]
  ext i j
  simp [wedge]

/-- Two skew forms with a common kernel have a common wedge factor. Their
support planes lie in the same three-dimensional annihilator and must meet. -/
theorem common_factor_two (S T : AssemblyMatrix)
    (hS : S.transpose = -S) (hT : T.transpose = -T)
    (k : AssemblyVector) (hk : k ≠ 0) (hSk : S.mulVec k = 0) (hTk : T.mulVec k = 0) :
    ∃ u : AssemblyVector, u ≠ 0 ∧ ∃ v w, S = wedge u v ∧ T = wedge u w := by
  obtain ⟨u, hu, v, heS⟩ := factor_skew_with_kernel S hS k hk hSk
  obtain ⟨p, hp, q, heT⟩ := factor_skew_with_kernel T hT k hk hTk
  by_cases hS0 : S = 0
  · refine ⟨p, hp, 0, q, ?_, heT⟩
    rw [hS0]
    ext i j
    simp [wedge]
  by_cases hT0 : T = 0
  · refine ⟨u, hu, v, 0, heS, ?_⟩
    rw [hT0]
    ext i j
    simp [wedge]
  have hSne : wedge u v ≠ 0 := heS ▸ hS0
  have hTne : wedge p q ≠ 0 := heT ▸ hT0
  obtain ⟨huk, hvk⟩ := wedge_support_annihilates_kernel u v k hSne (heS ▸ hSk)
  obtain ⟨hpk, hqk⟩ := wedge_support_annihilates_kernel p q k hTne (heT ▸ hTk)
  let U := Submodule.span ℂ {u, v}
  let V := Submodule.span ℂ {p, q}
  let H := LinearMap.ker (dotProductEquiv ℂ (Fin 4) k)
  have hU : U ≤ H := by
    apply Submodule.span_le.mpr
    intro z hz
    change k ⬝ᵥ z = 0
    rcases Set.mem_insert_iff.mp hz with hz | hz
    · simpa only [hz, dotProduct_comm] using huk
    · simpa only [Set.mem_singleton_iff.mp hz, dotProduct_comm] using hvk
  have hV : V ≤ H := by
    apply Submodule.span_le.mpr
    intro z hz
    change k ⬝ᵥ z = 0
    rcases Set.mem_insert_iff.mp hz with hz | hz
    · simpa only [hz, dotProduct_comm] using hpk
    · simpa only [Set.mem_singleton_iff.mp hz, dotProduct_comm] using hqk
  have hdU : Module.finrank ℂ U = 2 := wedge_support_finrank u v hSne
  have hdV : Module.finrank ℂ V = 2 := wedge_support_finrank p q hTne
  have hdH : Module.finrank ℂ H = 3 := by
    have hf : dotProductEquiv ℂ (Fin 4) k ≠ 0 := by simpa using hk
    have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hf
    norm_num [Module.finrank_pi] at hd
    omega
  have hi : 0 < Module.finrank ℂ (U ⊓ V : Submodule ℂ AssemblyVector) := by
    have hd : Module.finrank ℂ (U ⊔ V : Submodule ℂ AssemblyVector) +
        Module.finrank ℂ (U ⊓ V : Submodule ℂ AssemblyVector) =
          Module.finrank ℂ U + Module.finrank ℂ V := U.finrank_sup_add_finrank_inf_eq V
    have hle : Module.finrank ℂ (U ⊔ V : Submodule ℂ AssemblyVector) ≤
        Module.finrank ℂ H := Submodule.finrank_mono (sup_le hU hV)
    omega
  obtain ⟨w, hw⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hi
  have hw0 : w.val ≠ 0 := fun he ↦ hw (Subtype.ext he)
  obtain ⟨a, ha⟩ := wedge_factor_of_mem_span u v w.val hw0 w.property.1
  obtain ⟨b, hb⟩ := wedge_factor_of_mem_span p q w.val hw0 w.property.2
  exact ⟨w.val, hw0, a, b, heS.trans ha, heT.trans hb⟩

/-- A two-dimensional parameter space needs only the preceding two-form
argument; no classification of arbitrary decomposable families is used. -/
theorem common_factor_two_dimensional_family {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (F : V →ₗ[ℂ] AssemblyMatrix) (hd : Module.finrank ℂ V = 2)
    (hF : ∀ a, (F a).transpose = -F a)
    (k : AssemblyVector) (hk : k ≠ 0) (hFk : ∀ a, (F a).mulVec k = 0) :
    ∃ u : AssemblyVector, u ≠ 0 ∧ ∀ a, ∃ v, F a = wedge u v := by
  let b := Module.finBasisOfFinrankEq ℂ V hd
  obtain ⟨u, hu, v, w, hv, hw⟩ := common_factor_two (F (b 0)) (F (b 1))
    (hF _) (hF _) k hk (hFk _) (hFk _)
  refine ⟨u, hu, fun a ↦ ⟨b.repr a 0 • v + b.repr a 1 • w, ?_⟩⟩
  have hb : b.repr a 0 • b 0 + b.repr a 1 • b 1 = a := by
    simpa only [Fin.sum_univ_two] using b.sum_repr a
  have he := congrArg F hb
  simp only [map_add, map_smul] at he
  rw [← he, hv, hw]
  ext i j
  simp [wedge]
  ring

end TwoForms

section CyclicCoordinates

open Polynomial

/-- The actual quotient algebra acts on the cyclic matrix, by Cayley--Hamilton.
The quotient lift allows a noncommutative matrix target. -/
def cyclicRepresentation (M : AssemblyMatrix) :
    AdjoinRoot M.charpoly →ₐ[ℂ] AssemblyMatrix :=
  Ideal.Quotient.liftₐ (Ideal.span {M.charpoly}) (Polynomial.aeval M) (by
    intro p hp
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hp
    rw [hq, map_mul, Matrix.aeval_self_charpoly, zero_mul])

@[simp] theorem cyclicRepresentation_mk (M : AssemblyMatrix) (p : ℂ[X]) :
    cyclicRepresentation M (AdjoinRoot.mk M.charpoly p) = Polynomial.aeval M p := rfl

@[simp] theorem cyclicRepresentation_root (M : AssemblyMatrix) :
    cyclicRepresentation M (AdjoinRoot.root M.charpoly) = M := by
  rw [← AdjoinRoot.mk_X, cyclicRepresentation_mk, Polynomial.aeval_X]

/-- Evaluation at a fixed cyclic generator identifies the regular algebra
module with the given four-dimensional vector space. -/
def cyclicEvaluation (M : AssemblyMatrix) (x : AssemblyVector) :
    AdjoinRoot M.charpoly →ₗ[ℂ] AssemblyVector where
  toFun r := (cyclicRepresentation M r).mulVec x
  map_add' r s := by simp [Matrix.add_mulVec]
  map_smul' c r := by simp [Matrix.smul_mulVec]

@[simp] theorem cyclicEvaluation_one (M : AssemblyMatrix) (x : AssemblyVector) :
    cyclicEvaluation M x 1 = x := by
  change (cyclicRepresentation M 1).mulVec x = x
  simp

theorem cyclicEvaluation_root_mul (M : AssemblyMatrix) (x : AssemblyVector)
    (r : AdjoinRoot M.charpoly) :
    cyclicEvaluation M x (AdjoinRoot.root M.charpoly * r) =
      M.mulVec (cyclicEvaluation M x r) := by
  change (cyclicRepresentation M (_ * r)).mulVec x =
    M.mulVec ((cyclicRepresentation M r).mulVec x)
  rw [map_mul, cyclicRepresentation_root, Matrix.mulVec_mulVec]

theorem cyclicEvaluation_surjective (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) : Function.Surjective (cyclicEvaluation M x) := by
  have hs := hx.span_eq_top_of_card_eq_finrank' (by simp)
  have hle : Submodule.span ℂ (Set.range (fun i : Fin 4 ↦ (M ^ i.val).mulVec x)) ≤
      (cyclicEvaluation M x).range := by
    apply Submodule.span_le.mpr
    rintro y ⟨i, rfl⟩
    refine ⟨AdjoinRoot.root M.charpoly ^ i.val, ?_⟩
    change (cyclicRepresentation M (_ ^ i.val)).mulVec x = _
    rw [map_pow, cyclicRepresentation_root]
  exact LinearMap.range_eq_top.mp (top_unique (hs ▸ hle))

/-- The cyclic identification is an actual linear equivalence of the quotient
algebra with the original matrix module, including inseparable/repeated roots. -/
def cyclicAlgebraEquiv (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) :
    AdjoinRoot M.charpoly ≃ₗ[ℂ] AssemblyVector := by
  letI := M.charpoly_monic.finite_adjoinRoot
  have hd : Module.finrank ℂ (AdjoinRoot M.charpoly) = 4 := by
    change Module.finrank ℂ (ℂ[X] ⧸ Ideal.span {M.charpoly}) = 4
    rw [finrank_quotient_span_eq_natDegree]
    simp
  have hsurj := cyclicEvaluation_surjective M x hx
  have hinj : Function.Injective (cyclicEvaluation M x) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (K := ℂ) (V := AdjoinRoot M.charpoly) (V₂ := AssemblyVector)
      (by simpa using hd)).mpr hsurj
  exact LinearEquiv.ofBijective (cyclicEvaluation M x) ⟨hinj, hsurj⟩

@[simp] theorem cyclicAlgebraEquiv_apply (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) (r : AdjoinRoot M.charpoly) :
    cyclicAlgebraEquiv M x hx r = cyclicEvaluation M x r := rfl

theorem cyclicAlgebraEquiv_root_mul (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) (r : AdjoinRoot M.charpoly) :
    cyclicAlgebraEquiv M x hx (AdjoinRoot.root M.charpoly * r) =
      M.mulVec (cyclicAlgebraEquiv M x hx r) :=
  cyclicEvaluation_root_mul M x r

/-- The standard matrix basis, transported into the actual cyclic algebra. -/
def cyclicAlgebraBasis (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) :
    Module.Basis (Fin 4) ℂ (AdjoinRoot M.charpoly) :=
  (Pi.basisFun ℂ (Fin 4)).map (cyclicAlgebraEquiv M x hx).symm

theorem cyclicAlgebraBasis_equivFun (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) :
    (cyclicAlgebraBasis M x hx).equivFun = cyclicAlgebraEquiv M x hx := by
  simp [cyclicAlgebraBasis, Module.Basis.map_equivFun, Pi.basisFun_equivFun]

/-- Conjugation of an arbitrary matrix to the cyclic algebra. -/
def matrixInCyclicAlgebra (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) (A : AssemblyMatrix) :
    AdjoinRoot M.charpoly →ₗ[ℂ] AdjoinRoot M.charpoly :=
  (cyclicAlgebraEquiv M x hx).symm.toLinearMap.comp
    (A.mulVecLin.comp (cyclicAlgebraEquiv M x hx).toLinearMap)

theorem matrixInCyclicAlgebra_toMatrix (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) (A : AssemblyMatrix) :
    LinearMap.toMatrix (cyclicAlgebraBasis M x hx) (cyclicAlgebraBasis M x hx)
      (matrixInCyclicAlgebra M x hx A) = A := by
  let e := cyclicAlgebraEquiv M x hx
  change LinearMap.toMatrix ((Pi.basisFun ℂ (Fin 4)).map e.symm)
    ((Pi.basisFun ℂ (Fin 4)).map e.symm)
    (e.symm.toLinearMap.comp (A.mulVecLin.comp e.toLinearMap)) = A
  rw [LinearMap.toMatrix_map_left, LinearMap.toMatrix_map_right]
  have he : e.symm.symm.toLinearMap.comp
      ((e.symm.toLinearMap.comp (A.mulVecLin.comp e.toLinearMap)).comp
        e.symm.toLinearMap) = A.mulVecLin := by
    ext v
    simp
  rw [he, LinearMap.toMatrix_eq_toMatrix']
  exact LinearMap.toMatrix'_toLin' A

theorem matrixInCyclicAlgebra_cyclic (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) :
    matrixInCyclicAlgebra M x hx M = LinearMap.mulLeft ℂ (AdjoinRoot.root M.charpoly) := by
  ext r
  apply (cyclicAlgebraEquiv M x hx).injective
  change (cyclicAlgebraEquiv M x hx)
      ((cyclicAlgebraEquiv M x hx).symm (M.mulVec (cyclicAlgebraEquiv M x hx r))) = _
  rw [LinearEquiv.apply_symm_apply, LinearMap.mulLeft_apply, cyclicAlgebraEquiv_root_mul]

open UpperBound.Step1Pfaffian

/-- The symmetrizer attached to a functional on the cyclic algebra. -/
def cyclicOmega (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) (φ : AdjoinRoot M.charpoly →ₗ[ℂ] ℂ) :
    AssemblyMatrix :=
  LinearMap.BilinForm.toMatrix (cyclicAlgebraBasis M x hx) (omegaForm M.charpoly φ)

theorem cyclicOmega_symmetric (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) (φ : AdjoinRoot M.charpoly →ₗ[ℂ] ℂ) :
    (cyclicOmega M x hx φ).transpose = cyclicOmega M x hx φ := by
  change (LinearMap.BilinForm.toMatrix (cyclicAlgebraBasis M x hx)
    (omegaForm M.charpoly φ)).IsSymm
  apply (LinearMap.BilinForm.isSymm_toMatrix_iff_isSymm _).mpr
  exact ⟨omegaForm_symm M.charpoly φ⟩

theorem cyclicOmega_symmetrizes (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) (φ : AdjoinRoot M.charpoly →ₗ[ℂ] ℂ) :
    cyclicOmega M x hx φ * M = M.transpose * cyclicOmega M x hx φ := by
  have hZ : LinearMap.toMatrix (cyclicAlgebraBasis M x hx) (cyclicAlgebraBasis M x hx)
      (LinearMap.mulLeft ℂ (AdjoinRoot.root M.charpoly)) = M := by
    rw [← matrixInCyclicAlgebra_cyclic M x hx]
    exact matrixInCyclicAlgebra_toMatrix M x hx M
  have he := (matrix_symmetrizer_iff_unique_functional M.charpoly
    (cyclicAlgebraBasis M x hx) (cyclicOmega M x hx φ)).mpr
    (show ∃! ψ, cyclicOmega M x hx φ =
        LinearMap.BilinForm.toMatrix (cyclicAlgebraBasis M x hx) (omegaForm M.charpoly ψ) from by
      refine ⟨φ, rfl, ?_⟩
      intro ψ hψ
      apply omegaForm_injective M.charpoly
      apply (LinearMap.BilinForm.toMatrix (cyclicAlgebraBasis M x hx)).injective
      exact hψ.symm)
  simpa only [hZ] using he

/-- The matrix skew pairing is exactly equation (1) in the quotient algebra. -/
theorem cyclicSkew_pairing (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) (A : AssemblyMatrix)
    (φ : AdjoinRoot M.charpoly →ₗ[ℂ] ℂ) (r s : AdjoinRoot M.charpoly) :
    (cyclicAlgebraEquiv M x hx r) ⬝ᵥ
        (assemblySkewFor (cyclicOmega M x hx φ) A).mulVec (cyclicAlgebraEquiv M x hx s) =
      φ (r * matrixInCyclicAlgebra M x hx A s - s * matrixInCyclicAlgebra M x hx A r) := by
  let b := cyclicAlgebraBasis M x hx
  let B := ΩForm M.charpoly φ (matrixInCyclicAlgebra M x hx A)
  have hmat : LinearMap.BilinForm.toMatrix b B =
      assemblySkewFor (cyclicOmega M x hx φ) A := by
    rw [ΩForm_toMatrix, matrixInCyclicAlgebra_toMatrix]
    rfl
  rw [← hmat]
  have he := LinearMap.BilinForm.dotProduct_toMatrix_mulVec b B
    (cyclicAlgebraEquiv M x hx r) (cyclicAlgebraEquiv M x hx s)
  rw [show b.equivFun = cyclicAlgebraEquiv M x hx from
    cyclicAlgebraBasis_equivFun M x hx] at he
  simpa only [LinearEquiv.symm_apply_apply, ΩForm_apply, B] using he

/-- A common matrix skew-kernel vector satisfies the cyclic product identity.
Every functional is tested using its explicitly constructed symmetrizer. -/
theorem product_identity_of_common_skew_kernel (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) (A : AssemblyMatrix) (k : AssemblyVector)
    (hk : ∀ ω : AssemblyMatrix, ω.transpose = ω → ω * M = M.transpose * ω →
      (assemblySkewFor ω A).mulVec k = 0) :
    ∀ y : AdjoinRoot M.charpoly,
      (cyclicAlgebraEquiv M x hx).symm k * matrixInCyclicAlgebra M x hx A y =
        y * matrixInCyclicAlgebra M x hx A ((cyclicAlgebraEquiv M x hx).symm k) := by
  intro y
  apply Eq.symm
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro φ
  have he := cyclicSkew_pairing M x hx A φ y ((cyclicAlgebraEquiv M x hx).symm k)
  rw [LinearEquiv.apply_symm_apply,
    hk _ (cyclicOmega_symmetric M x hx φ) (cyclicOmega_symmetrizes M x hx φ),
    dotProduct_zero] at he
  exact he.symm

@[simp] theorem matrixInCyclicAlgebra_equiv_apply (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) (A : AssemblyMatrix) (r : AdjoinRoot M.charpoly) :
    cyclicAlgebraEquiv M x hx (matrixInCyclicAlgebra M x hx A r) =
      A.mulVec (cyclicAlgebraEquiv M x hx r) :=
  (cyclicAlgebraEquiv M x hx).apply_symm_apply _

/-- The one-dimensional cyclic ideal exits through a simultaneous eigenline
of the original matrices, not merely an eigenline in auxiliary coordinates. -/
theorem matrix_common_eigenline_of_ideal_line (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) (A : AssemblyMatrix) (k : AssemblyVector) (hk0 : k ≠ 0)
    (hk : ∀ ω : AssemblyMatrix, ω.transpose = ω → ω * M = M.transpose * ω →
      (assemblySkewFor ω A).mulVec k = 0)
    (hd : Module.finrank ℂ (LinearMap.range (LinearMap.mulLeft ℂ
      ((cyclicAlgebraEquiv M x hx).symm k))) = 1) :
    ∃ μ a : ℂ, M.mulVec k = μ • k ∧ A.mulVec k = a • k := by
  have := M.charpoly_monic.finite_adjoinRoot
  have hkn : (cyclicAlgebraEquiv M x hx).symm k ≠ 0 := by
    intro hz
    apply hk0
    simpa using congrArg (cyclicAlgebraEquiv M x hx) hz
  obtain ⟨μ, a, hμ, ha⟩ := common_eigenline_of_ideal_line
    (matrixInCyclicAlgebra M x hx A) (AdjoinRoot.root M.charpoly)
    ((cyclicAlgebraEquiv M x hx).symm k) hkn hd
    (product_identity_of_common_skew_kernel M x hx A k hk)
  refine ⟨μ, a, ?_, ?_⟩
  · have he := congrArg (cyclicAlgebraEquiv M x hx) hμ
    simpa only [cyclicAlgebraEquiv_root_mul, map_smul,
      LinearEquiv.apply_symm_apply] using he
  · have he := congrArg (cyclicAlgebraEquiv M x hx) ha
    simpa only [matrixInCyclicAlgebra_equiv_apply, map_smul,
      LinearEquiv.apply_symm_apply] using he

/-- Product-isotropic hyperplanes transport to the exact component predicate,
using all symmetrizers, including singular ones. -/
theorem hyperplaneComponent_of_product_hyperplane (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) (A : AssemblyMatrix)
    (E : Submodule ℂ (AdjoinRoot M.charpoly)) (hdE : Module.finrank ℂ E = 3)
    (hE : ∀ r ∈ E, ∀ s ∈ E,
      r * matrixInCyclicAlgebra M x hx A s = s * matrixInCyclicAlgebra M x hx A r) :
    HyperplaneComponent M A := by
  let e := cyclicAlgebraEquiv M x hx
  let b := cyclicAlgebraBasis M x hx
  refine ⟨E.map e.toLinearMap, (e.finrank_map_eq E).trans hdE, ?_⟩
  intro ω _hω hωM u hu v hv
  obtain ⟨r, hr, rfl⟩ := Submodule.mem_map.mp hu
  obtain ⟨s, hs, rfl⟩ := Submodule.mem_map.mp hv
  have hZ : LinearMap.toMatrix b b (LinearMap.mulLeft ℂ (AdjoinRoot.root M.charpoly)) = M := by
    rw [← matrixInCyclicAlgebra_cyclic M x hx]
    exact matrixInCyclicAlgebra_toMatrix M x hx M
  have hωZ : ω * LinearMap.toMatrix b b (LinearMap.mulLeft ℂ (AdjoinRoot.root M.charpoly)) =
      (LinearMap.toMatrix b b (LinearMap.mulLeft ℂ (AdjoinRoot.root M.charpoly))).transpose * ω := by
    simpa only [hZ] using hωM
  obtain ⟨φ, hφ, _⟩ := (matrix_symmetrizer_iff_unique_functional M.charpoly b ω).mp hωZ
  change (e r) ⬝ᵥ (assemblySkewFor ω A).mulVec (e s) = 0
  change ω = cyclicOmega M x hx φ at hφ
  rw [hφ, cyclicSkew_pairing, hE r hr s hs, sub_self, map_zero]

/-- The large-ideal branch of the matrix common-skew-kernel problem. -/
theorem hyperplaneComponent_of_large_ideal (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) (A : AssemblyMatrix) (k : AssemblyVector)
    (hk : ∀ ω : AssemblyMatrix, ω.transpose = ω → ω * M = M.transpose * ω →
      (assemblySkewFor ω A).mulVec k = 0)
    (hd : 3 ≤ Module.finrank ℂ (LinearMap.range (LinearMap.mulLeft ℂ
      ((cyclicAlgebraEquiv M x hx).symm k)))) : HyperplaneComponent M A := by
  have := M.charpoly_monic.finite_adjoinRoot
  have hdR : Module.finrank ℂ (AdjoinRoot M.charpoly) = 4 := by
    simpa using (cyclicAlgebraEquiv M x hx).finrank_eq
  obtain ⟨E, hdE, hE⟩ := largeIdeal_product_hyperplane
    (matrixInCyclicAlgebra M x hx A) ((cyclicAlgebraEquiv M x hx).symm k) hdR hd
    (product_identity_of_common_skew_kernel M x hx A k hk)
  exact hyperplaneComponent_of_product_hyperplane M x hx A E hdE hE

/-- The dimension-two bound specialized to a common matrix skew kernel. -/
theorem matrix_planeIdeal_skew_finrank_le_two (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) (A : AssemblyMatrix) (k : AssemblyVector)
    (hk : ∀ ω : AssemblyMatrix, ω.transpose = ω → ω * M = M.transpose * ω →
      (assemblySkewFor ω A).mulVec k = 0)
    (hd : Module.finrank ℂ (LinearMap.range (LinearMap.mulLeft ℂ
      ((cyclicAlgebraEquiv M x hx).symm k))) = 2) :
    Module.finrank ℂ (productSkewRows (matrixInCyclicAlgebra M x hx A)).range ≤ 2 := by
  have := M.charpoly_monic.finite_adjoinRoot
  apply productSkewRows_finrank_le_two _ _ _ hd
    (product_identity_of_common_skew_kernel M x hx A k hk)
  simpa using (cyclicAlgebraEquiv M x hx).finrank_eq

/-- Sampling a form in the transported basis is linear. -/
def cyclicFormSampling (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) :
    (AdjoinRoot M.charpoly → AdjoinRoot M.charpoly → ℂ) →ₗ[ℂ] AssemblyMatrix where
  toFun f i j := f (cyclicAlgebraBasis M x hx i) (cyclicAlgebraBasis M x hx j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cyclicSkewFamily (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) (A : AssemblyMatrix) :
    (AdjoinRoot M.charpoly →ₗ[ℂ] ℂ) →ₗ[ℂ] AssemblyMatrix :=
  (cyclicFormSampling M x hx).comp (productSkewRows (matrixInCyclicAlgebra M x hx A))

theorem cyclicSkewFamily_eq (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) (A : AssemblyMatrix) (φ : AdjoinRoot M.charpoly →ₗ[ℂ] ℂ) :
    cyclicSkewFamily M x hx A φ = assemblySkewFor (cyclicOmega M x hx φ) A := by
  have he : cyclicSkewFamily M x hx A φ =
      LinearMap.BilinForm.toMatrix (cyclicAlgebraBasis M x hx)
        (ΩForm M.charpoly φ (matrixInCyclicAlgebra M x hx A)) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, ΩForm_apply]
    rfl
  rw [he, ΩForm_toMatrix, matrixInCyclicAlgebra_toMatrix]
  rfl

theorem exists_cyclicOmega (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) (ω : AssemblyMatrix) (hM : ω * M = M.transpose * ω) :
    ∃ φ, ω = cyclicOmega M x hx φ := by
  have hZ : LinearMap.toMatrix (cyclicAlgebraBasis M x hx) (cyclicAlgebraBasis M x hx)
      (LinearMap.mulLeft ℂ (AdjoinRoot.root M.charpoly)) = M := by
    rw [← matrixInCyclicAlgebra_cyclic M x hx]
    exact matrixInCyclicAlgebra_toMatrix M x hx M
  have he := (matrix_symmetrizer_iff_unique_functional M.charpoly
    (cyclicAlgebraBasis M x hx) ω).mp (by simpa only [hZ] using hM)
  obtain ⟨φ, hφ, _⟩ := he
  exact ⟨φ, hφ⟩

/-- The entire `dim(kR) = 2` branch, including every nongeneric normalized map.
Its skew family factors through the plane `Ann(k)⁎`, so two forms suffice. -/
theorem hyperplaneComponent_of_plane_ideal (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) (A : AssemblyMatrix) (k : AssemblyVector) (hk0 : k ≠ 0)
    (hk : ∀ ω : AssemblyMatrix, ω.transpose = ω → ω * M = M.transpose * ω →
      (assemblySkewFor ω A).mulVec k = 0)
    (hd : Module.finrank ℂ (LinearMap.range (LinearMap.mulLeft ℂ
      ((cyclicAlgebraEquiv M x hx).symm k))) = 2) : HyperplaneComponent M A := by
  have := M.charpoly_monic.finite_adjoinRoot
  let A' := matrixInCyclicAlgebra M x hx A
  let k' := (cyclicAlgebraEquiv M x hx).symm k
  let J := LinearMap.ker (LinearMap.mulLeft ℂ k')
  let D := A' - LinearMap.mulLeft ℂ (A' 1)
  have hdR : Module.finrank ℂ (AdjoinRoot M.charpoly) = 4 := by
    simpa using (cyclicAlgebraEquiv M x hx).finrank_eq
  have hdJ : Module.finrank ℂ J = 2 := by
    have hn := annihilator_finrank (K := ℂ) k'
    change Module.finrank ℂ _ + Module.finrank ℂ J = _ at hn
    change Module.finrank ℂ (LinearMap.range (LinearMap.mulLeft ℂ k')) = 2 at hd
    omega
  have hD : ∀ y, k' * D y = 0 := (normalized_kernel A' k'
    (product_identity_of_common_skew_kernel M x hx A k hk)).2
  let F := (cyclicSkewFamily M x hx A).comp (Subspace.dualLift J)
  have hdim : Module.finrank ℂ (J →ₗ[ℂ] ℂ) = 2 := by
    rw [Subspace.dual_finrank_eq]
    exact hdJ
  have hFsk (ψ : J →ₗ[ℂ] ℂ) : (F ψ).transpose = -F ψ := by
    change (cyclicSkewFamily M x hx A (Subspace.dualLift J ψ)).transpose =
      -(cyclicSkewFamily M x hx A (Subspace.dualLift J ψ))
    simp only [cyclicSkewFamily_eq]
    exact Ω_transpose _ A (cyclicOmega_symmetric M x hx (Subspace.dualLift J ψ))
  have hFk (ψ : J →ₗ[ℂ] ℂ) : (F ψ).mulVec k = 0 := by
    change (cyclicSkewFamily M x hx A (Subspace.dualLift J ψ)).mulVec k = 0
    rw [cyclicSkewFamily_eq]
    exact hk _ (cyclicOmega_symmetric M x hx _) (cyclicOmega_symmetrizes M x hx _)
  obtain ⟨u, hu, hfactor⟩ := common_factor_two_dimensional_family F hdim hFsk k hk0 hFk
  have hlift (φ : AdjoinRoot M.charpoly →ₗ[ℂ] ℂ) :
      F (J.dualRestrict φ) = cyclicSkewFamily M x hx A φ := by
    have he := productSkewRows_lift_restrict D k' hD φ
    simp only [D, productSkewRows_normalized] at he
    exact congrArg (cyclicFormSampling M x hx) he
  apply ZeroComponentCover.hyperplaneComponent_of_common_factor M A u hu
  intro ω _hω hωM
  obtain ⟨φ, rfl⟩ := exists_cyclicOmega M x hx ω hωM
  obtain ⟨v, hv⟩ := hfactor (J.dualRestrict φ)
  refine ⟨v, ?_⟩
  rw [← cyclicSkewFamily_eq M x hx A φ]
  exact (hlift φ).symm.trans hv

/-- The common-skew-kernel branch of the zero-component cover. All possible
dimensions of `kR` are included, and the eigenline is the original kernel line. -/
theorem common_skew_kernel_branch (M A : AssemblyMatrix) (hM : AssemblyCyclic M)
    (k : AssemblyVector) (hk0 : k ≠ 0)
    (hk : ∀ ω : AssemblyMatrix, ω.transpose = ω → ω * M = M.transpose * ω →
      (assemblySkewFor ω A).mulVec k = 0) :
    (∃ μ a : ℂ, M.mulVec k = μ • k ∧ A.mulVec k = a • k) ∨ HyperplaneComponent M A := by
  obtain ⟨x, hx⟩ := hM
  have := M.charpoly_monic.finite_adjoinRoot
  let e := cyclicAlgebraEquiv M x hx
  let I := LinearMap.range (LinearMap.mulLeft ℂ (e.symm k))
  have hkn : e.symm k ≠ 0 := by
    intro hz
    apply hk0
    simpa only [LinearEquiv.apply_symm_apply, map_zero] using congrArg e hz
  have hkI : e.symm k ∈ I := ⟨1, by simp⟩
  have hpos : 0 < Module.finrank ℂ I := Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨e.symm k, hkI⟩, fun h ↦ hkn (congrArg Subtype.val h)⟩
  by_cases h₁ : Module.finrank ℂ I = 1
  · exact Or.inl (matrix_common_eigenline_of_ideal_line M x hx A k hk0 hk h₁)
  by_cases h₂ : Module.finrank ℂ I = 2
  · exact Or.inr (hyperplaneComponent_of_plane_ideal M x hx A k hk0 hk h₂)
  right
  apply hyperplaneComponent_of_large_ideal M x hx A k hk
  change 3 ≤ Module.finrank ℂ I
  omega

/-- The common-kernel branch already has the fixed, at-most-four eigenline
representatives required by `Gap_ZeroComponentCover`. -/
theorem common_skew_kernel_component_cover (M : AssemblyMatrix) (hM : AssemblyCyclic M) :
    ∃ (n : ℕ) (v : Fin n → AssemblyVector), n ≤ 4 ∧ (∀ i, v i ≠ 0) ∧
      (∀ i, ∃ μ : ℂ, M.mulVec (v i) = μ • v i) ∧
      ∀ A : AssemblyMatrix,
        (∃ k : AssemblyVector, k ≠ 0 ∧ ∀ ω : AssemblyMatrix, ω.transpose = ω →
          ω * M = M.transpose * ω → (assemblySkewFor ω A).mulVec k = 0) →
        (∃ (i : Fin n) (a : ℂ), A.mulVec (v i) = a • v i) ∨ HyperplaneComponent M A := by
  obtain ⟨n, v, hn, hv, hMv, hrep⟩ := ZeroComponentCover.exists_eigenline_representatives M hM
  refine ⟨n, v, hn, hv, hMv, ?_⟩
  rintro A ⟨k, hk0, hk⟩
  rcases common_skew_kernel_branch M A hM k hk0 hk with ⟨μ, a, hMk, hAk⟩ | hP
  · obtain ⟨i, c, hc, hki⟩ := hrep k μ hk0 hMk
    left
    refine ⟨i, a, ?_⟩
    apply smul_right_injective AssemblyVector hc
    simpa only [hki, Matrix.mulVec_smul, smul_smul, mul_comm] using hAk
  · exact Or.inr hP

end CyclicCoordinates

end Maxrank444.Step1Closure.ZeroCyclicIdeal
