module

public import Maxrank444.Closure.C3RankTwo

/-!
# Excluding the scalar rank-two family

The scalar exclusion following (10) in §6 of
`docs/research/step2_c2c3_proof.md`. Polynomial gcds provide a common
factor and a Bézout identity even when the quotient has nilpotents.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3ScalarExclusion

/-- Lift two quotient elements to polynomials and project their gcd and its
Bézout identity. No reducedness or nonzero modulus is required. -/
theorem projected_gcd_factors {K : Type*} [Field K]
    (m : Polynomial K) (a h : AdjoinRoot m) :
    ∃ g x y u v : AdjoinRoot m,
      a = x * g ∧ h = y * g ∧ g = u * a + v * h := by
  classical
  obtain ⟨A, rfl⟩ := AdjoinRoot.mk_surjective a
  obtain ⟨H, rfl⟩ := AdjoinRoot.mk_surjective h
  obtain ⟨⟨X, hX⟩, ⟨Y, hY⟩⟩ := EuclideanDomain.gcd_dvd A H
  exact ⟨AdjoinRoot.mk m (EuclideanDomain.gcd A H),
    AdjoinRoot.mk m X, AdjoinRoot.mk m Y,
    AdjoinRoot.mk m (EuclideanDomain.gcdA A H),
    AdjoinRoot.mk m (EuclideanDomain.gcdB A H),
    by simpa only [map_mul, mul_comm] using congrArg (AdjoinRoot.mk m) hX,
    by simpa only [map_mul, mul_comm] using congrArg (AdjoinRoot.mk m) hY,
    by simpa only [map_add, map_mul, mul_comm] using
      congrArg (AdjoinRoot.mk m) (EuclideanDomain.gcd_eq_gcd_ab A H)⟩

/-- The scalar product vanishes whenever a common factor has a Bézout
expression in the two left factors. This identity works in any commutative ring. -/
theorem scalar_product_zero_of_factors {R : Type*} [CommRing R]
    (a h b d g x y u v : R)
    (ha : a = x * g) (hh : h = y * g) (hg : g = u * a + v * h)
    (had : a * d = 0) (hhb : h * b = 0) (hab : a * b = h * d) :
    a * b = 0 := by
  linear_combination (b - u * d * y) * ha + u * d * x * hh +
    x * b * hg + u * y * had + v * x * hhb + u * x * hab

/-- In a one-generator quotient, a scalar triangular product family has zero
diagonal product. -/
theorem scalar_product_zero {K : Type*} [Field K] (m : Polynomial K)
    (a h b d : AdjoinRoot m) (had : a * d = 0) (hhb : h * b = 0)
    (hab : a * b = h * d) : a * b = 0 := by
  obtain ⟨g, x, y, u, v, ha, hh, hg⟩ := projected_gcd_factors m a h
  exact scalar_product_zero_of_factors a h b d g x y u v ha hh hg had hhb hab

/-- A nonzero diagonal product excludes a zero upper-right product. -/
theorem off_diagonal_product_ne_zero {K : Type*} [Field K] (m : Polynomial K)
    (a h b d : AdjoinRoot m) (had : a * d = 0) (hab : a * b = h * d)
    (hne : a * b ≠ 0) : h * b ≠ 0 :=
  fun hhb ↦ hne (scalar_product_zero m a h b d had hhb hab)

/-- An injective pairing sends a nonzero element to a nonzero functional. -/
theorem pairing_functional_ne_zero
    {D : Type*} [CommRing D] [Algebra ℂ D]
    (pair : D →ₗ[ℂ] (D →ₗ[ℂ] ℂ)) (hpair : Function.Injective pair)
    (z : D) (hz : z ≠ 0) : pair z ≠ 0 :=
  fun he ↦ hz (hpair (he.trans (map_zero pair).symm))

/-- Regularity in `triangular_products` excludes the scalar family, both as
an algebra element and as an off-diagonal functional. -/
theorem triangular_products_nonscalar
    (m : Polynomial ℂ)
    (pair : AdjoinRoot m →ₗ[ℂ] (AdjoinRoot m →ₗ[ℂ] ℂ))
    (hpair : Function.Injective pair) (a h b d : AdjoinRoot m)
    (hlower : ∀ s, pair (a * d) s = 0)
    (hdiag : ∀ s, pair (a * b) s = pair (h * d) s)
    (hregular : ∃ s,
      (!![pair (a * b) s, pair (h * b) s; pair (a * d) s, pair (h * d) s] :
        C3RankTwo.TwoMatrix).det ≠ 0) :
    a * d = 0 ∧ a * b = h * d ∧ a * b ≠ 0 ∧
      h * b ≠ 0 ∧ pair (h * b) ≠ 0 := by
  obtain ⟨had, hab, hne⟩ := C3RankTwo.triangular_products pair hpair a h b d
    hlower hdiag hregular
  exact ⟨had, hab, hne, off_diagonal_product_ne_zero m a h b d had hab hne,
    pairing_functional_ne_zero pair hpair (h * b)
      (off_diagonal_product_ne_zero m a h b d had hab hne)⟩

/-- A diagonal pencil packages simultaneous nonvanishing of two forms. -/
private def diagonalForms {E : Type*} [AddCommGroup E] [Module ℂ E]
    (f g : E →ₗ[ℂ] ℂ) : E →ₗ[ℂ] C3RankTwo.TwoMatrix :=
  f.smulRight !![1, 0; 0, 0] + g.smulRight !![0, 0; 0, 1]

private theorem diagonalForms_det {E : Type*} [AddCommGroup E] [Module ℂ E]
    (f g : E →ₗ[ℂ] ℂ) (s : E) :
    (diagonalForms f g s).det = f s * g s := by
  simp [diagonalForms, Matrix.det_fin_two]

/-- Two nonzero forms remain simultaneously nonzero on any nonempty
determinant chart of a linear matrix family. -/
theorem forms_nonzero_on_chart
    {E n : Type*} [AddCommGroup E] [Module ℂ E]
    [Fintype n] [DecidableEq n]
    (f g : E →ₗ[ℂ] ℂ) (hf : ∃ s, f s ≠ 0) (hg : ∃ s, g s ≠ 0)
    (L : E →ₗ[ℂ] Matrix n n ℂ) (hL : ∃ s, (L s).det ≠ 0) :
    ∃ s, f s ≠ 0 ∧ g s ≠ 0 ∧ (L s).det ≠ 0 := by
  obtain ⟨s₀, hf₀, hg₀⟩ := C3RankTwo.common_regular_parameter
    (diagonalForms f f) (diagonalForms g g)
    (by simpa only [diagonalForms_det, mul_self_ne_zero] using hf)
    (by simpa only [diagonalForms_det, mul_self_ne_zero] using hg)
  obtain ⟨s, hfg, hs⟩ := C3RankTwo.common_regular_parameter (diagonalForms f g) L
    ⟨s₀, by simpa only [diagonalForms_det, mul_ne_zero_iff, and_self]
      using And.intro hf₀ hg₀⟩ hL
  simpa only [diagonalForms_det, mul_ne_zero_iff, and_assoc] using
    (show ∃ s, (diagonalForms f g s).det ≠ 0 ∧ (L s).det ≠ 0 from ⟨s, hfg, hs⟩)

/-- The determinant chart of the regular representation is precisely the
unit chart, so two nonzero forms have a common unit witness. -/
theorem forms_nonzero_at_unit
    {D ι : Type*} [CommRing D] [Algebra ℂ D] [Fintype ι] [DecidableEq ι]
    (basis : Module.Basis ι ℂ D) (f g : D →ₗ[ℂ] ℂ)
    (hf : ∃ s, f s ≠ 0) (hg : ∃ s, g s ≠ 0) :
    ∃ s, IsUnit s ∧ f s ≠ 0 ∧ g s ≠ 0 := by
  obtain ⟨s, hfs, hgs, hs⟩ := forms_nonzero_on_chart f g hf hg
    (Algebra.leftMulMatrix basis).toLinearMap ⟨1, by simp⟩
  exact ⟨s, Algebra.lmul_isUnit_iff.mp ((LinearMap.isUnit_toMatrix_iff basis).mp
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hs))), hfs, hgs⟩

/-- On the actual unit chart, the diagonal and upper-right entries in (10)
are simultaneously nonzero. The sole extra requirement is the nonzero modulus
needed for the finite regular representation; a monic quartic satisfies it. -/
theorem triangular_products_unit_parameter
    (m : Polynomial ℂ) (hm : m ≠ 0)
    (pair : AdjoinRoot m →ₗ[ℂ] (AdjoinRoot m →ₗ[ℂ] ℂ))
    (hpair : Function.Injective pair) (a h b d : AdjoinRoot m)
    (hlower : ∀ s, pair (a * d) s = 0)
    (hdiag : ∀ s, pair (a * b) s = pair (h * d) s)
    (hregular : ∃ s,
      (!![pair (a * b) s, pair (h * b) s; pair (a * d) s, pair (h * d) s] :
        C3RankTwo.TwoMatrix).det ≠ 0) :
    ∃ s, IsUnit s ∧ pair (a * b) s ≠ 0 ∧ pair (h * b) s ≠ 0 := by
  obtain ⟨_, _, hne, _, hform⟩ :=
    triangular_products_nonscalar m pair hpair a h b d hlower hdiag hregular
  exact forms_nonzero_at_unit (AdjoinRoot.powerBasisAux hm)
    (pair (a * b)) (pair (h * b))
    (DFunLike.ne_iff.mp (pairing_functional_ne_zero pair hpair (a * b) hne))
    (DFunLike.ne_iff.mp hform)

end Maxrank444.C3ScalarExclusion
