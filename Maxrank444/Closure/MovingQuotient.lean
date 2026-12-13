module

public import Maxrank444.Closure.MovingQuadratic

/-!
# The algebra on the cyclic eigen-hyperplane

The quotient in §1 and §2.3 of `docs/research/step3_final_closure.md`
(audited in §1–2 of `step3_audit.md`) is the ambient cyclic algebra
modulo the annihilator of `z - θ`. Multiplication by `z - θ` identifies
this quotient with the eigen-hyperplane. Slice operators need not preserve
the annihilator: their induced maps are projection after restriction to
the hyperplane, rather than quotient endomorphisms of the original maps.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.MovingQuotient

open scoped BigOperators

section Algebra

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- The ideal killed by the hyperplane generator. -/
abbrev annihilator (g : R) : Ideal R := (Submodule.span R {g}).annihilator

omit [Algebra ℂ R] in
@[simp] theorem mem_annihilator (g r : R) : r ∈ annihilator g ↔ g * r = 0 := by
  simpa only [annihilator, smul_eq_mul, mul_comm] using
    (Submodule.mem_annihilator_span_singleton g r)

/-- The three-dimensional algebra is `R / Ann(z - θ)`. -/
abbrev Quotient (g : R) := R ⧸ annihilator g

/-- Projection of the ambient cyclic algebra. -/
def projection (g : R) : R →ₐ[ℂ] Quotient g := Ideal.Quotient.mkₐ ℂ (annihilator g)

/-- Multiplication by `g` descends to an injection into the ambient algebra. -/
def embedding (g : R) : Quotient g →ₗ[ℂ] R :=
  (Submodule.liftQ ((annihilator g).restrictScalars ℂ) (LinearMap.mulLeft ℂ g)
    (fun r hr ↦ (mem_annihilator g r).mp hr)).comp
      (Submodule.Quotient.restrictScalarsEquiv ℂ (annihilator g)).symm.toLinearMap

@[simp] theorem embedding_projection (g r : R) : embedding g (projection g r) = g * r := rfl

theorem embedding_injective (g : R) : Function.Injective (embedding g) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact (mem_annihilator g r).mpr hx

/-- The image is exactly the principal ideal defining the eigen-hyperplane. -/
theorem embedding_range (g : R) :
    (embedding g).range = (LinearMap.mulLeft ℂ g).range := by
  ext r
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨s, rfl⟩
  · rintro ⟨s, rfl⟩
    exact ⟨projection g s, rfl⟩

/-- The hyperplane identification is a map of modules over the ambient algebra. -/
theorem embedding_mul_projection (g : R) (x : Quotient g) (r : R) :
    embedding g (x * projection g r) = embedding g x * r := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
  change embedding g (projection g s * projection g r) = (g * s) * r
  rw [← map_mul, embedding_projection, mul_assoc]

/-- Restrict to `gR`, apply the slice, and project modulo `Ann(g)`. -/
def induced (g : R) (A : R →ₗ[ℂ] R) : Quotient g →ₗ[ℂ] Quotient g :=
  (projection g).toLinearMap.comp (A.comp (embedding g))

@[simp] theorem induced_apply (g : R) (A : R →ₗ[ℂ] R) (x : Quotient g) :
    induced g A x = projection g (A (embedding g x)) := rfl

/-- Cancelling the hyperplane injection gives precisely the alternating
products used by `MovingQuadratic.character_of_moving_products`. -/
theorem embedding_alternating_product (g : R) (A : R →ₗ[ℂ] R)
    (x y : Quotient g) :
    embedding g (x * induced g A y - y * induced g A x) =
      embedding g x * A (embedding g y) - embedding g y * A (embedding g x) := by
  rw [map_sub, induced_apply, induced_apply,
    embedding_mul_projection, embedding_mul_projection]

/-- Dimension is inherited from the hyperplane, including nonreduced algebras. -/
theorem quotient_finrank [FiniteDimensional ℂ R] (g : R)
    (h : Module.finrank ℂ (LinearMap.mulLeft ℂ g).range = 3) :
    Module.finrank ℂ (Quotient g) = 3 := by
  rw [← LinearMap.finrank_range_of_inj (embedding_injective g), embedding_range, h]

/-- A basis can therefore be chosen without imposing additional data. -/
def quotientBasis [FiniteDimensional ℂ R] (g : R)
    (h : Module.finrank ℂ (LinearMap.mulLeft ℂ g).range = 3) :
    Module.Basis (Fin 3) ℂ (Quotient g) :=
  (Module.finBasis ℂ (Quotient g)).reindex (finCongr (quotient_finrank g h))

end Algebra

section Columns

variable {V U : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup U] [Module ℂ U]

/-- Moving column factors descend along a surjective parameter map. In
particular no independence hypothesis is lost on restricting ambient duals
to the cyclic hyperplane. -/
theorem movingColumns_of_surjective (f : V →ₗ[ℂ] U) (hf : Function.Surjective f)
    (P Q : U →ₗ[ℂ] (Fin 3 → ℂ))
    (h : Step3MovingColumns (P.comp f) (Q.comp f)) : Step3MovingColumns P Q := by
  obtain ⟨S, hS, p, q, hpq, hfac⟩ := h
  obtain ⟨i, hi⟩ : ∃ i, S i ≠ 0 := by simpa using Function.ne_iff.mp hS
  let p' := (S i)⁻¹ • (LinearMap.proj i).comp P
  let q' := (S i)⁻¹ • (LinearMap.proj i).comp Q
  have hp : p'.comp f = p := by
    ext x
    have hx := congrFun (hfac x).1 i
    change P (f x) i = p x * S i at hx
    change (S i)⁻¹ * P (f x) i = p x
    rw [hx, mul_comm (p x), ← mul_assoc, inv_mul_cancel₀ hi, one_mul]
  have hq : q'.comp f = q := by
    ext x
    have hx := congrFun (hfac x).2 i
    change Q (f x) i = q x * S i at hx
    change (S i)⁻¹ * Q (f x) i = q x
    rw [hx, mul_comm (q x), ← mul_assoc, inv_mul_cancel₀ hi, one_mul]
  have hind : LinearIndependent ℂ ![p', q'] := by
    apply LinearIndependent.of_comp f.dualMap
    have he : f.dualMap ∘ ![p', q'] = ![p, q] := by
      funext j
      fin_cases j
      · exact hp
      · exact hq
    rw [he]
    exact hpq
  refine ⟨S, hS, p', q', hind, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hf y
  simpa only [← hp, ← hq, LinearMap.comp_apply] using hfac x

end Columns

section RestrictionProducts

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- The restriction column before cancelling the hyperplane injection. -/
def ambientColumn (g : R) (b : Module.Basis (Fin 3) ℂ (Quotient g))
    (A : R →ₗ[ℂ] R) : Module.Dual ℂ R →ₗ[ℂ] (Fin 3 → ℂ) :=
  (MovingQuadratic.productColumn b (induced g A)).comp (embedding g).dualMap

@[simp] theorem ambientColumn_apply (g : R)
    (b : Module.Basis (Fin 3) ℂ (Quotient g)) (A : R →ₗ[ℂ] R)
    (φ : Module.Dual ℂ R) (i : Fin 3) :
    ambientColumn g b A φ i =
      φ (embedding g (MovingQuadratic.alternatingProducts b (induced g A) i)) := rfl

/-- Moving scalar restrictions on the ambient algebra give moving product
columns on the quotient, with independent coefficient functionals. -/
theorem moving_products_of_ambient (g : R)
    (b : Module.Basis (Fin 3) ℂ (Quotient g)) (A B : R →ₗ[ℂ] R)
    (h : Step3MovingColumns (ambientColumn g b A) (ambientColumn g b B)) :
    Step3MovingColumns (MovingQuadratic.productColumn b (induced g A))
      (MovingQuadratic.productColumn b (induced g B)) :=
  movingColumns_of_surjective (embedding g).dualMap
    (LinearMap.dualMap_surjective_of_injective (embedding_injective g)) _ _ h

/-- The socle line and its character are consequences of the original
ambient moving restrictions; no radical or annihilator vectors are assumed. -/
theorem character_of_ambient_restrictions (g : R)
    (b : Module.Basis (Fin 3) ℂ (Quotient g)) (A B : R →ₗ[ℂ] R)
    (h : Step3MovingColumns (ambientColumn g b A) (ambientColumn g b B)) :
    ∃ (k : Quotient g) (ρ : Quotient g →ₐ[ℂ] ℂ), k ≠ 0 ∧
      (∀ y, k * y = ρ y • k) ∧
      (induced g A k = ρ (induced g A 1) • k ∧
        ∀ y, ρ (induced g A y) = ρ (induced g A 1) * ρ y) ∧
      (induced g B k = ρ (induced g B 1) • k ∧
        ∀ y, ρ (induced g B y) = ρ (induced g B 1) * ρ y) :=
  MovingQuadratic.character_of_moving_products b _ _ (moving_products_of_ambient g b A B h)

/-- The selected socle vector lifts to a nonzero vector in the cyclic
hyperplane and is an eigenvector of multiplication by any ambient element. -/
theorem lifted_socle_identity (g : R) (k : Quotient g) (hk : k ≠ 0)
    (ρ : Quotient g →ₐ[ℂ] ℂ) (hρ : ∀ y, k * y = ρ y • k) :
    embedding g k ≠ 0 ∧ ∀ r : R, r * embedding g k = ρ (projection g r) • embedding g k := by
  refine ⟨fun hz ↦ hk ((embedding_injective g) (hz.trans (map_zero _).symm)), fun r ↦ ?_⟩
  rw [mul_comm r, ← embedding_mul_projection, hρ, map_smul]

end RestrictionProducts

section RestrictedData

variable {T : Tensor3 ℂ 4 4 4} {c : AssemblyVector} {ω : AssemblyMatrix}

/-- The actual eigen-hyperplane in the restricted datum. -/
def hyperplane (D : Step3RestrictedData T c ω) : Submodule ℂ AssemblyVector :=
  (dotProductBilin ℂ ℂ D.ρ).ker

/-- The nonzero eigenrow makes this a three-dimensional hyperplane. -/
theorem hyperplane_finrank (D : Step3RestrictedData T c ω) :
    Module.finrank ℂ (hyperplane D) = 3 := by
  have hn : dotProductBilin ℂ ℂ D.ρ ≠ 0 := by
    intro hz
    apply D.rho_ne
    ext i
    have hi := LinearMap.congr_fun hz (Pi.single i 1)
    simpa using hi
  have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  change Module.finrank ℂ (hyperplane D) + 1 = _ at hd
  simpa [AssemblyVector] using hd

theorem frame_range (D : Step3RestrictedData T c ω) :
    D.E.mulVecLin.range = hyperplane D := by
  ext x
  exact D.hyperplane x

/-- The supplied three columns form a basis, even though independence is
not a separate field of `Step3RestrictedData`. -/
theorem frame_injective (D : Step3RestrictedData T c ω) : Function.Injective D.E.mulVec := by
  have hd := D.E.mulVecLin.finrank_range_add_finrank_ker
  rw [frame_range D, hyperplane_finrank D] at hd
  have hk : Module.finrank ℂ D.E.mulVecLin.ker = 0 := by
    simpa using hd
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hk)

end RestrictedData

section PolynomialQuotient

open Polynomial

/-- `z - θ` in the quartic algebra, with the selected factor displayed. -/
def rootDifference (θ : ℂ) (q : ℂ[X]) : AdjoinRoot ((X - C θ) * q) :=
  AdjoinRoot.mk _ (X - C θ)

/-- Forget the selected linear factor of the modulus. -/
def cofactorProjection (θ : ℂ) (q : ℂ[X]) :
    AdjoinRoot ((X - C θ) * q) →ₐ[ℂ] AdjoinRoot q :=
  AdjoinRoot.algHomOfDvd ℂ _ _ (dvd_mul_left q (X - C θ))

@[simp] theorem cofactorProjection_mk (θ : ℂ) (q p : ℂ[X]) :
    cofactorProjection θ q (AdjoinRoot.mk _ p) = AdjoinRoot.mk q p := by
  change Polynomial.aeval (AdjoinRoot.root q) p = AdjoinRoot.mk q p
  exact AdjoinRoot.aeval_eq p

theorem cofactorProjection_surjective (θ : ℂ) (q : ℂ[X]) :
    Function.Surjective (cofactorProjection θ q) := by
  intro x
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  exact ⟨AdjoinRoot.mk _ p, cofactorProjection_mk θ q p⟩

/-- Polynomial cancellation identifies the quotient ideal exactly. This
also covers `θ` repeated in `q`, with no square-freeness assumption. -/
theorem annihilator_eq_cofactor_kernel (θ : ℂ) (q : ℂ[X]) :
    annihilator (rootDifference θ q) = RingHom.ker (cofactorProjection θ q) := by
  ext x
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [mem_annihilator]
  change AdjoinRoot.mk _ (X - C θ) * AdjoinRoot.mk _ p = 0 ↔
    cofactorProjection θ q (AdjoinRoot.mk _ p) = 0
  rw [← map_mul, AdjoinRoot.mk_eq_zero, cofactorProjection_mk, AdjoinRoot.mk_eq_zero]
  exact mul_dvd_mul_iff_left (X_sub_C_ne_zero θ)

/-- The abstract quotient used for induced slices is the usual cyclic
cofactor algebra `ℂ[z]/(m/(z - θ))`. -/
def cofactorEquiv (θ : ℂ) (q : ℂ[X]) :
    Quotient (rootDifference θ q) ≃ₐ[ℂ] AdjoinRoot q :=
  (Ideal.quotientEquivAlgOfEq ℂ (annihilator_eq_cofactor_kernel θ q)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (cofactorProjection_surjective θ q))

@[simp] theorem cofactorEquiv_projection (θ : ℂ) (q : ℂ[X])
    (r : AdjoinRoot ((X - C θ) * q)) :
    cofactorEquiv θ q (projection (rootDifference θ q) r) = cofactorProjection θ q r := by
  simp [cofactorEquiv, projection, Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk]

/-- The cofactor quotient has dimension three when the cofactor is cubic. -/
theorem cofactorQuotient_finrank (θ : ℂ) (q : ℂ[X]) (hq : q.natDegree = 3) :
    Module.finrank ℂ (Quotient (rootDifference θ q)) = 3 := by
  rw [(cofactorEquiv θ q).toLinearEquiv.finrank_eq]
  exact (finrank_quotient_span_eq_natDegree (f := q)).trans hq

/-- The algebra generator is the image of `z`, so the induced algebra is
cyclic even at a multiple root of the original quartic. -/
theorem cofactorQuotient_cyclic (θ : ℂ) (q : ℂ[X]) :
    Algebra.adjoin ℂ {projection (rootDifference θ q) (AdjoinRoot.root _)} = ⊤ := by
  apply (Subalgebra.map_injective (f := (cofactorEquiv θ q).toAlgHom)
    (cofactorEquiv θ q).injective)
  rw [AlgHom.map_adjoin_singleton, Algebra.map_top,
    (AlgHom.range_eq_top _).mpr (cofactorEquiv θ q).surjective]
  simpa [cofactorEquiv_projection, cofactorProjection, AdjoinRoot.algHomOfDvd_root] using
    (AdjoinRoot.adjoinRoot_eq_top (f := q))

end PolynomialQuotient

section CyclicCoordinates

open Polynomial
open UpperBound.Step2Cyclic

/-- Cyclicity alone supplies quartic algebra coordinates. The construction
uses the first dependent Krylov power and is independent of Jordan form. -/
theorem exists_cyclic_coordinates (M : AssemblyMatrix) (hM : AssemblyCyclic M) :
    ∃ (m : ℂ[X]) (_ : m.Monic), m.natDegree = 4 ∧
      ∃ e : AssemblyVector ≃ₗ[ℂ] AdjoinRoot m,
        ∀ y, e (M.mulVec y) = AdjoinRoot.root m * e y := by
  obtain ⟨x, hx⟩ := hM
  let b : Module.Basis (Fin 4) ℂ AssemblyVector :=
    basisOfLinearIndependentOfCardEqFinrank hx (by simp [AssemblyVector])
  have hb (i : Fin 4) : b i = (M ^ i.val).mulVec x :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hx (by simp)) i
  let a : Fin 4 → ℂ := b.equivFun ((M ^ 4).mulVec x)
  let m : ℂ[X] := X ^ 4 - ofFn 4 a
  have hm : m.Monic := monic_X_pow_sub (ofFn_degree_lt _)
  have hd : m.natDegree = 4 := by
    apply natDegree_eq_of_degree_eq_some
    exact (degree_sub_eq_left_of_degree_lt (by simpa using ofFn_degree_lt a)).trans
      (degree_X_pow 4)
  let e := b.equivFun.trans (coordinatesEquiv m hm hd).symm
  have hpower (i : Fin 4) : e (b i) = AdjoinRoot.root m ^ i.val := by
    change encode m (b.equivFun (b i)) = _
    rw [show b.equivFun (b i) = Pi.single i 1 by
      ext j
      rw [Module.Basis.equivFun_self]
      simp only [Pi.single_apply, eq_comm]]
    simp [encode, ofFn_eq_sum_monomial, Pi.single_apply, apply_ite,
      ← C_mul_X_pow_eq_monomial]
  have hfour : AdjoinRoot.root m ^ 4 = encode m a := by
    have h := AdjoinRoot.mk_self (f := m)
    change AdjoinRoot.mk m (X ^ 4 - ofFn 4 a) = 0 at h
    simpa only [map_sub, map_pow, AdjoinRoot.mk_X, sub_eq_zero, encode] using h
  have hstep (n : ℕ) : M.mulVec ((M ^ n).mulVec x) =
      (M ^ (n + 1)).mulVec x := by rw [Matrix.mulVec_mulVec, ← pow_succ']
  refine ⟨m, hm, hd, e, fun y ↦ ?_⟩
  have hlin : e.toLinearMap.comp M.toLin' =
      (LinearMap.mulLeft ℂ (AdjoinRoot.root m)).comp e.toLinearMap := by
    apply b.ext
    intro i
    change e (M.mulVec (b i)) = AdjoinRoot.root m * e (b i)
    rw [hpower, hb, hstep]
    have hp (j : Fin 4) : e ((M ^ j.val).mulVec x) = AdjoinRoot.root m ^ j.val := by
      rw [← hb]
      exact hpower j
    fin_cases i
    · simpa using hp 1
    · simpa [pow_succ'] using hp 2
    · simpa [pow_succ'] using hp 3
    · change encode m a = AdjoinRoot.root m * AdjoinRoot.root m ^ 3
      simpa only [pow_succ'] using hfour.symm
  exact LinearMap.congr_fun hlin y

end CyclicCoordinates

section EigenHyperplane

open Polynomial

/-- In cyclic coordinates a left eigenrow is a scalar multiple of evaluation. -/
theorem eigenFunctional_polynomial (m : ℂ[X]) (θ : ℂ)
    (ℓ : Module.Dual ℂ (AdjoinRoot m))
    (hℓ : ∀ y, ℓ (AdjoinRoot.root m * y) = θ * ℓ y) (p : ℂ[X]) :
    ℓ (AdjoinRoot.mk m p) = p.eval θ * ℓ 1 := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [AdjoinRoot.mk_C, eval_C]
    change ℓ (algebraMap ℂ (AdjoinRoot m) a) = a * ℓ 1
    rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul]
  | add p q hp hq => simp only [map_add, eval_add, hp, hq, add_mul]
  | monomial n a hp =>
    rw [show C a * X ^ (n + 1) = X * (C a * X ^ n) by ring,
      map_mul, AdjoinRoot.mk_X, hℓ, hp]
    simp only [eval_mul, eval_X]
    ring

theorem eigenFunctional_one_ne_zero (m : ℂ[X]) (θ : ℂ)
    (ℓ : Module.Dual ℂ (AdjoinRoot m)) (hn : ℓ ≠ 0)
    (hℓ : ∀ y, ℓ (AdjoinRoot.root m * y) = θ * ℓ y) : ℓ 1 ≠ 0 := by
  intro hz
  apply hn
  ext x
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  simp [eigenFunctional_polynomial m θ ℓ hℓ, hz]

/-- The root selected by the recorded row is a root of the actual cyclic modulus. -/
theorem eigenFunctional_root (m : ℂ[X]) (θ : ℂ)
    (ℓ : Module.Dual ℂ (AdjoinRoot m)) (hn : ℓ ≠ 0)
    (hℓ : ∀ y, ℓ (AdjoinRoot.root m * y) = θ * ℓ y) : m.IsRoot θ := by
  have h := eigenFunctional_polynomial m θ ℓ hℓ m
  rw [AdjoinRoot.mk_self, map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_right (eigenFunctional_one_ne_zero m θ ℓ hn hℓ)

/-- The eigen-hyperplane is exactly the principal ideal `gR`. -/
theorem eigenFunctional_kernel (θ : ℂ) (q : ℂ[X])
    (ℓ : Module.Dual ℂ (AdjoinRoot ((X - C θ) * q))) (hn : ℓ ≠ 0)
    (hℓ : ∀ y, ℓ (AdjoinRoot.root _ * y) = θ * ℓ y) :
    (LinearMap.mulLeft ℂ (rootDifference θ q)).range = ℓ.ker := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    change ℓ (rootDifference θ q * y) = 0
    have hg : rootDifference θ q = AdjoinRoot.root _ - algebraMap ℂ _ θ := by
      simp [rootDifference, map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
        AdjoinRoot.algebraMap_eq]
    rw [hg]
    simp only [sub_mul, map_sub, hℓ, ← Algebra.smul_def, map_smul, smul_eq_mul, sub_self]
  · intro hx
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    have hp : p.IsRoot θ := by
      have hv := eigenFunctional_polynomial _ θ ℓ hℓ p
      rw [show ℓ (AdjoinRoot.mk _ p) = 0 from hx] at hv
      exact (mul_eq_zero.mp hv.symm).resolve_right
        (eigenFunctional_one_ne_zero _ θ ℓ hn hℓ)
    obtain ⟨s, hs⟩ := (dvd_iff_isRoot.mpr hp)
    refine ⟨AdjoinRoot.mk _ s, ?_⟩
    change AdjoinRoot.mk _ (X - C θ) * AdjoinRoot.mk _ s = AdjoinRoot.mk _ p
    rw [← map_mul, ← hs]

/-- Transport the actual nonzero eigenrow to a cyclic algebra model. -/
theorem restricted_eigenFunctional {T c ω} (D : Step3RestrictedData T c ω)
    (m : ℂ[X]) (e : AssemblyVector ≃ₗ[ℂ] AdjoinRoot m)
    (he : ∀ y, e ((assemblyCombination T c).mulVec y) = AdjoinRoot.root m * e y) :
    let ℓ := (dotProductBilin ℂ ℂ D.ρ).comp e.symm.toLinearMap
    ℓ ≠ 0 ∧ ∀ y, ℓ (AdjoinRoot.root m * y) = D.θ * ℓ y := by
  dsimp only
  constructor
  · intro hz
    apply D.rho_ne
    ext i
    have hi := LinearMap.congr_fun hz (e (Pi.single i 1))
    simpa using hi
  · intro y
    have hy : e.symm (AdjoinRoot.root m * y) =
        (assemblyCombination T c).mulVec (e.symm y) := by
      apply e.injective
      simp only [e.apply_symm_apply, he]
    change D.ρ ⬝ᵥ e.symm (AdjoinRoot.root m * y) = D.θ * (D.ρ ⬝ᵥ e.symm y)
    rw [hy, Matrix.dotProduct_mulVec, D.eigenrow, smul_dotProduct, smul_eq_mul]

end EigenHyperplane

section SymmetrizerParameters

open Polynomial
open LinearMap (BilinForm)

/-- Balance for the cyclic generator implies balance for the entire algebra. -/
theorem cyclic_balancedForm (m : ℂ[X]) (B : BilinForm ℂ (AdjoinRoot m))
    (hB : ∀ x y, B (AdjoinRoot.root m * x) y = B x (AdjoinRoot.root m * y))
    (v x y : AdjoinRoot m) : B (v * x) y = B x (v * y) := by
  have hp (p : ℂ[X]) : ∀ x y, B (AdjoinRoot.mk m p * x) y =
      B x (AdjoinRoot.mk m p * y) := by
    induction p using Polynomial.induction_on with
    | C a =>
      intro x y
      change B (algebraMap ℂ (AdjoinRoot m) a * x) y =
        B x (algebraMap ℂ (AdjoinRoot m) a * y)
      rw [← Algebra.smul_def, ← Algebra.smul_def,
        LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
    | add p q hp hq =>
      intro x y
      rw [map_add, add_mul, add_mul, LinearMap.BilinForm.add_left,
        LinearMap.BilinForm.add_right, hp, hq]
    | monomial n a hp =>
      intro x y
      rw [show C a * X ^ (n + 1) = (C a * X ^ n) * X by ring,
        (AdjoinRoot.mk m).map_mul, AdjoinRoot.mk_X, mul_assoc, hp, hB]
      congr 1
      ring
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective v
  exact hp p x y

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- A multiplication pairing in the original four-vector coordinates. -/
def pairingForm (e : AssemblyVector ≃ₗ[ℂ] R) (φ : Module.Dual ℂ R) :
    BilinForm ℂ AssemblyVector :=
  LinearMap.mk₂ ℂ (fun x y ↦ φ (e x * e y))
    (fun x y z ↦ by simp [add_mul]) (fun a x y ↦ by simp)
    (fun x y z ↦ by simp [mul_add]) (fun a x y ↦ by simp)

/-- Multiplication pairings depend linearly on the functional. -/
def pairingMatrix (e : AssemblyVector ≃ₗ[ℂ] R) : Module.Dual ℂ R →ₗ[ℂ] AssemblyMatrix where
  toFun φ i j := φ (e (Pi.single i 1) * e (Pi.single j 1))
  map_add' φ ψ := by ext i j; rfl
  map_smul' a φ := by ext i j; rfl

theorem pairingMatrix_apply (e : AssemblyVector ≃ₗ[ℂ] R) (φ : Module.Dual ℂ R)
    (x y : AssemblyVector) : x ⬝ᵥ (pairingMatrix e φ).mulVec y = φ (e x * e y) := by
  have hm : pairingMatrix e φ = (pairingForm e φ).toMatrix' := by ext i j; rfl
  rw [← Matrix.toBilin'_apply', hm, Matrix.toBilin'_toMatrix']
  rfl

theorem pairingMatrix_symmetrizer (M : AssemblyMatrix) (e : AssemblyVector ≃ₗ[ℂ] R)
    (z : R) (he : ∀ x, e (M.mulVec x) = z * e x) (φ : Module.Dual ℂ R) :
    Step3Symmetrizer M (pairingMatrix e φ) := by
  constructor
  · ext i j
    change φ (e (Pi.single j 1) * e (Pi.single i 1)) = _
    rw [mul_comm]
    rfl
  · have hxy (x y : AssemblyVector) :
        x ⬝ᵥ (pairingMatrix e φ * M).mulVec y =
          x ⬝ᵥ (M.transpose * pairingMatrix e φ).mulVec y := by
      simp only [← Matrix.mulVec_mulVec]
      rw [pairingMatrix_apply, Matrix.dotProduct_transpose_mulVec, dotProduct_comm,
        pairingMatrix_apply, he, he]
      congr 1
      ring
    ext i j
    simpa using hxy (Pi.single i 1) (Pi.single j 1)

/-- All linear functionals, including degenerate pairings, parameterize
the full symmetrizer space used by `Step3MovingMember`. -/
def symmetrizerParameters (M : AssemblyMatrix) (e : AssemblyVector ≃ₗ[ℂ] R)
    (z : R) (he : ∀ x, e (M.mulVec x) = z * e x) :
    Module.Dual ℂ R →ₗ[ℂ] step3SymmetrizerSpace M :=
  (pairingMatrix e).codRestrict (step3SymmetrizerSpace M)
    (pairingMatrix_symmetrizer M e z he)

theorem symmetrizerParameters_surjective (M : AssemblyMatrix) (m : ℂ[X])
    (e : AssemblyVector ≃ₗ[ℂ] AdjoinRoot m)
    (he : ∀ x, e (M.mulVec x) = AdjoinRoot.root m * e x) :
    Function.Surjective (symmetrizerParameters M e (AdjoinRoot.root m) he) := by
  intro σ
  let B : BilinForm ℂ (AdjoinRoot m) := LinearMap.BilinForm.congr e σ.val.toBilin'
  have hi (y : AdjoinRoot m) : e.symm (AdjoinRoot.root m * y) = M.mulVec (e.symm y) := by
    apply e.injective
    simp only [e.apply_symm_apply, he]
  have hb (x y : AdjoinRoot m) :
      B (AdjoinRoot.root m * x) y = B x (AdjoinRoot.root m * y) := by
    simp only [B, LinearMap.BilinForm.congr_apply, Matrix.toBilin'_apply']
    rw [hi, hi, dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec,
      ← σ.property.2, Matrix.mulVec_mulVec]
  have hmul (x y : AdjoinRoot m) : B x y = B 1 (x * y) := by
    simpa only [mul_one] using cyclic_balancedForm m B hb x 1 y
  refine ⟨B 1, Subtype.ext ?_⟩
  ext i j
  have h := hmul (e (Pi.single i 1)) (e (Pi.single j 1))
  change B 1 (e (Pi.single i 1) * e (Pi.single j 1)) = σ.val i j
  simpa [B, LinearMap.BilinForm.congr_apply, Matrix.toBilin'_apply'] using h.symm

end SymmetrizerParameters

section RestrictedModel

open Polynomial

variable {T : Tensor3 ℂ 4 4 4} {c : AssemblyVector} {ω : AssemblyMatrix}

/-- The basis on the quotient can be chosen to agree with the actual three
columns in the restricted datum, so no exterior-square basis change is needed. -/
theorem basis_of_hyperplane_model (D : Step3RestrictedData T c ω)
    {R : Type*} [CommRing R] [Algebra ℂ R]
    (e : AssemblyVector ≃ₗ[ℂ] R) (g : R)
    (hg : ∀ r, r ∈ (embedding g).range ↔ D.ρ ⬝ᵥ e.symm r = 0) :
    ∃ b : Module.Basis (Fin 3) ℂ (Quotient g),
      ∀ i, embedding g (b i) = e (D.E.col i) := by
  let F := e.toLinearMap.comp D.E.mulVecLin
  have hF : Function.Injective F := e.injective.comp (frame_injective D)
  have hr : F.range = (embedding g).range := by
    ext r
    constructor
    · rintro ⟨y, rfl⟩
      apply (hg _).mpr
      change D.ρ ⬝ᵥ e.symm (e (D.E.mulVec y)) = 0
      rw [e.symm_apply_apply]
      exact (D.hyperplane _).mp ⟨y, rfl⟩
    · intro hr
      obtain ⟨y, hy⟩ := (D.hyperplane _).mpr ((hg r).mp hr)
      refine ⟨y, ?_⟩
      change e (D.E.mulVec y) = r
      rw [hy, e.apply_symm_apply]
  let f : (Fin 3 → ℂ) ≃ₗ[ℂ] Quotient g :=
    (LinearEquiv.ofInjective F hF).trans
      ((LinearEquiv.ofEq _ _ hr).trans
        (LinearEquiv.ofInjective (embedding g) (embedding_injective g)).symm)
  have hf (y : Fin 3 → ℂ) : embedding g (f y) = F y := by
    change embedding g ((LinearEquiv.ofInjective (embedding g)
      (embedding_injective g)).symm
        ((LinearEquiv.ofEq _ _ hr) ((LinearEquiv.ofInjective F hF) y))) = F y
    rw [LinearEquiv.ofInjective_symm_apply]
    rfl
  refine ⟨(Pi.basisFun ℂ (Fin 3)).map f, fun i ↦ ?_⟩
  simpa [F] using hf (Pi.single i 1)

/-- Fully constructed cyclic quotient coordinates for one restricted datum. -/
structure RestrictedModel (D : Step3RestrictedData T c ω) where
  q : ℂ[X]
  monic : q.Monic
  degree : q.natDegree = 3
  e : AssemblyVector ≃ₗ[ℂ] AdjoinRoot ((X - C D.θ) * q)
  intertwines : ∀ y, e ((assemblyCombination T c).mulVec y) = AdjoinRoot.root _ * e y
  basis : Module.Basis (Fin 3) ℂ (Quotient (rootDifference D.θ q))
  basis_image : ∀ i, embedding (rootDifference D.θ q) (basis i) = e (D.E.col i)

/-- The only input to the cyclic quotient model is the actual cyclic matrix
and the recorded restricted datum. Root, cubic dimension, and basis matching
are conclusions of the construction. -/
theorem exists_restrictedModel (D : Step3RestrictedData T c ω)
    (hM : AssemblyCyclic (assemblyCombination T c)) : Nonempty (RestrictedModel D) := by
  obtain ⟨m, hm, hd, e, he⟩ := exists_cyclic_coordinates _ hM
  let ℓ := (dotProductBilin ℂ ℂ D.ρ).comp e.symm.toLinearMap
  have hℓ := restricted_eigenFunctional D m e he
  have hroot := eigenFunctional_root m D.θ ℓ hℓ.1 hℓ.2
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hroot
  subst m
  have hqm : q.Monic := (monic_X_sub_C D.θ).of_mul_monic_left hm
  have hqd : q.natDegree = 3 := by
    rw [natDegree_mul (X_sub_C_ne_zero D.θ) hqm.ne_zero, natDegree_X_sub_C] at hd
    omega
  have hg : ∀ r, r ∈ (embedding (rootDifference D.θ q)).range ↔
      D.ρ ⬝ᵥ e.symm r = 0 := by
    intro r
    rw [embedding_range, eigenFunctional_kernel D.θ q ℓ hℓ.1 hℓ.2]
    rfl
  obtain ⟨b, hb⟩ := basis_of_hyperplane_model D e (rootDifference D.θ q) hg
  exact ⟨⟨q, hqm, hqd, e, he, b, hb⟩⟩

/-- A slice in the ambient cyclic algebra coordinates. -/
def RestrictedModel.operator {D : Step3RestrictedData T c ω} (C : RestrictedModel D)
    (A : AssemblyMatrix) : AdjoinRoot ((X - Polynomial.C D.θ) * C.q) →ₗ[ℂ]
      AdjoinRoot ((X - Polynomial.C D.θ) * C.q) := C.e.conj A.toLin'

end RestrictedModel

section ColumnCorrespondence

/-- Surjective changes of the symmetrizer parameters preserve independence
of both moving coefficient functionals. -/
theorem movingColumns_precomp {V U : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U] [Module ℂ U] (f : V →ₗ[ℂ] U) (hf : Function.Surjective f)
    (P Q : U →ₗ[ℂ] (Fin 3 → ℂ)) (h : Step3MovingColumns P Q) :
    Step3MovingColumns (P.comp f) (Q.comp f) := by
  obtain ⟨S, hS, p, q, hpq, hfac⟩ := h
  refine ⟨S, hS, p.comp f, q.comp f, ?_, fun x ↦ hfac (f x)⟩
  have hli := hpq.map' f.dualMap (LinearMap.ker_eq_bot.mpr
    (LinearMap.dualMap_injective_of_surjective hf))
  convert hli using 1
  funext i
  fin_cases i <;> rfl

/-- Matrix restriction is evaluation of the same bilinear alternating
product, with the ordered pair of frame columns unchanged. -/
theorem matrix_restriction_entry (E : Matrix (Fin 4) (Fin 3) ℂ)
    (S : AssemblyMatrix) (i j : Fin 3) :
    (E.transpose * S * E) i j = E.col i ⬝ᵥ S.mulVec (E.col j) := by
  change (∑ k, (∑ l, E l i * S l k) * E k j) =
    ∑ l, E l i * (∑ k, S l k * E k j)
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The skew restriction agrees with the alternating product under every
multiplication pairing, with no nondegeneracy condition. -/
theorem restricted_pairing_entry {R : Type*} [CommRing R] [Algebra ℂ R]
    (e : AssemblyVector ≃ₗ[ℂ] R) (φ : Module.Dual ℂ R)
    (E : Matrix (Fin 4) (Fin 3) ℂ) (A : AssemblyMatrix) (i j : Fin 3) :
    (E.transpose * assemblySkewFor (pairingMatrix e φ) A * E) i j =
      φ (e (E.col i) * e (A.mulVec (E.col j)) -
        e (E.col j) * e (A.mulVec (E.col i))) := by
  rw [matrix_restriction_entry]
  simp only [assemblySkewFor, Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec]
  rw [pairingMatrix_apply, Matrix.dotProduct_transpose_mulVec, dotProduct_comm,
    pairingMatrix_apply, ← map_sub]
  congr 1
  ring

variable {T : Tensor3 ℂ 4 4 4} {c : AssemblyVector} {ω : AssemblyMatrix}
  {D : Step3RestrictedData T c ω}

/-- The induced operator agrees with applying the original slice between
the hyperplane injection and the quotient projection. -/
@[simp] theorem RestrictedModel.operator_image (C : RestrictedModel D)
    (A : AssemblyMatrix) (x : AssemblyVector) : C.operator A (C.e x) = C.e (A.mulVec x) := by
  change C.e (A.mulVec (C.e.symm (C.e x))) = C.e (A.mulVec x)
  rw [C.e.symm_apply_apply]

/-- Exact equality of the two restriction-column presentations. -/
theorem RestrictedModel.column_correspondence (C : RestrictedModel D) (A : AssemblyMatrix) :
    (step3RestrictionOn (assemblyCombination T c) D.E A).comp
      (symmetrizerParameters _ C.e (AdjoinRoot.root _) C.intertwines) =
        ambientColumn (rootDifference D.θ C.q) C.basis (C.operator A) := by
  ext φ i
  have hentry (j k : Fin 3) := restricted_pairing_entry C.e φ D.E A j k
  have hp (j k : Fin 3) :
      φ (embedding (rootDifference D.θ C.q)
        (C.basis j * induced (rootDifference D.θ C.q) (C.operator A) (C.basis k) -
          C.basis k * induced (rootDifference D.θ C.q) (C.operator A) (C.basis j))) =
        φ (C.e (D.E.col j) * C.e (A.mulVec (D.E.col k)) -
          C.e (D.E.col k) * C.e (A.mulVec (D.E.col j))) := by
    rw [embedding_alternating_product, C.basis_image, C.basis_image,
      RestrictedModel.operator_image, RestrictedModel.operator_image]
  change step3Restriction D.E (pairingMatrix C.e φ) A i =
    φ (embedding (rootDifference D.θ C.q)
      (MovingQuadratic.alternatingProducts C.basis (induced _ (C.operator A)) i))
  fin_cases i
  · exact (hentry 0 1).trans (hp 0 1).symm
  · exact (hentry 0 2).trans (hp 0 2).symm
  · exact (hentry 1 2).trans (hp 1 2).symm

/-- The recorded moving alternative gives exactly the product-column
alternative consumed by `character_of_moving_products`. -/
theorem RestrictedModel.moving_products (C : RestrictedModel D) (h : Step3MovingMember D) :
    Step3MovingColumns
      (MovingQuadratic.productColumn C.basis (induced (rootDifference D.θ C.q)
        (C.operator (assemblyCombination T D.a))))
      (MovingQuadratic.productColumn C.basis (induced (rootDifference D.θ C.q)
        (C.operator (assemblyCombination T D.b)))) := by
  apply moving_products_of_ambient
  rw [← C.column_correspondence, ← C.column_correspondence]
  exact movingColumns_precomp _ (symmetrizerParameters_surjective _ _ C.e C.intertwines) _ _ h

end ColumnCorrespondence

section MovingCharacter

open Polynomial

variable {T : Tensor3 ℂ 4 4 4} {c : AssemblyVector} {ω : AssemblyMatrix}
  {D : Step3RestrictedData T c ω}

/-- The socle and simultaneous eigen-identities furnished by the moving
alternative, in the quotient constructed from the recorded eigen-hyperplane. -/
structure MovingCharacter (C : RestrictedModel D) where
  k : Quotient (rootDifference D.θ C.q)
  ρ : Quotient (rootDifference D.θ C.q) →ₐ[ℂ] ℂ
  ne_zero : k ≠ 0
  socle : ∀ y, k * y = ρ y • k
  a_eigen :
    let A := induced (rootDifference D.θ C.q) (C.operator (assemblyCombination T D.a))
    A k = ρ (A 1) • k ∧ ∀ y, ρ (A y) = ρ (A 1) * ρ y
  b_eigen :
    let B := induced (rootDifference D.θ C.q) (C.operator (assemblyCombination T D.b))
    B k = ρ (B 1) • k ∧ ∀ y, ρ (B y) = ρ (B 1) * ρ y

/-- The algebraic character is obtained by applying the existing theorem,
after proving every quotient and moving-column hypothesis from the datum. -/
theorem RestrictedModel.character (C : RestrictedModel D) (h : Step3MovingMember D) :
    Nonempty (MovingCharacter C) := by
  obtain ⟨k, ρ, hk, hs, ha, hb⟩ := MovingQuadratic.character_of_moving_products C.basis
    _ _ (C.moving_products h)
  exact ⟨⟨k, ρ, hk, hs, ha, hb⟩⟩

/-- Pointwise quotient-algebra correspondence without additional assumptions
on Jordan type, eigenvalue multiplicity, or the quotient radical. -/
theorem character_of_restrictedData (D : Step3RestrictedData T c ω)
    (hM : AssemblyCyclic (assemblyCombination T c)) (h : Step3MovingMember D) :
    ∃ C : RestrictedModel D, Nonempty (MovingCharacter C) := by
  obtain ⟨C⟩ := exists_restrictedModel D hM
  exact ⟨C, C.character h⟩

/-- The construction keeps the same nonempty open set as the moving input.
It introduces no new generic selection or descent obligation. -/
theorem character_of_movingInput (T : Tensor3 ℂ 4 4 4) (h : Step3MovingInput T) :
    AssemblyGeneral T (fun c ω ↦ ∃ D : Step3RestrictedData T c ω,
      ∃ C : RestrictedModel D, Nonempty (MovingCharacter C)) := by
  obtain ⟨q, hq, h⟩ := h
  refine ⟨q, hq, fun c ω hdata hq ↦ ?_⟩
  obtain ⟨D, hD⟩ := h c ω hdata hq
  exact ⟨D, character_of_restrictedData D hdata.1 hD⟩

/-- The character selects a root of the cubic cofactor itself. -/
theorem cofactor_character_root (θ : ℂ) (q : ℂ[X])
    (ρ : Quotient (rootDifference θ q) →ₐ[ℂ] ℂ) :
    q.IsRoot (ρ (projection (rootDifference θ q) (AdjoinRoot.root _))) := by
  apply MovingQuadratic.socle_character_root ρ
  apply (cofactorEquiv θ q).injective
  rw [map_zero, ← Polynomial.aeval_algHom_apply]
  simp [cofactorEquiv_projection, cofactorProjection, AdjoinRoot.algHomOfDvd_root,
    AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

/-- The nonzero socle vector lifts to an actual right eigenvector of the
recorded matrix, at the root selected by the quotient character. -/
theorem MovingCharacter.lifted_eigenvector {C : RestrictedModel D} (S : MovingCharacter C) :
    let v := C.e.symm (embedding (rootDifference D.θ C.q) S.k)
    v ≠ 0 ∧ (assemblyCombination T c).mulVec v =
      S.ρ (projection (rootDifference D.θ C.q) (AdjoinRoot.root _)) • v := by
  dsimp only
  have h := lifted_socle_identity (rootDifference D.θ C.q) S.k S.ne_zero S.ρ S.socle
  refine ⟨fun hz ↦ h.1 (C.e.symm.injective (hz.trans (map_zero _).symm)), ?_⟩
  apply C.e.injective
  rw [C.intertwines, C.e.apply_symm_apply, map_smul, C.e.apply_symm_apply, h.2]

end MovingCharacter

section CharacteristicModulus

open Polynomial

/-- The cyclic intertwining identity extends to every polynomial. -/
theorem cyclic_coordinates_polynomial (M : AssemblyMatrix) (m : ℂ[X])
    (e : AssemblyVector ≃ₗ[ℂ] AdjoinRoot m)
    (he : ∀ x, e (M.mulVec x) = AdjoinRoot.root m * e x) (p : ℂ[X]) :
    ∀ x, e ((Polynomial.aeval M p).mulVec x) = AdjoinRoot.mk m p * e x := by
  induction p using Polynomial.induction_on with
  | C a =>
    intro x
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
      Matrix.one_mulVec, map_smul, AdjoinRoot.mk_C]
    change a • e x = algebraMap ℂ (AdjoinRoot m) a * e x
    exact Algebra.smul_def a (e x)
  | add p q hp hq =>
    intro x
    rw [map_add, Matrix.add_mulVec, map_add, hp, hq, map_add, add_mul]
  | monomial n a hp =>
    intro x
    rw [show C a * X ^ (n + 1) = X * (C a * X ^ n) by ring]
    have hmul : Polynomial.aeval M (X * (C a * X ^ n)) =
        M * Polynomial.aeval M (C a * X ^ n) := by
      simpa only [Polynomial.aeval_X] using
        (map_mul (Polynomial.aeval M) X (C a * X ^ n))
    have hmk : AdjoinRoot.mk m (X * (C a * X ^ n)) =
        AdjoinRoot.root m * AdjoinRoot.mk m (C a * X ^ n) := by
      simpa only [AdjoinRoot.mk_X] using
        (map_mul (AdjoinRoot.mk m) X (C a * X ^ n))
    rw [hmul, ← Matrix.mulVec_mulVec, he, hp, hmk, mul_assoc]

/-- The constructed monic quartic is the characteristic polynomial of the
recorded matrix, so its cofactor has the literal meaning used in the notes. -/
theorem cyclic_modulus_eq_charpoly (M : AssemblyMatrix) (m : ℂ[X])
    (hm : m.Monic) (hd : m.natDegree = 4) (e : AssemblyVector ≃ₗ[ℂ] AdjoinRoot m)
    (he : ∀ x, e (M.mulVec x) = AdjoinRoot.root m * e x) : m = M.charpoly := by
  have h := cyclic_coordinates_polynomial M m e he M.charpoly (e.symm 1)
  rw [Matrix.aeval_self_charpoly, Matrix.zero_mulVec, map_zero,
    e.apply_symm_apply, mul_one] at h
  exact (eq_of_monic_of_dvd_of_natDegree_le hm M.charpoly_monic
    (AdjoinRoot.mk_eq_zero.mp h.symm) (by simp [hd])).symm

variable {T : Tensor3 ℂ 4 4 4} {c : AssemblyVector} {ω : AssemblyMatrix}
  {D : Step3RestrictedData T c ω}

theorem RestrictedModel.modulus_eq_charpoly (C : RestrictedModel D) :
    (X - Polynomial.C D.θ) * C.q = (assemblyCombination T c).charpoly := by
  apply cyclic_modulus_eq_charpoly _ _ ((monic_X_sub_C D.θ).mul C.monic) _ C.e C.intertwines
  rw [natDegree_mul (X_sub_C_ne_zero D.θ) C.monic.ne_zero,
    natDegree_X_sub_C, C.degree]

theorem RestrictedModel.cofactor_eq (C : RestrictedModel D) :
    C.q = (assemblyCombination T c).charpoly /ₘ (X - Polynomial.C D.θ) := by
  rw [← C.modulus_eq_charpoly, mul_divByMonic_cancel_left _ (monic_X_sub_C D.θ)]

end CharacteristicModulus

end Maxrank444.MovingQuotient
