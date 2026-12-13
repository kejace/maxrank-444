module

public import Maxrank444.Closure.Step3Geometry

/-!
# Algebra for the moving member on a repeated component

The calculations follow §1, equation (3), and §2.3 of
`docs/research/step3_final_closure.md`, checked in `step3_audit.md`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.MovingRepeated

open scoped BigOperators

section RestrictionAlgebra

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- Removing multiplication by `C(1)` makes the radical vector vanish and
puts the image in its annihilator. This does not require a reduced algebra. -/
theorem radical_normalization (C : R →ₗ[ℂ] R) (k : R)
    (h : ∀ y, k * C y = y * C k) :
    C k = k * C 1 ∧ C k - k * C 1 = 0 ∧
      ∀ y, k * (C y - y * C 1) = 0 := by
  have hk : C k = k * C 1 := by simpa using (h 1).symm
  refine ⟨hk, sub_eq_zero.mpr hk, fun y ↦ ?_⟩
  rw [mul_sub, h y, hk]
  ring

/-- Every alternating product occurring in the restriction lies in `Ann(k)`. -/
theorem alternating_product_annihilated (C : R →ₗ[ℂ] R) (k : R)
    (h : ∀ y, k * C y = y * C k) (x y : R) :
    k * (x * C y - y * C x) = 0 := by
  calc
    k * (x * C y - y * C x) = x * (k * C y) - y * (k * C x) := by ring
    _ = 0 := by rw [h y, h x]; ring

/-- The two independent moving coefficients force the principal ideal `kR`
to be a line in the three-dimensional quotient algebra. -/
theorem multiplication_range_finrank [FiniteDimensional ℂ R]
    (hdim : Module.finrank ℂ R = 3) (k u v : R) (hk : k ≠ 0)
    (huv : LinearIndependent ℂ ![u, v]) (hu : k * u = 0) (hv : k * v = 0) :
    Module.finrank ℂ (LinearMap.range (LinearMap.mulLeft ℂ k)) = 1 := by
  let L := LinearMap.mulLeft ℂ k
  have hs : Submodule.span ℂ (Set.range ![u, v]) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hu
    · exact hv
  have hker : 2 ≤ Module.finrank ℂ L.ker := by
    have hd := finrank_span_eq_card huv
    simpa only [Fintype.card_fin, hd] using Submodule.finrank_mono hs
  have hpos : 0 < Module.finrank ℂ L.range := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    refine ⟨⟨k, ⟨1, mul_one k⟩⟩, ?_⟩
    intro hz
    exact hk (congrArg Subtype.val hz)
  have hrank := L.finrank_range_add_finrank_ker
  rw [hdim] at hrank
  change Module.finrank ℂ L.range = 1
  omega

/-- A one-dimensional principal ideal determines an algebra character, even
when the ambient algebra has nilpotents. -/
theorem character_of_multiplication_line [FiniteDimensional ℂ R]
    (k : R) (hk : k ≠ 0)
    (hdim : Module.finrank ℂ (LinearMap.range (LinearMap.mulLeft ℂ k)) = 1) :
    ∃ ρ : R →ₐ[ℂ] ℂ, ∀ x, k * x = ρ x • k := by
  let L := LinearMap.mulLeft ℂ k
  have hline : L.range = Submodule.span ℂ {k} :=
    eq_span_singleton_of_mem_of_finrank_eq_one hdim ⟨1, mul_one k⟩ hk
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ hk
  let ρ : R →ₗ[ℂ] ℂ := f.comp L
  have hscalar (x : R) : k * x = ρ x • k := by
    have hx : k * x ∈ Submodule.span ℂ {k} := hline ▸ ⟨x, rfl⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx
    have hρ : ρ x = a := by
      change f (k * x) = a
      rw [← ha, map_smul, hf, smul_eq_mul, mul_one]
    exact hρ ▸ ha.symm
  refine ⟨AlgHom.ofLinearMap ρ ?_ ?_, hscalar⟩
  · change f (k * 1) = 1
    simpa only [mul_one] using hf
  · intro x y
    change f (k * (x * y)) = ρ x * ρ y
    rw [← mul_assoc, hscalar x, smul_mul_assoc, hscalar y,
      smul_smul, map_smul, hf, smul_eq_mul, mul_one]

/-- The socle character is simultaneously a left eigenvector for every
restricted operator whose alternating product has radical `k`. -/
theorem character_eigenrows (k : R) (hk : k ≠ 0) (ρ : R →ₐ[ℂ] ℂ)
    (hρ : ∀ x, k * x = ρ x • k) (C : R →ₗ[ℂ] R)
    (h : ∀ y, k * C y = y * C k) :
    C k = ρ (C 1) • k ∧ ∀ y, ρ (C y) = ρ (C 1) * ρ y := by
  have hC : C k = ρ (C 1) • k := by
    rw [(radical_normalization C k h).1, hρ]
  refine ⟨hC, fun y ↦ ?_⟩
  apply (smul_left_injective ℂ hk)
  change ρ (C y) • k = (ρ (C 1) * ρ y) • k
  rw [← hρ, h y, hC, mul_smul_comm, mul_comm y k, hρ, smul_smul]

/-- The quotient-algebra part of (3): independent coefficient vectors for one
alternating restriction produce a common socle character and both eigen-identities. -/
theorem moving_restriction_character [FiniteDimensional ℂ R]
    (hdim : Module.finrank ℂ R = 3) (C : Fin 2 → R →ₗ[ℂ] R)
    (v : Fin 2 → R) (hv : LinearIndependent ℂ v) (S : R → R → ℂ)
    (hS : ∃ x y, S x y ≠ 0) (k : R) (hk : k ≠ 0)
    (hrad : ∀ y, S k y = 0)
    (hfactor : ∀ i x y, x * C i y - y * C i x = S x y • v i) :
    ∃ ρ : R →ₐ[ℂ] ℂ, (∀ x, k * x = ρ x • k) ∧
      ∀ i, C i k = ρ (C i 1) • k ∧
        ∀ y, ρ (C i y) = ρ (C i 1) * ρ y := by
  have hC (i : Fin 2) (y : R) : k * C i y = y * C i k := by
    apply sub_eq_zero.mp
    rw [hfactor, hrad, zero_smul]
  obtain ⟨x, y, hxy⟩ := hS
  have hann (i : Fin 2) : k * v i = 0 := by
    have hz := alternating_product_annihilated (C i) k (hC i) x y
    rw [hfactor, mul_smul_comm] at hz
    exact (smul_eq_zero_iff_right hxy).mp hz
  have hvpair : LinearIndependent ℂ ![v 0, v 1] := by
    have he : ![v 0, v 1] = v := by
      ext i
      fin_cases i <;> rfl
    rw [he]
    exact hv
  obtain ⟨ρ, hρ⟩ := character_of_multiplication_line k hk
    (multiplication_range_finrank hdim k (v 0) (v 1) hk hvpair (hann 0) (hann 1))
  exact ⟨ρ, hρ, fun i ↦ character_eigenrows k hk ρ hρ (C i) (hC i)⟩

end RestrictionAlgebra

/-- The character selected in the quotient is evaluation at an actual root
of its defining polynomial; repeated roots are allowed. -/
theorem quotient_character_isRoot (p : Polynomial ℂ)
    (ρ : AdjoinRoot p →ₐ[ℂ] ℂ) : p.IsRoot (ρ (AdjoinRoot.root p)) := by
  simpa only [Polynomial.IsRoot, Polynomial.aeval_def, Algebra.algebraMap_self,
    Polynomial.eval₂_id] using AdjoinRoot.aeval_algHom_eq_zero p ρ

section EigenpairCoefficients

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Uniqueness of the normalized first eigenvector coefficient. Applied to
`L=M-νI`, the scalar `b` is `θ-ν`, which is nonzero for the simple root. -/
theorem normalized_correction (L : V →ₗ[ℂ] V) (l : V →ₗ[ℂ] ℂ)
    (e f x : V) (a b : ℂ) (hb : b ≠ 0)
    (hLf : L f = b • f) (hLx : L x = a • f)
    (hle : l e = 1) (hlf : l f = 0) (hlx : l x = 0)
    (hker : ∀ y, L y = 0 → ∃ c : ℂ, y = c • e) :
    x = (a / b) • f := by
  have hz : L (x - (a / b) • f) = 0 := by
    rw [map_sub, map_smul, hLx, hLf, smul_smul, div_mul_cancel₀ a hb, sub_self]
  obtain ⟨c, hc⟩ := hker _ hz
  have hc0 : c = 0 := by
    have hh := congrArg l hc
    simpa only [map_sub, map_smul, hlx, hlf, hle, smul_eq_mul,
      mul_zero, sub_zero, mul_one] using hh.symm
  exact sub_eq_zero.mp (by simpa only [hc0, zero_smul] using hc)

/-- Applying the normalized left eigenvector to the first two exact coefficient
equations gives the perturbation formulas in §2.3. No power-series convergence
or differentiation of a chosen complex branch is used. -/
theorem eigenvalue_coefficients (M X : V →ₗ[ℂ] V) (l : V →ₗ[ℂ] ℂ)
    (e e₁ e₂ : V) (ν ν₁ ν₂ : ℂ)
    (hleft : ∀ y, l (M y) = ν * l y)
    (hle : l e = 1) (hl₁ : l e₁ = 0) (hl₂ : l e₂ = 0)
    (h₁ : M e₁ + X e = ν • e₁ + ν₁ • e)
    (h₂ : M e₂ + X e₁ = ν • e₂ + ν₁ • e₁ + ν₂ • e) :
    ν₁ = l (X e) ∧ ν₂ = l (X e₁) := by
  constructor
  · have h := congrArg l h₁
    simpa only [map_add, map_smul, hleft, hle, hl₁, smul_eq_mul,
      mul_zero, mul_one, zero_add] using h.symm
  · have h := congrArg l h₂
    simpa only [map_add, map_smul, hleft, hle, hl₁, hl₂, smul_eq_mul,
      mul_zero, mul_one, zero_add] using h.symm

/-- The row inclusion in (3) annihilates every first correction on the repeated
eigenline, once both rows annihilate that line. -/
theorem row_span_annihilates_correction (X : V →ₗ[ℂ] V)
    (l ρ : V →ₗ[ℂ] ℂ) (f x : V)
    (hrow : l.comp X ∈ Submodule.span ℂ ({l, ρ} : Set (V →ₗ[ℂ] ℂ)))
    (hx : x ∈ Submodule.span ℂ ({f} : Set V)) (hlf : l f = 0) (hρf : ρ f = 0) :
    l (X x) = 0 := by
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hrow
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
  have hf : l (X f) = 0 := by
    have h := LinearMap.congr_fun hab f
    simpa only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      hlf, hρf, smul_zero, add_zero] using h.symm
  rw [← hc, map_smul, map_smul, hf, smul_zero]

/-- The exact vanishing computation for a simple moving root adjacent to a
multiple root: (3) puts the first correction on the other eigenline, and its
row inclusion then kills the second eigenvalue coefficient. -/
theorem moving_simple_second_coefficient_zero
    (M X : V →ₗ[ℂ] V) (l ρ : V →ₗ[ℂ] ℂ)
    (e f e₁ e₂ : V) (ν θ ν₁ ν₂ a : ℂ) (hne : θ ≠ ν)
    (hleft : ∀ y, l (M y) = ν * l y) (hMf : M f = θ • f)
    (hle : l e = 1) (hlf : l f = 0) (hρf : ρ f = 0)
    (hl₁ : l e₁ = 0) (hl₂ : l e₂ = 0)
    (hker : ∀ y, M y = ν • y → ∃ c : ℂ, y = c • e)
    (hforce : X e = ν₁ • e + a • f)
    (hrow : l.comp X ∈ Submodule.span ℂ ({l, ρ} : Set (V →ₗ[ℂ] ℂ)))
    (h₁ : M e₁ + X e = ν • e₁ + ν₁ • e)
    (h₂ : M e₂ + X e₁ = ν • e₂ + ν₁ • e₁ + ν₂ • e) : ν₂ = 0 := by
  let L := M - ν • LinearMap.id
  have hLf : L f = (θ - ν) • f := by
    simp only [L, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      hMf, sub_smul]
  have hL₁ : L e₁ = -a • f := by
    change M e₁ - ν • e₁ = -a • f
    calc
      _ = (M e₁ + X e) - (ν • e₁ + ν₁ • e) - a • f := by rw [hforce]; abel
      _ = -a • f := by rw [h₁, sub_self, zero_sub, neg_smul]
  have hcor := normalized_correction L l e f e₁ (-a) (θ - ν)
    (sub_ne_zero.mpr hne) hLf hL₁ hle hlf hl₁ (fun y hy ↦
      hker y (sub_eq_zero.mp hy))
  have hmem : e₁ ∈ Submodule.span ℂ ({f} : Set V) :=
    Submodule.mem_span_singleton.mpr ⟨-a / (θ - ν), hcor.symm⟩
  rw [(eigenvalue_coefficients M X l e e₁ e₂ ν ν₁ ν₂ hleft hle hl₁ hl₂ h₁ h₂).2]
  exact row_span_annihilates_correction X l ρ f e₁ hrow hmem hlf hρf

/-- Polarization turns vanishing second directional coefficients into vanishing
mixed coefficients for a symmetric Hessian in characteristic zero. -/
theorem hessian_zero_of_directional_zero (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ)
    (hsym : ∀ x y, B x y = B y x) (hdiag : ∀ x, B x x = 0) :
    ∀ x y, B x y = 0 := by
  intro x y
  have h := hdiag (x + y)
  simp only [map_add, LinearMap.add_apply, hdiag, zero_add, add_zero] at h
  rw [← hsym x y] at h
  linear_combination (1 / 2 : ℂ) * h

/-- The alternating form on the three-dimensional restricted algebra always
has a nonzero radical vector. This uses only the odd skew determinant identity. -/
theorem alternating_radical_of_finrank_three [FiniteDimensional ℂ V]
    (hdim : Module.finrank ℂ V = 3) (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ)
    (hdiag : ∀ x, B x x = 0) : ∃ k : V, k ≠ 0 ∧ ∀ y, B k y = 0 := by
  let b := Module.finBasisOfFinrankEq ℂ V hdim
  let A : Matrix (Fin 3) (Fin 3) ℂ := fun i j ↦ B (b i) (b j)
  have hswap (x y : V) : B x y = -B y x := by
    have h := hdiag (x + y)
    simp only [map_add, LinearMap.add_apply, hdiag, zero_add, add_zero] at h
    linear_combination h
  have hskew : A.transpose = -A := by
    ext i j
    exact hswap (b j) (b i)
  have hdet : A.det = 0 := by
    have h := congrArg Matrix.det hskew
    simp only [Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin] at h
    norm_num at h
    linear_combination (1 / 2 : ℂ) * h
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let k := ∑ i, v i • b i
  have hk : k ≠ 0 := by
    intro hz
    apply hv
    ext i
    exact Fintype.linearIndependent_iff.mp b.linearIndependent v hz i
  have hcol (i : Fin 3) : B (b i) k = 0 := by
    have hi := congrFun hAv i
    simpa only [k, map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct,
      A, mul_comm, Pi.zero_apply] using hi
  have hrow (i : Fin 3) : B k (b i) = 0 := by rw [hswap, hcol, neg_zero]
  refine ⟨k, hk, fun y ↦ ?_⟩
  rw [← b.sum_repr y]
  simp only [map_sum, map_smul, hrow, smul_zero, Finset.sum_const_zero]

end EigenpairCoefficients

/-- The complete pointwise quotient calculation: no radical vector, socle
character, or annihilator-dimension bound is supplied as an extra hypothesis. -/
theorem moving_alternating_character {R : Type*} [CommRing R] [Algebra ℂ R]
    [FiniteDimensional ℂ R] (hdim : Module.finrank ℂ R = 3)
    (C : Fin 2 → R →ₗ[ℂ] R) (v : Fin 2 → R) (hv : LinearIndependent ℂ v)
    (B : R →ₗ[ℂ] R →ₗ[ℂ] ℂ) (hB : B ≠ 0) (hdiag : ∀ x, B x x = 0)
    (hfactor : ∀ i x y, x * C i y - y * C i x = B x y • v i) :
    ∃ (k : R) (ρ : R →ₐ[ℂ] ℂ), k ≠ 0 ∧ (∀ x, k * x = ρ x • k) ∧
      ∀ i, C i k = ρ (C i 1) • k ∧
        ∀ y, ρ (C i y) = ρ (C i 1) * ρ y := by
  have hnonzero : ∃ x y, B x y ≠ 0 := by
    by_contra! hz
    apply hB
    ext x y
    exact hz x y
  obtain ⟨k, hk, hrad⟩ := alternating_radical_of_finrank_three hdim B hdiag
  obtain ⟨ρ, hρ, hC⟩ := moving_restriction_character hdim C v hv
    (fun x y ↦ B x y) hnonzero k hk hrad hfactor
  exact ⟨k, ρ, hk, hρ, hC⟩

/-- Translation is an exact polynomial substitution, so a section through a
known point of a basic open supplies a polynomial open on the plane. -/
theorem translate_polynomial_eval (q : MvPolynomial (Fin 4) ℂ)
    (a c : AssemblyVector) :
    MvPolynomial.eval c (MvPolynomial.eval₂ MvPolynomial.C
      (fun i ↦ MvPolynomial.X i + MvPolynomial.C (a i)) q) =
        MvPolynomial.eval (c + a) q := by
  rw [← MvPolynomial.eval_assoc]
  apply congrArg (fun z ↦ MvPolynomial.eval z q)
  ext i
  simp

/-- Descent along `M ↦ M-ell(M)I`. A single affine section through the
nonvanishing witness suffices; the open need not meet `ell=0` before translation. -/
theorem descend_general_to_plane (ell : AssemblyVector →ₗ[ℂ] ℂ)
    (hell : ell (Pi.single 0 1) = 1) (P : AssemblyVector → Prop)
    (h : Step3GeneralOn Set.univ (fun c ↦ P (c - ell c • Pi.single 0 1))) :
    Step3GeneralOn (ell.ker : Set AssemblyVector) P := by
  obtain ⟨q, ⟨c₀, _, hq₀⟩, hq⟩ := h
  let a : AssemblyVector := ell c₀ • Pi.single 0 1
  let q' := MvPolynomial.eval₂ MvPolynomial.C
    (fun i ↦ MvPolynomial.X i + MvPolynomial.C (a i)) q
  have ha : ell a = ell c₀ := by simp [a, hell]
  have hb₀ : ell (c₀ - a) = 0 := by rw [map_sub, ha, sub_self]
  refine ⟨q', ⟨c₀ - a, hb₀, ?_⟩, ?_⟩
  · simpa only [q', translate_polynomial_eval, sub_add_cancel] using hq₀
  · intro b hb hqb
    have hb' : ell b = 0 := hb
    have hqba : MvPolynomial.eval (b + a) q ≠ 0 := by
      simpa only [q', translate_polynomial_eval] using hqb
    have hp := hq (b + a) (Set.mem_univ _) hqba
    have he : b + a - ell (b + a) • Pi.single 0 1 = b := by
      rw [map_add, hb', zero_add, ha]
      exact add_sub_cancel_right b a
    simpa only [he] using hp

/-- The two-vector inclusion in (3) gives the orbit bound required by the
kernel-lines interface, including when the two displayed vectors coincide. -/
theorem orbit_finrank_le_two_of_pair (T : Tensor3 ℂ 4 4 4) (e f : AssemblyVector)
    (h : ∀ c, (assemblyCombination T c).mulVec e ∈
      Submodule.span ℂ ({e, f} : Set AssemblyVector)) :
    Module.finrank ℂ (step3Orbit T e) ≤ 2 := by
  have hle : step3Orbit T e ≤ Submodule.span ℂ ({e, f} : Set AssemblyVector) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨c, rfl⟩
    exact h c
  have hrange : Set.range ![e, f] = ({e, f} : Set AssemblyVector) := by
    ext x
    simp [or_comm]
  have hsmall : Module.finrank ℂ (Submodule.span ℂ ({e, f} : Set AssemblyVector)) ≤ 2 := by
    have hd := finrank_range_le_card (R := ℂ) ![e, f]
    change Module.finrank ℂ (Submodule.span ℂ (Set.range ![e, f])) ≤ 2 at hd
    rw [hrange] at hd
    exact hd
  exact (Submodule.finrank_mono hle).trans hsmall

end Maxrank444.MovingRepeated
