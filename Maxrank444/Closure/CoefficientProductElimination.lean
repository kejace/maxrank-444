module

public import Maxrank444.Closure.Step1Pfaffian

/-!
# Multiplication component of the coefficient elimination

Exact resolvent and annihilator calculations for §4.2 of
`docs/research/step1_omega_pfaffian.md` and audit Part B.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step1Closure.CoefficientProductElimination

open scoped BigOperators
open LinearMap (BilinForm)
open Polynomial

section SpectralIdentities

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The spectral trilinear expression, before choosing a cyclic algebra. -/
def spectralTriple (ℓ : Fin 4 → V →ₗ[ℂ] ℂ) (d : Fin 4 → ℂ)
    (v w y : V) : ℂ := ∑ i, ℓ i v * ℓ i w * ℓ i y / d i

/-- The same expression bundled as a trilinear map for `resolvent_scaling`. -/
def spectralTripleMap (ℓ : Fin 4 → V →ₗ[ℂ] ℂ) (d : Fin 4 → ℂ) :
    V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] ℂ :=
  ∑ i, (d i)⁻¹ • (ℓ i).smulRight ((ℓ i).smulRight (ℓ i))

theorem spectralTripleMap_apply (ℓ : Fin 4 → V →ₗ[ℂ] ℂ) (d : Fin 4 → ℂ)
    (v w y : V) : spectralTripleMap ℓ d v w y = spectralTriple ℓ d v w y := by
  simp only [spectralTripleMap, spectralTriple, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.smulRight_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem spectralTripleMap_swap₁₂ (ℓ : Fin 4 → V →ₗ[ℂ] ℂ) (d : Fin 4 → ℂ)
    (v w y : V) : spectralTripleMap ℓ d v w y = spectralTripleMap ℓ d w v y := by
  simp only [spectralTripleMap_apply, spectralTriple]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem spectralTripleMap_swap₂₃ (ℓ : Fin 4 → V →ₗ[ℂ] ℂ) (d : Fin 4 → ℂ)
    (v w y : V) : spectralTripleMap ℓ d v w y = spectralTripleMap ℓ d v y w := by
  simp only [spectralTripleMap_apply, spectralTriple]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The first identity in (8), using the normalized resolvent columns. -/
theorem spectralTriple_unit (ℓ : Fin 4 → V →ₗ[ℂ] ℂ) (d : Fin 4 → ℂ)
    (B : BilinForm ℂ V) (u : V) (hu : ∀ i, ℓ i u = 1)
    (hexp : ∀ v w, (∑ i, ℓ i v * ℓ i w / d i) = B v w) (v w : V) :
    spectralTriple ℓ d u v w = B v w := by
  simpa only [spectralTriple, hu, one_mul] using hexp v w

/-- The second identity in (8). The eigenvalue terms cancel term by term. -/
theorem spectralTriple_boundary (ℓ : Fin 4 → V →ₗ[ℂ] ℂ) (d μ : Fin 4 → ℂ)
    (B : BilinForm ℂ V) (M : V →ₗ[ℂ] V) (u : V)
    (hexp : ∀ v w, (∑ i, ℓ i v * ℓ i w / d i) = B v w)
    (hM : ∀ i v, ℓ i (M v) = μ i * ℓ i v + B u v) (v w y : V) :
    spectralTriple ℓ d (M v) w y - spectralTriple ℓ d v (M w) y =
      B u v * B w y - B u w * B v y := by
  simp only [spectralTriple, ← Finset.sum_sub_distrib, hM]
  calc
    (∑ i, ((μ i * ℓ i v + B u v) * ℓ i w * ℓ i y / d i -
        ℓ i v * (μ i * ℓ i w + B u w) * ℓ i y / d i)) =
        ∑ i, (B u v * (ℓ i w * ℓ i y / d i) -
          B u w * (ℓ i v * ℓ i y / d i)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = B u v * B w y - B u w * B v y := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hexp, hexp]

end SpectralIdentities

section CyclicTrilinear

variable (m : ℂ[X])

local notation "R" => UpperBound.Step2Cyclic.D m
local notation "z" => AdjoinRoot.root m

/-- Fixing the last argument gives a bilinear form. -/
def sliceThird (T : R →ₗ[ℂ] R →ₗ[ℂ] R →ₗ[ℂ] ℂ) (y : R) : BilinForm ℂ R where
  toFun v := (T v).flip y
  map_add' v w := by ext x; simp
  map_smul' a v := by ext x; simp

/-- A symmetric trilinear form balanced for `z` factors through triple
multiplication. This is the factorization used to prove (9). -/
theorem triple_factors (T : R →ₗ[ℂ] R →ₗ[ℂ] R →ₗ[ℂ] ℂ)
    (h12 : ∀ v w y, T v w y = T w v y)
    (h23 : ∀ v w y, T v w y = T v y w)
    (hz : ∀ v w y, T (z * v) w y = T v (z * w) y) (v w y : R) :
    T v w y = T 1 1 (v * w * y) := by
  have hbal (a b c t : R) : T (a * b) c t = T b (a * c) t :=
    UpperBound.Step1Pfaffian.balanced_of_Lz m (sliceThird m T t)
      (fun b c ↦ hz b c t) a b c
  calc
    T v w y = T 1 (v * w) y := by simpa only [mul_one] using hbal v 1 w y
    _ = T (v * w) y 1 := (h12 _ _ _).trans (h23 _ _ _)
    _ = T 1 ((v * w) * y) 1 := by simpa only [mul_one] using hbal (v * w) 1 y 1
    _ = T 1 1 (v * w * y) := h23 _ _ _

/-- Equation (9), deduced from (8). The two resolvents may have completely
different eigenvalues and eigenvectors. -/
theorem resolvent_scaling (φ : R →ₗ[ℂ] ℂ)
    (T S : R →ₗ[ℂ] R →ₗ[ℂ] R →ₗ[ℂ] ℂ) (u : Rˣ) (s : ℂ)
    (hT12 : ∀ v w y, T v w y = T w v y)
    (hT23 : ∀ v w y, T v w y = T v y w)
    (hS12 : ∀ v w y, S v w y = S w v y)
    (hS23 : ∀ v w y, S v w y = S v y w)
    (hTz : ∀ v w y, T (z * v) w y - T v (z * w) y =
      φ (u.val * v) * φ (w * y) - φ (u.val * w) * φ (v * y))
    (hSz : ∀ v w y, S (z * v) w y - S v (z * w) y =
      s * (φ (u.val * v) * φ (w * y) - φ (u.val * w) * φ (v * y)))
    (hTu : ∀ v w, T u.val v w = φ (v * w))
    (hSu : ∀ v w, S u.val v w = s⁻¹ * φ (v * w)) (v w y : R) :
    S v w y = s * T v w y + (s⁻¹ - s) * φ (v * w * y * (↑u⁻¹ : R)) := by
  let Δ := S - s • T
  have hΔ (a b c : R) : Δ a b c = S a b c - s * T a b c := rfl
  have h12 : ∀ a b c, Δ a b c = Δ b a c := by
    intro a b c
    simp only [hΔ, hS12 a b c, hT12 a b c]
  have h23 : ∀ a b c, Δ a b c = Δ a c b := by
    intro a b c
    simp only [hΔ, hS23 a b c, hT23 a b c]
  have hz : ∀ a b c, Δ (z * a) b c = Δ a (z * b) c := by
    intro a b c
    simp only [hΔ]
    linear_combination hSz a b c - s * hTz a b c
  have hf := triple_factors m Δ h12 h23 hz
  have he : Δ v w y = Δ u.val (v * w * y * (↑u⁻¹ : R)) 1 := by
    rw [hf v w y, hf u.val (v * w * y * (↑u⁻¹ : R)) 1, mul_one]
    congr 1
    calc
      v * w * y = (v * w * y) * ((↑u⁻¹ : R) * ↑u) := by simp
      _ = ↑u * (v * w * y * (↑u⁻¹ : R)) := by ring
  rw [hΔ, hΔ, hSu, hTu, mul_one] at he
  linear_combination he

/-- Moving one generator from the third slot to the second using (8). -/
theorem transfer_generator (φ : R →ₗ[ℂ] ℂ)
    (T : R →ₗ[ℂ] R →ₗ[ℂ] R →ₗ[ℂ] ℂ) (u : R)
    (hcycle : ∀ a b, T a b 1 = T 1 a b)
    (hcomm : ∀ a b c, T (z * a) b c - T a (z * b) c =
      φ (u * a) * φ (b * c) - φ (u * b) * φ (a * c)) (h v : R) :
    T 1 h (z * v) = T 1 (z * h) v +
      φ (u * v) * φ h - φ (u * h) * φ v := by
  have he := hcomm h v 1
  simp only [mul_one, hcycle] at he
  linear_combination -he

/-- The expression in the linear annihilator branch, before specializing `u`.
Its right hand side is linear in `u`, including when `u` is a nonunit. -/
theorem linear_annihilator_expression (φ : R →ₗ[ℂ] ℂ)
    (T : R →ₗ[ℂ] R →ₗ[ℂ] R →ₗ[ℂ] ℂ) (u : R)
    (hcycle : ∀ a b, T a b 1 = T 1 a b)
    (hcomm : ∀ a b c, T (z * a) b c - T a (z * b) c =
      φ (u * a) * φ (b * c) - φ (u * b) * φ (a * c))
    (h v : R) (μ : ℂ) (hh : z * h = μ • h) :
    T 1 h (z * v - μ • v) = φ (u * v) * φ h - φ (u * h) * φ v := by
  have he := transfer_generator m φ T u hcycle hcomm h v
  simp only [hh, map_smul, LinearMap.smul_apply, smul_eq_mul] at he
  simp only [map_sub, map_smul, smul_eq_mul]
  linear_combination he

/-- The expression in the quadratic annihilator branch, obtained by moving
the generator twice. This is the displayed formula following (9). -/
theorem quadratic_annihilator_expression (φ : R →ₗ[ℂ] ℂ)
    (T : R →ₗ[ℂ] R →ₗ[ℂ] R →ₗ[ℂ] ℂ) (u : R)
    (hcycle : ∀ a b, T a b 1 = T 1 a b)
    (hcomm : ∀ a b c, T (z * a) b c - T a (z * b) c =
      φ (u * a) * φ (b * c) - φ (u * b) * φ (a * c))
    (h v : R) (a b : ℂ) (hh : z ^ 2 * h + a • (z * h) + b • h = 0) :
    T 1 h (z ^ 2 * v + a • (z * v) + b • v) =
      φ (u * v) * (φ (z * h) + a * φ h) + φ (u * (z * v)) * φ h -
        (φ (u * (z * h)) + a * φ (u * h)) * φ v - φ (u * h) * φ (z * v) := by
  have he₁ := transfer_generator m φ T u hcycle hcomm h (z * v)
  have he₂ := transfer_generator m φ T u hcycle hcomm (z * h) v
  have he₃ := transfer_generator m φ T u hcycle hcomm h v
  have he₄ := congrArg (fun q : R ↦ T 1 q v) hh
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, map_zero, LinearMap.zero_apply] at he₄
  simp only [map_add, map_smul, smul_eq_mul]
  have hpow (q : R) : z * (z * q) = z ^ 2 * q := by ring
  simp only [hpow] at he₁ he₂
  linear_combination he₁ + he₂ + a * he₃ + he₄

end CyclicTrilinear

section Annihilators

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The dimension bound for a totally isotropic subspace, allowing a radical.
It also handles the pullback pairing used in the linear annihilator case. -/
theorem isotropic_finrank_bound (B : BilinForm ℂ V) (W : Submodule ℂ V)
    (hW : ∀ v ∈ W, ∀ w ∈ W, B v w = 0) :
    2 * Module.finrank ℂ W ≤ Module.finrank ℂ V + Module.finrank ℂ B.ker := by
  have hle : W ≤ B.orthogonal W := fun w hw v hv ↦ hW v hv w hw
  have h₁ := Submodule.finrank_mono hle
  have h₂ := B.finrank_add_finrank_orthogonal' W
  have h₃ := Submodule.finrank_mono (show W ⊓ B.ker ≤ B.ker from inf_le_right)
  omega

/-- A two-plane cannot be totally isotropic in a nondegenerate three-space. -/
theorem linear_annihilator_dimension (B : BilinForm ℂ V)
    (hB : B.Nondegenerate) (hV : Module.finrank ℂ V = 3)
    (W : Submodule ℂ V) (hW : Module.finrank ℂ W = 2)
    (hiso : ∀ v ∈ W, ∀ w ∈ W, B v w = 0) : False := by
  have h := isotropic_finrank_bound B W hiso
  have hk : LinearMap.ker B = ⊥ := LinearMap.separatingLeft_iff_ker_eq_bot.mp hB.1
  rw [hk, finrank_bot, hV, hW] at h
  omega

/-- The linear annihilator case, using the pullback pairing on the original
four-space. Its radical is one-dimensional and the preimage of the test plane
has dimension three, so that preimage cannot be totally isotropic. -/
theorem linear_annihilator_elimination (B : BilinForm ℂ V)
    (hB : B.Nondegenerate) (hV : Module.finrank ℂ V = 4)
    (L : V →ₗ[ℂ] V) (hker : Module.finrank ℂ (LinearMap.ker L) = 1)
    (hsym : ∀ v w, B (L v) w = B (L w) v)
    (J : Submodule ℂ V) (hJ : Module.finrank ℂ J = 2)
    (hJL : J ≤ LinearMap.range L)
    (hdiag : ∀ v, L v ∈ J → B (L v) v = 0) : False := by
  let W := J.comap L
  let C : BilinForm ℂ V := LinearMap.comp B L
  have hkW : LinearMap.ker L ≤ W := by
    intro v hv
    change L v ∈ J
    rw [LinearMap.mem_ker.mp hv]
    exact J.zero_mem
  have hrange : LinearMap.range (L.domRestrict W) = J := by
    ext v
    constructor
    · rintro ⟨⟨w, hw⟩, rfl⟩
      exact hw
    · intro hv
      obtain ⟨w, hw⟩ := hJL hv
      exact ⟨⟨w, by change L w ∈ J; rwa [hw]⟩, hw⟩
  have hkerRestrict : LinearMap.ker (L.domRestrict W) =
      (LinearMap.ker L).comap W.subtype := by ext v; rfl
  have hdimker : Module.finrank ℂ (LinearMap.ker (L.domRestrict W)) = 1 := by
    rw [hkerRestrict, (Submodule.comapSubtypeEquivOfLe hkW).finrank_eq, hker]
  have hdimW : Module.finrank ℂ W = 3 := by
    have he := LinearMap.finrank_range_add_finrank_ker (L.domRestrict W)
    rw [hrange, hJ, hdimker] at he
    omega
  have hkB : LinearMap.ker B = ⊥ := LinearMap.separatingLeft_iff_ker_eq_bot.mp hB.1
  have hBinj : Function.Injective B := LinearMap.ker_eq_bot.mp hkB
  have hkC : LinearMap.ker C = LinearMap.ker L := by
    ext v
    change B (L v) = 0 ↔ L v = 0
    constructor
    · intro hv
      apply hBinj
      exact hv.trans B.map_zero.symm
    · intro hv
      rw [hv, map_zero]
  have hiso : ∀ v ∈ W, ∀ w ∈ W, C v w = 0 := by
    intro v hv w hw
    have he := hdiag (v + w) (by simpa only [map_add] using J.add_mem hv hw)
    simp only [map_add, LinearMap.add_apply] at he
    rw [hdiag v hv, hdiag w hw, ← hsym v w] at he
    change B (L v) w = 0
    linear_combination he / 2
  have he := isotropic_finrank_bound C W hiso
  rw [hkC, hker, hV, hdimW] at he
  omega

variable (m : ℂ[X])

local notation "R" => UpperBound.Step2Cyclic.D m
local notation "z" => AdjoinRoot.root m

/-- Polarization of a multiplication pairing over `ℂ`. -/
theorem multiplication_zero_of_diagonal (φ : R →ₗ[ℂ] ℂ)
    (hnondeg : ∀ a, (∀ b, φ (a * b) = 0) → a = 0) (a : R)
    (h : ∀ v, φ (a * v * v) = 0) : a = 0 := by
  apply hnondeg a
  intro v
  have h₁ : φ a = 0 := by simpa using h 1
  have he : a * (v + 1) * (v + 1) = a * v * v + a * v + a * v + a := by ring
  have hv := h (v + 1)
  rw [he, map_add, map_add, map_add, h v, h₁] at hv
  linear_combination hv / 2

/-- The degree obstruction in the quadratic annihilator branch: a quadratic
times a linear polynomial has degree below the quartic modulus. -/
theorem quadratic_linear_residue (hd : m.natDegree = 4)
    (d : ℂ[X]) (hdeg : d.natDegree = 2) (a b : ℂ)
    (h : AdjoinRoot.mk m (d * (C a + C b * X)) = 0) : a = 0 ∧ b = 0 := by
  have hl : (C a + C b * X : ℂ[X]).natDegree ≤ 1 := by
    simpa using natDegree_C_mul_X_pow_le b 1
  have hp : d * (C a + C b * X) = 0 :=
    eq_zero_of_dvd_of_natDegree_lt (AdjoinRoot.mk_eq_zero.mp h)
      ((natDegree_mul_le).trans_lt (by omega))
  have hdne : d ≠ 0 := by
    intro he
    simp only [he, natDegree_zero] at hdeg
    omega
  have hlzero := (mul_eq_zero.mp hp).resolve_left hdne
  exact ⟨by simpa using congrArg (fun p : ℂ[X] ↦ p.coeff 0) hlzero,
    by simpa using congrArg (fun p : ℂ[X] ↦ p.coeff 1) hlzero⟩

/-- Four vanishing moments annihilate an element of the quartic algebra for
every nondegenerate multiplication pairing, not just the top-coefficient one. -/
theorem zero_of_four_moments (hm : m.Monic) (hd : m.natDegree = 4)
    (φ : R →ₗ[ℂ] ℂ) (hnondeg : ∀ a, (∀ b, φ (a * b) = 0) → a = 0)
    (h : R) (hmom : ∀ i : Fin 4, φ (z ^ i.val * h) = 0) : h = 0 := by
  apply hnondeg h
  intro b
  obtain ⟨a, rfl⟩ := UpperBound.Step2Cyclic.encode_surjective m hm hd b
  simp only [UpperBound.Step2Cyclic.encode, ofFn_eq_sum_monomial, map_sum,
    ← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X]
  rw [Finset.mul_sum, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  have he : h * (AdjoinRoot.mk m (C (a i)) * z ^ i.val) =
      a i • (z ^ i.val * h) := by
    change h * (algebraMap ℂ R (a i) * z ^ i.val) = _
    rw [Algebra.smul_def]
    ring
  rw [he, map_smul, hmom, smul_zero]

/-- A nondegenerate multiplication functional cannot kill an eigenvector:
the ideal generated by that eigenvector is a line. -/
theorem eigenvector_functional_ne_zero (hm : m.Monic) (hd : m.natDegree = 4)
    (φ : R →ₗ[ℂ] ℂ) (hnondeg : ∀ a, (∀ b, φ (a * b) = 0) → a = 0)
    (h : R) (μ : ℂ) (hh : z * h = μ • h) (hne : h ≠ 0) : φ h ≠ 0 := by
  intro h₀
  have hmom (n : ℕ) : φ (z ^ n * h) = 0 := by
    induction n with
    | zero => simpa using h₀
    | succ n ih =>
      rw [pow_succ, mul_assoc, hh, Algebra.mul_smul_comm, map_smul, ih, smul_zero]
  exact hne (zero_of_four_moments m hm hd φ hnondeg h (fun i ↦ hmom i.val))

/-- A quadratic annihilator propagates the first two vanishing moments to
all four moments. This is the final nonsingularity contradiction in §4.2. -/
theorem zero_of_quadratic_moments (hm : m.Monic) (hd : m.natDegree = 4)
    (φ : R →ₗ[ℂ] ℂ) (hnondeg : ∀ a, (∀ b, φ (a * b) = 0) → a = 0)
    (h : R) (a b : ℂ) (hrel : z ^ 2 * h = -(a • (z * h)) - b • h)
    (h₀ : φ h = 0) (h₁ : φ (z * h) = 0) : h = 0 := by
  have h₂ : φ (z ^ 2 * h) = 0 := by simp only [hrel, map_sub, map_neg, map_smul, h₀, h₁, smul_zero, neg_zero, sub_zero]
  have hrel₃ : z ^ 3 * h = -(a • (z ^ 2 * h)) - b • (z * h) := by
    calc
      z ^ 3 * h = z * (z ^ 2 * h) := by ring
      _ = z * (-(a • (z * h)) - b • h) := by rw [hrel]
      _ = -(a • (z ^ 2 * h)) - b • (z * h) := by
        simp only [Algebra.smul_def]
        ring
  have h₃ : φ (z ^ 3 * h) = 0 := by simp only [hrel₃, map_sub, map_neg, map_smul, h₂, h₁, smul_zero, neg_zero, sub_zero]
  apply zero_of_four_moments m hm hd φ hnondeg h
  intro i
  fin_cases i
  · simpa using h₀
  · simpa using h₁
  · exact h₂
  · exact h₃

/-- The multiplication component in the quadratic annihilator case is zero
as soon as the specialized expression from (8) vanishes. -/
theorem quadratic_annihilator_elimination (hm : m.Monic) (hd : m.natDegree = 4)
    (φ : R →ₗ[ℂ] ℂ) (hnondeg : ∀ q, (∀ r, φ (q * r) = 0) → q = 0)
    (h : R) (a b : ℂ)
    (hann : (z ^ 2 + a • z + b • (1 : R)) * h = 0)
    (hdiag : ∀ v : R,
      φ (((z ^ 2 + a • z + b • (1 : R)) * v) *
        ((φ (z * h) + a * φ h) • v + φ h • (z * v))) = 0) : h = 0 := by
  let d : ℂ[X] := X ^ 2 + C a * X + C b
  let α := φ (z * h) + a * φ h
  let β := φ h
  have hddeg : d.natDegree = 2 := by
    simpa only [d, C_1, one_mul] using
      (natDegree_quadratic (a := (1 : ℂ)) (b := a) (c := b) one_ne_zero)
  have hdR : AdjoinRoot.mk m d = z ^ 2 + a • z + b • (1 : R) := by
    simp only [d, map_add, map_mul, map_pow, AdjoinRoot.mk_X, Algebra.smul_def,
      mul_one]
    rfl
  have hprod : AdjoinRoot.mk m (d * (C α + C β * X)) = 0 := by
    have hlR : AdjoinRoot.mk m (C α + C β * X) = α • (1 : R) + β • z := by
      simp only [map_add, map_mul, AdjoinRoot.mk_X, Algebra.smul_def, mul_one]
      rfl
    rw [map_mul, hdR, hlR]
    apply multiplication_zero_of_diagonal m φ hnondeg
    intro v
    have he : (z ^ 2 + a • z + b • (1 : R)) * (α • (1 : R) + β • z) * v * v =
        ((z ^ 2 + a • z + b • (1 : R)) * v) * (α • v + β • (z * v)) := by
      simp only [Algebra.smul_def]
      ring
    rw [he]
    exact hdiag v
  obtain ⟨hα, hβ⟩ := quadratic_linear_residue m hd d hddeg α β hprod
  have h₀ : φ h = 0 := hβ
  have h₁ : φ (z * h) = 0 := by
    simpa only [α, h₀, mul_zero, add_zero] using hα
  have hrel : z ^ 2 * h = -(a • (z * h)) - b • h := by
    simp only [Algebra.smul_def] at hann ⊢
    linear_combination hann
  exact zero_of_quadratic_moments m hm hd φ hnondeg h a b hrel h₀ h₁

end Annihilators

section CoefficientTransport

open UpperBound.Step1Pfaffian
open scoped Matrix

/-- Every vector annihilating the two plane coordinates is an allowed test
vector in `CoefficientVanishes`. An explicit rank-one matrix realizes it. -/
theorem coefficient_annihilator (M ω A : AssemblyMatrix)
    (K : Submodule ℂ AssemblyVector) (h : CoefficientVanishes M ω A K)
    (R : AssemblyMatrixˣ) (d e p k : AssemblyVector)
    (hR : AssemblyC2Coordinates M ω R d e) (hp : ∀ i, p i ≠ 0)
    (hxp : R.val.mulVec p ∈ K) (hxk : R.val.mulVec k ∈ K)
    (hpk : (assemblySkew (R.val.transpose * ω * A * R.val)).mulVec p = 0)
    (hkk : (assemblySkew (R.val.transpose * ω * A * R.val)).mulVec k = 0)
    (Y : AssemblyVector) (hpY : p ⬝ᵥ Y = 0) (hkY : k ⬝ᵥ Y = 0) :
    let B := R.val.transpose * ω * A * R.val
    ∑ i, ((B.mulVec k) i * p i - (B.mulVec p) i * k i) * Y i = 0 := by
  let Z : AssemblyMatrix := Matrix.vecMulVec Y (Pi.single 0 (p 0)⁻¹)
  have hZ : Z.mulVec p = Y := by
    simp only [Z, Matrix.vecMulVec_mulVec, single_dotProduct, inv_mul_cancel₀ (hp 0),
      MulOpposite.op_one, one_smul]
  have he := h R d e hR p k hp hxp hxk hpk hkk Z
    (by simpa only [hZ] using hpY) (by simpa only [hZ] using hkY)
  rw [bCoefficient_sum _ _ _ _ hp,
    vecMul_eq_of_skew_kernel _ _ hpk, vecMul_eq_of_skew_kernel _ _ hkk, hZ] at he
  exact he

end CoefficientTransport

end Maxrank444.Step1Closure.CoefficientProductElimination
