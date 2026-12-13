module

public import Maxrank444.UpperBound.Step2Cyclic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.Tactic.FieldSimp

/-!
# Exact algebra for the Step 1 Pfaffian

The Pfaffian convention is `S₁₂ S₃₄ - S₁₃ S₂₄ + S₁₄ S₂₃`.
This file develops the algebra in §§2–4 of `docs/research/step1_omega_pfaffian.md`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.UpperBound.Step1Pfaffian

open scoped Matrix
open LinearMap (BilinForm)

variable {K : Type*}

section Matrices

variable [CommRing K]

/-- The Pfaffian in dimension four, with indices starting at zero. -/
def pf4 (S : Matrix (Fin 4) (Fin 4) K) : K :=
  S 0 1 * S 2 3 - S 0 2 * S 1 3 + S 0 3 * S 1 2

/-- The determinant of a skew matrix is the square of its Pfaffian. -/
theorem det_eq_pf4_sq [CharZero K] [NoZeroDivisors K] (S : Matrix (Fin 4) (Fin 4) K)
    (hS : S.transpose = -S) : S.det = pf4 S ^ 2 := by
  have h (i j : Fin 4) : S j i = -S i j := congrFun (congrFun hS i) j
  have hd (i : Fin 4) : S i i = 0 := CharZero.eq_neg_self_iff.mp (h i i)
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove,
    hd, h 0 1, h 0 2, h 0 3, h 1 2, h 1 3, h 2 3, pf4]
  ring

/-- The skew form associated to a symmetrizer and an endomorphism. -/
def Ω {n : Type*} [Fintype n] (ω A : Matrix n n K) : Matrix n n K :=
  ω * A - A.transpose * ω

/-- Symmetry of `ω` makes `Ω ω A` skew. -/
theorem Ω_transpose {n : Type*} [Fintype n] (ω A : Matrix n n K)
    (hω : ω.transpose = ω) : (Ω ω A).transpose = -Ω ω A := by
  simp [Ω, Matrix.transpose_sub, Matrix.transpose_mul, hω]

/-- Additivity in the endomorphism. -/
theorem Ω_add {n : Type*} [Fintype n] (ω A B : Matrix n n K) :
    Ω ω (A + B) = Ω ω A + Ω ω B := by
  simp only [Ω, Matrix.mul_add, Matrix.transpose_add, Matrix.add_mul]
  abel

/-- Scalar linearity in the endomorphism. -/
theorem Ω_smul {n : Type*} [Fintype n] (ω A : Matrix n n K) (s : K) :
    Ω ω (s • A) = s • Ω ω A := by
  simp [Ω, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

/-- Every affine combination of `I` and a symmetrized matrix has zero skew form. -/
theorem Ω_affine {n : Type*} [Fintype n] [DecidableEq n]
    (ω M : Matrix n n K) (hM : ω * M = M.transpose * ω) (c d : K) :
    Ω ω (c • 1 + d • M) = 0 := by
  rw [Ω_add, Ω_smul, Ω_smul]
  simp [Ω, hM]

/-- Adding `I,M` does not change the skew form; this is the quotient invariance. -/
theorem Ω_add_affine {n : Type*} [Fintype n] [DecidableEq n]
    (ω M A : Matrix n n K) (hM : ω * M = M.transpose * ω) (c d : K) :
    Ω ω (A + (c • 1 + d • M)) = Ω ω A := by
  rw [Ω_add, Ω_affine ω M hM, add_zero]

/-- The mixed coefficient of the Pfaffian, without a factor of two. -/
def pf4Polar (S T : Matrix (Fin 4) (Fin 4) K) : K :=
  S 0 1 * T 2 3 + T 0 1 * S 2 3 - S 0 2 * T 1 3 - T 0 2 * S 1 3 +
    S 0 3 * T 1 2 + T 0 3 * S 1 2

/-- The explicit homogeneous quadratic expansion, valid for arbitrary matrices. -/
theorem pf4_linear_combination (S T : Matrix (Fin 4) (Fin 4) K) (s t : K) :
    pf4 (s • S + t • T) = pf4 S * s ^ 2 + pf4Polar S T * s * t + pf4 T * t ^ 2 := by
  simp only [pf4, pf4Polar, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The binary quadratic attached to two complementary slices. -/
def q (ω A₁ A₂ : Matrix (Fin 4) (Fin 4) K) (s t : K) : K :=
  pf4 (Ω ω (s • A₁ + t • A₂))

/-- Explicit coefficients of the binary quadratic in the complementary slice coordinates. -/
theorem q_expansion (ω A₁ A₂ : Matrix (Fin 4) (Fin 4) K) (s t : K) :
    q ω A₁ A₂ s t = pf4 (Ω ω A₁) * s ^ 2 +
      pf4Polar (Ω ω A₁) (Ω ω A₂) * s * t + pf4 (Ω ω A₂) * t ^ 2 := by
  unfold q
  rw [Ω_add, Ω_smul, Ω_smul, pf4_linear_combination]

/-- The slice Pfaffian depends only on the class modulo the span of `I,M`. -/
theorem pf4_Ω_add_affine (ω M A : Matrix (Fin 4) (Fin 4) K)
    (hM : ω * M = M.transpose * ω) (c d : K) :
    pf4 (Ω ω (A + (c • 1 + d • M))) = pf4 (Ω ω A) := by
  rw [Ω_add_affine ω M A hM]

end Matrices

/-- A symmetric rank-one binary quadratic over any GCD domain is a scalar times a square.
The scalar need not itself be a square; no algebraic closure hypothesis is used. -/
theorem quadratic_coefficients_factor {R : Type*} [CommRing R] [IsDomain R] [GCDMonoid R]
    (a b d : R) (h : b ^ 2 = a * d) :
    ∃ g α β : R, a = g * α ^ 2 ∧ b = g * α * β ∧ d = g * β ^ 2 := by
  by_cases ha : a = 0
  · have hb : b = 0 := by simpa [ha] using h
    exact ⟨d, 0, 1, by simp [ha], by simp [hb], by simp⟩
  obtain ⟨α, β, hα, hβ, hcop⟩ := extract_gcd a b
  have hg : gcd a b ≠ 0 := by
    intro hg
    exact ha (by simpa [hg] using hα)
  have hα0 : α ≠ 0 := by
    intro hα0
    exact ha (by simpa [hα0] using hα)
  have heq : α * d = gcd a b * (β * β) := by
    apply mul_left_cancel₀ hg
    calc
      gcd a b * (α * d) = a * d := by rw [← mul_assoc, ← hα]
      _ = b ^ 2 := h.symm
      _ = gcd a b * (gcd a b * (β * β)) := by
        conv_lhs => rw [hβ]
        ring
  have hrel : IsRelPrime α β := gcd_isUnit_iff_isRelPrime.mp hcop
  obtain ⟨g, hg'⟩ : α ∣ gcd a b :=
    (hrel.mul_right hrel).dvd_of_dvd_mul_right ⟨d, heq.symm⟩
  refine ⟨g, α, β, ?_, ?_, ?_⟩
  · rw [hα, hg']; ring
  · rw [hβ, hg']; ring
  · apply mul_left_cancel₀ hα0
    calc
      α * d = gcd a b * (β * β) := heq
      _ = α * (g * β ^ 2) := by rw [hg']; ring

/-- Audit patch P1: the common divisor of the extreme coefficients divides the middle one. -/
theorem gcd_extremes_dvd_middle {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [GCDMonoid R] (a b d : R) (h : b ^ 2 = a * d) :
    gcd a d ∣ b := by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).mp
  rw [h, pow_two]
  exact mul_dvd_mul (gcd_dvd_left a d) (gcd_dvd_right a d)

/-- Vanishing of the normalized discriminant factors the whole binary form. -/
theorem binary_quadratic_factor {R : Type*} [CommRing R] [IsDomain R] [GCDMonoid R]
    (a b d : R) (h : b ^ 2 - a * d = 0) :
    ∃ g α β : R, ∀ s t : R,
      a * s ^ 2 + 2 * b * s * t + d * t ^ 2 = g * (α * s + β * t) ^ 2 := by
  obtain ⟨g, α, β, rfl, rfl, rfl⟩ := quadratic_coefficients_factor a b d (sub_eq_zero.mp h)
  exact ⟨g, α, β, fun s t ↦ by ring⟩

/-- Polynomial version with the usual discriminant and the unscaled mixed coefficient.
The coefficient variables are arbitrary, in particular `Fin 4` for the symmetrizers. -/
theorem polynomial_discriminant_zero_factor [Field K] [CharZero K] {σ : Type*}
    (a b d : MvPolynomial σ K) (h : b ^ 2 - 4 * a * d = 0) :
    ∃ g α β : MvPolynomial σ K, ∀ s t : MvPolynomial σ K,
      a * s ^ 2 + b * s * t + d * t ^ 2 = g * (α * s + β * t) ^ 2 := by
  let _ : GCDMonoid (MvPolynomial σ K) :=
    UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial σ K)
  let u : MvPolynomial σ K := MvPolynomial.C ((2 : K)⁻¹)
  have hu : (2 : MvPolynomial σ K) * u = 1 := by
    have hk : (2 : K) * (2 : K)⁻¹ = 1 := mul_inv_cancel₀ (by norm_num)
    simpa only [map_mul, map_ofNat, map_one] using congrArg (MvPolynomial.C (σ := σ)) hk
  have hhalf : (u * b) ^ 2 - a * d = 0 := by
    linear_combination u ^ 2 * h +
      (a * d * (2 * u + 1)) * hu
  obtain ⟨g, α, β, hf⟩ := binary_quadratic_factor a (u * b) d hhalf
  refine ⟨g, α, β, fun s t ↦ ?_⟩
  have hb : 2 * (u * b) = b := by rw [← mul_assoc, hu, one_mul]
  simpa only [hb] using hf s t

/-- Vanishing polynomial discriminant factors the Pfaffian quadratic itself. -/
theorem q_discriminant_zero_factor [Field K] [CharZero K] {σ : Type*}
    (ω A₁ A₂ : Matrix (Fin 4) (Fin 4) (MvPolynomial σ K))
    (h : pf4Polar (Ω ω A₁) (Ω ω A₂) ^ 2 -
      4 * pf4 (Ω ω A₁) * pf4 (Ω ω A₂) = 0) :
    ∃ g α β : MvPolynomial σ K, ∀ s t : MvPolynomial σ K,
      q ω A₁ A₂ s t = g * (α * s + β * t) ^ 2 := by
  obtain ⟨g, α, β, hf⟩ := polynomial_discriminant_zero_factor
    (pf4 (Ω ω A₁)) (pf4Polar (Ω ω A₁) (Ω ω A₂)) (pf4 (Ω ω A₂)) h
  exact ⟨g, α, β, fun s t ↦ (q_expansion ω A₁ A₂ s t).trans (hf s t)⟩

section Cyclic

open Polynomial Step2Cyclic

variable [Field K]

variable (m : K[X])

/-- The multiplication pairing associated to an arbitrary linear functional. -/
def omegaForm (ψ : D m →ₗ[K] K) : BilinForm K (D m) :=
  LinearMap.mk₂ K (fun x y ↦ ψ (x * y))
    (fun x y z ↦ by simp [add_mul])
    (fun c x y ↦ by simp)
    (fun x y z ↦ by simp [mul_add])
    (fun c x y ↦ by simp)

/-- Every multiplication pairing is symmetric. -/
theorem omegaForm_symm (ψ : D m →ₗ[K] K) (x y : D m) :
    omegaForm m ψ x y = omegaForm m ψ y x := by
  change ψ (x * y) = ψ (y * x)
  rw [mul_comm]

/-- Multiplication by the cyclic generator is self-adjoint for every multiplication pairing. -/
theorem omegaForm_Lz (ψ : D m →ₗ[K] K) (x y : D m) :
    omegaForm m ψ (Lz m x) y = omegaForm m ψ x (Lz m y) := by
  change ψ ((AdjoinRoot.root m * x) * y) = ψ (x * (AdjoinRoot.root m * y))
  simp only [mul_assoc, mul_left_comm]

/-- Moving the generator across a bilinear form moves every element of the cyclic algebra. -/
theorem balanced_of_Lz (B : BilinForm K (D m))
    (hB : ∀ x y, B (Lz m x) y = B x (Lz m y)) (v x y : D m) :
    B (v * x) y = B x (v * y) := by
  have hp (p : K[X]) : ∀ x y, B (AdjoinRoot.mk m p * x) y =
      B x (AdjoinRoot.mk m p * y) := by
    induction p using Polynomial.induction_on with
    | C a =>
      intro x y
      change B (algebraMap K (D m) a * x) y = B x (algebraMap K (D m) a * y)
      rw [← Algebra.smul_def, ← Algebra.smul_def,
        LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
    | add p q hp hq =>
      intro x y
      rw [(AdjoinRoot.mk m).map_add, add_mul, add_mul,
        LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right, hp, hq]
    | monomial n a hp =>
      intro x y
      have he : C a * X ^ (n + 1) = (C a * X ^ n) * X := by ring
      rw [he, (AdjoinRoot.mk m).map_mul, AdjoinRoot.mk_X]
      rw [mul_assoc, hp]
      change B (Lz m x) (AdjoinRoot.mk m (C a * X ^ n) * y) = _
      rw [hB]
      congr 1
      simp [Lz, mul_assoc, mul_left_comm]
  induction v using AdjoinRoot.induction_on with
  | ih p => exact hp p x y

/-- A self-adjoint cyclic generator determines the form from its value on `1`. -/
theorem eq_omegaForm_of_Lz (B : BilinForm K (D m))
    (hB : ∀ x y, B (Lz m x) y = B x (Lz m y)) :
    B = omegaForm m (B 1) := by
  ext x y
  change B x y = B 1 (x * y)
  simpa only [mul_one] using balanced_of_Lz m B hB x 1 y

/-- Distinct functionals give distinct multiplication pairings. -/
theorem omegaForm_injective : Function.Injective (omegaForm (K := K) m) := by
  intro ψ χ h
  ext y
  have he := congrArg (fun B : BilinForm K (D m) ↦ B 1 y) h
  change ψ (1 * y) = χ (1 * y) at he
  simpa only [one_mul] using he

/-- Classification with a unique functional, with no squarefree hypothesis on the modulus. -/
theorem symmetrizer_iff_unique_functional (B : BilinForm K (D m)) :
    (∀ x y, B (Lz m x) y = B x (Lz m y)) ↔ ∃! ψ, B = omegaForm m ψ := by
  constructor
  · intro hB
    refine ⟨B 1, eq_omegaForm_of_Lz m B hB, ?_⟩
    intro ψ hψ
    apply omegaForm_injective m
    exact hψ.symm.trans (eq_omegaForm_of_Lz m B hB)
  · rintro ⟨ψ, rfl, _⟩
    exact omegaForm_Lz m ψ

/-- The symmetric symmetrizers of the cyclic generator, viewed as bilinear forms. -/
def symmetrizers : Submodule K (BilinForm K (D m)) where
  carrier := {B | (∀ x y, B x y = B y x) ∧
    (∀ x y, B (Lz m x) y = B x (Lz m y))}
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  add_mem' := by
    intro B C hB hC
    constructor
    · intro x y
      change B x y + C x y = B y x + C y x
      rw [hB.1 x y, hC.1 x y]
    · intro x y
      change B (Lz m x) y + C (Lz m x) y = B x (Lz m y) + C x (Lz m y)
      rw [hB.2 x y, hC.2 x y]
  smul_mem' := by
    intro c B hB
    constructor
    · intro x y
      change c * B x y = c * B y x
      rw [hB.1 x y]
    · intro x y
      change c * B (Lz m x) y = c * B x (Lz m y)
      rw [hB.2 x y]

/-- The symmetrizer space is linearly isomorphic to the dual of the cyclic algebra. -/
def symmetrizersEquiv : Module.Dual K (D m) ≃ₗ[K] symmetrizers (K := K) m where
  toFun ψ := ⟨omegaForm m ψ, omegaForm_symm m ψ, omegaForm_Lz m ψ⟩
  invFun B := B.val 1
  left_inv ψ := by
    ext y
    change ψ (1 * y) = ψ y
    rw [one_mul]
  right_inv B := by
    apply Subtype.ext
    exact (eq_omegaForm_of_Lz m B.val B.property.2).symm
  map_add' ψ χ := by
    apply Subtype.ext
    ext x y
    rfl
  map_smul' c ψ := by
    apply Subtype.ext
    ext x y
    rfl

/-- For a quartic modulus the symmetrizer space has dimension four. -/
theorem finrank_symmetrizers (hd : m.natDegree = 4) :
    Module.finrank K (symmetrizers (K := K) m) = 4 := by
  calc
    Module.finrank K (symmetrizers (K := K) m) =
        Module.finrank K (Module.Dual K (D m)) := (symmetrizersEquiv m).symm.finrank_eq
    _ = Module.finrank K (D m) := Subspace.dual_finrank_eq
    _ = m.natDegree := finrank_quotient_span_eq_natDegree
    _ = 4 := hd

/-- The coordinate-free skew form, corresponding to the matrix `Ω`. -/
def ΩForm (ψ : D m →ₗ[K] K) (A : D m →ₗ[K] D m) : BilinForm K (D m) :=
  (omegaForm m ψ).compl₂ A - ((omegaForm m ψ).compl₂ A).flip

/-- Equation (1): evaluation of the cyclic skew form. -/
theorem ΩForm_apply (ψ : D m →ₗ[K] K) (A : D m →ₗ[K] D m) (x y : D m) :
    ΩForm m ψ A x y = ψ (x * A y - y * A x) := by
  change ψ (x * A y) - ψ (y * A x) = ψ (x * A y - y * A x)
  rw [map_sub]

/-- The coordinate-free skew form has exactly the matrix `Ω` in every finite basis. -/
theorem ΩForm_toMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (b : Module.Basis n K (D m)) (ψ : D m →ₗ[K] K) (A : D m →ₗ[K] D m) :
    LinearMap.BilinForm.toMatrix b (ΩForm m ψ A) =
      Ω (LinearMap.BilinForm.toMatrix b (omegaForm m ψ)) (LinearMap.toMatrix b b A) := by
  have he : ΩForm m ψ A =
      (omegaForm m ψ).compRight A - (omegaForm m ψ).compLeft A := by
    ext x y
    change ψ (x * A y) - ψ (y * A x) = ψ (x * A y) - ψ (A x * y)
    rw [mul_comm y (A x)]
  rw [he]
  change LinearMap.BilinForm.toMatrix b ((omegaForm m ψ).compRight A) -
    LinearMap.BilinForm.toMatrix b ((omegaForm m ψ).compLeft A) = _
  rw [LinearMap.BilinForm.toMatrix_compRight,
    LinearMap.BilinForm.toMatrix_compLeft]
  rfl

/-- The common kernel of all cyclic skew forms consists exactly of multiplication maps. -/
theorem common_kernel_iff_multiplication (A : D m →ₗ[K] D m) :
    (∀ ψ : D m →ₗ[K] K, ΩForm m ψ A = 0) ↔
      ∃ h : D m, ∀ x, A x = h * x := by
  constructor
  · intro hA
    refine ⟨A 1, fun x ↦ ?_⟩
    have he : A x - x * A 1 = 0 := by
      apply (Module.forall_dual_apply_eq_zero_iff K _).mp
      intro ψ
      have h := congrArg (fun B : BilinForm K (D m) ↦ B 1 x) (hA ψ)
      rw [ΩForm_apply] at h
      simpa only [one_mul, LinearMap.zero_apply] using h
    simpa only [mul_comm x (A 1)] using sub_eq_zero.mp he
  · rintro ⟨h, hh⟩ ψ
    ext x y
    rw [ΩForm_apply, hh x, hh y]
    simp [mul_left_comm, mul_comm]

/-- Matrix version of the cyclic classification, in any finite basis. -/
theorem matrix_symmetrizer_iff_unique_functional {n : Type*} [Fintype n] [DecidableEq n]
    (b : Module.Basis n K (D m)) (ω : Matrix n n K) :
    (ω * LinearMap.toMatrix b b (LinearMap.mulLeft K (AdjoinRoot.root m)) =
      (LinearMap.toMatrix b b (LinearMap.mulLeft K (AdjoinRoot.root m))).transpose * ω) ↔
      ∃! ψ : D m →ₗ[K] K, ω = LinearMap.BilinForm.toMatrix b (omegaForm m ψ) := by
  let B := Matrix.toBilin b ω
  let Z : D m →ₗ[K] D m := LinearMap.mulLeft K (AdjoinRoot.root m)
  have hmat : LinearMap.BilinForm.toMatrix b B = ω :=
    LinearMap.BilinForm.toMatrix_toBilin b ω
  have hiff : (∀ x y, B (Lz m x) y = B x (Lz m y)) ↔
      ω * LinearMap.toMatrix b b Z = (LinearMap.toMatrix b b Z).transpose * ω := by
    constructor
    · intro h
      have he : B.compRight Z = B.compLeft Z := by
        ext x y
        exact (h x y).symm
      have he' := congrArg (LinearMap.BilinForm.toMatrix b) he
      simpa only [LinearMap.BilinForm.toMatrix_compRight,
        LinearMap.BilinForm.toMatrix_compLeft, hmat] using he'
    · intro h x y
      have he : B.compLeft Z = B.compRight Z := by
        apply (LinearMap.BilinForm.toMatrix b).injective
        rw [LinearMap.BilinForm.toMatrix_compRight,
          LinearMap.BilinForm.toMatrix_compLeft, hmat]
        exact h.symm
      exact congrArg (fun C : BilinForm K (D m) ↦ C x y) he
  rw [← hiff, symmetrizer_iff_unique_functional]
  constructor
  · rintro ⟨ψ, hψ, hu⟩
    refine ⟨ψ, ?_, fun χ hχ ↦ hu χ ?_⟩
    · rw [← hmat, hψ]
    · apply (LinearMap.BilinForm.toMatrix b).injective
      rw [hmat]
      exact hχ
  · rintro ⟨ψ, hψ, hu⟩
    have he : B = omegaForm m ψ := by
      apply (LinearMap.BilinForm.toMatrix b).injective
      rw [hmat]
      exact hψ
    refine ⟨ψ, he, fun χ hχ ↦ hu χ ?_⟩
    rw [← hmat, hχ]

end Cyclic

section DoubleRoot

variable [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- The diagonal correction in §4.1. Coordinate denominators are explicit. -/
def normalizedMatrix (B : Matrix n n K) (p : n → K) : Matrix n n K :=
  B - Matrix.diagonal (fun i ↦ (p ᵥ* B) i / p i)

/-- The corrected matrix always has the prescribed left kernel when its denominators are nonzero. -/
theorem vecMul_normalizedMatrix (B : Matrix n n K) (p : n → K) (hp : ∀ i, p i ≠ 0) :
    p ᵥ* normalizedMatrix B p = 0 := by
  ext i
  simp only [normalizedMatrix, Matrix.vecMul_sub, Pi.sub_apply,
    Matrix.vecMul_diagonal, Pi.zero_apply]
  field_simp [hp i]
  ring

/-- The double-root coefficient before any scalar normalization of `p`. -/
def bCoefficient (B S₂ : Matrix n n K) (p k : n → K) : K :=
  k ⬝ᵥ normalizedMatrix B p *ᵥ (Matrix.diagonal p *ᵥ (S₂ *ᵥ p))

/-- Cancellation of all coordinate denominators in the formula for `b`. -/
theorem bCoefficient_sum (B S₂ : Matrix n n K) (p k : n → K) (hp : ∀ i, p i ≠ 0) :
    bCoefficient B S₂ p k =
      ∑ i, ((k ᵥ* B) i * p i - (p ᵥ* B) i * k i) * (S₂ *ᵥ p) i := by
  rw [bCoefficient, Matrix.dotProduct_mulVec]
  simp only [normalizedMatrix, Matrix.vecMul_sub, dotProduct, Pi.sub_apply,
    Matrix.vecMul_diagonal, Matrix.mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [hp i]

omit [DecidableEq n] in
/-- A vector in the kernel of the skew part has equal left and right actions. -/
theorem vecMul_eq_of_skew_kernel (B : Matrix n n K) (v : n → K)
    (hv : (B - B.transpose) *ᵥ v = 0) : v ᵥ* B = B *ᵥ v := by
  rw [Matrix.sub_mulVec, sub_eq_zero, Matrix.mulVec_transpose] at hv
  exact hv.symm

/-- The trilinear form of §4.1 in an orthogonal basis with diagonal pairing `d`.
Here the three vector arguments are coordinates, so the pairing coordinates are `dᵢvᵢ`. -/
def spectralTrilinear (d v w y : n → K) : K :=
  ∑ i, (d i * v i) * (d i * w i) * (d i * y i) / d i

/-- Equation (5) in orthogonal coordinates, including all kernel and denominator hypotheses. -/
theorem bCoefficient_eq_spectralTrilinear (A S₂ : Matrix n n K) (d p k Y : n → K)
    (hd : ∀ i, d i ≠ 0) (hp : ∀ i, p i ≠ 0)
    (hpk : (Matrix.diagonal d * A - (Matrix.diagonal d * A).transpose) *ᵥ p = 0)
    (hkk : (Matrix.diagonal d * A - (Matrix.diagonal d * A).transpose) *ᵥ k = 0)
    (hY : S₂ *ᵥ p = Matrix.diagonal d *ᵥ Y) :
    bCoefficient (Matrix.diagonal d * A) S₂ p k =
      spectralTrilinear d p (A *ᵥ k) Y - spectralTrilinear d k (A *ᵥ p) Y := by
  rw [bCoefficient_sum _ _ _ _ hp,
    vecMul_eq_of_skew_kernel _ _ hpk, vecMul_eq_of_skew_kernel _ _ hkk, hY]
  simp only [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, spectralTrilinear,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [hd i]

omit [DecidableEq n] in
/-- Exact projected Taylor model for §4.3. The correction vectors `z,w` contribute only
terms divisible by `η³` or `ηε`; the displayed leading terms are `cη² - bε`. -/
theorem projected_residual_expansion (S₀ S₂ N₀ N₂ : Matrix n n K)
    (p₀ y z w v k : n → K) (hk : k ᵥ* S₀ = 0) (hy : S₀ *ᵥ y = S₂ *ᵥ p₀)
    (η ε : K) :
    k ⬝ᵥ ((S₀ - η • S₂) *ᵥ (p₀ + η • y + η ^ 2 • z + ε • w) -
      (N₀ - η • N₂) *ᵥ (ε • v)) =
      (-(k ⬝ᵥ S₂ *ᵥ y)) * η ^ 2 - (k ⬝ᵥ N₀ *ᵥ v) * ε +
        ((k ⬝ᵥ N₂ *ᵥ v) - (k ⬝ᵥ S₂ *ᵥ w)) * η * ε -
        (k ⬝ᵥ S₂ *ᵥ z) * η ^ 3 := by
  have hleft (a : n → K) : k ⬝ᵥ S₀ *ᵥ a = 0 := by
    rw [Matrix.dotProduct_mulVec, hk, zero_dotProduct]
  have htrans : k ⬝ᵥ S₂ *ᵥ p₀ = 0 := by rw [← hy, hleft]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_smul, dotProduct_sub, dotProduct_add, dotProduct_smul,
    hleft, htrans, smul_eq_mul]
  ring

/-- Weighted substitution used in §4.3, with its higher-weight terms kept exactly. -/
theorem weighted_leading_identity (c b r t s ζ : K) :
    c * (s * ζ) ^ 2 - b * s ^ 2 + r * (s * ζ) * s ^ 2 - t * (s * ζ) ^ 3 =
      s ^ 2 * (c * ζ ^ 2 - b + s * (r * ζ - t * ζ ^ 3)) := by
  ring

/-- Every root of the reduced quadratic is simple when `b ≠ 0` in characteristic zero. -/
theorem reduced_root_simple [CharZero K] (c b ζ : K) (hb : b ≠ 0)
    (hroot : c * ζ ^ 2 = b) : 2 * c * ζ ≠ 0 := by
  have hc : c ≠ 0 := by
    intro hc
    exact hb (by simpa only [hc, zero_mul] using hroot.symm)
  have hζ : ζ ≠ 0 := by
    intro hζ
    exact hb (by simpa only [hζ, zero_pow two_ne_zero, mul_zero] using hroot.symm)
  exact mul_ne_zero (mul_ne_zero (by norm_num) hc) hζ

end DoubleRoot

end Maxrank444.UpperBound.Step1Pfaffian
