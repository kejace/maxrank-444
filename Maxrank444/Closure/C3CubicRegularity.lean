module

public import Maxrank444.Closure.RankOneCollision
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Polynomial regularity of the Step 2 quotient cubic

The Krylov inverse is written using its adjugate and determinant. All tests
are resultants of polynomials of fixed degrees, so clearing the one Krylov
denominator produces principal opens in the original affine parameters.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step2Closure.C3CubicRegularity

open scoped BigOperators

variable {σ : Type*}

/-- Expressions regular on some principal neighbourhood of the given point. -/
inductive Regular (a : σ → ℂ) : ((σ → ℂ) → ℂ) → Prop
  | polynomial (p : MvPolynomial σ ℂ) : Regular a (fun t ↦ MvPolynomial.eval t p)
  | add {f g} : Regular a f → Regular a g → Regular a (f + g)
  | mul {f g} : Regular a f → Regular a g → Regular a (f * g)
  | neg {f} : Regular a f → Regular a (-f)
  | inv {f} : Regular a f → f a ≠ 0 → Regular a (fun t ↦ (f t)⁻¹)

/-- The expression language is a subring of the ring of scalar functions. -/
def regularRing (a : σ → ℂ) : Subring ((σ → ℂ) → ℂ) where
  carrier := {f | Regular a f}
  zero_mem' := by
    change Regular a (fun _ ↦ 0)
    simpa only [map_zero] using Regular.polynomial (a := a) 0
  one_mem' := by
    change Regular a (fun _ ↦ 1)
    simpa only [map_one] using Regular.polynomial (a := a) 1
  add_mem' := Regular.add
  mul_mem' := Regular.mul
  neg_mem' := Regular.neg

/-- Every regular expression has an explicit polynomial numerator and a
denominator nonzero at the supplied point. -/
theorem fraction {a : σ → ℂ} {f : (σ → ℂ) → ℂ} (hf : Regular a f) :
    ∃ p q : MvPolynomial σ ℂ, MvPolynomial.eval a q ≠ 0 ∧
      ∀ t, MvPolynomial.eval t q ≠ 0 →
        f t = MvPolynomial.eval t p / MvPolynomial.eval t q := by
  induction hf with
  | polynomial p => exact ⟨p, 1, by simp, by simp⟩
  | @add f g _ _ hf hg =>
    obtain ⟨p, q, hq, hf⟩ := hf
    obtain ⟨r, s, hs, hg⟩ := hg
    refine ⟨p * s + r * q, q * s, by simpa using mul_ne_zero hq hs, ?_⟩
    intro t ht
    simp only [map_mul, ne_eq, mul_eq_zero, not_or] at ht
    simp only [Pi.add_apply, hf t ht.1, hg t ht.2, map_add, map_mul]
    field_simp [ht.1, ht.2]
  | @mul f g _ _ hf hg =>
    obtain ⟨p, q, hq, hf⟩ := hf
    obtain ⟨r, s, hs, hg⟩ := hg
    refine ⟨p * r, q * s, by simpa using mul_ne_zero hq hs, ?_⟩
    intro t ht
    simp only [map_mul, ne_eq, mul_eq_zero, not_or] at ht
    simp only [Pi.mul_apply, hf t ht.1, hg t ht.2, map_mul]
    exact div_mul_div_comm _ _ _ _
  | @neg f _ hf =>
    obtain ⟨p, q, hq, hf⟩ := hf
    refine ⟨-p, q, hq, ?_⟩
    intro t ht
    simp only [Pi.neg_apply, map_neg, neg_div]
    exact congrArg Neg.neg (hf t ht)
  | @inv f _ hne hf =>
    obtain ⟨p, q, hq, hf⟩ := hf
    have hp : MvPolynomial.eval a p ≠ 0 := by
      intro hp
      exact hne (by simp [hf a hq, hp])
    refine ⟨q * q, q * p, by simpa using mul_ne_zero hq hp, ?_⟩
    intro t ht
    simp only [map_mul, ne_eq, mul_eq_zero, not_or] at ht
    dsimp only
    rw [hf t ht.1]
    simp only [map_mul, inv_div]
    field_simp [ht.1, ht.2]

/-- A nonvanishing regular expression contains a nonempty principal open. -/
theorem nonvanishing {a : σ → ℂ} {f : (σ → ℂ) → ℂ}
    (hf : Regular a f) (hfa : f a ≠ 0) :
    PolynomialOpen (fun t ↦ f t ≠ 0) := by
  obtain ⟨p, q, hq, hf⟩ := fraction hf
  have hp : MvPolynomial.eval a p ≠ 0 := by
    intro hp
    exact hfa (by simp [hf a hq, hp])
  have hqp : MvPolynomial.eval a (q * p) ≠ 0 := by
    simpa only [map_mul] using mul_ne_zero hq hp
  refine ⟨q * p, fun hz ↦ hqp (by rw [hz, map_zero]), ?_⟩
  intro t ht
  rw [map_mul] at ht
  obtain ⟨hqt, hpt⟩ := mul_ne_zero_iff.mp ht
  rw [hf t hqt]
  exact div_ne_zero hpt hqt

/-- Constants and coordinate functions belong to the regular ring. -/
def constant (a : σ → ℂ) (c : ℂ) : regularRing a :=
  ⟨fun _ ↦ c, by
    change Regular a (fun _ ↦ c)
    simpa only [MvPolynomial.eval_C] using
      Regular.polynomial (a := a) (MvPolynomial.C c)⟩

def coordinate (a : σ → ℂ) (i : σ) : regularRing a :=
  ⟨fun t ↦ t i, by
    change Regular a (fun t ↦ t i)
    simpa only [MvPolynomial.eval_X] using
      Regular.polynomial (a := a) (MvPolynomial.X i)⟩

/-- Evaluation is a ring homomorphism even outside the chosen chart. -/
def evaluation (a t : σ → ℂ) : regularRing a →+* ℂ :=
  (Pi.evalRingHom (fun _ : σ → ℂ ↦ ℂ) t).comp (regularRing a).subtype

@[simp] theorem evaluation_constant (a t : σ → ℂ) (c : ℂ) :
    evaluation a t (constant a c) = c := rfl

@[simp] theorem evaluation_coordinate (a t : σ → ℂ) (i : σ) :
    evaluation a t (coordinate a i) = t i := rfl

/-- Adjoining an inverse requires precisely one nonvanishing denominator. -/
def inverse (a : σ → ℂ) (f : regularRing a) (hf : evaluation a a f ≠ 0) :
    regularRing a :=
  ⟨fun t ↦ (evaluation a t f)⁻¹, Regular.inv f.property hf⟩

@[simp] theorem evaluation_inverse (a t : σ → ℂ) (f : regularRing a)
    (hf : evaluation a a f ≠ 0) :
    evaluation a t (inverse a f hf) = (evaluation a t f)⁻¹ := rfl

/-- Krylov matrices over the ring of regular expressions. -/
def krylovOver {R : Type*} [CommRing R]
    (F : Matrix (Fin 4) (Fin 4) R) (u : Fin 4 → R) : Matrix (Fin 4) (Fin 4) R :=
  fun i j ↦ ((F ^ j.val).mulVec u) i

@[simp] theorem map_krylovOver {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (F : Matrix (Fin 4) (Fin 4) R) (u : Fin 4 → R) :
    (krylovOver F u).map φ = krylovOver (F.map φ) (φ ∘ u) := by
  ext i j
  simp only [krylovOver, Matrix.map_apply, RingHom.map_mulVec, Matrix.map_pow]

/-- Mapping coefficients commutes with removing exactly one zero root. -/
@[simp] theorem map_divX {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (p : Polynomial R) :
    p.divX.map φ = (p.map φ).divX := by
  ext i
  simp only [Polynomial.coeff_map, Polynomial.coeff_divX]

/-- Fixed-size resultant test for a polynomial of degree `d + 1`. -/
def separabilityTest {R : Type*} [CommRing R] (p : Polynomial R) (d : ℕ) : R :=
  p.resultant p.derivative (d + 1) d

@[simp] theorem map_separabilityTest {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (p : Polynomial R) (d : ℕ) :
    φ (separabilityTest p d) = separabilityTest (p.map φ) d := by
  unfold separabilityTest
  rw [Polynomial.derivative_map, Polynomial.resultant_map_map]

/-- Over the complex numbers the fixed-size test is exactly separability. -/
theorem separabilityTest_iff (p : Polynomial ℂ) (d : ℕ)
    (hp : p.natDegree = d + 1) :
    separabilityTest p d ≠ 0 ↔ p.Separable := by
  have hne : p ≠ 0 := by
    intro hz
    simp [hz] at hp
  have hd : p.derivative.natDegree = d := by
    rw [Polynomial.natDegree_derivative, hp]
    omega
  change p.resultant p.derivative (d + 1) d ≠ 0 ↔ IsCoprime p p.derivative
  constructor
  · intro hn
    by_contra hc
    apply hn
    have hz := Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hne, hc⟩
    simpa only [hp, hd] using hz
  · intro hc
    simpa only [hp, hd] using Polynomial.resultant_ne_zero p p.derivative hc

/-- Both degrees are fixed for the two characteristic polynomials. -/
theorem coprimeTest_iff (F M : AssemblyMatrix) :
    F.charpoly.resultant M.charpoly 4 4 ≠ 0 ↔ IsCoprime F.charpoly M.charpoly := by
  have hF : F.charpoly.natDegree = 4 := by simp
  have hM : M.charpoly.natDegree = 4 := by simp
  constructor
  · intro hn
    by_contra hc
    apply hn
    have hz := Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl F.charpoly_monic.ne_zero, hc⟩
    simpa only [hF, hM] using hz
  · intro hc
    simpa only [hF, hM] using Polynomial.resultant_ne_zero F.charpoly M.charpoly hc

/-- Constant matrices in the ring of regular expressions. -/
def constantMatrix (a : σ → ℂ) (M : AssemblyMatrix) :
    Matrix (Fin 4) (Fin 4) (regularRing a) := fun i j ↦ constant a (M i j)

@[simp] theorem map_constantMatrix (a t : σ → ℂ) (M : AssemblyMatrix) :
    (constantMatrix a M).map (evaluation a t) = M := rfl

/-- The two intrinsic vector families, lifted without introducing new parameters. -/
def vectorU {n : ℕ} (a : Parameters n) : Fin 4 → regularRing a :=
  fun i ↦ coordinate a (Sum.inl i)

def vectorX {n : ℕ} (a : Parameters n) (b : Fin n → AssemblyVector) :
    Fin 4 → regularRing a :=
  fun j ↦ ∑ i, coordinate a (Sum.inr i) * constant a (b i j)

@[simp] theorem evaluation_vectorU {n : ℕ} (a t : Parameters n) :
    evaluation a t ∘ vectorU a = parameterU t := rfl

@[simp] theorem evaluation_vectorX {n : ℕ} (a t : Parameters n)
    (b : Fin n → AssemblyVector) :
    evaluation a t ∘ vectorX a b = parameterX b t := by
  ext j
  simp [vectorX, map_sum, parameterX, vector,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The secular matrix expression works over every commutative ring. -/
def secularOver {R : Type*} [CommRing R] (M ω : Matrix (Fin 4) (Fin 4) R)
    (u : Fin 4 → R) : Matrix (Fin 4) (Fin 4) R :=
  M - Matrix.vecMulVec u (ω.mulVec u)

@[simp] theorem map_secularOver {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (M ω : Matrix (Fin 4) (Fin 4) R) (u : Fin 4 → R) :
    (secularOver M ω u).map φ = secularOver (M.map φ) (ω.map φ) (φ ∘ u) := by
  ext i j
  simp [secularOver, Matrix.map_apply, Matrix.vecMulVec_apply,
    Matrix.mulVec, dotProduct, map_sum, Function.comp_def]

@[simp] theorem map_vectorProduct {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (M : Matrix (Fin 4) (Fin 4) R) (x : Fin 4 → R) :
    φ ∘ M.mulVec x = (M.map φ).mulVec (φ ∘ x) := by
  ext i
  exact φ.map_mulVec M x i

@[simp] theorem map_matrix_sub {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (A B : Matrix (Fin 4) (Fin 4) R) :
    (A - B).map φ = A.map φ - B.map φ :=
  φ.mapMatrix.map_sub A B

/-- The sole inverse denominator is the determinant of the base Krylov matrix. -/
def inverseMatrix (a : σ → ℂ) (K : Matrix (Fin 4) (Fin 4) (regularRing a))
    (hK : evaluation a a K.det ≠ 0) : Matrix (Fin 4) (Fin 4) (regularRing a) :=
  fun i j ↦ inverse a K.det hK * K.adjugate i j

/-- The adjugate expression specializes to the actual matrix inverse at every
point, including points outside the original chart. -/
@[simp] theorem map_inverseMatrix (a t : σ → ℂ)
    (K : Matrix (Fin 4) (Fin 4) (regularRing a))
    (hK : evaluation a a K.det ≠ 0) :
    (inverseMatrix a K hK).map (evaluation a t) = (K.map (evaluation a t))⁻¹ := by
  let φ := evaluation a t
  ext i j
  change φ (inverse a K.det hK * K.adjugate i j) = ((K.map φ)⁻¹) i j
  rw [map_mul, evaluation_inverse, RingHom.map_det]
  have hadj := congrFun (congrFun (φ.map_adjugate K) i) j
  change φ (K.adjugate i j) = (K.map φ).adjugate i j at hadj
  rw [hadj, Matrix.inv_def, Ring.inverse_eq_inv]
  rfl

/-- Evaluation lemmas keep matrix homomorphisms opaque in the main proof. -/
theorem evaluation_det (a t : σ → ℂ)
    (B : Matrix (Fin 4) (Fin 4) (regularRing a)) :
    evaluation a t B.det = (B.map (evaluation a t)).det :=
  (evaluation a t).map_det B

theorem evaluation_separability (a t : σ → ℂ)
    (B : Matrix (Fin 4) (Fin 4) (regularRing a)) (d : ℕ) :
    evaluation a t (separabilityTest B.charpoly d) =
      separabilityTest (B.map (evaluation a t)).charpoly d := by
  rw [map_separabilityTest, ← Matrix.charpoly_map]

theorem evaluation_quotient_separability (a t : σ → ℂ)
    (B : Matrix (Fin 4) (Fin 4) (regularRing a)) :
    evaluation a t (separabilityTest B.charpoly.divX 2) =
      separabilityTest (B.map (evaluation a t)).charpoly.divX 2 := by
  rw [map_separabilityTest, map_divX, ← Matrix.charpoly_map]

theorem evaluation_coprimality (a t : σ → ℂ)
    (B C : Matrix (Fin 4) (Fin 4) (regularRing a)) :
    evaluation a t (B.charpoly.resultant C.charpoly 4 4) =
      (B.map (evaluation a t)).charpoly.resultant
        (C.map (evaluation a t)).charpoly 4 4 := by
  rw [← Polynomial.resultant_map_map, ← Matrix.charpoly_map, ← Matrix.charpoly_map]

private theorem map_det_ring {R : Type*} [CommRing R] (φ : R →+* ℂ)
    (B : Matrix (Fin 4) (Fin 4) R) :
    φ B.det = (B.map φ).det :=
  φ.map_det B

private theorem map_separability_ring {R : Type*} [CommRing R] (φ : R →+* ℂ)
    (B : Matrix (Fin 4) (Fin 4) R) (d : ℕ) :
    φ (separabilityTest B.charpoly d) = separabilityTest (B.map φ).charpoly d := by
  rw [map_separabilityTest, ← Matrix.charpoly_map]

private theorem map_quotient_separability_ring {R : Type*} [CommRing R] (φ : R →+* ℂ)
    (B : Matrix (Fin 4) (Fin 4) R) :
    φ (separabilityTest B.charpoly.divX 2) = separabilityTest (B.map φ).charpoly.divX 2 := by
  rw [map_separabilityTest, map_divX, ← Matrix.charpoly_map]

private theorem map_coprimality_ring {R : Type*} [CommRing R] (φ : R →+* ℂ)
    (B C : Matrix (Fin 4) (Fin 4) R) :
    φ (B.charpoly.resultant C.charpoly 4 4) =
      (B.map φ).charpoly.resultant (C.map φ).charpoly 4 4 := by
  rw [← Polynomial.resultant_map_map, ← Matrix.charpoly_map, ← Matrix.charpoly_map]

private theorem regularity_of_test {n : ℕ} (a : Parameters n)
    (P : Parameters n → Prop) (ha : P a) (q : regularRing a)
    (hcondition : ∀ t : Parameters n, evaluation a t q ≠ 0 ↔ P t) :
    PolynomialOpen P := by
  have hqa : evaluation a a q ≠ 0 := (hcondition a).mpr ha
  obtain ⟨p, hp, hgood⟩ := nonvanishing q.property hqa
  exact ⟨p, hp, fun t ht ↦ (hcondition t).mp (hgood t ht)⟩

private theorem regularity_of_ring {R : Type*} [CommRing R] {n : ℕ}
    (eval : Parameters n → R →+* ℂ)
    (M ω A : AssemblyMatrix) (b : Fin n → AssemblyVector)
    (cM cω : Matrix (Fin 4) (Fin 4) R)
    (uR xR : Fin 4 → R)
    (F K Kx T : Matrix (Fin 4) (Fin 4) R)
    (hcM : ∀ t : Parameters n, cM.map (eval t) = M)
    (hcω : ∀ t : Parameters n, cω.map (eval t) = ω)
    (huR : ∀ t : Parameters n, eval t ∘ uR = parameterU t)
    (hxR : ∀ t : Parameters n, eval t ∘ xR = parameterX b t)
    (hF : ∀ t : Parameters n, F.map (eval t) = secularMatrix M ω (parameterU t))
    (hK : ∀ t : Parameters n,
      K.map (eval t) = krylov (secularMatrix M ω (parameterU t)) (parameterU t))
    (hKx : ∀ t : Parameters n,
      Kx.map (eval t) = krylov (secularMatrix M ω (parameterU t)) (parameterX b t))
    (hT : ∀ t : Parameters n,
      T.map (eval t) = quotientOperator M ω A (parameterU t) (parameterX b t)) :
    ∃ q : R, ∀ t : Parameters n,
      eval t q ≠ 0 ↔
        (SpectralAt M ω (parameterU t) (parameterX b t) ∧
          CubicSimple M ω A (parameterU t) (parameterX b t)) := by
  have hsep (B : AssemblyMatrix) :
      separabilityTest B.charpoly 3 ≠ 0 ↔ B.charpoly.Separable :=
    separabilityTest_iff B.charpoly 3 (by simp)
  have hcubic (B : AssemblyMatrix) :
      separabilityTest B.charpoly.divX 2 ≠ 0 ↔ B.charpoly.divX.Separable :=
    separabilityTest_iff B.charpoly.divX 2
      (by simp [Polynomial.natDegree_divX_eq_natDegree_tsub_one])
  refine ⟨separabilityTest F.charpoly 3 *
      F.charpoly.resultant cM.charpoly 4 4 *
      K.det * Kx.det *
      (uR ⬝ᵥ cω.mulVec xR) *
      separabilityTest T.charpoly.divX 2, fun t ↦ ?_⟩
  have h1 : eval t (separabilityTest F.charpoly 3) ≠ 0 ↔
      (secularMatrix M ω (parameterU t)).charpoly.Separable := by
    rw [map_separability_ring, hF]
    exact hsep _
  have h2 : eval t (F.charpoly.resultant cM.charpoly 4 4) ≠ 0 ↔
      IsCoprime (secularMatrix M ω (parameterU t)).charpoly M.charpoly := by
    rw [map_coprimality_ring, hF, hcM]
    exact coprimeTest_iff _ _
  have h3 : eval t K.det ≠ 0 ↔
      (krylov (secularMatrix M ω (parameterU t)) (parameterU t)).det ≠ 0 := by
    rw [map_det_ring, hK]
  have h4 : eval t Kx.det ≠ 0 ↔
      (krylov (secularMatrix M ω (parameterU t)) (parameterX b t)).det ≠ 0 := by
    rw [map_det_ring, hKx]
  have h5 : eval t (uR ⬝ᵥ cω.mulVec xR) =
      parameterU t ⬝ᵥ ω.mulVec (parameterX b t) := by
    rw [RingHom.map_dotProduct, map_vectorProduct, hcω, huR, hxR]
  have h6 : eval t (separabilityTest T.charpoly.divX 2) ≠ 0 ↔
      CubicSimple M ω A (parameterU t) (parameterX b t) := by
    rw [map_quotient_separability_ring, hT]
    exact hcubic _
  simp only [map_mul, mul_ne_zero_iff, h1, h2, h3, h4, h5, h6]
  simp only [SpectralAt, and_assoc]

/-- The six tests use only regular expressions in the original parameters.
Their common nonvanishing locus therefore contains a principal open whenever
it contains a point. -/
theorem regularity (M ω A : AssemblyMatrix) (n : ℕ) (b : Fin n → AssemblyVector)
    (hex : ∃ t : Parameters n,
      SpectralAt M ω (parameterU t) (parameterX b t) ∧
        CubicSimple M ω A (parameterU t) (parameterX b t)) :
    PolynomialOpen (fun t : Parameters n ↦
      SpectralAt M ω (parameterU t) (parameterX b t) ∧
        CubicSimple M ω A (parameterU t) (parameterX b t)) := by
  obtain ⟨a, ha⟩ := hex
  let F := secularOver (constantMatrix a M) (constantMatrix a ω) (vectorU a)
  let K := krylovOver F (vectorU a)
  let Kx := krylovOver F (vectorX a b)
  let KAx := krylovOver F ((constantMatrix a A).mulVec (vectorX a b))
  have hF (t : Parameters n) :
      F.map (evaluation a t) = secularMatrix M ω (parameterU t) := by
    dsimp only [F]
    rw [map_secularOver, map_constantMatrix, map_constantMatrix, evaluation_vectorU]
    rfl
  have hK (t : Parameters n) :
      K.map (evaluation a t) = krylov (secularMatrix M ω (parameterU t)) (parameterU t) := by
    dsimp only [K]
    rw [map_krylovOver, hF, evaluation_vectorU]
    rfl
  have hKx (t : Parameters n) :
      Kx.map (evaluation a t) = krylov (secularMatrix M ω (parameterU t))
        (parameterX b t) := by
    dsimp only [Kx]
    rw [map_krylovOver, hF, evaluation_vectorX]
    rfl
  have hKAx (t : Parameters n) :
      KAx.map (evaluation a t) = krylov (secularMatrix M ω (parameterU t))
        (A.mulVec (parameterX b t)) := by
    dsimp only [KAx]
    rw [map_krylovOver, hF, map_vectorProduct, map_constantMatrix, evaluation_vectorX]
    rfl
  have hdet : evaluation a a K.det ≠ 0 := by
    rw [evaluation_det, hK]
    exact ha.1.2.2.1
  let T := Kx * inverseMatrix a K hdet * constantMatrix a A -
    KAx * inverseMatrix a K hdet
  have hT (t : Parameters n) :
      T.map (evaluation a t) = quotientOperator M ω A (parameterU t) (parameterX b t) := by
    dsimp only [T]
    rw [map_matrix_sub, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul,
      map_inverseMatrix, hKx, hKAx, map_constantMatrix, hK]
    rfl
  obtain ⟨q, hq⟩ := regularity_of_ring (fun t ↦ evaluation a t) M ω A b
    (constantMatrix a M) (constantMatrix a ω) (vectorU a) (vectorX a b) F K Kx T
    (fun t ↦ map_constantMatrix a t M) (fun t ↦ map_constantMatrix a t ω)
    (fun t ↦ evaluation_vectorU a t) (fun t ↦ evaluation_vectorX a t b)
    hF hK hKx hT
  exact regularity_of_test a _ ha q hq

end Maxrank444.Step2Closure.C3CubicRegularity


namespace Maxrank444

/-- Polynomial separability tests after clearing the Krylov inverse denominator
close the regularity gap without any hypotheses on the fixed matrices. -/
theorem gap_step2C3CubicRegularity : Gap_Step2C3CubicRegularity := by
  intro M ω A n b hex
  exact Step2Closure.C3CubicRegularity.regularity M ω A n b hex

end Maxrank444
