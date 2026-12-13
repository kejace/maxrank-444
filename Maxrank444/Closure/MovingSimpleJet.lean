module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Tactic.Module

/-!
# The determinant jet at a moving simple root

The simple-root calculation in §2.3 of
`docs/research/step3_final_closure.md`, over the original coefficient field.
The proof uses an affine polynomial pencil and its adjugate.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.MovingSimpleJet

open scoped BigOperators

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- A normalized left null vector forces the determinant to vanish. -/
theorem det_zero_of_normalized_left_null (B : Matrix n n K) (l e : n → K)
    (hle : l ⬝ᵥ e = 1) (hlB : Matrix.vecMul l B = 0) : B.det = 0 := by
  have h : Matrix.vecMul l (B * B.adjugate) = 0 := by
    rw [← Matrix.vecMul_vecMul, hlB, Matrix.zero_vecMul]
  simpa [Matrix.mul_adjugate, Matrix.vecMul_smul, smul_dotProduct, hle]
    using congrArg (fun v : n → K ↦ v ⬝ᵥ e) h

/-- The adjugate kills the hyperplane annihilated by a normalized left null
vector. Cramer's rule includes matrices of every rank, so no rank split or
splitting field is needed. -/
theorem adjugate_kills_left_hyperplane (B : Matrix n n K) (l e v : n → K)
    (hle : l ⬝ᵥ e = 1) (hlB : Matrix.vecMul l B = 0) (hlv : l ⬝ᵥ v = 0) :
    B.adjugate.mulVec v = 0 := by
  exact (Matrix.cramer_eq_adjugate_mulVec B v).symm.trans
    (funext fun i ↦ det_zero_of_normalized_left_null (B.updateCol i v) l e hle
      (by simp [Matrix.vecMul_updateCol, hlB, hlv]))

/-- The matrix polynomial `B + t Y`. -/
def pencil (B Y : Matrix n n K) : Matrix n n (Polynomial K) :=
  B.map (Polynomial.C : K →+* Polynomial K) + (Polynomial.X : Polynomial K) •
    Y.map (Polynomial.C : K →+* Polynomial K)

/-- Constant vectors in the polynomial module. -/
def constantVector (v : n → K) : n → Polynomial K := Polynomial.C ∘ v

omit [DecidableEq n] in
theorem constant_mulVec (B : Matrix n n K) (v : n → K) :
    (B.map Polynomial.C).mulVec (constantVector v) = constantVector (B.mulVec v) := by
  exact (funext fun i ↦ (Polynomial.C.map_mulVec B v i).symm)

omit [Fintype n] [DecidableEq n] in
@[simp] theorem constantVector_zero : constantVector (0 : n → K) = 0 := by
  exact funext fun _ ↦ Polynomial.C_0

omit [Fintype n] [DecidableEq n] in
@[simp] theorem constantVector_smul (s : K) (v : n → K) :
    constantVector (s • v) = Polynomial.C s • constantVector v := by
  exact funext fun i ↦ map_mul Polynomial.C s (v i)

omit [DecidableEq n] in
theorem constantVector_dot (v w : n → K) :
    constantVector v ⬝ᵥ constantVector w = Polynomial.C (v ⬝ᵥ w) := by
  exact (Polynomial.C.map_dotProduct v w).symm

omit [DecidableEq n] in
/-- The corrected vector has residual of order two, exactly. -/
theorem corrected_vector (B Y : Matrix n n K) (e f : n → K) (r δ : K)
    (hBe : B.mulVec e = 0) (hBf : B.mulVec f = δ • f)
    (hYe : Y.mulVec e = (r * δ) • f) :
    (pencil B Y).mulVec (constantVector e -
      (Polynomial.X * Polynomial.C r) • constantVector f) =
      -(Polynomial.X ^ 2 * Polynomial.C r) • constantVector (Y.mulVec f) := by
  simp only [pencil, Matrix.mulVec_sub, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.mulVec_smul, constant_mulVec, hBe, hBf, hYe,
    constantVector_zero, constantVector_smul, zero_add, smul_add, smul_smul,
    Polynomial.C_mul]
  module

omit [DecidableEq n] in
/-- Distinct right and left eigenvalues give orthogonal vectors. -/
theorem left_null_orthogonal (B : Matrix n n K) (l f : n → K) (δ : K)
    (hδ : δ ≠ 0) (hlB : Matrix.vecMul l B = 0)
    (hBf : B.mulVec f = δ • f) : l ⬝ᵥ f = 0 := by
  exact (mul_eq_zero.mp (show δ * (l ⬝ᵥ f) = 0 from by
    simpa only [Matrix.dotProduct_mulVec, hlB, zero_dotProduct,
      dotProduct_smul, smul_eq_mul] using
      (congrArg (fun v : n → K ↦ l ⬝ᵥ v) hBf).symm)).resolve_left hδ

/-- Applying the adjugate and then the normalized left row removes the
corrected vector from the determinant side of the identity. -/
theorem determinant_factorization (B Y : Matrix n n K) (e f l : n → K) (r δ : K)
    (hBe : B.mulVec e = 0) (hBf : B.mulVec f = δ • f)
    (hYe : Y.mulVec e = (r * δ) • f)
    (hle : l ⬝ᵥ e = 1) (hlf : l ⬝ᵥ f = 0) :
    (pencil B Y).det = -(Polynomial.X ^ 2 * Polynomial.C r) *
      (constantVector l ⬝ᵥ (pencil B Y).adjugate.mulVec
        (constantVector (Y.mulVec f))) := by
  simpa only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_smul, dotProduct_smul, dotProduct_sub,
    constantVector_dot, hle, hlf, map_one, map_zero, smul_eq_mul,
    mul_zero, sub_zero, mul_one] using
    congrArg (fun v ↦ constantVector l ⬝ᵥ (pencil B Y).adjugate.mulVec v)
      (corrected_vector B Y e f r δ hBe hBf hYe)

theorem eval_pencil_zero (B Y : Matrix n n K) :
    (Polynomial.evalRingHom (0 : K)).mapMatrix (pencil B Y) = B := by
  exact Matrix.ext fun i j ↦ by
    simp [pencil, RingHom.mapMatrix_apply, Matrix.map_apply]

theorem adjugate_entry_constant (B Y : Matrix n n K) (i j : n) :
    ((pencil B Y).adjugate i j).coeff 0 = B.adjugate i j := by
  have h : (Polynomial.evalRingHom (0 : K)).mapMatrix (pencil B Y).adjugate =
      B.adjugate := by
    rw [RingHom.map_adjugate, eval_pencil_zero]
  simpa only [Polynomial.coeff_zero_eq_eval_zero, RingHom.mapMatrix_apply,
    Matrix.map_apply, Polynomial.coe_evalRingHom] using
    congrArg (fun A : Matrix n n K ↦ A i j) h

theorem adjugate_contraction_constant (B Y : Matrix n n K) (l v : n → K) :
    (constantVector l ⬝ᵥ (pencil B Y).adjugate.mulVec (constantVector v)).coeff 0 =
      l ⬝ᵥ B.adjugate.mulVec v := by
  simp only [dotProduct, Matrix.mulVec, constantVector, Function.comp_apply,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_mul_C,
    adjugate_entry_constant]

/-- The moving-simple-root hypotheses force order at least three in the
determinant of the normalized affine pencil. -/
theorem determinant_vanishes_to_third_order (B Y : Matrix n n K) (e f l : n → K)
    (a δ : K) (hδ : δ ≠ 0)
    (hBe : B.mulVec e = 0) (hlB : Matrix.vecMul l B = 0)
    (hle : l ⬝ᵥ e = 1) (hBf : B.mulVec f = δ • f)
    (hYe : Y.mulVec e = a • f) (hlYf : l ⬝ᵥ Y.mulVec f = 0) :
    Polynomial.X ^ 3 ∣ (pencil B Y).det := by
  have hfac := determinant_factorization B Y e f l (a / δ) δ hBe hBf
    (by simpa only [div_mul_cancel₀ a hδ] using hYe) hle
    (left_null_orthogonal B l f δ hδ hlB hBf)
  have hq0 : (constantVector l ⬝ᵥ (pencil B Y).adjugate.mulVec
      (constantVector (Y.mulVec f))).coeff 0 = 0 := by
    rw [adjugate_contraction_constant,
      adjugate_kills_left_hyperplane B l e (Y.mulVec f) hle hlB hlYf,
      dotProduct_zero]
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hq0
  refine ⟨-(Polynomial.C (a / δ) * q), hfac.trans ?_⟩
  rw [hq]
  ring

/-- The constant, linear, and quadratic coefficients vanish. This works
over any field and for matrices of any finite size. -/
theorem coefficients_zero (B Y : Matrix n n K) (e f l : n → K)
    (a δ : K) (hδ : δ ≠ 0)
    (hBe : B.mulVec e = 0) (hlB : Matrix.vecMul l B = 0)
    (hle : l ⬝ᵥ e = 1) (hBf : B.mulVec f = δ • f)
    (hYe : Y.mulVec e = a • f) (hlYf : l ⬝ᵥ Y.mulVec f = 0) :
    (pencil B Y).det.coeff 0 = 0 ∧ (pencil B Y).det.coeff 1 = 0 ∧
      (pencil B Y).det.coeff 2 = 0 := by
  have h := Polynomial.X_pow_dvd_iff.mp
    (determinant_vanishes_to_third_order B Y e f l a δ hδ hBe hlB hle hBf hYe hlYf)
  exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide)⟩

/-- The formulation of §2.3, with `B = M - ν I` and
`Y = X - (l X e) I` substituted explicitly. In particular this applies to
four-by-four complex matrices without extending their coefficient field. -/
theorem normalized_coefficients_zero (M X : Matrix n n K) (e f l : n → K)
    (ν θ a : K) (hθν : θ ≠ ν)
    (hBe : (M - ν • (1 : Matrix n n K)).mulVec e = 0)
    (hlB : Matrix.vecMul l (M - ν • (1 : Matrix n n K)) = 0)
    (hle : l ⬝ᵥ e = 1)
    (hBf : (M - ν • (1 : Matrix n n K)).mulVec f = (θ - ν) • f)
    (hYe : (X - (l ⬝ᵥ X.mulVec e) • (1 : Matrix n n K)).mulVec e = a • f)
    (hlYf : l ⬝ᵥ (X - (l ⬝ᵥ X.mulVec e) • (1 : Matrix n n K)).mulVec f = 0) :
    let p := (pencil (M - ν • (1 : Matrix n n K))
      (X - (l ⬝ᵥ X.mulVec e) • (1 : Matrix n n K))).det
    p.coeff 0 = 0 ∧ p.coeff 1 = 0 ∧ p.coeff 2 = 0 := by
  exact coefficients_zero _ _ e f l a (θ - ν) (sub_ne_zero.mpr hθν)
    hBe hlB hle hBf hYe hlYf

end Maxrank444.MovingSimpleJet
