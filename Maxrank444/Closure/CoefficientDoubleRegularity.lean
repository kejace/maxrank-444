module

public import Maxrank444.Closure.CoefficientWitnessTransport

/-!
# Intrinsic regularity of the double coefficient

The scalar `(Tₓ y)ᵀ (ωD - Dᵀω) x` clears the normalized frame from
the double coefficient. Its sole rational denominator is the Krylov determinant.
-/

@[expose] public section

noncomputable section

namespace Maxrank444

open scoped BigOperators
open Step2Closure

namespace CoefficientDoubleRegularity

theorem polynomial_eigenframe (F W : AssemblyMatrix) (μ c : AssemblyVector)
    (hWF : W * F = Matrix.diagonal μ * W) :
    W * (∑ i : Fin 4, c i • F ^ i.val) =
      Matrix.diagonal (fun j ↦ ∑ i : Fin 4, c i * μ j ^ i.val) * W := by
  have hp (n : ℕ) : W * F ^ n = Matrix.diagonal μ ^ n * W :=
    SemiconjBy.pow_right hWF n
  simp only [Matrix.mul_sum, Matrix.mul_smul]
  simp_rw [hp]
  ext r s
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_pow,
    Matrix.diagonal_mul, Pi.pow_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]

/-- Audit P1: polynomial interpolation in any normalized left eigenframe. -/
theorem interpolator_eigenframe (M ω W : AssemblyMatrix) (u y μ : AssemblyVector)
    (hu : (krylov (secularMatrix M ω u) u).det ≠ 0)
    (hWF : W * secularMatrix M ω u = Matrix.diagonal μ * W)
    (hnorm : W.mulVec u = fun _ ↦ 1) :
    W * interpolator M ω u y = Matrix.diagonal (W.mulVec y) * W := by
  let F := secularMatrix M ω u
  let c := (krylov F u)⁻¹.mulVec y
  let q : AssemblyVector := fun j ↦ ∑ i : Fin 4, c i * μ j ^ i.val
  have hpoly : W * interpolator M ω u y = Matrix.diagonal q * W := by
    rw [interpolator_polynomial M ω u y hu]
    exact polynomial_eigenframe F W μ c hWF
  have hy : W.mulVec y = q := by
    calc
      W.mulVec y = (W * interpolator M ω u y).mulVec u := by
        rw [← Matrix.mulVec_mulVec, interpolator_apply M ω u y hu]
      _ = (Matrix.diagonal q * W).mulVec u := congrArg (fun J ↦ J.mulVec u) hpoly
      _ = q := by
        rw [← Matrix.mulVec_mulVec, hnorm]
        ext i
        rw [Matrix.mulVec_diagonal, mul_one]
  rw [← hy] at hpoly
  exact hpoly

/-- The congruence conditions recover the normalized left secular eigenframe. -/
theorem coordinates_left_eigenframe (M ω : AssemblyMatrix) (u x : AssemblyVector)
    (R : AssemblyMatrixˣ) (d e p : AssemblyVector) (h : Coordinates M ω u x R d e p) :
    (R.val.transpose * ω) * secularMatrix M ω u =
      Matrix.diagonal (fun i ↦ e i / d i) * (R.val.transpose * ω) := by
  let W := R.val.transpose * ω
  have hnorm : W.mulVec u = fun _ ↦ 1 := by
    rw [show W = R.val.transpose * ω from rfl, ← Matrix.mulVec_mulVec]
    exact h.2.2.2.2
  have hones : W * Matrix.vecMulVec u (ω.mulVec u) * R.val = assemblyOnes := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hnorm,
      ← Matrix.mulVec_transpose, h.2.2.2.2]
    ext i j
    simp [Matrix.vecMulVec, assemblyOnes]
  have hWFR : W * secularMatrix M ω u * R.val = Matrix.diagonal e := by
    rw [secularMatrix, Matrix.mul_sub, Matrix.sub_mul, hones]
    exact add_sub_cancel_right (Matrix.diagonal e) assemblyOnes ▸
      congrArg (fun C : AssemblyMatrix ↦ C - assemblyOnes) h.1.2.1
  apply Matrix.mul_left_injective_of_inv R.val R.inv R.val_inv
  change (W * secularMatrix M ω u) * R.val =
    (Matrix.diagonal (fun i ↦ e i / d i) * W) * R.val
  rw [hWFR, Matrix.mul_assoc, show (R.val.transpose * ω) * R.val =
    Matrix.diagonal d from h.1.1, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  exact (div_mul_cancel₀ (e i) (h.1.2.2.1 i)).symm

/-- A normalized frame with four distinct eigenvalues makes the base vector cyclic. -/
theorem coordinates_krylov_det (M ω : AssemblyMatrix) (u x : AssemblyVector)
    (R : AssemblyMatrixˣ) (d e p : AssemblyVector)
    (h : Coordinates M ω u x R d e p) :
    (krylov (secularMatrix M ω u) u).det ≠ 0 := by
  classical
  let F := secularMatrix M ω u
  let W := R.val.transpose * ω
  let μ := fun i ↦ e i / d i
  have hWF : W * F = Matrix.diagonal μ * W :=
    coordinates_left_eigenframe M ω u x R d e p h
  have hnorm : W.mulVec u = fun _ ↦ 1 := by
    exact (Matrix.mulVec_mulVec _ _ _).symm.trans h.2.2.2.2
  have hp (n : ℕ) : W * F ^ n = Matrix.diagonal μ ^ n * W :=
    SemiconjBy.pow_right hWF n
  have hker (z : AssemblyVector) (hz : (krylov F u).mulVec z = 0) : z = 0 := by
    have heval (i : Fin 4) : (Polynomial.ofFn 4 z).eval (μ i) = 0 := by
      have hh := congrFun (congrArg W.mulVec hz) i
      rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec] at hh
      have hrow (j : Fin 4) : (W * krylov F u) i j = μ i ^ j.val := by
        change (W.mulVec ((F ^ j.val).mulVec u)) i = _
        rw [Matrix.mulVec_mulVec, hp, ← Matrix.mulVec_mulVec,
          Matrix.diagonal_pow, hnorm, Matrix.mulVec_diagonal, mul_one]
        rfl
      simpa [Polynomial.ofFn_eq_sum_monomial, Matrix.mulVec, dotProduct,
        hrow, mul_comm, Polynomial.eval_finsetSum] using hh
    have hzpoly := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
      (Polynomial.ofFn 4 z) h.1.2.2.2.1 heval
      (Polynomial.ofFn_natDegree_lt (by decide) z)
    ext i
    have hc := congrArg (fun q : Polynomial ℂ ↦ q.coeff i.val) hzpoly
    simpa using hc
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  exact (LinearMap.ker_eq_bot).mp (LinearMap.ker_eq_bot'.mpr hker :
    LinearMap.ker (krylov F u).mulVecLin = ⊥)

/-- Equation (3), with the affine normalization pairing kept explicitly. -/
theorem operator_transport (M ω A : AssemblyMatrix) (hsym : ω.transpose = ω)
    (hdet : ω.det ≠ 0) (u x : AssemblyVector)
    (hu : (krylov (secularMatrix M ω u) u).det ≠ 0)
    (hkernel : (assemblySkewFor ω A).mulVec x = 0)
    (R : AssemblyMatrixˣ) (d e p : AssemblyVector) (h : Coordinates M ω u x R d e p) :
    quotientOperator M ω A u x * R.val =
      R.val * ((u ⬝ᵥ ω.mulVec x) •
        (Matrix.diagonal p * assemblyResidual (R.val.transpose * ω * A * R.val) p)) := by
  let W := R.val.transpose * ω
  let B := W * A * R.val
  let σ := u ⬝ᵥ ω.mulVec x
  have hσ : σ ≠ 0 := h.2.2.1
  have hGram : W * R.val = Matrix.diagonal d := h.1.1
  have hnorm : W.mulVec u = fun _ ↦ 1 := by
    rw [show W = R.val.transpose * ω from rfl, ← Matrix.mulVec_mulVec]
    exact h.2.2.2.2
  have hWF : W * secularMatrix M ω u = Matrix.diagonal (fun i ↦ e i / d i) * W :=
    coordinates_left_eigenframe M ω u x R d e p h
  have hJ (y : AssemblyVector) :
      W * interpolator M ω u y = Matrix.diagonal (W.mulVec y) * W :=
    interpolator_eigenframe M ω W u y _ hu hWF hnorm
  have hWx : W.mulVec x = σ • (Matrix.diagonal d).mulVec p := by
    have hh := congrArg W.mulVec h.2.2.2.1
    rw [Matrix.mulVec_mulVec, hGram, Matrix.mulVec_smul] at hh
    exact ((eq_inv_smul_iff₀ hσ).mp hh).symm
  have hBkernel : (assemblySkew B).mulVec p = 0 := by
    change (assemblySkew (R.val.transpose * ω * A * R.val)).mulVec p = 0
    rw [step2_skew_congruence ω A R.val hsym, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, h.2.2.2.1, Matrix.mulVec_smul, hkernel,
      smul_zero, Matrix.mulVec_zero]
  have hBsym : B.mulVec p = Matrix.vecMul p B := by
    simpa only [assemblySkew, Matrix.sub_mulVec, Matrix.mulVec_transpose,
      sub_eq_zero] using hBkernel
  have hWAx : W.mulVec (A.mulVec x) = σ • Matrix.vecMul p B := by
    have hh : B.mulVec p = σ⁻¹ • W.mulVec (A.mulVec x) := by
      change (W * A * R.val).mulVec p = _
      rw [← Matrix.mulVec_mulVec, h.2.2.2.1, Matrix.mulVec_smul,
        ← Matrix.mulVec_mulVec]
    rw [hBsym] at hh
    exact ((eq_inv_smul_iff₀ hσ).mp hh).symm
  have hWT : W * quotientOperator M ω A u x * R.val =
      Matrix.diagonal d * (σ • (Matrix.diagonal p * assemblyResidual B p)) := by
    rw [quotientOperator, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc,
      hJ x, hJ (A.mulVec x)]
    rw [Matrix.mul_assoc (Matrix.diagonal (W.mulVec x)) W A,
      Matrix.mul_assoc (Matrix.diagonal (W.mulVec x)) (W * A) R.val,
      Matrix.mul_assoc (Matrix.diagonal (W.mulVec (A.mulVec x))) W R.val,
      hGram, hWx, hWAx]
    change Matrix.diagonal (σ • (Matrix.diagonal d).mulVec p) * B -
      Matrix.diagonal (σ • Matrix.vecMul p B) * Matrix.diagonal d = _
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal, assemblyResidual,
      Matrix.sub_apply]
    by_cases hij : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq, Pi.smul_apply, smul_eq_mul]
      field_simp [h.2.1.1 i]
    · simp only [Matrix.diagonal_apply_ne _ hij]
      ring
  have hWdet : W.det ≠ 0 := by
    change (R.val.transpose * ω).det ≠ 0
    rw [Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (Matrix.det_ne_zero_of_left_inverse R.inv_val) hdet
  apply Matrix.mul_right_injective_of_inv W⁻¹ W
    (Matrix.nonsing_inv_mul W (isUnit_iff_ne_zero.mpr hWdet))
  change W * (quotientOperator M ω A u x * R.val) =
    W * (R.val * (σ • (Matrix.diagonal p * assemblyResidual B p)))
  rw [← Matrix.mul_assoc, hWT, ← Matrix.mul_assoc, hGram]

/-- On a skew-kernel vector, the residual has the same left and right action. -/
theorem residual_transpose_kernel (B : AssemblyMatrix) (p k : AssemblyVector)
    (hk : (assemblySkew B).mulVec k = 0) :
    (assemblyResidual B p).transpose.mulVec k = (assemblyResidual B p).mulVec k := by
  have hb : B.transpose.mulVec k = B.mulVec k := by
    simpa only [assemblySkew, Matrix.sub_mulVec, sub_eq_zero] using (sub_eq_zero.mp (show B.mulVec k - B.transpose.mulVec k = 0 by
      simpa only [assemblySkew, Matrix.sub_mulVec] using hk)).symm
  simp only [assemblyResidual, Matrix.transpose_sub, Matrix.diagonal_transpose,
    Matrix.sub_mulVec, hb]

/-- Reordering the scalar formula exposes the intrinsic operator. -/
theorem doubleCoefficient_pairing (B D : AssemblyMatrix) (p k : AssemblyVector)
    (hk : (assemblySkew B).mulVec k = 0) :
    assemblyDoubleCoefficient B D p k =
      ((Matrix.diagonal p * assemblyResidual B p).mulVec k) ⬝ᵥ
        (assemblySkew D).mulVec p := by
  unfold assemblyDoubleCoefficient
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, residual_transpose_kernel B p k hk]
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.diagonal_transpose]

/-- Change of frame for a bilinear scalar, without a choice of eigenvalues. -/
theorem congruence_pairing (R S : AssemblyMatrix) (v w : AssemblyVector) :
    R.mulVec v ⬝ᵥ S.mulVec (R.mulVec w) =
      v ⬝ᵥ (R.transpose * S * R).mulVec w := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    dotProduct_comm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- The intrinsic double coefficient. The normalization contributes exactly σ². -/
theorem intrinsic_identity (M ω A D : AssemblyMatrix) (hsym : ω.transpose = ω)
    (hdet : ω.det ≠ 0) (u x : AssemblyVector)
    (hkernel : (assemblySkewFor ω A).mulVec x = 0)
    (R : AssemblyMatrixˣ) (d e p k : AssemblyVector)
    (h : Coordinates M ω u x R d e p)
    (hk : (assemblySkew (R.val.transpose * ω * A * R.val)).mulVec k = 0) :
    (quotientOperator M ω A u x).mulVec (R.val.mulVec k) ⬝ᵥ
        (assemblySkewFor ω D).mulVec x =
      (u ⬝ᵥ ω.mulVec x) ^ 2 *
        assemblyDoubleCoefficient (R.val.transpose * ω * A * R.val)
          (R.val.transpose * ω * D * R.val) p k := by
  let σ := u ⬝ᵥ ω.mulVec x
  have hx : x = σ • R.val.mulVec p := by
    exact ((eq_inv_smul_iff₀ h.2.2.1).mp h.2.2.2.1).symm
  have hT := operator_transport M ω A hsym hdet u x
    (coordinates_krylov_det M ω u x R d e p h) hkernel R d e p h
  change quotientOperator M ω A u x * R.val =
    R.val * (σ • (Matrix.diagonal p *
      assemblyResidual (R.val.transpose * ω * A * R.val) p)) at hT
  change _ = σ ^ 2 * _
  rw [Matrix.mulVec_mulVec, hT, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec,
    Matrix.mulVec_smul, hx, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    congruence_pairing, ← step2_skew_congruence ω D R.val hsym,
    ← doubleCoefficient_pairing _ _ p k hk]
  change σ * (σ * _) = σ ^ 2 * _
  ring

/-- Krylov matrices over the polynomial coefficient ring. -/
def krylovOver {K : Type*} [CommRing K]
    (F : Matrix (Fin 4) (Fin 4) K) (v : Fin 4 → K) : Matrix (Fin 4) (Fin 4) K :=
  fun i j ↦ ((F ^ j.val).mulVec v) i

/-- The adjugate clears the only denominator in the intrinsic operator. -/
def clearedOperator {K : Type*} [CommRing K]
    (F A : Matrix (Fin 4) (Fin 4) K) (u x : Fin 4 → K) :
    Matrix (Fin 4) (Fin 4) K :=
  krylovOver F x * (krylovOver F u).adjugate * A -
    krylovOver F (A.mulVec x) * (krylovOver F u).adjugate

/-- A polynomial scalar with a fixed second kernel vector. -/
def clearedCoefficient {K : Type*} [CommRing K]
    (F A S : Matrix (Fin 4) (Fin 4) K) (u x y : Fin 4 → K) : K :=
  (clearedOperator F A u x).mulVec y ⬝ᵥ S.mulVec x

@[simp] theorem map_krylovOver {K L : Type*} [CommRing K] [CommRing L]
    (φ : K →+* L) (F : Matrix (Fin 4) (Fin 4) K) (v : Fin 4 → K) :
    (krylovOver F v).map φ = krylovOver (F.map φ) (φ ∘ v) := by
  ext i j
  simp only [krylovOver, Matrix.map_apply, RingHom.map_mulVec, Matrix.map_pow]

/-- Clearing the denominator commutes with evaluation. -/
theorem map_clearedOperator {K L : Type*} [CommRing K] [CommRing L]
    (φ : K →+* L) (F A : Matrix (Fin 4) (Fin 4) K) (u x : Fin 4 → K) :
    (clearedOperator F A u x).map φ =
      clearedOperator (F.map φ) (A.map φ) (φ ∘ u) (φ ∘ x) := by
  unfold clearedOperator
  have hsub (B C : Matrix (Fin 4) (Fin 4) K) :
      (B - C).map φ = B.map φ - C.map φ := φ.mapMatrix.map_sub B C
  rw [hsub]
  have hadj (B : Matrix (Fin 4) (Fin 4) K) :
      B.adjugate.map φ = (B.map φ).adjugate := φ.map_adjugate B
  have hv : φ ∘ A.mulVec x = (A.map φ).mulVec (φ ∘ x) :=
    funext (φ.map_mulVec A x)
  simp only [Matrix.map_mul, hadj, map_krylovOver, hv]

/-- The numerator is a polynomial operation over any commutative ring. -/
theorem map_clearedCoefficient {K L : Type*} [CommRing K] [CommRing L]
    (φ : K →+* L) (F A S : Matrix (Fin 4) (Fin 4) K) (u x y : Fin 4 → K) :
    φ (clearedCoefficient F A S u x y) =
      clearedCoefficient (F.map φ) (A.map φ) (S.map φ) (φ ∘ u) (φ ∘ x) (φ ∘ y) := by
  unfold clearedCoefficient
  rw [φ.map_dotProduct]
  have hv (B : Matrix (Fin 4) (Fin 4) K) (v : Fin 4 → K) :
      φ ∘ B.mulVec v = (B.map φ).mulVec (φ ∘ v) := by
    ext i
    exact φ.map_mulVec B v i
  rw [hv, hv, map_clearedOperator]

/-- On an admissible chart, the numerator is determinant times the actual scalar. -/
theorem clearedCoefficient_eq (M ω A D : AssemblyMatrix) (u x y : AssemblyVector)
    (hK : (krylov (secularMatrix M ω u) u).det ≠ 0) :
    clearedCoefficient (secularMatrix M ω u) A (assemblySkewFor ω D) u x y =
      (krylov (secularMatrix M ω u) u).det *
        ((quotientOperator M ω A u x).mulVec y ⬝ᵥ (assemblySkewFor ω D).mulVec x) := by
  have hclear : clearedOperator (secularMatrix M ω u) A u x =
      (krylov (secularMatrix M ω u) u).det • quotientOperator M ω A u x := by
    unfold clearedOperator
    change _ = (krylov (secularMatrix M ω u) u).det •
      (krylov (secularMatrix M ω u) x * (krylov (secularMatrix M ω u) u)⁻¹ * A -
        krylov (secularMatrix M ω u) (A.mulVec x) *
          (krylov (secularMatrix M ω u) u)⁻¹)
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mul_smul,
      Matrix.smul_mul, smul_sub, smul_smul, mul_inv_cancel₀ hK, one_smul]
    rfl
  rw [clearedCoefficient, hclear, Matrix.smul_mulVec, smul_dotProduct, smul_eq_mul]

/-- An explicit polynomial numerator in the original intrinsic parameters. -/
theorem polynomial_numerator (M ω A D : AssemblyMatrix) (n : ℕ)
    (b : Fin n → AssemblyVector) (y : AssemblyVector) :
    ∃ q : MvPolynomial (Fin 4 ⊕ Fin n) ℂ, ∀ t : Parameters n,
      MvPolynomial.eval t q =
        clearedCoefficient (secularMatrix M ω (parameterU t)) A (assemblySkewFor ω D)
          (parameterU t) (parameterX b t) y := by
  classical
  let P := MvPolynomial (Fin 4 ⊕ Fin n) ℂ
  let C (B : AssemblyMatrix) : Matrix (Fin 4) (Fin 4) P := B.map MvPolynomial.C
  let U : Fin 4 → P := fun i ↦ MvPolynomial.X (Sum.inl i)
  let X : Fin 4 → P := fun j ↦ ∑ i, MvPolynomial.X (Sum.inr i) * MvPolynomial.C (b i j)
  let Y : Fin 4 → P := fun j ↦ MvPolynomial.C (y j)
  let F := C M - Matrix.vecMulVec U ((C ω).mulVec U)
  refine ⟨clearedCoefficient F (C A) (C (assemblySkewFor ω D)) U X Y, ?_⟩
  intro t
  let φ : P →+* ℂ := MvPolynomial.eval t
  have hC (B : AssemblyMatrix) : (C B).map φ = B := by
    ext i j
    exact MvPolynomial.eval_C _
  have hU : φ ∘ U = parameterU t := by
    ext i
    exact MvPolynomial.eval_X _
  have hX : φ ∘ X = parameterX b t := by
    ext j
    simp only [Function.comp_apply, X, map_sum, map_mul]
    change (∑ i, φ (MvPolynomial.X (Sum.inr i)) *
      φ (MvPolynomial.C (b i j))) = _
    simp only [parameterX, vector, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg₂ (fun a b : ℂ ↦ a * b)
      (MvPolynomial.eval_X _) (MvPolynomial.eval_C _)
  have hY : φ ∘ Y = y := by
    ext i
    exact MvPolynomial.eval_C _
  have hF : F.map φ = secularMatrix M ω (parameterU t) := by
    ext i j
    change φ (C M i j - U i * ((C ω).mulVec U) j) = _
    simp only [map_sub, map_mul, φ.map_mulVec]
    change φ (C M i j) - (φ ∘ U) i *
      ((C ω).map φ).mulVec (φ ∘ U) j = _
    rw [hU, hC]
    change φ (MvPolynomial.C (M i j)) - _ = _
    rw [MvPolynomial.eval_C]
    rfl
  change φ (clearedCoefficient F (C A) (C (assemblySkewFor ω D)) U X Y) = _
  rw [map_clearedCoefficient, hF, hC, hC, hU, hX, hY]

/-- The residual construction forces the normalized vector into its left kernel. -/
theorem residual_left (B : AssemblyMatrix) (p : AssemblyVector)
    (hp : ∀ i, p i ≠ 0) : Matrix.vecMul p (assemblyResidual B p) = 0 := by
  ext i
  simp only [assemblyResidual, Matrix.vecMul_sub, Pi.sub_apply,
    Matrix.vecMul_diagonal, Pi.zero_apply]
  field_simp [hp i]
  ring

/-- A nonzero double coefficient itself certifies independence of the kernel pair. -/
theorem independent_of_coefficient (B D : AssemblyMatrix) (p k : AssemblyVector)
    (hp : AssemblyNormalizedPoint p) (hc : assemblyDoubleCoefficient B D p k ≠ 0) :
    LinearIndependent ℂ ![p, k] := by
  let v := (assemblyResidual B p * Matrix.diagonal p * assemblySkew D).mulVec p
  have hpv : p ⬝ᵥ v = 0 := by
    dsimp only [v]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      residual_left B p hp.1, zero_dotProduct]
  have hkv : k ⬝ᵥ v ≠ 0 := hc
  have hpne : p ≠ 0 := fun hz ↦ hp.1 0 (congrFun hz 0)
  rw [linearIndependent_fin2]
  change k ≠ 0 ∧ ∀ a : ℂ, a • k ≠ p
  refine ⟨fun hz ↦ hkv (by rw [hz, zero_dotProduct]), ?_⟩
  intro a ha
  have hprod : a * (k ⬝ᵥ v) = 0 := by
    rw [← smul_eq_mul, ← smul_dotProduct, ha]
    exact hpv
  have ha0 : a = 0 := (mul_eq_zero.mp hprod).resolve_right hkv
  exact hpne (by simpa only [ha0, zero_smul] using ha.symm)

/-- A nonzero intrinsic numerator supplies the coefficient condition in every frame. -/
theorem coefficientAt_of_numerator (M ω A D : AssemblyMatrix)
    (hsym : ω.transpose = ω) (hdet : ω.det ≠ 0)
    (hrank : (assemblySkewFor ω A).rank = 2)
    (hpf : assemblyPfaffian (assemblySkewFor ω A) = 0)
    (htrans : assemblyPfaffian (assemblySkewFor ω D) ≠ 0)
    (u x y : AssemblyVector)
    (hx : (assemblySkewFor ω A).mulVec x = 0)
    (hy : (assemblySkewFor ω A).mulVec y = 0)
    (hnum : clearedCoefficient (secularMatrix M ω u) A (assemblySkewFor ω D) u x y ≠ 0) :
    CoefficientAt M ω A D u x := by
  classical
  intro R d e p h
  let B := R.val.transpose * ω * A * R.val
  let H := R.val.transpose * ω * D * R.val
  let k := R.inv.mulVec y
  have hRy : R.val.mulVec k = y := by
    rw [Matrix.mulVec_mulVec, R.val_inv, Matrix.one_mulVec]
  have hpk : (assemblySkew B).mulVec p = 0 := by
    rw [step2_skew_congruence ω A R.val hsym, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, h.2.2.2.1, Matrix.mulVec_smul, hx,
      smul_zero, Matrix.mulVec_zero]
  have hkk : (assemblySkew B).mulVec k = 0 := by
    rw [step2_skew_congruence ω A R.val hsym, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hRy, hy, Matrix.mulVec_zero]
  have hc : assemblyDoubleCoefficient B H p k ≠ 0 := by
    intro hz
    apply hnum
    rw [clearedCoefficient_eq M ω A D u x y
      (coordinates_krylov_det M ω u x R d e p h), ← hRy,
      intrinsic_identity M ω A D hsym hdet u x hx R d e p k h hkk,
      hz, mul_zero, mul_zero]
  have hR : R.val.det ≠ 0 := Matrix.det_ne_zero_of_left_inverse R.inv_val
  have hr : (assemblySkew B).rank = 2 := by
    rw [step2_skew_congruence ω A R.val hsym,
      Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hR,
      Matrix.rank_mul_eq_right_of_det_ne_zero _ _ (by simpa using hR)]
    exact hrank
  have hskew : (assemblySkewFor ω A).transpose = -assemblySkewFor ω A := by
    simp [assemblySkewFor, Matrix.transpose_mul, hsym]
  have hpf' : assemblyPfaffian (assemblySkew B) = 0 := by
    apply sq_eq_zero_iff.mp
    rw [step2_skew_congruence ω A R.val hsym,
      step2_pfaffian_congruence_sq _ _ hskew, hpf, zero_pow two_ne_zero, mul_zero]
  refine ⟨k, ⟨hr, hpf', hpk, hkk, independent_of_coefficient B H p k h.2.1 hc⟩,
    CoefficientWitnessTransport.transverse_congruence ω D R hsym htrans, ?_⟩
  by_cases hl : assemblyPfaffianLinear (assemblySkew B) (assemblySkew H) = 0
  · exact Or.inr ⟨hl, hc⟩
  · exact Or.inl hl

end CoefficientDoubleRegularity

/-- The double coefficient defines a nonempty polynomial open in the original
six intrinsic parameters, without an additional regularity assumption. -/
theorem gap_step2CoefficientDoubleRegularity : Gap_Step2CoefficientDoubleRegularity := by
  classical
  intro T c a δ ω b h hzero _hex
  rcases h.coefficient with hlin | ⟨_, htest⟩
  · exact False.elim (hlin hzero)
  obtain ⟨R, d, e, p, k, hC2, hp, hk, hc⟩ := htest
  obtain ⟨t₀, ht₀⟩ := CoefficientWitnessTransport.recover_parameters
    T c a δ ω b h R d e p k hC2 hp hk
  let M := assemblyCombination T c
  let A := assemblyCombination T a
  let D := assemblyCombination T δ
  let y := R.val.mulVec k
  have hy : (assemblySkewFor ω A).mulVec y = 0 :=
    CoefficientWitnessTransport.recover_kernel ω A R k h.cyclicData.2.1 hk.2.2.2.1
  have hK : (krylov (secularMatrix M ω (parameterU t₀)) (parameterU t₀)).det ≠ 0 :=
    CoefficientDoubleRegularity.coordinates_krylov_det M ω
      (parameterU t₀) (parameterX b t₀) R d e p ht₀
  have hnum : CoefficientDoubleRegularity.clearedCoefficient
      (secularMatrix M ω (parameterU t₀)) A (assemblySkewFor ω D)
      (parameterU t₀) (parameterX b t₀) y ≠ 0 := by
    rw [CoefficientDoubleRegularity.clearedCoefficient_eq M ω A D
      (parameterU t₀) (parameterX b t₀) y hK]
    apply mul_ne_zero hK
    change (quotientOperator M ω A (parameterU t₀) (parameterX b t₀)).mulVec
      (R.val.mulVec k) ⬝ᵥ (assemblySkewFor ω D).mulVec (parameterX b t₀) ≠ 0
    rw [CoefficientDoubleRegularity.intrinsic_identity M ω A D
      h.cyclicData.2.1 h.cyclicData.2.2.1 (parameterU t₀) (parameterX b t₀)
      (h.kernel (t₀ ∘ Sum.inr)) R d e p k ht₀ hk.2.2.2.1]
    exact mul_ne_zero (pow_ne_zero 2 ht₀.2.2.1) hc
  obtain ⟨q, hq⟩ := CoefficientDoubleRegularity.polynomial_numerator M ω A D 2 b y
  have hq₀ : MvPolynomial.eval t₀ q ≠ 0 := by
    rw [hq]
    exact hnum
  refine ⟨q, fun hz ↦ hq₀ (by rw [hz, map_zero]), ?_⟩
  intro t ht
  exact CoefficientDoubleRegularity.coefficientAt_of_numerator M ω A D
    h.cyclicData.2.1 h.cyclicData.2.2.1 h.skewRank h.pfaffian h.transverse
    (parameterU t) (parameterX b t) y (h.kernel (t ∘ Sum.inr)) hy
    (by rwa [← hq t])

/-- The simple and double coefficient conditions hold on a nonempty intrinsic open. -/
theorem gap_step2CoefficientOpen : Gap_Step2CoefficientOpen :=
  gap_step2CoefficientOpen_of_simple_witnessTransport_doubleRegularity
    gap_step2CoefficientSimple gap_step2CoefficientWitnessTransport
    gap_step2CoefficientDoubleRegularity

end Maxrank444
