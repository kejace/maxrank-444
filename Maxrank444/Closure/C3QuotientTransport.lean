module

public import Maxrank444.Closure.RankOneCollision

/-!
# Transport of the Step 2 quotient cubic

Equation (3) of `docs/research/step2_c2c3_proof.md`, including audit patch P1.
The rectangular characteristic-polynomial identity removes exactly one zero.
-/

@[expose] public section

noncomputable section

namespace Maxrank444

open scoped BigOperators
open Step2Closure

namespace C3QuotientTransport

/-- A simple complex spectrum gives an eigenframe with distinct indexed roots. -/
theorem eigenframe {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ)
    (hF : F.charpoly.Separable) :
    ∃ (S : (Matrix (Fin n) (Fin n) ℂ)ˣ) (μ : Fin n → ℂ),
      Function.Injective μ ∧ F = S.val * Matrix.diagonal μ * S.inv := by
  classical
  have hc : Fintype.card (F.charpoly.rootSet ℂ) = Fintype.card (Fin n) := by
    rw [Polynomial.card_rootSet_eq_natDegree hF (IsAlgClosed.splits _)]
    simp
  let e : Fin n ≃ F.charpoly.rootSet ℂ := (Fintype.equivOfCardEq hc).symm
  let μ : Fin n → ℂ := fun i ↦ (e i).val
  have hμ : Function.Injective μ := Subtype.val_injective.comp e.injective
  have he (i : Fin n) : Module.End.HasEigenvalue F.toLin' (μ i) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    simpa [μ, Polynomial.IsRoot, Polynomial.aeval_def] using
      Polynomial.aeval_eq_zero_of_mem_rootSet (e i).property
  choose v hv using fun i ↦ (he i).exists_hasEigenvector
  let b := basisOfPiSpaceOfLinearIndependent
    (Module.End.eigenvectors_linearIndependent' F.toLin' μ hμ v hv)
  let b₀ := Pi.basisFun ℂ (Fin n)
  let S : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
    ⟨b₀.toMatrix b, b.toMatrix b₀, b₀.toMatrix_mul_toMatrix_flip b,
      b.toMatrix_mul_toMatrix_flip b₀⟩
  have hFS : F * S.val = S.val * Matrix.diagonal μ := by
    ext i j
    rw [Matrix.mul_diagonal]
    have hij := congrFun (hv j).apply_eq_smul i
    simpa [S, b₀, b, Module.Basis.toMatrix_apply, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm] using hij
  refine ⟨S, μ, hμ, ?_⟩
  rw [← hFS, Matrix.mul_assoc, S.val_inv, Matrix.mul_one]

theorem separable_of_frame {n : ℕ} (S : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (μ : Fin n → ℂ) (hμ : Function.Injective μ) :
    (S.val * Matrix.diagonal μ * S.inv).charpoly.Separable := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, S.inv_val,
    Matrix.one_mul, Matrix.charpoly_diagonal]
  exact Polynomial.separable_prod_X_sub_C_iff.mpr hμ

/-- Nonzero scalar normalization preserves simplicity, including a simple zero. -/
theorem separable_smul_iff {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ)
    (c : ℂ) (hc : c ≠ 0) : (c • F).charpoly.Separable ↔ F.charpoly.Separable := by
  have forward (G : Matrix (Fin n) (Fin n) ℂ) (a : ℂ) (ha : a ≠ 0)
      (hG : G.charpoly.Separable) : (a • G).charpoly.Separable := by
    obtain ⟨S, μ, hμ, hframe⟩ := eigenframe G hG
    have hscaled : a • G = S.val * Matrix.diagonal (fun i ↦ a * μ i) * S.inv := by
      change a • G = S.val * Matrix.diagonal (a • μ) * S.inv
      rw [hframe, Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hscaled]
    exact separable_of_frame S _ (fun i j hij ↦ hμ (mul_left_cancel₀ ha hij))
  constructor
  · intro h
    have hh := forward (c • F) c⁻¹ (inv_ne_zero hc) h
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hh
  · exact forward F c hc

/-- The explicit middle quotient matrix is diagonal in the first three coordinates. -/
theorem middle (p : AssemblyVector) :
    assemblyP * assemblyH p * assemblyE =
      Matrix.diagonal (fun i : Fin 3 ↦ (p i.castSucc)⁻¹) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [assemblyP, assemblyH, assemblyE, assemblyOnes, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.diagonal_apply]

/-- Selecting rows commutes with diagonal multiplication. -/
theorem select_diagonal (p : AssemblyVector) :
    Matrix.diagonal (fun i : Fin 3 ↦ p i.castSucc) * assemblyP =
      assemblyP * Matrix.diagonal p := by
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, assemblyP]
  split_ifs with h
  · rw [h]
    simp
  · simp

theorem middle_det (p : AssemblyVector) (hp : ∀ i, p i ≠ 0) :
    (assemblyP * assemblyH p * assemblyE).det ≠ 0 := by
  rw [middle, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ inv_ne_zero (hp i.castSucc))

/-- The assembly quotient is the restriction of `diag(p) N` to the sum-zero plane. -/
theorem restriction (B : AssemblyMatrix) (p : AssemblyVector) (hp : ∀ i, p i ≠ 0) :
    (assemblyP * assemblyH p * assemblyE)⁻¹ *
        (assemblyP * assemblyResidual B p * assemblyE) =
      assemblyP * (Matrix.diagonal p * assemblyResidual B p) * assemblyE := by
  have hinv : (assemblyP * assemblyH p * assemblyE)⁻¹ =
      Matrix.diagonal (fun i : Fin 3 ↦ p i.castSucc) := by
    apply Matrix.inv_eq_left_inv
    rw [middle, Matrix.diagonal_mul_diagonal]
    simp [hp]
  rw [hinv]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, select_diagonal]
  simp only [Matrix.mul_assoc]

theorem residual_left (B : AssemblyMatrix) (p : AssemblyVector)
    (hp : ∀ i, p i ≠ 0) : Matrix.vecMul p (assemblyResidual B p) = 0 := by
  ext i
  simp only [assemblyResidual, Matrix.vecMul_sub, Pi.sub_apply,
    Matrix.vecMul_diagonal, Pi.zero_apply]
  field_simp [hp i]
  ring

/-- `E P` is the identity on matrices whose columns have coordinate sum zero. -/
theorem sum_zero_projection (L : AssemblyMatrix) (hL : ∀ j, ∑ i, L i j = 0) :
    assemblyE * (assemblyP * L) = L := by
  ext i j
  have hs := hL j
  simp [Fin.sum_univ_succ] at hs
  fin_cases i <;>
    simp [assemblyE, assemblyP, Matrix.mul_apply, Fin.sum_univ_succ]
  linear_combination -hs

/-- Rectangular multiplication gives the quotient characteristic polynomial. -/
theorem quotient_charpoly (B : AssemblyMatrix) (p : AssemblyVector)
    (hp : ∀ i, p i ≠ 0) (c : ℂ) :
    (c • (Matrix.diagonal p * assemblyResidual B p)).charpoly.divX =
      (c • (assemblyP * (Matrix.diagonal p * assemblyResidual B p) * assemblyE)).charpoly := by
  let L := Matrix.diagonal p * assemblyResidual B p
  have hs (j : Fin 4) : ∑ i, L i j = 0 := by
    have hh := congrFun (residual_left B p hp) j
    simpa only [L, Matrix.diagonal_mul, Matrix.vecMul, dotProduct,
      Pi.zero_apply] using hh
  have hL : assemblyE * (assemblyP * L) = L := sum_zero_projection L hs
  have hh := Matrix.charpoly_mul_comm_of_le (c • assemblyE) (assemblyP * L)
    (show Fintype.card (Fin 3) ≤ Fintype.card (Fin 4) by decide)
  rw [Matrix.smul_mul, hL, Matrix.mul_smul] at hh
  norm_num only [Fintype.card_fin, Nat.reduceSub, pow_one] at hh
  rw [hh]
  ext n
  rw [Polynomial.coeff_divX, Polynomial.coeff_X_mul]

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

theorem assembly_simple_iff (B : AssemblyMatrix) (p : AssemblyVector)
    (hp : ∀ i, p i ≠ 0) :
    AssemblyQuotientSimple B p ↔
      (assemblyP * (Matrix.diagonal p * assemblyResidual B p) * assemblyE).charpoly.Separable := by
  change ((assemblyP * assemblyH p * assemblyE).det ≠ 0 ∧ _) ↔ _
  rw [restriction B p hp]
  constructor
  · rintro ⟨_, S, μ, hμ, he⟩
    rw [he]
    exact separable_of_frame S μ hμ
  · intro hs
    exact ⟨middle_det p hp, eigenframe _ hs⟩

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

end C3QuotientTransport

/-- The normalized assembly quotient and the intrinsic quotient cubic have the
same simplicity condition in every resolvent frame. -/
theorem gap_step2C3QuotientTransport : Gap_Step2C3QuotientTransport := by
  intro M ω A hsym hdet _hself u x hspec hkernel R d e p h
  have hchar := Matrix.charpoly_eq_of_mul_eq_mul
    (Matrix.det_ne_zero_of_left_inverse R.inv_val)
    (C3QuotientTransport.operator_transport M ω A hsym hdet u x hspec.2.2.1
      hkernel R d e p h)
  unfold CubicSimple
  rw [C3QuotientTransport.assembly_simple_iff _ p h.2.1.1, hchar,
    C3QuotientTransport.quotient_charpoly _ p h.2.1.1,
    C3QuotientTransport.separable_smul_iff _ _ h.2.2.1]

end Maxrank444
