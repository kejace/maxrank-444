module

public import Maxrank444.Closure.MovingSimpleJet
public import Maxrank444.Closure.MovingSimpleLinear

/-!
# The correction supplied by equation (3)

The distinct-root inclusions in §2.3 of
`docs/research/step3_final_closure.md` imply the hypotheses of the
determinant jet calculation. The repeated-root input is the explicit
annihilation `ρ ⬝ᵥ f = 0`; no eigenrows or moving characters are constructed.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.MovingSimpleCorrection

open scoped BigOperators

section Field

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- Center a right eigenvector at an arbitrary scalar. -/
theorem centered_right (M : Matrix n n K) (e : n → K) (μ ν : K)
    (he : M.mulVec e = μ • e) :
    (M - ν • (1 : Matrix n n K)).mulVec e = (μ - ν) • e := by
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, he, sub_smul]

/-- Center a left eigenrow at its eigenvalue. -/
theorem centered_left (M : Matrix n n K) (l : n → K) (ν : K)
    (hl : Matrix.vecMul l M = ν • l) :
    Matrix.vecMul l (M - ν • (1 : Matrix n n K)) = 0 := by
  simp only [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one, hl, sub_self]

/-- Distinct eigenvalues make the left row at `ν` kill the vector at `θ`. -/
theorem eigenrow_orthogonal (M : Matrix n n K) (l f : n → K) (ν θ : K)
    (hθν : θ ≠ ν) (hl : Matrix.vecMul l M = ν • l)
    (hf : M.mulVec f = θ • f) : l ⬝ᵥ f = 0 := by
  exact MovingSimpleJet.left_null_orthogonal (M - ν • 1) l f (θ - ν)
    (sub_ne_zero.mpr hθν) (centered_left M l ν hl) (centered_right M f θ ν hf)

/-- Normalization removes exactly the component on the simple eigenline. -/
theorem normalized_forcing_of_eq (X : Matrix n n K) (e f l : n → K)
    (u a : K) (hle : l ⬝ᵥ e = 1) (hlf : l ⬝ᵥ f = 0)
    (hXe : X.mulVec e = u • e + a • f) :
    (X - (l ⬝ᵥ X.mulVec e) • (1 : Matrix n n K)).mulVec e = a • f := by
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    hXe, dotProduct_add, dotProduct_smul, hle, hlf, smul_eq_mul,
    mul_one, mul_zero, add_zero, add_sub_cancel_left]

/-- The column inclusion in (3) supplies the forcing coefficient. -/
theorem normalized_forcing (X : Matrix n n K) (e f l : n → K)
    (hle : l ⬝ᵥ e = 1) (hlf : l ⬝ᵥ f = 0)
    (hcol : X.mulVec e ∈ Submodule.span K {e, f}) :
    ∃ a : K,
      (X - (l ⬝ᵥ X.mulVec e) • (1 : Matrix n n K)).mulVec e = a • f :=
  Exists.elim (Submodule.mem_span_pair.mp hcol) fun u hu ↦
    Exists.elim hu fun a ha ↦
      ⟨a, normalized_forcing_of_eq X e f l u a hle hlf ha.symm⟩

omit [DecidableEq n] in
/-- The row inclusion in (3) kills the other eigenline when both generators do. -/
theorem row_span_annihilates (X : Matrix n n K) (l ρ f : n → K)
    (hlf : l ⬝ᵥ f = 0) (hρf : ρ ⬝ᵥ f = 0)
    (hrow : Matrix.vecMul l X ∈ Submodule.span K {l, ρ}) :
    l ⬝ᵥ X.mulVec f = 0 :=
  Exists.elim (Submodule.mem_span_pair.mp hrow) fun u hu ↦
    Exists.elim hu fun v hv ↦
      (Matrix.dotProduct_mulVec l X f).trans
        ((congrArg (fun r : n → K ↦ r ⬝ᵥ f) hv).symm.trans (by
          simp only [add_dotProduct, smul_dotProduct, hlf, hρf, smul_zero, add_zero]))

/-- Subtracting a scalar identity preserves annihilation of the other line. -/
theorem normalized_row_annihilates (X : Matrix n n K) (e f l ρ : n → K)
    (hlf : l ⬝ᵥ f = 0) (hρf : ρ ⬝ᵥ f = 0)
    (hrow : Matrix.vecMul l X ∈ Submodule.span K {l, ρ}) :
    l ⬝ᵥ (X - (l ⬝ᵥ X.mulVec e) • (1 : Matrix n n K)).mulVec f = 0 := by
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, hlf, smul_eq_mul, mul_zero, sub_zero,
    row_span_annihilates X l ρ f hlf hρf hrow]

/-- The explicit first correction along the other eigenline. -/
def correction (ν θ a : K) (f : n → K) : n → K := -(a / (θ - ν)) • f

omit [Fintype n] [DecidableEq n] in
theorem correction_mem_span (ν θ a : K) (f : n → K) :
    correction ν θ a f ∈ Submodule.span K {f} :=
  Submodule.mem_span_singleton.mpr ⟨-(a / (θ - ν)), rfl⟩

/-- This is the first-order eigenvector equation, with its denominator explicit. -/
theorem correction_equation (M X : Matrix n n K) (e f l : n → K)
    (ν θ a : K) (hθν : θ ≠ ν) (hf : M.mulVec f = θ • f)
    (hforce : (X - (l ⬝ᵥ X.mulVec e) • (1 : Matrix n n K)).mulVec e = a • f) :
    (M - ν • (1 : Matrix n n K)).mulVec (correction ν θ a f) =
      -(X - (l ⬝ᵥ X.mulVec e) • (1 : Matrix n n K)).mulVec e := by
  simp only [correction, neg_smul, Matrix.mulVec_neg, Matrix.mulVec_smul,
    centered_right M f θ ν hf, smul_smul,
    div_mul_cancel₀ a (sub_ne_zero.mpr hθν), hforce]

omit [DecidableEq n] in
/-- The explicit correction respects the chosen normalization. -/
theorem correction_normalized (ν θ a : K) (f l : n → K) (hlf : l ⬝ᵥ f = 0) :
    l ⬝ᵥ correction ν θ a f = 0 := by
  simp only [correction, dotProduct_smul, hlf, smul_zero]

omit [DecidableEq n] in
/-- The row inclusion makes the second eigenvalue coefficient zero. -/
theorem correction_second_zero (X : Matrix n n K) (ν θ a : K) (f l ρ : n → K)
    (hlf : l ⬝ᵥ f = 0) (hρf : ρ ⬝ᵥ f = 0)
    (hrow : Matrix.vecMul l X ∈ Submodule.span K {l, ρ}) :
    l ⬝ᵥ X.mulVec (correction ν θ a f) = 0 := by
  simp only [correction, Matrix.mulVec_smul, dotProduct_smul,
    row_span_annihilates X l ρ f hlf hρf hrow, smul_zero]

/-- Equation (3) supplies a normalized first correction on the `θ` line,
and the row inclusion annihilates its second eigenvalue coefficient.
The annihilation `hρf` is the only repeated-root input needed here. -/
theorem correction_of_inclusions (M X : Matrix n n K) (e f l ρ : n → K)
    (ν θ : K) (hθν : θ ≠ ν)
    (hl : Matrix.vecMul l M = ν • l) (hf : M.mulVec f = θ • f)
    (hle : l ⬝ᵥ e = 1) (hρf : ρ ⬝ᵥ f = 0)
    (hcol : X.mulVec e ∈ Submodule.span K {e, f})
    (hrow : Matrix.vecMul l X ∈ Submodule.span K {l, ρ}) :
    ∃ a : K,
      (X - (l ⬝ᵥ X.mulVec e) • (1 : Matrix n n K)).mulVec e = a • f ∧
      correction ν θ a f ∈ Submodule.span K {f} ∧
      l ⬝ᵥ correction ν θ a f = 0 ∧
      (M - ν • (1 : Matrix n n K)).mulVec (correction ν θ a f) =
        -(X - (l ⬝ᵥ X.mulVec e) • (1 : Matrix n n K)).mulVec e ∧
      l ⬝ᵥ X.mulVec (correction ν θ a f) = 0 :=
  let hlf := eigenrow_orthogonal M l f ν θ hθν hl hf
  Exists.elim (normalized_forcing X e f l hle hlf hcol) fun a ha ↦
    ⟨a, ha, correction_mem_span ν θ a f, correction_normalized ν θ a f l hlf,
      correction_equation M X e f l ν θ a hθν hf ha,
      correction_second_zero X ν θ a f l ρ hlf hρf hrow⟩

/-- The direct link from equation (3) to the normalized determinant jet.
No simplicity test or row construction is needed after the normalized row
and the repeated-line annihilation have been supplied. -/
theorem coefficients_zero_of_inclusions (M X : Matrix n n K) (e f l ρ : n → K)
    (ν θ : K) (hθν : θ ≠ ν)
    (he : M.mulVec e = ν • e) (hf : M.mulVec f = θ • f)
    (hl : Matrix.vecMul l M = ν • l) (hle : l ⬝ᵥ e = 1)
    (hρf : ρ ⬝ᵥ f = 0)
    (hcol : X.mulVec e ∈ Submodule.span K {e, f})
    (hrow : Matrix.vecMul l X ∈ Submodule.span K {l, ρ}) :
    let p := (MovingSimpleJet.pencil (M - ν • (1 : Matrix n n K))
      (X - (l ⬝ᵥ X.mulVec e) • (1 : Matrix n n K))).det
    p.coeff 0 = 0 ∧ p.coeff 1 = 0 ∧ p.coeff 2 = 0 :=
  let hlf := eigenrow_orthogonal M l f ν θ hθν hl hf
  Exists.elim (normalized_forcing X e f l hle hlf hcol) fun a ha ↦
    MovingSimpleJet.normalized_coefficients_zero M X e f l ν θ a hθν
      (by simpa only [sub_self, zero_smul] using centered_right M e ν ν he)
      (centered_left M l ν hl) hle (centered_right M f θ ν hf) ha
      (normalized_row_annihilates X e f l ρ hlf hρf hrow)

end Field

/-- The linear functional obtained by evaluating the supplied row and vector
on the slices. This makes no spectral choices. -/
def eigenvalueFunctional (T : Tensor3 ℂ 4 4 4) (e l : AssemblyVector) :
    AssemblyVector →ₗ[ℂ] ℂ :=
  ∑ k : Fin 4, (l ⬝ᵥ (T k).mulVec e) • LinearMap.proj k

theorem eigenvalueFunctional_apply (T : Tensor3 ℂ 4 4 4) (e l d : AssemblyVector) :
    eigenvalueFunctional T e l d = l ⬝ᵥ (assemblyCombination T d).mulVec e := by
  simp [eigenvalueFunctional, assemblyCombination, Matrix.sum_mulVec,
    Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, mul_comm]

/-- The functional is normalized at the identity slice. -/
theorem eigenvalueFunctional_identity (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (e l : AssemblyVector) (hle : l ⬝ᵥ e = 1) :
    eigenvalueFunctional T e l (Pi.single 0 1) = 1 := by
  simp [eigenvalueFunctional, Pi.single_apply, hT, hle]

/-- The functional agrees with the chosen simple eigenvalue at the base. -/
theorem eigenvalueFunctional_base (T : Tensor3 ℂ 4 4 4) (c e l : AssemblyVector)
    (ν : ℂ) (he : (assemblyCombination T c).mulVec e = ν • e)
    (hle : l ⬝ᵥ e = 1) : eigenvalueFunctional T e l c = ν := by
  simp only [eigenvalueFunctional_apply, he, dotProduct_smul, hle, smul_eq_mul, mul_one]

/-- Coefficient correction agrees exactly with the normalized matrix pencil. -/
theorem normalized_pencil (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (c d e l : AssemblyVector) (ν : ℂ) :
    MovingTangent.pencil (assemblyCombination T (c - ν • Pi.single 0 1))
      (assemblyCombination T (d - eigenvalueFunctional T e l d • Pi.single 0 1)) =
    MovingSimpleJet.pencil (assemblyCombination T c - ν • (1 : AssemblyMatrix))
      (assemblyCombination T d -
        (l ⬝ᵥ (assemblyCombination T d).mulVec e) • (1 : AssemblyMatrix)) := by
  simpa only [eigenvalueFunctional_apply, MovingSimpleJet.pencil,
    ← MovingSimpleLinear.pencil_eq_matrix_polynomial] using
    congrArg₂ MovingTangent.pencil (MovingSimpleLinear.combination_corrected T hT c ν)
      (MovingSimpleLinear.combination_corrected T hT d (eigenvalueFunctional T e l d))

/-- The three coefficient tests in the precise coefficient-space interface
of `MovingSimpleLinear.global_linear_eigenvalue`. -/
theorem coefficient_tests (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (c e f l ρ : AssemblyVector) (ν θ : ℂ) (hθν : θ ≠ ν)
    (he : (assemblyCombination T c).mulVec e = ν • e)
    (hf : (assemblyCombination T c).mulVec f = θ • f)
    (hl : Matrix.vecMul l (assemblyCombination T c) = ν • l)
    (hle : l ⬝ᵥ e = 1) (hρf : ρ ⬝ᵥ f = 0)
    (hcol : ∀ d, (assemblyCombination T d).mulVec e ∈ Submodule.span ℂ {e, f})
    (hrow : ∀ d, Matrix.vecMul l (assemblyCombination T d) ∈ Submodule.span ℂ {l, ρ}) :
    ∀ d k, k ≤ 2 →
      (MovingTangent.pencil (assemblyCombination T (c - ν • Pi.single 0 1))
        (assemblyCombination T
          (d - eigenvalueFunctional T e l d • Pi.single 0 1))).det.coeff k = 0 :=
  fun d k hk ↦
    let h := coefficients_zero_of_inclusions (assemblyCombination T c)
      (assemblyCombination T d) e f l ρ ν θ hθν he hf hl hle hρf (hcol d) (hrow d)
    (congrArg (fun A : Matrix (Fin 4) (Fin 4) (Polynomial ℂ) ↦ A.det.coeff k)
      (normalized_pencil T hT c d e l ν)).trans
        (match k, hk with
        | 0, _ => h.1
        | 1, _ => h.2.1
        | 2, _ => h.2.2
        | k + 3, hk => False.elim (by omega))

/-- With a repeated linear factor away from the selected simple value,
equation (3) yields a global linear eigenvalue. The caller supplies only
the eigenvectors, the normalized eigenrow, the annihilating row and the
two inclusions; no moving character or further coefficient test is needed. -/
theorem global_linear_eigenvalue (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hfactor : Step3RepeatedFactor T ell)
    (c e f l ρ : AssemblyVector) (ν θ : ℂ) (hθν : θ ≠ ν) (hν : ν ≠ ell c)
    (he : (assemblyCombination T c).mulVec e = ν • e)
    (hf : (assemblyCombination T c).mulVec f = θ • f)
    (hl : Matrix.vecMul l (assemblyCombination T c) = ν • l)
    (hle : l ⬝ᵥ e = 1) (hρf : ρ ⬝ᵥ f = 0)
    (hcol : ∀ d, (assemblyCombination T d).mulVec e ∈ Submodule.span ℂ {e, f})
    (hrow : ∀ d, Matrix.vecMul l (assemblyCombination T d) ∈ Submodule.span ℂ {l, ρ}) :
    let lam := eigenvalueFunctional T e l
    (∀ d ∈ lam.ker, (assemblyCombination T d).det = 0) ∧
      ∀ d, (assemblyCombination T d - lam d • (1 : AssemblyMatrix)).det = 0 :=
  MovingSimpleLinear.global_linear_eigenvalue T hT ell hfactor
    (eigenvalueFunctional T e l) (eigenvalueFunctional_identity T hT e l hle) c ν
    (by simpa only [map_sub, map_smul, hfactor.1, smul_eq_mul, mul_one] using
      (sub_ne_zero.mpr hν.symm : ell c - ν ≠ 0))
    (coefficient_tests T hT c e f l ρ ν θ hθν he hf hl hle hρf hcol hrow)

end Maxrank444.MovingSimpleCorrection
