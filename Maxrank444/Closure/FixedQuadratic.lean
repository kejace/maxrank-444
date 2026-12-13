module

public import Maxrank444.Closure.Step3Geometry

/-!
# Fixed members on a quadratic determinant component

Exact local calculations for §2.2 of `docs/research/step3_final_closure.md`,
as discussed in §2 of `docs/research/step3_audit.md`.
The upper Jordan convention puts the right eigenvector first and the left
eigenvector second in each length-two block.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.FixedQuadratic

open scoped BigOperators

@[elab_as_elim]
private lemma fin2_rec {motive : Fin 2 → Prop} (h0 : motive 0) (h1 : motive 1) :
    ∀ i, motive i := by
  rintro ⟨_ | _ | n, hn⟩; exacts [h0, h1, by omega]

@[elab_as_elim]
private lemma fin3_rec {motive : Fin 3 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2) :
    ∀ i, motive i := by
  rintro ⟨_ | _ | _ | n, hn⟩; exacts [h0, h1, h2, by omega]

@[elab_as_elim]
private lemma fin4_rec {motive : Fin 4 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2)
    (h3 : motive 3) : ∀ i, motive i := by
  rintro ⟨_ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, by omega]

private lemma vec3_0 {α} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl
private lemma vec3_1 {α} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
private lemma vec3_2 {α} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

private lemma vec4_0 {α} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
private lemma vec4_1 {α} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
private lemma vec4_2 {α} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
private lemma vec4_3 {α} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

private lemma mul_apply_fin4 (A B : AssemblyMatrix) (i j : Fin 4) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]

/-- Two length-two blocks with distinct eigenvalues `0` and `δ`. -/
def jordan (δ : ℂ) : AssemblyMatrix :=
  !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, δ, 1; 0, 0, 0, δ]

def symmetrizer (a b c d : ℂ) : AssemblyMatrix :=
  !![0, a, 0, 0; a, b, 0, 0; 0, 0, 0, c; 0, 0, c, d]

/-- The kernel of the left eigenvector at zero. -/
def hyperplane : Matrix (Fin 4) (Fin 3) ℂ :=
  !![1, 0, 0; 0, 0, 0; 0, 1, 0; 0, 0, 1]

/-- The ten parameters of equation (2) at the first block. -/
def fixedFamily (v : AssemblyVector) (w : Fin 3 → ℂ) (h k r : ℂ) :
    AssemblyMatrix :=
  !![v 0, v 1, v 2, v 3; k, w 0, 0, 0;
    0, w 1, h, r; 0, w 2, 0, h]

theorem symmetrizer_mem (δ a b c d : ℂ) :
    Step3Symmetrizer (jordan δ) (symmetrizer a b c d) := by
  constructor
  · ext i j
    cases i using fin4_rec <;> cases j using fin4_rec <;> rfl
  · ext i j
    rw [mul_apply_fin4, mul_apply_fin4]
    cases i using fin4_rec <;> cases j using fin4_rec <;>
      dsimp [jordan, symmetrizer, vec4_0, vec4_1, vec4_2, vec4_3] <;>
      simp only [mul_zero, mul_one, add_zero, zero_add, mul_comm]

private lemma hyperplane_conj_apply (M : AssemblyMatrix) (i j : Fin 3) :
    (hyperplane.transpose * M * hyperplane) i j = M (![0, 2, 3] i) (![0, 2, 3] j) := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply]
  cases i using fin3_rec <;> cases j using fin3_rec <;>
    dsimp [hyperplane, vec4_0, vec4_1, vec4_2, vec4_3, vec3_0, vec3_1, vec3_2] <;>
    simp only [zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add]

theorem restriction (A : AssemblyMatrix) (a b c d : ℂ) :
    step3Restriction hyperplane (symmetrizer a b c d) A =
      ![a * A 1 2 - c * A 3 0,
        a * A 1 3 - c * A 2 0 - d * A 3 0,
        c * (A 3 3 - A 2 2) - d * A 3 2] := by
  have hmc (x : ℂ) (i j : Fin 4) : A i j * x = x * A i j := mul_comm _ _
  ext i
  cases i using fin3_rec <;>
    (dsimp [step3Restriction, vec3_0, vec3_1, vec3_2];
     rw [hyperplane_conj_apply];
     dsimp [assemblySkewFor, vec3_0, vec3_1, vec3_2];
     rw [mul_apply_fin4, mul_apply_fin4];
     dsimp [symmetrizer, vec4_0, vec4_1, vec4_2, vec4_3];
     simp only [zero_mul, add_zero, zero_add, mul_sub, hmc]) <;> abel

/-- Restriction against the whole symmetrizer space forces equation (2).
This direction needs no nonvanishing assumption on the other eigenvalue. -/
theorem fixed_family_of_restriction (δ : ℂ) (A : AssemblyMatrix)
    (h : ∀ σ, Step3Symmetrizer (jordan δ) σ →
      step3Restriction hyperplane σ A = 0) :
    ∃ (v : AssemblyVector) (w : Fin 3 → ℂ) (h k r : ℂ),
      A = fixedFamily v w h k r := by
  have hA := h _ (symmetrizer_mem δ 1 0 0 0)
  have hC := h _ (symmetrizer_mem δ 0 0 1 0)
  have hD := h _ (symmetrizer_mem δ 0 0 0 1)
  rw [restriction] at hA hC hD
  have hA0 := congrFun hA 0
  have hA1 := congrFun hA 1
  have hC0 := congrFun hC 0
  have hC1 := congrFun hC 1
  have hC2 := congrFun hC 2
  have hD2 := congrFun hD 2
  simp only [vec3_0, vec3_1, vec3_2, Pi.zero_apply, one_mul, zero_mul, sub_zero, zero_sub,
    neg_eq_zero] at hA0 hA1 hC0 hC1 hC2 hD2
  have h33 : A 3 3 = A 2 2 := sub_eq_zero.mp hC2
  refine ⟨A 0, ![A 1 1, A 2 1, A 3 1], A 2 2, A 1 0, A 2 3, ?_⟩
  ext i j
  cases i using fin4_rec <;> cases j using fin4_rec <;>
    dsimp [fixedFamily, vec4_0, vec4_1, vec4_2, vec4_3, vec3_0, vec3_1, vec3_2] <;>
    first | exact hA0 | exact hA1 | exact hC0 | exact hC1 | exact hD2 | exact h33

/-- An affine matrix pencil with polynomial entries. -/
def pencil (B A : AssemblyMatrix) : Matrix (Fin 4) (Fin 4) (Polynomial ℂ) :=
  fun i j ↦ Polynomial.C (B i j) + Polynomial.X * Polynomial.C (A i j)

private lemma coeff_one_X_C_mul (a : ℂ) (p : Polynomial ℂ) :
    (Polynomial.X * Polynomial.C a * p).coeff 1 = a * p.coeff 0 := by
  rw [mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]

private lemma det_submatrix_eval_zero (B A : AssemblyMatrix)
    (f g : Fin 3 → Fin 4) :
    ((pencil B A).submatrix f g).det.coeff 0 = (B.submatrix f g).det := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  change (Polynomial.evalRingHom 0) ((pencil B A).submatrix f g).det = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  change (Polynomial.C (B (f i) (g j)) + Polynomial.X * Polynomial.C (A (f i) (g j))).eval 0 = _
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    zero_mul, add_zero]
  rfl

private lemma first_coefficient_aux (B A : AssemblyMatrix)
    (hb00 : B 0 0 = 0) (hb10 : B 1 0 = 0) (hb20 : B 2 0 = 0) (hb30 : B 3 0 = 0)
    (ha20 : A 2 0 = 0) (ha30 : A 3 0 = 0) :
    ((pencil B A).det).coeff 1 =
      A 0 0 * (B.submatrix (Fin.succAbove 0) Fin.succ).det -
        A 1 0 * (B.submatrix (Fin.succAbove 1) Fin.succ).det := by
  rw [Matrix.det_succ_column_zero (pencil B A), Fin.sum_univ_four]
  have h00 : pencil B A 0 0 = Polynomial.X * Polynomial.C (A 0 0) := by
    simp only [pencil, hb00, map_zero, zero_add]
  have h10 : pencil B A 1 0 = Polynomial.X * Polynomial.C (A 1 0) := by
    simp only [pencil, hb10, map_zero, zero_add]
  have h20 : pencil B A 2 0 = 0 := by
    simp only [pencil, hb20, ha20, map_zero, mul_zero, add_zero]
  have h30 : pencil B A 3 0 = 0 := by
    simp only [pencil, hb30, ha30, map_zero, mul_zero, add_zero]
  simp only [h00, h10, h20, h30, zero_mul, mul_zero, add_zero, Fin.val_zero, Fin.val_one,
    pow_zero, pow_one, one_mul, neg_mul, Polynomial.coeff_add, Polynomial.coeff_neg,
    coeff_one_X_C_mul, det_submatrix_eval_zero, sub_eq_add_neg]

/-- Only the backward shift contributes to the linear determinant coefficient. -/
theorem first_coefficient (δ : ℂ) (v : AssemblyVector) (w : Fin 3 → ℂ)
    (h k r : ℂ) :
    ((pencil (jordan δ) (fixedFamily v w h k r)).det).coeff 1 = -(δ ^ 2 * k) := by
  rw [first_coefficient_aux (jordan δ) (fixedFamily v w h k r) rfl rfl rfl rfl rfl rfl]
  have hd0 : ((jordan δ).submatrix (Fin.succAbove 0) Fin.succ).det = 0 := by
    rw [Matrix.det_fin_three]; dsimp [jordan, Fin.succAbove, vec4_0, vec4_1, vec4_2, vec4_3]; ring
  have hd1 : ((jordan δ).submatrix (Fin.succAbove 1) Fin.succ).det = δ ^ 2 := by
    rw [Matrix.det_fin_three]; dsimp [jordan, Fin.succAbove, vec4_0, vec4_1, vec4_2, vec4_3]; ring
  rw [hd0, hd1]
  dsimp [fixedFamily, vec4_0, vec4_1]
  ring

theorem eval_pencil (B A : AssemblyMatrix) (t : ℂ) :
    (Polynomial.evalRingHom t).mapMatrix (pencil B A) = B + t • A := by
  ext i j
  change (Polynomial.C (B i j) + Polynomial.X * Polynomial.C (A i j)).eval t =
    B i j + t * A i j
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]

theorem constant_coefficient (B A : AssemblyMatrix) :
    ((pencil B A).det).coeff 0 = B.det := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  change (Polynomial.evalRingHom 0) (pencil B A).det = _
  rw [RingHom.map_det, eval_pencil]
  simp

/-- The derivative of a square vanishes at every zero, in coefficient form. -/
theorem square_first_coefficient (p : Polynomial ℂ) (hp : IsSquare p)
    (h0 : p.coeff 0 = 0) : p.coeff 1 = 0 := by
  obtain ⟨q, rfl⟩ := hp
  have hq : q.coeff 0 = 0 := mul_self_eq_zero.mp (by simpa using h0)
  simp [Polynomial.mul_coeff_one, hq]

/-- Cluster persistence at the double block follows directly from the exact
square determinant, without a formal-power-series assumption. -/
theorem backward_shift_zero (δ : ℂ) (hδ : δ ≠ 0) (v : AssemblyVector)
    (w : Fin 3 → ℂ) (h k r : ℂ)
    (hsq : IsSquare (pencil (jordan δ) (fixedFamily v w h k r)).det) : k = 0 := by
  have h0 : ((pencil (jordan δ) (fixedFamily v w h k r)).det).coeff 0 = 0 := by
    rw [constant_coefficient, Matrix.det_succ_column_zero, Fin.sum_univ_four]
    simp [jordan]
  have h1 := square_first_coefficient _ hsq h0
  rw [first_coefficient, neg_eq_zero] at h1
  exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hδ)

private lemma det_fixed_pattern {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R)
    (h10 : M 1 0 = 0) (h20 : M 2 0 = 0) (h30 : M 3 0 = 0)
    (h12 : M 1 2 = 0) (h13 : M 1 3 = 0) (h32 : M 3 2 = 0) :
    M.det = M 0 0 * M 1 1 * (M 2 2 * M 3 3) := by
  have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  rw [Matrix.det_succ_column_zero M, Fin.sum_univ_four]
  simp only [h10, h20, h30, zero_mul, mul_zero, add_zero, Fin.val_zero, pow_zero, one_mul]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_three]
  simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, hs2, h12, h13, zero_mul, mul_zero, add_zero, Fin.val_zero,
    pow_zero, one_mul]
  rw [Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, hs2, h32, mul_zero, sub_zero, mul_assoc]

/-- After removing the backward shift, the two eigenvalues on the selected
right and left lines are the only potentially unpaired roots. -/
theorem characteristic_factorization (v : AssemblyVector) (w : Fin 3 → ℂ)
    (h r : ℂ) :
    (pencil (fixedFamily v w h 0 r) 1).det =
      (Polynomial.X - Polynomial.C (-v 0)) *
        (Polynomial.X - Polynomial.C (-w 0)) *
          (Polynomial.X - Polynomial.C (-h)) ^ 2 := by
  rw [det_fixed_pattern (pencil (fixedFamily v w h 0 r) 1)
    (by simp [pencil, fixedFamily]) (by simp [pencil, fixedFamily])
    (by simp [pencil, fixedFamily]) (by simp [pencil, fixedFamily])
    (by simp [pencil, fixedFamily]) (by simp [pencil, fixedFamily])]
  dsimp [pencil, fixedFamily, Matrix.one_apply, vec4_0, vec4_1, vec4_2, vec4_3,
    vec3_0, vec3_1, vec3_2]
  simp only [map_one, map_neg, mul_one, sub_neg_eq_add, add_comm, pow_two]

/-- In a square polynomial, two linear factors outside a square must agree.
This argument also permits either root to coincide with a root of `r`. -/
theorem paired_roots_of_square (a b : ℂ) (r : Polynomial ℂ) (hr : r ≠ 0)
    (hsq : IsSquare ((Polynomial.X - Polynomial.C a) *
      (Polynomial.X - Polynomial.C b) * r ^ 2)) : a = b := by
  rw [pow_two] at hsq
  obtain ⟨q, hq⟩ := hsq
  have hab : (Polynomial.X - Polynomial.C a) *
      (Polynomial.X - Polynomial.C b) ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero a) (Polynomial.X_sub_C_ne_zero b)
  have hr2 := mul_ne_zero hr hr
  have hprod := mul_ne_zero hab hr2
  have hq2 : q * q ≠ 0 := hq ▸ hprod
  have hm := congrArg (Polynomial.rootMultiplicity a) hq
  rw [Polynomial.rootMultiplicity_mul hprod, Polynomial.rootMultiplicity_mul hab,
    Polynomial.rootMultiplicity_mul hr2, Polynomial.rootMultiplicity_mul hq2] at hm
  by_contra hn
  simp only [Polynomial.rootMultiplicity_X_sub_C, ite_eq_right hn, ite_true] at hm
  omega

/-- The exact square condition forces the two line eigenvalues to coincide. -/
theorem equal_line_eigenvalues (v : AssemblyVector) (w : Fin 3 → ℂ) (h r : ℂ)
    (hsq : IsSquare (pencil (fixedFamily v w h 0 r) 1).det) : v 0 = w 0 := by
  rw [characteristic_factorization] at hsq
  exact neg_injective (paired_roots_of_square (-v 0) (-w 0) _
    (Polynomial.X_sub_C_ne_zero (-h)) hsq)

theorem combination_add_smul (T : Tensor3 ℂ 4 4 4) (c d : AssemblyVector) (s t : ℂ) :
    assemblyCombination T (s • c + t • d) =
      s • assemblyCombination T c + t • assemblyCombination T d := by
  simp [assemblyCombination, add_smul, Finset.sum_add_distrib,
    Finset.smul_sum, smul_smul]

theorem quadratic_line (Q : AssemblyMatrix) (c d : AssemblyVector) (t : ℂ) :
    (c + t • d) ⬝ᵥ Q.mulVec (c + t • d) = c ⬝ᵥ Q.mulVec c +
      t * (c ⬝ᵥ Q.mulVec d + d ⬝ᵥ Q.mulVec c) + t ^ 2 * (d ⬝ᵥ Q.mulVec d) := by
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct,
    dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    mul_add, ← mul_assoc, pow_two]
  abel

/-- Every affine pencil inside a quadratic-square slice space has an explicit
polynomial square root. No choice of eigenvalues or square-root signs is used. -/
theorem determinant_pencil_square (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hQ : Step3Quadratic T Q) (c d : AssemblyVector) :
    IsSquare (pencil (assemblyCombination T c) (assemblyCombination T d)).det := by
  let q : Polynomial ℂ := Polynomial.C (c ⬝ᵥ Q.mulVec c) +
    Polynomial.X * Polynomial.C (c ⬝ᵥ Q.mulVec d + d ⬝ᵥ Q.mulVec c) +
      Polynomial.X ^ 2 * Polynomial.C (d ⬝ᵥ Q.mulVec d)
  refine ⟨q, ?_⟩
  apply Polynomial.funext
  intro t
  change (Polynomial.evalRingHom t)
    (pencil (assemblyCombination T c) (assemblyCombination T d)).det = (q * q).eval t
  rw [RingHom.map_det, eval_pencil,
    ← show assemblyCombination T (c + t • d) =
        assemblyCombination T c + t • assemblyCombination T d by
      simpa using combination_add_smul T c d 1 t,
    hQ.2.2, quadratic_line, pow_two]
  simp only [q, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]

/-- The fixed-member calculation on the quadratic square: both specified
eigenlines are preserved, and their eigenvalues agree. -/
theorem fixed_eigenlines_of_quadratic (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : T 0 = 1) (hQ : Step3Quadratic T Q) (δ : ℂ) (hδ : δ ≠ 0)
    (b a : AssemblyVector) (hB : assemblyCombination T b = jordan δ)
    (hrestrict : ∀ σ, Step3Symmetrizer (jordan δ) σ →
      step3Restriction hyperplane σ (assemblyCombination T a) = 0) :
    ∃ α : ℂ,
      (assemblyCombination T a).mulVec (Pi.single 0 1) = α • Pi.single 0 1 ∧
        Matrix.vecMul (Pi.single 1 1) (assemblyCombination T a) = α • Pi.single 1 1 := by
  obtain ⟨v, w, h, k, r, hA⟩ := fixed_family_of_restriction δ _ hrestrict
  have hsq := determinant_pencil_square T Q hQ b a
  rw [hB, hA] at hsq
  have hk := backward_shift_zero δ hδ v w h k r hsq
  subst k
  have hI : assemblyCombination T (Pi.single 0 1) = 1 := by
    simp [assemblyCombination, hT]
  have hchar := determinant_pencil_square T Q hQ a (Pi.single 0 1)
  rw [hA, hI] at hchar
  have hv := equal_line_eigenvalues v w h r hchar
  refine ⟨v 0, ?_, ?_⟩
  · rw [hA, Matrix.mulVec_single_one]
    ext i
    cases i using fin4_rec <;> simp [fixedFamily]
  · rw [hA, Matrix.single_vecMul]
    ext i
    cases i using fin4_rec <;> simp [fixedFamily, hv]

/-- Subtracting the common eigenvalue produces the simultaneous null pair
used in §4, with explicit nonzero right and left vectors. -/
theorem normalized_null_pair (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : T 0 = 1) (hQ : Step3Quadratic T Q) (δ : ℂ) (hδ : δ ≠ 0)
    (b a : AssemblyVector) (hB : assemblyCombination T b = jordan δ)
    (hrestrict : ∀ σ, Step3Symmetrizer (jordan δ) σ →
      step3Restriction hyperplane σ (assemblyCombination T a) = 0) :
    ∃ α : ℂ, ∃ e l : AssemblyVector, e ≠ 0 ∧ l ≠ 0 ∧
      (assemblyCombination T b).mulVec e = 0 ∧
        Matrix.vecMul l (assemblyCombination T b) = 0 ∧
          (assemblyCombination T a - α • 1).mulVec e = 0 ∧
            Matrix.vecMul l (assemblyCombination T a - α • 1) = 0 := by
  obtain ⟨α, he, hl⟩ := fixed_eigenlines_of_quadratic T Q hT hQ δ hδ b a hB hrestrict
  refine ⟨α, Pi.single 0 1, Pi.single 1 1, by simp, by simp, ?_, ?_, ?_, ?_⟩
  · rw [hB, Matrix.mulVec_single_one]
    ext i
    cases i using fin4_rec <;> rfl
  · rw [hB, Matrix.single_vecMul, one_smul]
    ext i
    cases i using fin4_rec <;> rfl
  · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, he, sub_self]
  · rw [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one, hl, sub_self]

theorem jordan_kernel (δ : ℂ) (hδ : δ ≠ 0) :
    LinearMap.ker (jordan δ).mulVecLin =
      Submodule.span ℂ {(Pi.single 0 1 : AssemblyVector)} := by
  apply le_antisymm
  · intro x hx
    change (jordan δ).mulVec x = 0 at hx
    have h1 := congrFun hx 0
    have h2 := congrFun hx 2
    have h3 := congrFun hx 3
    simp [jordan, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h1 h2 h3
    have hx3 : x 3 = 0 := h3.resolve_left hδ
    have hx2 : x 2 = 0 :=
      (mul_eq_zero.mp (by simpa [hx3] using h2 : δ * x 2 = 0)).resolve_left hδ
    apply Submodule.mem_span_singleton.mpr
    refine ⟨x 0, ?_⟩
    ext i
    cases i using fin4_rec <;> simp [h1, hx2, hx3]
  · apply Submodule.span_le.mpr
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    change (jordan δ).mulVec (Pi.single 0 1) = 0
    rw [Matrix.mulVec_single_one]
    ext i
    cases i using fin4_rec <;> rfl

theorem jordan_rank (δ : ℂ) (hδ : δ ≠ 0) : (jordan δ).rank = 3 := by
  have hd := (jordan δ).mulVecLin.finrank_range_add_finrank_ker
  change (jordan δ).rank + Module.finrank ℂ (LinearMap.ker (jordan δ).mulVecLin) =
    Module.finrank ℂ AssemblyVector at hd
  rw [jordan_kernel δ hδ, finrank_span_singleton (by simp)] at hd
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
  omega

/-- Shifting a member by the identity preserves independence from the selected matrix. -/
theorem shifted_pair_independent {V : Type*} [AddCommGroup V] [Module ℂ V]
    (u v w : V) (hframe : LinearIndependent ℂ ![u, v, w]) (α : ℂ) :
    LinearIndependent ℂ ![v, w - α • u] := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  have hrel : ∑ j : Fin 3, ![-(a 1 * α), a 0, a 1] j • ![u, v, w] j = 0 := by
    simpa [Fin.sum_univ_succ, smul_sub, smul_smul, sub_eq_add_neg,
      add_comm, add_left_comm, add_assoc] using ha
  have hz := Fintype.linearIndependent_iff.mp hframe _ hrel
  cases i using fin2_rec
  · simpa using hz 1
  · simpa using hz 2

/-- The complete pointwise conclusion defining `Step3FixedNullLines`, in
the chosen two-block coordinates. The second coefficient is explicit. -/
theorem normalized_fixed_null_line (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : T 0 = 1) (hQ : Step3Quadratic T Q) (δ : ℂ) (hδ : δ ≠ 0)
    (b a : AssemblyVector) (hB : assemblyCombination T b = jordan δ)
    (hframe : LinearIndependent ℂ ![Pi.single 0 1, b, a])
    (hrestrict : ∀ σ, Step3Symmetrizer (jordan δ) σ →
      step3Restriction hyperplane σ (assemblyCombination T a) = 0) :
    (assemblyCombination T b).rank = 3 ∧ ∃ d e l : AssemblyVector,
      LinearIndependent ℂ ![b, d] ∧ e ≠ 0 ∧ l ≠ 0 ∧
        (assemblyCombination T b).mulVec e = 0 ∧
        Matrix.vecMul l (assemblyCombination T b) = 0 ∧
        (assemblyCombination T d).mulVec e = 0 ∧
        Matrix.vecMul l (assemblyCombination T d) = 0 := by
  obtain ⟨α, e, l, he, hl, hbe, hbl, hae, hal⟩ :=
    normalized_null_pair T Q hT hQ δ hδ b a hB hrestrict
  have hI : assemblyCombination T (Pi.single 0 1) = 1 := by
    simp [assemblyCombination, hT]
  have hd : assemblyCombination T (a - α • Pi.single 0 1) =
      assemblyCombination T a - α • 1 := by
    simpa [sub_eq_add_neg, hI] using
      combination_add_smul T a (Pi.single 0 1) 1 (-α)
  refine ⟨hB ▸ jordan_rank δ hδ, a - α • Pi.single 0 1, e, l,
    shifted_pair_independent _ _ _ hframe α, he, hl, hbe, hbl, ?_, ?_⟩
  · rw [hd]
    exact hae
  · rw [hd]
    exact hal

/-- A common nonzero right null vector puts the whole coefficient line on
the determinant quadric, including every specialization of its parameters. -/
theorem shared_kernel_line_quadric (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hQ : Step3Quadratic T Q) (b d e : AssemblyVector) (he : e ≠ 0)
    (hb : (assemblyCombination T b).mulVec e = 0)
    (hd : (assemblyCombination T d).mulVec e = 0) (s t : ℂ) :
    (s • b + t • d) ⬝ᵥ Q.mulVec (s • b + t • d) = 0 := by
  have hker : (assemblyCombination T (s • b + t • d)).mulVec e = 0 := by
    rw [combination_add_smul, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, hb, hd]
    simp
  have hdet : (assemblyCombination T (s • b + t • d)).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨e, he, hker⟩
  rw [hQ.2.2] at hdet
  exact mul_self_eq_zero.mp (by simpa only [pow_two] using hdet)

/-- A nontrivial constant combination of the last two members of an
independent four-frame remains independent of the first two members. -/
theorem independent_combination {V : Type*} [AddCommGroup V] [Module ℂ V]
    (u v w z : V) (hframe : LinearIndependent ℂ ![u, v, w, z])
    (s t : ℂ) (hne : s ≠ 0 ∨ t ≠ 0) :
    LinearIndependent ℂ ![u, v, s • w + t • z] := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  have hrel : ∑ j : Fin 4, ![a 0, a 1, a 2 * s, a 2 * t] j • ![u, v, w, z] j = 0 := by
    simpa [Fin.sum_univ_succ, smul_add, smul_smul, add_assoc] using ha
  have hz := Fintype.linearIndependent_iff.mp hframe _ hrel
  have hs : a 2 * s = 0 := by simpa using hz 2
  have ht : a 2 * t = 0 := by simpa using hz 3
  have ha2 : a 2 = 0 := hne.elim
    (fun hn ↦ (mul_eq_zero.mp hs).resolve_right hn)
    (fun hn ↦ (mul_eq_zero.mp ht).resolve_right hn)
  cases i using fin3_rec
  · simpa using hz 0
  · simpa using hz 1
  · exact ha2

/-- The fixed relation produces an actual coefficient with the full required
independence, rather than only a matrix restriction identity. -/
theorem fixed_member_independent {T c ω} (D : Step3RestrictedData T c ω)
    (hfixed : Step3FixedMember D) :
    ∃ a : AssemblyVector,
      LinearIndependent ℂ ![1, assemblyCombination T c, assemblyCombination T a] ∧
        ∀ σ, Step3Symmetrizer (assemblyCombination T c) σ →
          step3Restriction D.E σ (assemblyCombination T a) = 0 := by
  obtain ⟨s, t, hne, hrestrict⟩ := step3_fixed_member_restriction D hfixed
  refine ⟨s • D.a + t • D.b, ?_, ?_⟩
  · rw [combination_add_smul]
    exact independent_combination _ _ _ _ D.frame s t hne
  · intro σ hσ
    rw [combination_add_smul]
    exact hrestrict σ hσ

/-- Matrix-frame independence implies coefficient-frame independence; this
uses only linearity and the identity slice, with no injectivity assumption. -/
theorem coefficient_frame_independent (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (b a : AssemblyVector)
    (hframe : LinearIndependent ℂ ![1, assemblyCombination T b, assemblyCombination T a]) :
    LinearIndependent ℂ ![Pi.single 0 1, b, a] := by
  let f : AssemblyVector →ₗ[ℂ] AssemblyMatrix :=
    { toFun := assemblyCombination T
      map_add' := fun c d ↦ by simpa using combination_add_smul T c d 1 1
      map_smul' := fun s c ↦ by simpa using combination_add_smul T c 0 s 0 }
  have he : f ∘ ![Pi.single 0 1, b, a] =
      ![1, assemblyCombination T b, assemblyCombination T a] := by
    funext i
    cases i using fin3_rec <;> simp [f, assemblyCombination, hT]
  apply LinearIndependent.of_comp f
  rw [he]
  exact hframe

/-- A recorded fixed member has the full shared-null-line conclusion once
its selected double block and hyperplane are in the indicated Jordan frame.
No trace, cluster-persistence, or eigenvalue-agreement hypothesis is needed. -/
theorem fixed_member_normalized_point {T b ω} (D : Step3RestrictedData T b ω)
    (hfixed : Step3FixedMember D) (hT : T 0 = 1) (Q : AssemblyMatrix)
    (hQ : Step3Quadratic T Q) (δ : ℂ) (hδ : δ ≠ 0)
    (hB : assemblyCombination T b = jordan δ) (hE : D.E = hyperplane) :
    (assemblyCombination T b).rank = 3 ∧ ∃ d e l : AssemblyVector,
      LinearIndependent ℂ ![b, d] ∧ e ≠ 0 ∧ l ≠ 0 ∧
        (assemblyCombination T b).mulVec e = 0 ∧
        Matrix.vecMul l (assemblyCombination T b) = 0 ∧
        (assemblyCombination T d).mulVec e = 0 ∧
        Matrix.vecMul l (assemblyCombination T d) = 0 := by
  obtain ⟨a, hframe, hrestrict⟩ := fixed_member_independent D hfixed
  apply normalized_fixed_null_line T Q hT hQ δ hδ b a hB
    (coefficient_frame_independent T hT b a hframe)
  intro σ hσ
  rw [← hE]
  exact hrestrict σ (by simpa only [hB] using hσ)

end Maxrank444.FixedQuadratic
