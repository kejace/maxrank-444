module

public import Maxrank444.Closure.FixedRepeated

/-!
# Pointwise fixed-member tests in the remaining Jordan blocks

Coordinate calculations for equation (2) and §2.2 of
`docs/research/step3_final_closure.md`. Indices follow the upper Jordan
convention. All persistence hypotheses are exact polynomial identities.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.FixedRepeatedBlocks

open scoped BigOperators
open Polynomial

@[elab_as_elim]
private lemma fin3_rec {motive : Fin 3 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2) :
    ∀ i, motive i := by
  rintro ⟨_ | _ | _ | n, hn⟩; exacts [h0, h1, h2, by omega]

@[elab_as_elim]
private lemma fin4_rec {motive : Fin 4 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2)
    (h3 : motive 3) : ∀ i, motive i := by
  rintro ⟨_ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, by omega]

private lemma det_fin4_col0_two {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R)
    (h20 : M 2 0 = 0) (h30 : M 3 0 = 0) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 3 2 * M 2 3 - M 2 1 * M 1 2 * M 3 3 +
        M 2 1 * M 3 2 * M 1 3 + M 3 1 * M 1 2 * M 2 3 - M 3 1 * M 2 2 * M 1 3) +
      (-M 1 0) * (M 0 1 * M 2 2 * M 3 3 - M 0 1 * M 3 2 * M 2 3 - M 2 1 * M 0 2 * M 3 3 +
        M 2 1 * M 3 2 * M 0 3 + M 3 1 * M 0 2 * M 2 3 - M 3 1 * M 2 2 * M 0 3) := by
  rw [← Matrix.det_transpose, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, h20, h30]

private lemma vec3_eq {α : Type*} {a0 a1 a2 b0 b1 b2 : α}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) :
    ![a0, a1, a2] = ![b0, b1, b2] := by
  rw [h0, h1, h2]

private lemma charmatrix_diag (M : AssemblyMatrix) (i : Fin 4) :
    M.charmatrix i i = X - C (M i i) := by
  simp [Matrix.charmatrix]

private lemma charmatrix_off (M : AssemblyMatrix) {i j : Fin 4} (h : i ≠ j) :
    M.charmatrix i j = -C (M i j) := by
  simp [Matrix.charmatrix, Matrix.diagonal_apply_ne _ h]

private lemma charmatrix_off_zero (M : AssemblyMatrix) {i j : Fin 4} (h : i ≠ j) (h0 : M i j = 0) :
    M.charmatrix i j = 0 := by
  rw [charmatrix_off M h, h0, map_zero, neg_zero]

private lemma s0 (l t : ℂ) : l * t * 0 - (0 + t * 0) = 0 := by ring
private lemma s1 (l t x : ℂ) : l * t * 0 - (0 + t * x) = -x * t := by ring
private lemma s2 (l t x : ℂ) : l * t * 0 - (1 + t * x) = -(1 + x * t) := by ring
private lemma s3 (l t x : ℂ) : l * t * 1 - (0 + t * x) = (l - x) * t := by ring
private lemma s4 (l t θ x : ℂ) : l * t * 1 - (θ + t * x) = (l - x) * t - θ := by ring
private lemma u0 (t : ℂ) : 0 - (0 + t * 0) = 0 := by ring
private lemma u1 (t x : ℂ) : 0 - (0 + t * x) = -x * t := by ring
private lemma u2 (t x : ℂ) : 0 - (1 + t * x) = -(1 + x * t) := by ring
private lemma u3 (l t x : ℂ) : l * t - (0 + t * x) = (l - x) * t := by ring
private lemma u4 (l t θ x : ℂ) : l * t - (θ + t * x) = (l - x) * t - θ := by ring

private lemma skew_entry (σ A : AssemblyMatrix) (i j : Fin 4) :
    assemblySkewFor σ A i j =
      (σ i 0 * A 0 j + σ i 1 * A 1 j + σ i 2 * A 2 j + σ i 3 * A 3 j) -
      (A 0 i * σ 0 j + A 1 i * σ 1 j + A 2 i * σ 2 j + A 3 i * σ 3 j) := by
  simp only [assemblySkewFor, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_four]

private lemma restriction_of_selector (E : Matrix (Fin 4) (Fin 3) ℂ) (p : Fin 3 → Fin 4)
    (hR : ∀ (M : AssemblyMatrix) (i : Fin 4) (j : Fin 3), (M * E) i j = M i (p j))
    (hL : ∀ (M : Matrix (Fin 4) (Fin 3) ℂ) (i j : Fin 3), (E.transpose * M) i j = M (p i) j)
    (σ A : AssemblyMatrix) :
    step3Restriction E σ A =
      ![assemblySkewFor σ A (p 0) (p 1),
        assemblySkewFor σ A (p 0) (p 2),
        assemblySkewFor σ A (p 1) (p 2)] := by
  simp only [step3Restriction, Matrix.mul_assoc, hL, hR]

private lemma mulVec_single_one (M : AssemblyMatrix) (k : Fin 4) :
    M.mulVec (Pi.single k 1) = fun i ↦ M i k := by
  ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma vecMul_single_one (M : AssemblyMatrix) (k : Fin 4) :
    Matrix.vecMul (Pi.single k 1) M = fun j ↦ M k j := by
  ext j; simp [Matrix.vecMul, dotProduct, Pi.single_apply]

def jordan31 (θ : ℂ) : AssemblyMatrix :=
  !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, θ]

def hyperplane31 : Matrix (Fin 4) (Fin 3) ℂ :=
  !![1, 0, 0; 0, 1, 0; 0, 0, 0; 0, 0, 1]

def symmetrizer31 (a b c d : ℂ) : AssemblyMatrix :=
  !![0, 0, a, 0; 0, a, b, 0; a, b, c, 0; 0, 0, 0, d]

private lemma mul_jordan31 (θ : ℂ) (σ : AssemblyMatrix) (i j : Fin 4) :
    (σ * jordan31 θ) i j = ![0, σ i 0, σ i 1, σ i 3 * θ] j := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  cases j using fin4_rec <;> simp [jordan31]

private lemma jordan31_transpose_mul (θ : ℂ) (σ : AssemblyMatrix) (i j : Fin 4) :
    ((jordan31 θ).transpose * σ) i j = ![0, σ 0 j, σ 1 j, θ * σ 3 j] i := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  cases i using fin4_rec <;> simp [jordan31]

theorem symmetrizer31_valid (θ a b c d : ℂ) :
    Step3Symmetrizer (jordan31 θ) (symmetrizer31 a b c d) := by
  constructor
  · ext i j
    cases i using fin4_rec <;> cases j using fin4_rec <;> rfl
  · ext i j
    rw [mul_jordan31, jordan31_transpose_mul]
    cases i using fin4_rec <;> cases j using fin4_rec <;> simp [symmetrizer31, mul_comm]

private lemma restriction_hyperplane31 (σ A : AssemblyMatrix) :
    step3Restriction hyperplane31 σ A =
      ![assemblySkewFor σ A 0 1, assemblySkewFor σ A 0 3, assemblySkewFor σ A 1 3] :=
  restriction_of_selector hyperplane31 ![0, 1, 3]
    (fun M i j ↦ by rw [Matrix.mul_apply, Fin.sum_univ_four]; cases j using fin3_rec <;> simp [hyperplane31])
    (fun M i j ↦ by rw [Matrix.mul_apply, Fin.sum_univ_four]; cases i using fin3_rec <;> simp [hyperplane31])
    σ A

theorem restriction31 (A : AssemblyMatrix) (a b c d : ℂ) :
    step3Restriction hyperplane31 (symmetrizer31 a b c d) A =
      ![a * (A 2 1 - A 1 0) - b * A 2 0,
        a * A 2 3 - d * A 3 0,
        a * A 1 3 + b * A 2 3 - d * A 3 1] := by
  rw [restriction_hyperplane31]
  apply vec3_eq
  · rw [skew_entry]
    change (0 * A 0 1 + 0 * A 1 1 + a * A 2 1 + 0 * A 3 1) -
      (A 0 0 * 0 + A 1 0 * a + A 2 0 * b + A 3 0 * 0) = _
    ring
  · rw [skew_entry]
    change (0 * A 0 3 + 0 * A 1 3 + a * A 2 3 + 0 * A 3 3) -
      (A 0 0 * 0 + A 1 0 * 0 + A 2 0 * 0 + A 3 0 * d) = _
    ring
  · rw [skew_entry]
    change (0 * A 0 3 + a * A 1 3 + b * A 2 3 + 0 * A 3 3) -
      (A 0 1 * 0 + A 1 1 * 0 + A 2 1 * 0 + A 3 1 * d) = _
    ring

def family31 (v : AssemblyVector) (k d a e w s : ℂ) : AssemblyMatrix :=
  !![v 0, v 1, v 2, v 3; k, d, a, 0; 0, k, e, 0; 0, 0, w, s]

/-- Equation (2) at the multiple root of type `3+1`: the backward shift
is retained until persistence is used. -/
theorem fixed_family31 (θ : ℂ) (A : AssemblyMatrix)
    (h : ∀ σ, Step3Symmetrizer (jordan31 θ) σ →
      step3Restriction hyperplane31 σ A = 0) :
    ∃ (v : AssemblyVector) (k d a e w s : ℂ), A = family31 v k d a e w s := by
  have hA := h _ (symmetrizer31_valid θ 1 0 0 0)
  have hB := h _ (symmetrizer31_valid θ 0 1 0 0)
  have hD := h _ (symmetrizer31_valid θ 0 0 0 1)
  rw [restriction31] at hA hB hD
  have hA0 := congrFun hA 0
  have hA1 := congrFun hA 1
  have hA2 := congrFun hA 2
  have hB0 := congrFun hB 0
  have hD1 := congrFun hD 1
  have hD2 := congrFun hD 2
  norm_num at hA0 hA1 hA2 hB0 hD1 hD2
  have heq := sub_eq_zero.mp hA0
  refine ⟨A 0, A 1 0, A 1 1, A 1 2, A 2 2, A 3 2, A 3 3, ?_⟩
  ext i j
  cases i using fin4_rec <;> cases j using fin4_rec
  all_goals first | rfl | exact hA1 | exact hA2 | exact hB0 | exact hD1 | exact hD2 | exact heq

def jordan22 (θ : ℂ) : AssemblyMatrix :=
  !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, θ, 1; 0, 0, 0, θ]

def hyperplane22 : Matrix (Fin 4) (Fin 3) ℂ :=
  !![1, 0, 0; 0, 0, 0; 0, 1, 0; 0, 0, 1]

def symmetrizer22 (a b c d : ℂ) : AssemblyMatrix :=
  !![0, a, 0, 0; a, b, 0, 0; 0, 0, 0, c; 0, 0, c, d]

private lemma mul_jordan22 (θ : ℂ) (σ : AssemblyMatrix) (i j : Fin 4) :
    (σ * jordan22 θ) i j = ![0, σ i 0, σ i 2 * θ, σ i 2 + σ i 3 * θ] j := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  cases j using fin4_rec <;> simp [jordan22]

private lemma jordan22_transpose_mul (θ : ℂ) (σ : AssemblyMatrix) (i j : Fin 4) :
    ((jordan22 θ).transpose * σ) i j = ![0, σ 0 j, θ * σ 2 j, σ 2 j + θ * σ 3 j] i := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  cases i using fin4_rec <;> simp [jordan22]

theorem symmetrizer22_valid (θ a b c d : ℂ) :
    Step3Symmetrizer (jordan22 θ) (symmetrizer22 a b c d) := by
  constructor
  · ext i j
    cases i using fin4_rec <;> cases j using fin4_rec <;> rfl
  · ext i j
    rw [mul_jordan22, jordan22_transpose_mul]
    cases i using fin4_rec <;> cases j using fin4_rec <;> simp [symmetrizer22, mul_comm]

private lemma restriction_hyperplane22 (σ A : AssemblyMatrix) :
    step3Restriction hyperplane22 σ A =
      ![assemblySkewFor σ A 0 2, assemblySkewFor σ A 0 3, assemblySkewFor σ A 2 3] :=
  restriction_of_selector hyperplane22 ![0, 2, 3]
    (fun M i j ↦ by rw [Matrix.mul_apply, Fin.sum_univ_four]; cases j using fin3_rec <;> simp [hyperplane22])
    (fun M i j ↦ by rw [Matrix.mul_apply, Fin.sum_univ_four]; cases i using fin3_rec <;> simp [hyperplane22])
    σ A

theorem restriction22 (A : AssemblyMatrix) (a b c d : ℂ) :
    step3Restriction hyperplane22 (symmetrizer22 a b c d) A =
      ![a * A 1 2 - c * A 3 0,
        a * A 1 3 - c * A 2 0 - d * A 3 0,
        c * (A 3 3 - A 2 2) - d * A 3 2] := by
  rw [restriction_hyperplane22]
  apply vec3_eq
  · rw [skew_entry]
    change (0 * A 0 2 + a * A 1 2 + 0 * A 2 2 + 0 * A 3 2) -
      (A 0 0 * 0 + A 1 0 * 0 + A 2 0 * 0 + A 3 0 * c) = _
    ring
  · rw [skew_entry]
    change (0 * A 0 3 + a * A 1 3 + 0 * A 2 3 + 0 * A 3 3) -
      (A 0 0 * 0 + A 1 0 * 0 + A 2 0 * c + A 3 0 * d) = _
    ring
  · rw [skew_entry]
    change (0 * A 0 3 + 0 * A 1 3 + 0 * A 2 3 + c * A 3 3) -
      (A 0 2 * 0 + A 1 2 * 0 + A 2 2 * c + A 3 2 * d) = _
    ring

def family22 (v : AssemblyVector) (k e p d a q : ℂ) : AssemblyMatrix :=
  !![v 0, v 1, v 2, v 3; k, e, 0, 0; 0, p, d, a; 0, q, 0, d]

/-- Equation (2) at the first double root of type `2+2`. -/
theorem fixed_family22 (θ : ℂ) (A : AssemblyMatrix)
    (h : ∀ σ, Step3Symmetrizer (jordan22 θ) σ →
      step3Restriction hyperplane22 σ A = 0) :
    ∃ (v : AssemblyVector) (k e p d a q : ℂ), A = family22 v k e p d a q := by
  have hA := h _ (symmetrizer22_valid θ 1 0 0 0)
  have hC := h _ (symmetrizer22_valid θ 0 0 1 0)
  have hD := h _ (symmetrizer22_valid θ 0 0 0 1)
  rw [restriction22] at hA hC hD
  have hA0 := congrFun hA 0
  have hA1 := congrFun hA 1
  have hC0 := congrFun hC 0
  have hC1 := congrFun hC 1
  have hC2 := congrFun hC 2
  have hD2 := congrFun hD 2
  norm_num at hA0 hA1 hC0 hC1 hC2 hD2
  have heq := sub_eq_zero.mp hC2
  refine ⟨A 0, A 1 0, A 1 1, A 2 1, A 2 2, A 2 3, A 3 1, ?_⟩
  ext i j
  cases i using fin4_rec <;> cases j using fin4_rec
  all_goals first | rfl | exact hA0 | exact hA1 | exact hC0 | exact hC1 | exact hD2 | exact heq

/-- A sparse determinant retaining both couplings to the simple block. -/
theorem determinant31 {R : Type*} [CommRing R]
    (x y z ε u v b p k w : R) :
    Matrix.det !![x, -u, -b, -p; -k, y, -v, 0;
      0, -k, z, 0; 0, 0, -w, ε] =
      ε * (x * y * z - u * k * z - x * v * k - b * k ^ 2) - p * w * k ^ 2 := by
  rw [det_fin4_col0_two _ rfl rfl]
  change x * (y * z * ε - y * (-w) * 0 - (-k) * (-v) * ε + (-k) * (-w) * 0 + 0 * (-v) * 0 - 0 * z * 0) +
    (-(-k)) * ((-u) * z * ε - (-u) * (-w) * 0 - (-k) * (-b) * ε + (-k) * (-w) * (-p) + 0 * (-b) * 0 - 0 * z * (-p)) = _
  simp only [zero_mul, mul_zero, add_zero, sub_zero, neg_neg]
  ring

theorem charpoly31 (v : AssemblyVector) (k d a e w s : ℂ) :
    (family31 v k d a e w s).charpoly =
      (X - C s) * ((X - C (v 0)) * (X - C d) * (X - C e) -
        C (v 1) * C k * (X - C e) - (X - C (v 0)) * C a * C k -
          C (v 2) * C k ^ 2) - C (v 3) * C w * C k ^ 2 := by
  change Matrix.det (Matrix.charmatrix _) = _
  convert determinant31 (X - C (v 0)) (X - C d) (X - C e) (X - C s)
    (C (v 1)) (C a) (C (v 2)) (C (v 3)) (C k) (C w) using 1
  congr 1
  apply Matrix.ext
  intro i j
  cases i using fin4_rec <;> cases j using fin4_rec
  · exact charmatrix_diag _ 0
  · exact charmatrix_off _ (by decide)
  · exact charmatrix_off _ (by decide)
  · exact charmatrix_off _ (by decide)
  · exact charmatrix_off _ (by decide)
  · exact charmatrix_diag _ 1
  · exact charmatrix_off _ (by decide)
  · exact charmatrix_off_zero _ (by decide) rfl
  · exact charmatrix_off_zero _ (by decide) rfl
  · exact charmatrix_off _ (by decide)
  · exact charmatrix_diag _ 2
  · exact charmatrix_off_zero _ (by decide) rfl
  · exact charmatrix_off_zero _ (by decide) rfl
  · exact charmatrix_off_zero _ (by decide) rfl
  · exact charmatrix_off _ (by decide)
  · exact charmatrix_diag _ 3

theorem derivative31 (v : AssemblyVector) (k d a e w s z : ℂ) :
    (family31 v k d a e w s).charpoly.derivative.eval z =
      (z - v 0) * (z - d) * (z - e) - v 1 * k * (z - e) -
        (z - v 0) * a * k - v 2 * k ^ 2 +
      (z - s) * ((z - d) * (z - e) + (z - v 0) * (z - e) +
        (z - v 0) * (z - d) - v 1 * k - a * k) := by
  rw [charpoly31]
  simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_pow,
    Polynomial.derivative_X, Polynomial.derivative_C, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul, mul_one]
  generalize z - v 0 = x0, z - d = x1, z - e = x2, z - s = x3
  ring

/-- Derivative persistence at the double selected root already kills the
backward shift; a triple-factor hypothesis is unnecessary for this conclusion. -/
theorem backwardShift31_test (θ : ℂ) (v : AssemblyVector) (k d a e w s l : ℂ)
    (hθ : θ ≠ 0)
    (h : ∀ t : ℂ, (jordan31 θ + t • family31 v k d a e w s).charpoly.derivative.eval
      (l * t) = 0) : k = 0 := by
  let U : Polynomial ℂ := 1 + C (v 1) * X
  let V : Polynomial ℂ := 1 + C a * X
  let q : Polynomial ℂ :=
    X * (X * C ((l - v 0) * (l - d) * (l - e)) -
      U * C (k * (l - e)) - V * C ((l - v 0) * k) - X * C (v 2 * k ^ 2)) +
    (C (l - s) * X - C θ) *
      (X * C ((l - d) * (l - e) + (l - v 0) * (l - e) +
        (l - v 0) * (l - d)) - U * C k - V * C k)
  have he (t : ℂ) : t ^ 2 * q.eval t = 0 := by
    have hm : jordan31 θ + t • family31 v k d a e w s =
        family31 ![v 0 * t, 1 + v 1 * t, v 2 * t, v 3 * t]
          (k * t) (d * t) (1 + a * t) (e * t) (w * t) (θ + s * t) := by
      ext i j
      cases i using fin4_rec <;> cases j using fin4_rec
      · change 0 + t * v 0 = v 0 * t; rw [zero_add, mul_comm]
      · change 1 + t * v 1 = 1 + v 1 * t; rw [mul_comm]
      · change 0 + t * v 2 = v 2 * t; rw [zero_add, mul_comm]
      · change 0 + t * v 3 = v 3 * t; rw [zero_add, mul_comm]
      · change 0 + t * k = k * t; rw [zero_add, mul_comm]
      · change 0 + t * d = d * t; rw [zero_add, mul_comm]
      · change 1 + t * a = 1 + a * t; rw [mul_comm]
      · change 0 + t * 0 = 0; rw [mul_zero, add_zero]
      · change 0 + t * 0 = 0; rw [mul_zero, add_zero]
      · change 0 + t * k = k * t; rw [zero_add, mul_comm]
      · change 0 + t * e = e * t; rw [zero_add, mul_comm]
      · change 0 + t * 0 = 0; rw [mul_zero, add_zero]
      · change 0 + t * 0 = 0; rw [mul_zero, add_zero]
      · change 0 + t * 0 = 0; rw [mul_zero, add_zero]
      · change 0 + t * w = w * t; rw [zero_add, mul_comm]
      · change θ + t * s = θ + s * t; rw [mul_comm]
    have hh := h t
    rw [hm, derivative31] at hh
    simp only [q, U, V, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hh
    have h0 : l * t - v 0 * t = (l - v 0) * t := by ring
    have h1 : l * t - d * t = (l - d) * t := by ring
    have h2 : l * t - e * t = (l - e) * t := by ring
    have h3 : l * t - (θ + s * t) = (l - s) * t - θ := by ring
    rw [h0, h1, h2, h3] at hh
    generalize l - v 0 = lv, l - d = ld, l - e = le, (l - s) * t - θ = ls,
      1 + v 1 * t = u, 1 + a * t = vv at hh ⊢
    linear_combination t * hh
  have hz := FixedRepeated.constant_of_double_vanishing q he
  have hk : (2 * θ) * k = 0 := by
    have hh : -k - k = 0 := (by simpa [q, U, V] using hz : θ = 0 ∨ -k - k = 0).resolve_left hθ
    linear_combination -θ * hh
  exact (mul_eq_zero.mp hk).resolve_left (mul_ne_zero (by norm_num) hθ)

/-- The `2+2` determinant has a nonzero first-order backward-shift term. -/
theorem determinant22 {R : Type*} [CommRing R]
    (x y z u v b p k r s : R) :
    Matrix.det !![x, -u, -b, -p; -k, y, 0, 0;
      0, -r, z, -v; 0, -s, 0, z] =
      (x * y - u * k) * z ^ 2 - b * k * r * z - b * k * v * s - p * k * s * z := by
  rw [det_fin4_col0_two _ rfl rfl]
  change x * (y * z * z - y * 0 * (-v) - (-r) * 0 * z + (-r) * 0 * 0 + (-s) * 0 * (-v) - (-s) * z * 0) +
    (-(-k)) * ((-u) * z * z - (-u) * 0 * (-v) - (-r) * (-b) * z + (-r) * 0 * (-p) + (-s) * (-b) * (-v) - (-s) * z * (-p)) = _
  simp only [zero_mul, mul_zero, add_zero, sub_zero, neg_neg]
  ring

/-- Determinant persistence alone eliminates the backward shift in `2+2`. -/
theorem backwardShift22_test (θ : ℂ) (v : AssemblyVector) (k e p d a r l : ℂ)
    (hθ : θ ≠ 0)
    (h : ∀ t : ℂ, (jordan22 θ + t • family22 v k e p d a r - (l * t) • 1).det = 0) :
    k = 0 := by
  let Z : Polynomial ℂ := C (l - d) * X - C θ
  let q : Polynomial ℂ :=
    (X * C ((l - v 0) * (l - e)) - (1 + C (v 1) * X) * C k) * Z ^ 2 -
    X ^ 2 * C (v 2 * k * p) * Z -
    X ^ 2 * C (v 2 * k * r) * (1 + C a * X) -
    X ^ 2 * C (v 3 * k * r) * Z
  have he (t : ℂ) : t ^ 2 * q.eval t = 0 := by
    have hm : (l * t) • (1 : AssemblyMatrix) - (jordan22 θ + t • family22 v k e p d a r) =
        !![(l - v 0) * t, -(1 + v 1 * t), -v 2 * t, -v 3 * t;
          -k * t, (l - e) * t, 0, 0;
          0, -p * t, (l - d) * t - θ, -(1 + a * t);
          0, -r * t, 0, (l - d) * t - θ] := by
      ext i j
      cases i using fin4_rec <;> cases j using fin4_rec
      · exact s3 l t (v 0)
      · exact s2 l t (v 1)
      · exact s1 l t (v 2)
      · exact s1 l t (v 3)
      · exact s1 l t k
      · exact s3 l t e
      · exact s0 l t
      · exact s0 l t
      · exact s0 l t
      · exact s1 l t p
      · exact s4 l t θ d
      · exact s2 l t a
      · exact s0 l t
      · exact s1 l t r
      · exact s0 l t
      · exact s4 l t θ d
    have hh : ((l * t) • (1 : AssemblyMatrix) -
        (jordan22 θ + t • family22 v k e p d a r)).det = 0 := by
      rw [← neg_sub, Matrix.det_neg]
      simpa using h t
    rw [hm] at hh
    simp only [neg_mul] at hh
    rw [determinant22] at hh
    simp only [q, Z, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
    generalize l - v 0 = lv, l - e = le, (l - d) * t - θ = zz,
      1 + v 1 * t = u, 1 + a * t = aa at hh ⊢
    linear_combination t * hh
  have hz := FixedRepeated.constant_of_double_vanishing q he
  have hk : k * θ ^ 2 = 0 := by simpa [q, Z] using hz
  exact (mul_eq_zero.mp hk).resolve_right (pow_ne_zero 2 hθ)

/-- At a multiple root in type `3+1`, the actual repeated factor and the
restriction test preserve both specified eigenlines. -/
theorem fixed_eigenlines31 (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (c a : AssemblyVector) (hc : ell c = 0) (θ : ℂ) (hθ : θ ≠ 0)
    (hM : assemblyCombination T c = jordan31 θ)
    (hfixed : ∀ σ, Step3Symmetrizer (jordan31 θ) σ →
      step3Restriction hyperplane31 σ (assemblyCombination T a) = 0) :
    ∃ dR dL : ℂ,
      (assemblyCombination T a).mulVec (Pi.single 0 1) = dR • Pi.single 0 1 ∧
      Matrix.vecMul (Pi.single 2 1) (assemblyCombination T a) = dL • Pi.single 2 1 := by
  obtain ⟨v, k, d, b, e, w, s, hA⟩ := fixed_family31 θ _ hfixed
  have hk : k = 0 := by
    apply backwardShift31_test θ v k d b e w s (ell a) hθ
    intro t
    simpa only [hM, hA] using (FixedRepeated.line_persistence T hT ell hf c a hc t).2
  refine ⟨v 0, e, ?_, ?_⟩
  · rw [hA, hk, mulVec_single_one]
    ext i
    cases i using fin4_rec <;> simp [family31]
  · rw [hA, hk, vecMul_single_one]
    ext i
    cases i using fin4_rec <;> simp [family31]

/-- The corresponding pointwise test at a multiple root in type `2+2`. -/
theorem fixed_eigenlines22 (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (c a : AssemblyVector) (hc : ell c = 0) (θ : ℂ) (hθ : θ ≠ 0)
    (hM : assemblyCombination T c = jordan22 θ)
    (hfixed : ∀ σ, Step3Symmetrizer (jordan22 θ) σ →
      step3Restriction hyperplane22 σ (assemblyCombination T a) = 0) :
    ∃ dR dL : ℂ,
      (assemblyCombination T a).mulVec (Pi.single 0 1) = dR • Pi.single 0 1 ∧
      Matrix.vecMul (Pi.single 1 1) (assemblyCombination T a) = dL • Pi.single 1 1 := by
  obtain ⟨v, k, e, p, d, b, r, hA⟩ := fixed_family22 θ _ hfixed
  have hk : k = 0 := by
    apply backwardShift22_test θ v k e p d b r (ell a) hθ
    intro t
    simpa only [hM, hA] using FixedRepeated.centered_line_persistence T hT ell hf c a hc t
  refine ⟨v 0, e, ?_, ?_⟩
  · rw [hA, hk, mulVec_single_one]
    ext i
    cases i using fin4_rec <;> simp [family22]
  · rw [hA, hk, vecMul_single_one]
    ext i
    cases i using fin4_rec <;> simp [family22]

private lemma restriction_j4Hyperplane (σ A : AssemblyMatrix) :
    step3Restriction step3J4Hyperplane σ A =
      ![assemblySkewFor σ A 0 1, assemblySkewFor σ A 0 2, assemblySkewFor σ A 1 2] :=
  restriction_of_selector step3J4Hyperplane ![0, 1, 2]
    (fun M i j ↦ by rw [Matrix.mul_apply, Fin.sum_univ_four]; cases j using fin3_rec <;> simp [step3J4Hyperplane])
    (fun M i j ↦ by rw [Matrix.mul_apply, Fin.sum_univ_four]; cases i using fin3_rec <;> simp [step3J4Hyperplane])
    σ A

/-- Restriction at the simple root of `3+1` deletes the last coordinate. -/
theorem simple_restriction31 (A : AssemblyMatrix) (a b c d : ℂ) :
    step3Restriction step3J4Hyperplane (symmetrizer31 a b c d) A =
      ![a * (A 2 1 - A 1 0) - b * A 2 0,
        a * (A 2 2 - A 0 0) - b * A 1 0 - c * A 2 0,
        a * (A 1 2 - A 0 1) + b * (A 2 2 - A 1 1) - c * A 2 1] := by
  rw [restriction_j4Hyperplane]
  apply vec3_eq
  · rw [skew_entry]
    change (0 * A 0 1 + 0 * A 1 1 + a * A 2 1 + 0 * A 3 1) -
      (A 0 0 * 0 + A 1 0 * a + A 2 0 * b + A 3 0 * 0) = _
    ring
  · rw [skew_entry]
    change (0 * A 0 2 + 0 * A 1 2 + a * A 2 2 + 0 * A 3 2) -
      (A 0 0 * a + A 1 0 * b + A 2 0 * c + A 3 0 * 0) = _
    ring
  · rw [skew_entry]
    change (0 * A 0 2 + a * A 1 2 + b * A 2 2 + 0 * A 3 2) -
      (A 0 1 * a + A 1 1 * b + A 2 1 * c + A 3 1 * 0) = _
    ring

def simpleFamily31 (d a b s : ℂ) (p r : Fin 3 → ℂ) : AssemblyMatrix :=
  !![d, a, b, p 0; 0, d, a, p 1; 0, 0, d, p 2; r 0, r 1, r 2, s]

/-- Equation (2) at a simple root forces multiplication on the triple block. -/
theorem simple_fixed_family31 (θ : ℂ) (A : AssemblyMatrix)
    (h : ∀ σ, Step3Symmetrizer (jordan31 θ) σ →
      step3Restriction step3J4Hyperplane σ A = 0) :
    ∃ (d a b s : ℂ) (p r : Fin 3 → ℂ), A = simpleFamily31 d a b s p r := by
  have hA := h _ (symmetrizer31_valid θ 1 0 0 0)
  have hB := h _ (symmetrizer31_valid θ 0 1 0 0)
  rw [simple_restriction31] at hA hB
  have hA0 := congrFun hA 0
  have hA1 := congrFun hA 1
  have hA2 := congrFun hA 2
  have hB0 := congrFun hB 0
  have hB1 := congrFun hB 1
  have hB2 := congrFun hB 2
  norm_num at hA0 hA1 hA2 hB0 hB1 hB2
  simp only [sub_eq_zero] at hA0 hA1 hA2 hB2
  refine ⟨A 0 0, A 0 1, A 0 2, A 3 3,
    ![A 0 3, A 1 3, A 2 3], ![A 3 0, A 3 1, A 3 2], ?_⟩
  ext i j
  cases i using fin4_rec <;> cases j using fin4_rec
  all_goals first | rfl | exact hB0 | exact hB1 | exact hA0.trans hB1 | exact hA1 | exact hA2 |
    exact hB2.symm.trans hA1

/-- Persistence and the checked Schur test preserve a right or left eigenline
of the repeated block when the restriction hyperplane belongs to the simple root. -/
theorem simple_fixed_eigenline31 (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (c a : AssemblyVector) (hc : ell c = 0) (θ : ℂ)
    (hM : assemblyCombination T c = jordan31 θ)
    (hfixed : ∀ σ, Step3Symmetrizer (jordan31 θ) σ →
      step3Restriction step3J4Hyperplane σ (assemblyCombination T a) = 0) :
    (∃ d : ℂ, (assemblyCombination T a).mulVec (Pi.single 0 1) = d • Pi.single 0 1) ∨
      (∃ d : ℂ, Matrix.vecMul (Pi.single 2 1) (assemblyCombination T a) = d • Pi.single 2 1) := by
  obtain ⟨d, b, v, s, p, r, hA⟩ := simple_fixed_family31 θ _ hfixed
  have hp : r 0 * p 2 = 0 := by
    apply FixedRepeated.simple_three_test θ d b v s (ell a) p r
    intro t
    have ht := (FixedRepeated.line_persistence T hT ell hf c a hc t).1
    rw [hM, hA, Matrix.eval_charpoly] at ht
    have hm : Matrix.scalar (Fin 4) (ell a * t) -
        (jordan31 θ + t • simpleFamily31 d b v s p r) =
        !![(ell a - d) * t, -(1 + b * t), -v * t, -p 0 * t;
          0, (ell a - d) * t, -(1 + b * t), -p 1 * t;
          0, 0, (ell a - d) * t, -p 2 * t;
          -r 0 * t, -r 1 * t, -r 2 * t, (ell a - s) * t - θ] := by
      ext i j
      cases i using fin4_rec <;> cases j using fin4_rec
      · exact u3 (ell a) t d
      · exact u2 t b
      · exact u1 t v
      · exact u1 t (p 0)
      · exact u0 t
      · exact u3 (ell a) t d
      · exact u2 t b
      · exact u1 t (p 1)
      · exact u0 t
      · exact u0 t
      · exact u3 (ell a) t d
      · exact u1 t (p 2)
      · exact u1 t (r 0)
      · exact u1 t (r 1)
      · exact u1 t (r 2)
      · exact u4 (ell a) t θ s
    simpa only [hm] using ht
  rcases mul_eq_zero.mp hp with hr | hp
  · left
    refine ⟨d, ?_⟩
    rw [hA, mulVec_single_one]
    ext i
    cases i using fin4_rec <;> simp [simpleFamily31, hr]
  · right
    refine ⟨d, ?_⟩
    rw [hA, vecMul_single_one]
    ext i
    cases i using fin4_rec <;> simp [simpleFamily31, hp]

/-- A uniform coordinate eigenline test supplies the pointwise orbit bound
for a genuine member of the restricted complementary pencil. -/
private theorem orbit_of_fixed_test {T c ω} (hT : T 0 = 1)
    (D : Step3RestrictedData T c ω) (M : AssemblyMatrix)
    (E : Matrix (Fin 4) (Fin 3) ℂ) (e : AssemblyVector)
    (hM : assemblyCombination T c = M) (hE : D.E = E)
    (he : M.mulVec e = 0)
    (htest : ∀ a : AssemblyVector,
      (∀ σ, Step3Symmetrizer M σ → step3Restriction E σ (assemblyCombination T a) = 0) →
        ∃ d : ℂ, (assemblyCombination T a).mulVec e = d • e)
    (hfixed : Step3FixedMember D) : Module.finrank ℂ (step3Orbit T e) ≤ 2 := by
  obtain ⟨s, t, hn, hr⟩ := step3_fixed_member_restriction D hfixed
  have ha : assemblyCombination T (s • D.a + t • D.b) =
      s • assemblyCombination T D.a + t • assemblyCombination T D.b := by
    simp [assemblyCombination, add_smul, Finset.sum_add_distrib,
      mul_smul, Finset.smul_sum]
  obtain ⟨d, hd⟩ := htest (s • D.a + t • D.b) (by
    intro σ hσ
    rw [ha]
    have hs : Step3Symmetrizer (assemblyCombination T c) σ := by rwa [hM]
    simpa only [hE] using hr σ hs)
  apply FixedRepeated.orbit_le_two_of_complement_eigenline hT D s t hn e 0 d
  · simpa only [hM, zero_smul] using he
  · simpa only [ha] using hd

/-- Pointwise `3+1` orbit conclusion, using the fixed member and its actual frame. -/
theorem fixed_orbit31 {T c ω} (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell) (hc : ell c = 0)
    (D : Step3RestrictedData T c ω) (θ : ℂ) (hθ : θ ≠ 0)
    (hM : assemblyCombination T c = jordan31 θ) (hE : D.E = hyperplane31)
    (hfixed : Step3FixedMember D) :
    Module.finrank ℂ (step3Orbit T (Pi.single 0 1)) ≤ 2 := by
  apply orbit_of_fixed_test hT D (jordan31 θ) hyperplane31 (Pi.single 0 1) hM hE
  · rw [mulVec_single_one]
    ext i
    cases i using fin4_rec <;> rfl
  · intro a h
    obtain ⟨dR, _, hR, _⟩ := fixed_eigenlines31 T hT ell hf c a hc θ hθ hM h
    exact ⟨dR, hR⟩
  · exact hfixed

/-- Pointwise `2+2` orbit conclusion at the selected double root. -/
theorem fixed_orbit22 {T c ω} (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell) (hc : ell c = 0)
    (D : Step3RestrictedData T c ω) (θ : ℂ) (hθ : θ ≠ 0)
    (hM : assemblyCombination T c = jordan22 θ) (hE : D.E = hyperplane22)
    (hfixed : Step3FixedMember D) :
    Module.finrank ℂ (step3Orbit T (Pi.single 0 1)) ≤ 2 := by
  apply orbit_of_fixed_test hT D (jordan22 θ) hyperplane22 (Pi.single 0 1) hM hE
  · rw [mulVec_single_one]
    ext i
    cases i using fin4_rec <;> rfl
  · intro a h
    obtain ⟨dR, _, hR, _⟩ := fixed_eigenlines22 T hT ell hf c a hc θ hθ hM h
    exact ⟨dR, hR⟩
  · exact hfixed

/-- Transposition exchanges right and left eigenline tests without changing
coefficient-space independence. -/
theorem transpose_combination (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector) :
    assemblyCombination (fun i ↦ (T i).transpose) c = (assemblyCombination T c).transpose := by
  simp [assemblyCombination, Matrix.transpose_sum, Matrix.transpose_smul]

/-- The left eigenline alternative also gives an orbit bound, after transposition. -/
theorem left_orbit_of_complement_eigenline {T c ω} (hT : T 0 = 1)
    (D : Step3RestrictedData T c ω) (s t : ℂ) (hn : s ≠ 0 ∨ t ≠ 0)
    (e : AssemblyVector) (θ d : ℂ)
    (hM : Matrix.vecMul e (assemblyCombination T c) = θ • e)
    (hA : Matrix.vecMul e (s • assemblyCombination T D.a + t • assemblyCombination T D.b) = d • e) :
    Module.finrank ℂ (step3Orbit (fun i ↦ (T i).transpose) e) ≤ 2 := by
  let U : Tensor3 ℂ 4 4 4 := fun i ↦ (T i).transpose
  let f := step3Evaluation U e
  have hi : f (Pi.single 0 1) = e := by
    change (assemblyCombination U (Pi.single 0 1)).mulVec e = e
    rw [FixedRepeated.identity_combination U (by simp [U, hT]), Matrix.one_mulVec]
  have hm : f c = θ • e := by
    change (assemblyCombination U c).mulVec e = θ • e
    simpa only [U, transpose_combination, Matrix.mulVec_transpose] using hM
  have ha : s • f D.a + t • f D.b = d • e := by
    change s • (assemblyCombination U D.a).mulVec e +
      t • (assemblyCombination U D.b).mulVec e = d • e
    simpa only [U, transpose_combination, Matrix.mulVec_transpose,
      Matrix.vecMul_add, Matrix.vecMul_smul] using hA
  apply FixedRepeated.orbit_le_two_of_independent_null_pair U e _ _
    (FixedRepeated.centered_pair_independent _ _ _ _
      (FixedRepeated.restricted_coefficient_frame hT D) θ d s t hn)
  · change f (c - θ • Pi.single 0 1) = 0
    rw [map_sub, map_smul, hi, hm, sub_self]
  · change f (s • D.a + t • D.b - d • Pi.single 0 1) = 0
    rw [map_sub, map_add, map_smul, map_smul, map_smul, hi, ha, sub_self]

def jordan211 (ν θ : ℂ) : AssemblyMatrix :=
  !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, ν, 0; 0, 0, 0, θ]

def symmetrizer211 (a b c d : ℂ) : AssemblyMatrix :=
  !![0, a, 0, 0; a, b, 0, 0; 0, 0, c, 0; 0, 0, 0, d]

private lemma mul_jordan211 (ν θ : ℂ) (σ : AssemblyMatrix) (i j : Fin 4) :
    (σ * jordan211 ν θ) i j = ![0, σ i 0, σ i 2 * ν, σ i 3 * θ] j := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  cases j using fin4_rec <;> simp [jordan211]

private lemma jordan211_transpose_mul (ν θ : ℂ) (σ : AssemblyMatrix) (i j : Fin 4) :
    ((jordan211 ν θ).transpose * σ) i j = ![0, σ 0 j, ν * σ 2 j, θ * σ 3 j] i := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  cases i using fin4_rec <;> simp [jordan211]

theorem symmetrizer211_valid (ν θ a b c d : ℂ) :
    Step3Symmetrizer (jordan211 ν θ) (symmetrizer211 a b c d) := by
  constructor
  · ext i j
    cases i using fin4_rec <;> cases j using fin4_rec <;> rfl
  · ext i j
    rw [mul_jordan211, jordan211_transpose_mul]
    cases i using fin4_rec <;> cases j using fin4_rec <;> simp [symmetrizer211, mul_comm]

theorem restriction211 (A : AssemblyMatrix) (a b c d : ℂ) :
    step3Restriction hyperplane22 (symmetrizer211 a b c d) A =
      ![a * A 1 2 - c * A 2 0, a * A 1 3 - d * A 3 0,
        c * A 2 3 - d * A 3 2] := by
  rw [restriction_hyperplane22]
  apply vec3_eq
  · rw [skew_entry]
    change (0 * A 0 2 + a * A 1 2 + 0 * A 2 2 + 0 * A 3 2) -
      (A 0 0 * 0 + A 1 0 * 0 + A 2 0 * c + A 3 0 * 0) = _
    ring
  · rw [skew_entry]
    change (0 * A 0 3 + a * A 1 3 + 0 * A 2 3 + 0 * A 3 3) -
      (A 0 0 * 0 + A 1 0 * 0 + A 2 0 * 0 + A 3 0 * d) = _
    ring
  · rw [skew_entry]
    change (0 * A 0 3 + 0 * A 1 3 + c * A 2 3 + 0 * A 3 3) -
      (A 0 2 * 0 + A 1 2 * 0 + A 2 2 * 0 + A 3 2 * d) = _
    ring

def family211 (v : AssemblyVector) (k e p d q s : ℂ) : AssemblyMatrix :=
  !![v 0, v 1, v 2, v 3; k, e, 0, 0; 0, p, d, 0; 0, q, 0, s]

/-- Equation (2) at the double root in type `2+1+1`. -/
theorem fixed_family211 (ν θ : ℂ) (A : AssemblyMatrix)
    (h : ∀ σ, Step3Symmetrizer (jordan211 ν θ) σ →
      step3Restriction hyperplane22 σ A = 0) :
    ∃ (v : AssemblyVector) (k e p d q s : ℂ), A = family211 v k e p d q s := by
  have hA := h _ (symmetrizer211_valid ν θ 1 0 0 0)
  have hC := h _ (symmetrizer211_valid ν θ 0 0 1 0)
  have hD := h _ (symmetrizer211_valid ν θ 0 0 0 1)
  rw [restriction211] at hA hC hD
  have hA0 := congrFun hA 0
  have hA1 := congrFun hA 1
  have hC0 := congrFun hC 0
  have hC2 := congrFun hC 2
  have hD1 := congrFun hD 1
  have hD2 := congrFun hD 2
  norm_num at hA0 hA1 hC0 hC2 hD1 hD2
  refine ⟨A 0, A 1 0, A 1 1, A 2 1, A 2 2, A 3 1, A 3 3, ?_⟩
  ext i j
  cases i using fin4_rec <;> cases j using fin4_rec
  all_goals first | rfl | exact hA0 | exact hA1 | exact hC0 | exact hC2 | exact hD1 | exact hD2

theorem determinant211 {R : Type*} [CommRing R]
    (x y z w u b p k r s : R) :
    Matrix.det !![x, -u, -b, -p; -k, y, 0, 0;
      0, -r, z, 0; 0, -s, 0, w] =
      (x * y - u * k) * z * w - b * k * r * w - p * k * s * z := by
  rw [det_fin4_col0_two _ rfl rfl]
  change x * (y * z * w - y * 0 * 0 - (-r) * 0 * w + (-r) * 0 * 0 + (-s) * 0 * 0 - (-s) * z * 0) +
    (-(-k)) * ((-u) * z * w - (-u) * 0 * 0 - (-r) * (-b) * w + (-r) * 0 * (-p) + (-s) * (-b) * 0 - (-s) * z * (-p)) = _
  simp only [zero_mul, mul_zero, add_zero, sub_zero, neg_neg]
  ring

theorem backwardShift211_test (ν θ : ℂ) (v : AssemblyVector) (k e p d q s l : ℂ)
    (hν : ν ≠ 0) (hθ : θ ≠ 0)
    (h : ∀ t : ℂ, (jordan211 ν θ + t • family211 v k e p d q s - (l * t) • 1).det = 0) :
    k = 0 := by
  let Z : Polynomial ℂ := C (l - d) * X - C ν
  let W : Polynomial ℂ := C (l - s) * X - C θ
  let Q : Polynomial ℂ :=
    (X * C ((l - v 0) * (l - e)) - (1 + C (v 1) * X) * C k) * Z * W -
    X ^ 2 * C (v 2 * k * p) * W - X ^ 2 * C (v 3 * k * q) * Z
  have he (t : ℂ) : t ^ 2 * Q.eval t = 0 := by
    have hm : (l * t) • (1 : AssemblyMatrix) - (jordan211 ν θ + t • family211 v k e p d q s) =
        !![(l - v 0) * t, -(1 + v 1 * t), -v 2 * t, -v 3 * t;
          -k * t, (l - e) * t, 0, 0;
          0, -p * t, (l - d) * t - ν, 0;
          0, -q * t, 0, (l - s) * t - θ] := by
      ext i j
      cases i using fin4_rec <;> cases j using fin4_rec
      · exact s3 l t (v 0)
      · exact s2 l t (v 1)
      · exact s1 l t (v 2)
      · exact s1 l t (v 3)
      · exact s1 l t k
      · exact s3 l t e
      · exact s0 l t
      · exact s0 l t
      · exact s0 l t
      · exact s1 l t p
      · exact s4 l t ν d
      · exact s0 l t
      · exact s0 l t
      · exact s1 l t q
      · exact s0 l t
      · exact s4 l t θ s
    have hh : ((l * t) • (1 : AssemblyMatrix) -
        (jordan211 ν θ + t • family211 v k e p d q s)).det = 0 := by
      rw [← neg_sub, Matrix.det_neg]
      simpa using h t
    rw [hm] at hh
    simp only [neg_mul] at hh
    rw [determinant211] at hh
    simp only [Q, Z, W, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
    generalize l - v 0 = lv, l - e = le, (l - d) * t - ν = zz,
      (l - s) * t - θ = ww, 1 + v 1 * t = u at hh ⊢
    linear_combination t * hh
  have hz := FixedRepeated.constant_of_double_vanishing Q he
  have hk : k * ν * θ = 0 := by simpa [Q, Z, W] using hz
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hk).resolve_right hθ)).resolve_right hν

/-- The actual repeated factor suffices at the double root of `2+1+1`. -/
theorem fixed_eigenlines211 (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (c a : AssemblyVector) (hc : ell c = 0) (ν θ : ℂ) (hν : ν ≠ 0) (hθ : θ ≠ 0)
    (hM : assemblyCombination T c = jordan211 ν θ)
    (hfixed : ∀ σ, Step3Symmetrizer (jordan211 ν θ) σ →
      step3Restriction hyperplane22 σ (assemblyCombination T a) = 0) :
    ∃ dR dL : ℂ,
      (assemblyCombination T a).mulVec (Pi.single 0 1) = dR • Pi.single 0 1 ∧
      Matrix.vecMul (Pi.single 1 1) (assemblyCombination T a) = dL • Pi.single 1 1 := by
  obtain ⟨v, k, e, p, d, q, s, hA⟩ := fixed_family211 ν θ _ hfixed
  have hk : k = 0 := by
    apply backwardShift211_test ν θ v k e p d q s (ell a) hν hθ
    intro t
    simpa only [hM, hA] using FixedRepeated.centered_line_persistence T hT ell hf c a hc t
  refine ⟨v 0, e, ?_, ?_⟩
  · rw [hA, hk, mulVec_single_one]
    ext i
    cases i using fin4_rec <;> simp [family211]
  · rw [hA, hk, vecMul_single_one]
    ext i
    cases i using fin4_rec <;> simp [family211]

theorem simple_restriction211 (A : AssemblyMatrix) (a b c d : ℂ) :
    step3Restriction step3J4Hyperplane (symmetrizer211 a b c d) A =
      ![a * (A 1 1 - A 0 0) - b * A 1 0,
        a * A 1 2 - c * A 2 0, a * A 0 2 + b * A 1 2 - c * A 2 1] := by
  rw [restriction_j4Hyperplane]
  apply vec3_eq
  · rw [skew_entry]
    change (0 * A 0 1 + a * A 1 1 + 0 * A 2 1 + 0 * A 3 1) -
      (A 0 0 * a + A 1 0 * b + A 2 0 * 0 + A 3 0 * 0) = _
    ring
  · rw [skew_entry]
    change (0 * A 0 2 + a * A 1 2 + 0 * A 2 2 + 0 * A 3 2) -
      (A 0 0 * 0 + A 1 0 * 0 + A 2 0 * c + A 3 0 * 0) = _
    ring
  · rw [skew_entry]
    change (a * A 0 2 + b * A 1 2 + 0 * A 2 2 + 0 * A 3 2) -
      (A 0 1 * 0 + A 1 1 * 0 + A 2 1 * c + A 3 1 * 0) = _
    ring

def simpleFamily211 (d e f a q s : ℂ) (p r : Fin 2 → ℂ) : AssemblyMatrix :=
  !![d, a, 0, p 0; 0, d, 0, p 1; 0, 0, e, q; r 0, r 1, s, f]

/-- At a simple root the other simple block and all its couplings are retained. -/
theorem simple_fixed_family211 (ν θ : ℂ) (A : AssemblyMatrix)
    (h : ∀ σ, Step3Symmetrizer (jordan211 ν θ) σ →
      step3Restriction step3J4Hyperplane σ A = 0) :
    ∃ (d e f a q s : ℂ) (p r : Fin 2 → ℂ), A = simpleFamily211 d e f a q s p r := by
  have hA := h _ (symmetrizer211_valid ν θ 1 0 0 0)
  have hB := h _ (symmetrizer211_valid ν θ 0 1 0 0)
  have hC := h _ (symmetrizer211_valid ν θ 0 0 1 0)
  rw [simple_restriction211] at hA hB hC
  have hA0 := congrFun hA 0
  have hA1 := congrFun hA 1
  have hA2 := congrFun hA 2
  have hB0 := congrFun hB 0
  have hC1 := congrFun hC 1
  have hC2 := congrFun hC 2
  norm_num at hA0 hA1 hA2 hB0 hC1 hC2
  have heq := sub_eq_zero.mp hA0
  refine ⟨A 0 0, A 2 2, A 3 3, A 0 1, A 2 3, A 3 2,
    ![A 0 3, A 1 3], ![A 3 0, A 3 1], ?_⟩
  ext i j
  cases i using fin4_rec <;> cases j using fin4_rec
  all_goals first | rfl | exact hA1 | exact hA2 | exact hB0 | exact hC1 | exact hC2 | exact heq

/-- The checked length-two Schur test yields a right or left eigenline at
simple restriction roots in type `2+1+1`. -/
theorem simple_fixed_eigenline211 (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (c a : AssemblyVector) (hc : ell c = 0) (ν θ : ℂ) (hν : ν ≠ 0) (hθ : θ ≠ 0)
    (hM : assemblyCombination T c = jordan211 ν θ)
    (hfixed : ∀ σ, Step3Symmetrizer (jordan211 ν θ) σ →
      step3Restriction step3J4Hyperplane σ (assemblyCombination T a) = 0) :
    (∃ d : ℂ, (assemblyCombination T a).mulVec (Pi.single 0 1) = d • Pi.single 0 1) ∨
      (∃ d : ℂ, Matrix.vecMul (Pi.single 1 1) (assemblyCombination T a) = d • Pi.single 1 1) := by
  obtain ⟨d, e, f, b, q, s, p, r, hA⟩ := simple_fixed_family211 ν θ _ hfixed
  have hp : r 0 * p 1 = 0 := by
    apply (FixedRepeated.simple_two_test ν θ d e f b q s (ell a) p r hν hθ ?_).2
    intro t
    have hm : jordan211 ν θ + t • simpleFamily211 d e f b q s p r =
        !![d * t, 1 + b * t, 0, p 0 * t;
          0, d * t, 0, p 1 * t;
          0, 0, ν + e * t, q * t;
          r 0 * t, r 1 * t, s * t, θ + f * t] := by
      ext i j
      cases i using fin4_rec <;> cases j using fin4_rec
      · change 0 + t * d = d * t; rw [zero_add, mul_comm]
      · change 1 + t * b = 1 + b * t; rw [mul_comm]
      · change 0 + t * 0 = 0; rw [mul_zero, add_zero]
      · change 0 + t * p 0 = p 0 * t; rw [zero_add, mul_comm]
      · change 0 + t * 0 = 0; rw [mul_zero, add_zero]
      · change 0 + t * d = d * t; rw [zero_add, mul_comm]
      · change 0 + t * 0 = 0; rw [mul_zero, add_zero]
      · change 0 + t * p 1 = p 1 * t; rw [zero_add, mul_comm]
      · change 0 + t * 0 = 0; rw [mul_zero, add_zero]
      · change 0 + t * 0 = 0; rw [mul_zero, add_zero]
      · change ν + t * e = ν + e * t; rw [mul_comm]
      · change 0 + t * q = q * t; rw [zero_add, mul_comm]
      · change 0 + t * r 0 = r 0 * t; rw [zero_add, mul_comm]
      · change 0 + t * r 1 = r 1 * t; rw [zero_add, mul_comm]
      · change 0 + t * s = s * t; rw [zero_add, mul_comm]
      · change θ + t * f = θ + f * t; rw [mul_comm]
    simpa only [hM, hA, hm] using FixedRepeated.line_persistence T hT ell hf c a hc t
  rcases mul_eq_zero.mp hp with hr | hp
  · left
    refine ⟨d, ?_⟩
    rw [hA, mulVec_single_one]
    ext i
    cases i using fin4_rec <;> simp [simpleFamily211, hr]
  · right
    refine ⟨d, ?_⟩
    rw [hA, vecMul_single_one]
    ext i
    cases i using fin4_rec <;> simp [simpleFamily211, hp]

/-- Pointwise orbit conclusion at the double root of `2+1+1`. -/
theorem fixed_orbit211 {T c ω} (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell) (hc : ell c = 0)
    (D : Step3RestrictedData T c ω) (ν θ : ℂ) (hν : ν ≠ 0) (hθ : θ ≠ 0)
    (hM : assemblyCombination T c = jordan211 ν θ) (hE : D.E = hyperplane22)
    (hfixed : Step3FixedMember D) :
    Module.finrank ℂ (step3Orbit T (Pi.single 0 1)) ≤ 2 := by
  apply orbit_of_fixed_test hT D (jordan211 ν θ) hyperplane22 (Pi.single 0 1) hM hE
  · rw [mulVec_single_one]
    ext i
    cases i using fin4_rec <;> rfl
  · intro a h
    obtain ⟨dR, _, hR, _⟩ := fixed_eigenlines211 T hT ell hf c a hc ν θ hν hθ hM h
    exact ⟨dR, hR⟩
  · exact hfixed

private theorem orbit_alternative_of_fixed_test {T c ω} (hT : T 0 = 1)
    (D : Step3RestrictedData T c ω) (M : AssemblyMatrix)
    (E : Matrix (Fin 4) (Fin 3) ℂ) (eR eL : AssemblyVector)
    (hM : assemblyCombination T c = M) (hE : D.E = E)
    (heR : M.mulVec eR = 0) (heL : Matrix.vecMul eL M = 0)
    (htest : ∀ a : AssemblyVector,
      (∀ σ, Step3Symmetrizer M σ → step3Restriction E σ (assemblyCombination T a) = 0) →
        (∃ d : ℂ, (assemblyCombination T a).mulVec eR = d • eR) ∨
          (∃ d : ℂ, Matrix.vecMul eL (assemblyCombination T a) = d • eL))
    (hfixed : Step3FixedMember D) :
    Module.finrank ℂ (step3Orbit T eR) ≤ 2 ∨
      Module.finrank ℂ (step3Orbit (fun i ↦ (T i).transpose) eL) ≤ 2 := by
  obtain ⟨s, t, hn, hr⟩ := step3_fixed_member_restriction D hfixed
  have ha : assemblyCombination T (s • D.a + t • D.b) =
      s • assemblyCombination T D.a + t • assemblyCombination T D.b := by
    simp [assemblyCombination, add_smul, Finset.sum_add_distrib,
      mul_smul, Finset.smul_sum]
  have ht := htest (s • D.a + t • D.b) (by
    intro σ hσ
    rw [ha]
    have hs : Step3Symmetrizer (assemblyCombination T c) σ := by rwa [hM]
    simpa only [hE] using hr σ hs)
  rcases ht with ⟨d, hd⟩ | ⟨d, hd⟩
  · left
    apply FixedRepeated.orbit_le_two_of_complement_eigenline hT D s t hn eR 0 d
    · simpa only [hM, zero_smul] using heR
    · simpa only [ha] using hd
  · right
    apply left_orbit_of_complement_eigenline hT D s t hn eL 0 d
    · simpa only [hM, zero_smul] using heL
    · simpa only [ha] using hd

/-- At the simple restriction root of `3+1`, the fixed-member data give a
right orbit or an explicitly transposed left orbit of dimension at most two. -/
theorem simple_fixed_orbit31 {T c ω} (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell) (hc : ell c = 0)
    (D : Step3RestrictedData T c ω) (θ : ℂ)
    (hM : assemblyCombination T c = jordan31 θ) (hE : D.E = step3J4Hyperplane)
    (hfixed : Step3FixedMember D) :
    Module.finrank ℂ (step3Orbit T (Pi.single 0 1)) ≤ 2 ∨
      Module.finrank ℂ (step3Orbit (fun i ↦ (T i).transpose) (Pi.single 2 1)) ≤ 2 := by
  apply orbit_alternative_of_fixed_test hT D (jordan31 θ) step3J4Hyperplane
    (Pi.single 0 1) (Pi.single 2 1) hM hE
  · rw [mulVec_single_one]
    ext i
    cases i using fin4_rec <;> rfl
  · rw [vecMul_single_one]
    ext i
    cases i using fin4_rec <;> rfl
  · intro a h
    exact simple_fixed_eigenline31 T hT ell hf c a hc θ hM h
  · exact hfixed

/-- The simple restriction roots of `2+1+1` have the same orbit alternative.
The two simple roots can be put in this order by exchanging their coordinates. -/
theorem simple_fixed_orbit211 {T c ω} (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell) (hc : ell c = 0)
    (D : Step3RestrictedData T c ω) (ν θ : ℂ) (hν : ν ≠ 0) (hθ : θ ≠ 0)
    (hM : assemblyCombination T c = jordan211 ν θ) (hE : D.E = step3J4Hyperplane)
    (hfixed : Step3FixedMember D) :
    Module.finrank ℂ (step3Orbit T (Pi.single 0 1)) ≤ 2 ∨
      Module.finrank ℂ (step3Orbit (fun i ↦ (T i).transpose) (Pi.single 1 1)) ≤ 2 := by
  apply orbit_alternative_of_fixed_test hT D (jordan211 ν θ) step3J4Hyperplane
    (Pi.single 0 1) (Pi.single 1 1) hM hE
  · rw [mulVec_single_one]
    ext i
    cases i using fin4_rec <;> rfl
  · rw [vecMul_single_one]
    ext i
    cases i using fin4_rec <;> rfl
  · intro a h
    exact simple_fixed_eigenline211 T hT ell hf c a hc ν θ hν hθ hM h
  · exact hfixed

end Maxrank444.FixedRepeatedBlocks
