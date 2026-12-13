module

public import Maxrank444.Closure.Step3Geometry

/-!
# Exact persistence tests for the fixed-member branch

These calculations implement parts of §2.2 of
`docs/research/step3_final_closure.md`, including the simple-root Schur
test singled out in §2 of `step3_audit.md`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.FixedRepeated

open scoped BigOperators
open Polynomial

@[elab_as_elim]
private lemma fin2_rec {motive : Fin 2 → Prop} (h0 : motive 0) (h1 : motive 1) : ∀ i, motive i := by
  rintro ⟨_ | _ | n, hn⟩; exacts [h0, h1, by omega]

@[elab_as_elim]
private lemma fin4_rec {motive : Fin 4 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2)
    (h3 : motive 3) : ∀ i, motive i := by
  rintro ⟨_ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, by omega]

private lemma det_fin4_col0_outer {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R)
    (h10 : M 1 0 = 0) (h20 : M 2 0 = 0) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 3 2 * M 2 3 - M 2 1 * M 1 2 * M 3 3 +
        M 2 1 * M 3 2 * M 1 3 + M 3 1 * M 1 2 * M 2 3 - M 3 1 * M 2 2 * M 1 3) +
      (-M 3 0) * (M 0 1 * M 1 2 * M 2 3 - M 0 1 * M 2 2 * M 1 3 - M 1 1 * M 0 2 * M 2 3 +
        M 1 1 * M 2 2 * M 0 3 + M 2 1 * M 0 2 * M 1 3 - M 2 1 * M 1 2 * M 0 3) := by
  rw [← Matrix.det_transpose, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, h10, h20,
    show (-1 : R) ^ 3 = -1 by ring]

private lemma det_fin4_col0_two {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R)
    (h20 : M 2 0 = 0) (h30 : M 3 0 = 0) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 3 2 * M 2 3 - M 2 1 * M 1 2 * M 3 3 +
        M 2 1 * M 3 2 * M 1 3 + M 3 1 * M 1 2 * M 2 3 - M 3 1 * M 2 2 * M 1 3) +
      (-M 1 0) * (M 0 1 * M 2 2 * M 3 3 - M 0 1 * M 3 2 * M 2 3 - M 2 1 * M 0 2 * M 3 3 +
        M 2 1 * M 3 2 * M 0 3 + M 3 1 * M 0 2 * M 2 3 - M 3 1 * M 2 2 * M 0 3) := by
  rw [← Matrix.det_transpose, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, h20, h30]

private lemma charmatrix_diag (M : AssemblyMatrix) (i : Fin 4) :
    M.charmatrix i i = X - C (M i i) := by
  simp [Matrix.charmatrix]

private lemma charmatrix_off (M : AssemblyMatrix) {i j : Fin 4} (h : i ≠ j) :
    M.charmatrix i j = -C (M i j) := by
  simp [Matrix.charmatrix, Matrix.diagonal_apply_ne _ h]

private lemma charmatrix_off_zero (M : AssemblyMatrix) {i j : Fin 4} (h : i ≠ j) (h0 : M i j = 0) :
    M.charmatrix i j = 0 := by
  rw [charmatrix_off M h, h0, map_zero, neg_zero]

private lemma mulVec_single_one (M : AssemblyMatrix) (k : Fin 4) :
    M.mulVec (Pi.single k 1) = fun i ↦ M i k := by
  ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma vecMul_single_one (M : AssemblyMatrix) (k : Fin 4) :
    Matrix.vecMul (Pi.single k 1) M = fun j ↦ M k j := by
  ext j; simp [Matrix.vecMul, dotProduct, Pi.single_apply]

private lemma z0 (l t : ℂ) : 0 + t * 0 - l * t * 0 = 0 := by ring
private lemma z1 (l t x : ℂ) : 0 + t * x - l * t * 0 = x * t := by ring
private lemma z2 (l t x : ℂ) : 1 + t * x - l * t * 0 = 1 + x * t := by ring
private lemma z3 (l t x : ℂ) : 0 + t * x - l * t * 1 = (x - l) * t := by ring

/-- The normalized identity slice evaluates to the identity matrix. -/
theorem identity_combination (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1) :
    assemblyCombination T (Pi.single 0 1) = 1 := by
  simp [assemblyCombination, Pi.single_apply, hT]

/-- Subtracting the selected eigenvalue puts a coefficient vector on its plane. -/
theorem centered_combination (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (c : AssemblyVector) :
    assemblyCombination T (c - ell c • Pi.single 0 1) =
      assemblyCombination T c - ell c • (1 : AssemblyMatrix) := by
  simp [assemblyCombination, sub_smul, Finset.sum_sub_distrib,
    Pi.single_apply, hT]

theorem centered_mem (ell : AssemblyVector →ₗ[ℂ] ℂ)
    (hell : ell (Pi.single 0 1) = 1) (c : AssemblyVector) :
    ell (c - ell c • Pi.single 0 1) = 0 := by
  simp [hell]

/-- The repeated eigenvalue persists exactly at every specialization, including
singular or nongeneral members. The remaining factor is displayed explicitly. -/
theorem charpoly_factor (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (c : AssemblyVector) :
    ∃ q : Polynomial ℂ,
      (assemblyCombination T c).charpoly = (X - C (ell c)) ^ 2 * q := by
  obtain ⟨hell, Q, hQ⟩ := hf
  let v : Fin 4 → Polynomial ℂ := fun i ↦
    X * C ((Pi.single 0 1 : AssemblyVector) i) - C (c i)
  let q : Polynomial ℂ := ∑ i, v i * ∑ j, C (Q i j) * v j
  refine ⟨q, Polynomial.funext (fun t ↦ ?_)⟩
  have hv (i : Fin 4) :
      (v i).eval t = (t • (Pi.single 0 1 : AssemblyVector) - c) i := by
    simp only [v, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have he : assemblyCombination T (t • Pi.single 0 1 - c) =
      Matrix.scalar (Fin 4) t - assemblyCombination T c := by
    have hi := identity_combination T hT
    have hm : assemblyCombination T (t • Pi.single 0 1 - c) =
        t • assemblyCombination T (Pi.single 0 1) - assemblyCombination T c := by
      simp [assemblyCombination, sub_smul, Finset.sum_sub_distrib, Pi.single_apply]
    rw [hm, hi]
    congr 1
    ext i j
    simp [Matrix.scalar, Matrix.one_apply, Matrix.diagonal_apply]
  rw [Matrix.eval_charpoly, ← he, hQ]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, map_sub, map_smul, hell, smul_eq_mul, mul_one]
  congr 1
  simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, hv, dotProduct, Matrix.mulVec]

/-- Both the characteristic polynomial and its first derivative vanish at the
selected repeated eigenvalue. No formal or convergent root choice is involved. -/
theorem repeated_root (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (c : AssemblyVector) :
    (assemblyCombination T c).charpoly.eval (ell c) = 0 ∧
      (assemblyCombination T c).charpoly.derivative.eval (ell c) = 0 := by
  obtain ⟨q, hq⟩ := charpoly_factor T hT ell hf c
  rw [hq]
  simp [Polynomial.derivative_mul, Polynomial.derivative_pow]

/-- The length-three Schur determinant, with all coupling entries retained.
This identity works over a polynomial ring as well as over the base field. -/
theorem schur_three_det {R : Type*} [CommRing R]
    (δ ε u b : R) (p r : Fin 3 → R) :
    (Matrix.det !![δ, -u, -b, -p 0;
      0, δ, -u, -p 1; 0, 0, δ, -p 2; -r 0, -r 1, -r 2, ε]) =
      ε * δ ^ 3 - δ ^ 2 * (p 0 * r 0 + p 1 * r 1 + p 2 * r 2) -
        δ * u * (p 1 * r 0 + p 2 * r 1) - (u ^ 2 + δ * b) * p 2 * r 0 := by
  rw [det_fin4_col0_outer _ rfl rfl]
  change δ * (δ * δ * ε - δ * (-r 2) * (-p 2) - 0 * (-u) * ε +
      0 * (-r 2) * (-p 1) + (-r 1) * (-u) * (-p 2) - (-r 1) * δ * (-p 1)) +
    (-(-r 0)) * ((-u) * (-u) * (-p 2) - (-u) * δ * (-p 1) - δ * (-b) * (-p 2) +
      δ * δ * (-p 0) + 0 * (-b) * (-p 1) - 0 * (-u) * (-p 0)) = _
  simp only [zero_mul, add_zero, sub_zero, neg_neg]
  ring

/-- Extract a limiting constant purely algebraically, without limits or series. -/
theorem constant_of_double_vanishing (q : Polynomial ℂ)
    (h : ∀ t : ℂ, t ^ 2 * q.eval t = 0) : q.eval 0 = 0 := by
  have hp : X ^ 2 * q = 0 := by
    apply Polynomial.funext
    intro t
    simpa only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_zero] using h t
  have hq : q = 0 := (mul_eq_zero.mp hp).resolve_left (pow_ne_zero 2 X_ne_zero)
  simp [hq]

/-- The simple-root Schur test for a length-three repeated block. The spectral
parameter may have any linear velocity `l`; it need not be assumed to equal `d`.
This is the degree-two obstruction in the audit, before division by a unit. -/
theorem simple_three_test (θ d a b s l : ℂ) (p r : Fin 3 → ℂ)
    (h : ∀ t : ℂ, Matrix.det
      !![(l - d) * t, -(1 + a * t), -b * t, -p 0 * t;
        0, (l - d) * t, -(1 + a * t), -p 1 * t;
        0, 0, (l - d) * t, -p 2 * t;
        -r 0 * t, -r 1 * t, -r 2 * t, (l - s) * t - θ] = 0) :
    r 0 * p 2 = 0 := by
  let q : Polynomial ℂ :=
    X * C ((l - d) ^ 3) * (C (l - s) * X - C θ) -
      X ^ 2 * C ((l - d) ^ 2 * (p 0 * r 0 + p 1 * r 1 + p 2 * r 2)) -
      X * C (l - d) * (1 + C a * X) * C (p 1 * r 0 + p 2 * r 1) -
      ((1 + C a * X) ^ 2 + X ^ 2 * C ((l - d) * b)) * C (p 2 * r 0)
  have he (t : ℂ) : t ^ 2 * q.eval t = 0 := by
    have hh := h t
    have hd := schur_three_det ((l - d) * t) ((l - s) * t - θ)
      (1 + a * t) (b * t) (fun i ↦ p i * t) (fun i ↦ r i * t)
    simp only [neg_mul] at hh
    rw [hd] at hh
    simp only [q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one]
    have h0 : p 0 * t * (r 0 * t) + p 1 * t * (r 1 * t) + p 2 * t * (r 2 * t) =
        t ^ 2 * (p 0 * r 0 + p 1 * r 1 + p 2 * r 2) := by ring
    have h1 : p 1 * t * (r 0 * t) + p 2 * t * (r 1 * t) =
        t ^ 2 * (p 1 * r 0 + p 2 * r 1) := by ring
    have h2 (x : ℂ) : x * (p 2 * t) * (r 0 * t) = x * (t ^ 2 * (p 2 * r 0)) := by ring
    rw [h0, h1, h2] at hh
    generalize l - d = ld, (l - s) * t - θ = ls, 1 + a * t = u,
      p 0 * r 0 + p 1 * r 1 + p 2 * r 2 = pr0, p 1 * r 0 + p 2 * r 1 = pr1,
      p 2 * r 0 = pr2 at hh ⊢
    linear_combination hh
  have hz := constant_of_double_vanishing q he
  have hz' : p 2 * r 0 = 0 := by simpa [q] using hz
  simpa only [mul_comm] using hz'

/-- The length-two Schur determinant. The third diagonal entry is the other
simple block; its coupling to the selected simple block is also retained. -/
theorem schur_two_det {R : Type*} [CommRing R]
    (δ ε ζ u q s : R) (p r : Fin 2 → R) :
    (Matrix.det !![δ, -u, 0, -p 0;
      0, δ, 0, -p 1; 0, 0, ε, -q; -r 0, -r 1, -s, ζ]) =
      δ ^ 2 * (ε * ζ - q * s) -
        ε * (δ * (p 0 * r 0 + p 1 * r 1) + u * p 1 * r 0) := by
  rw [det_fin4_col0_outer _ rfl rfl]
  change δ * (δ * ε * ζ - δ * (-s) * (-q) - 0 * 0 * ζ +
      0 * (-s) * (-p 1) + (-r 1) * 0 * (-q) - (-r 1) * ε * (-p 1)) +
    (-(-r 0)) * ((-u) * 0 * (-q) - (-u) * ε * (-p 1) - δ * 0 * (-q) +
      δ * ε * (-p 0) + 0 * 0 * (-p 1) - 0 * 0 * (-p 0)) = _
  simp only [zero_mul, mul_zero, add_zero, sub_zero, neg_neg]
  ring

/-- Characteristic polynomial of the complete simple-root arrow form for a
length-two block. This does not discard the other simple-block coupling. -/
theorem simple_two_charpoly (d e f u q s : ℂ) (p r : Fin 2 → ℂ) :
    ( !![d, u, 0, p 0; 0, d, 0, p 1; 0, 0, e, q;
        r 0, r 1, s, f] : AssemblyMatrix).charpoly =
      (X - C d) ^ 2 * ((X - C e) * (X - C f) - C q * C s) -
        (X - C e) * ((X - C d) * (C (p 0) * C (r 0) + C (p 1) * C (r 1)) +
          C u * C (p 1) * C (r 0)) := by
  change Matrix.det (Matrix.charmatrix _) = _
  convert schur_two_det (X - C d) (X - C e) (X - C f) (C u) (C q) (C s)
    (fun i ↦ C (p i)) (fun i ↦ C (r i)) using 1
  congr 1
  apply Matrix.ext
  intro i j
  cases i using fin4_rec <;> cases j using fin4_rec
  · exact charmatrix_diag _ 0
  · exact charmatrix_off _ (by decide)
  · exact charmatrix_off_zero _ (by decide) rfl
  · exact charmatrix_off _ (by decide)
  · exact charmatrix_off_zero _ (by decide) rfl
  · exact charmatrix_diag _ 1
  · exact charmatrix_off_zero _ (by decide) rfl
  · exact charmatrix_off _ (by decide)
  · exact charmatrix_off_zero _ (by decide) rfl
  · exact charmatrix_off_zero _ (by decide) rfl
  · exact charmatrix_diag _ 2
  · exact charmatrix_off _ (by decide)
  · exact charmatrix_off _ (by decide)
  · exact charmatrix_off _ (by decide)
  · exact charmatrix_off _ (by decide)
  · exact charmatrix_diag _ 3

/-- Differentiating the displayed determinant gives the velocity test without
assuming a formal root expansion. -/
theorem simple_two_derivative (d e f u q s : ℂ) (p r : Fin 2 → ℂ) (z : ℂ) :
    ( !![d, u, 0, p 0; 0, d, 0, p 1; 0, 0, e, q;
        r 0, r 1, s, f] : AssemblyMatrix).charpoly.derivative.eval z =
      2 * (z - d) * ((z - e) * (z - f) - q * s) +
        (z - d) ^ 2 * ((z - e) + (z - f)) -
        ((z - d) * (p 0 * r 0 + p 1 * r 1) + u * p 1 * r 0) -
        (z - e) * (p 0 * r 0 + p 1 * r 1) := by
  rw [simple_two_charpoly]
  simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_pow,
    Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C,
    Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C,
    Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
    mul_zero, zero_mul, add_zero, sub_zero, one_mul, mul_one]
  generalize z - d = xd, z - e = xe, z - f = xf, p 0 * r 0 + p 1 * r 1 = pr
  ring

/-- The length-two simple-root test, including the first-order velocity
calculation. Both hypotheses are consequences of `repeated_root`. -/
theorem simple_two_test (ν θ d e f a q s l : ℂ) (p r : Fin 2 → ℂ)
    (hν : ν ≠ 0) (hθ : θ ≠ 0)
    (h : ∀ t : ℂ,
      let B : AssemblyMatrix :=
        !![d * t, 1 + a * t, 0, p 0 * t;
          0, d * t, 0, p 1 * t;
          0, 0, ν + e * t, q * t;
          r 0 * t, r 1 * t, s * t, θ + f * t]
      B.charpoly.eval (l * t) = 0 ∧ B.charpoly.derivative.eval (l * t) = 0) :
    l = d ∧ r 0 * p 1 = 0 := by
  let ε : Polynomial ℂ := -C ν + C (l - e) * X
  let ζ : Polynomial ℂ := -C θ + C (l - f) * X
  let v := p 0 * r 0 + p 1 * r 1
  let w := p 1 * r 0
  let D : Polynomial ℂ :=
    2 * C (l - d) * (ε * ζ - C (q * s) * X ^ 2) +
      C ((l - d) ^ 2) * X * (ε + ζ) -
      X * (C (l - d) * X * C v + (1 + C a * X) * C w) - ε * X * C v
  have hD (t : ℂ) : t ^ 2 * D.eval t = 0 := by
    have hd := (simple_two_derivative (d * t) (ν + e * t) (θ + f * t)
      (1 + a * t) (q * t) (s * t) (fun i ↦ p i * t) (fun i ↦ r i * t)
      (l * t)).symm.trans (h t).2
    simp only [D, ε, ζ, v, w, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_neg,
      Polynomial.eval_one]
    have h1 : l * t - d * t = (l - d) * t := by ring
    have h2 : l * t - (ν + e * t) = -ν + (l - e) * t := by ring
    have h3 : l * t - (θ + f * t) = -θ + (l - f) * t := by ring
    have h4 : p 0 * t * (r 0 * t) + p 1 * t * (r 1 * t) = t ^ 2 * (p 0 * r 0 + p 1 * r 1) := by ring
    have h5 : (1 + a * t) * (p 1 * t) * (r 0 * t) = t ^ 2 * ((1 + a * t) * (p 1 * r 0)) := by ring
    have h6 : q * t * (s * t) = q * s * t ^ 2 := by ring
    rw [h1, h2, h3, h4, h5, h6] at hd
    generalize l - d = ld, -ν + (l - e) * t = ee, -θ + (l - f) * t = zz,
      q * s = qs, 1 + a * t = u, p 0 * r 0 + p 1 * r 1 = vv, p 1 * r 0 = ww at hd ⊢
    linear_combination t * hd
  have hz := constant_of_double_vanishing D hD
  have hl : l = d := by
    have hlinear : (l - d) * (2 * ν * θ) = 0 := by
      simpa [D, ε, ζ] using hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hlinear).resolve_right
      (mul_ne_zero (mul_ne_zero (by norm_num) hν) hθ))
  refine ⟨hl, ?_⟩
  let Q : Polynomial ℂ := ε * (1 + C a * X) * C w
  have hQ (t : ℂ) : t ^ 2 * Q.eval t = 0 := by
    have hv := (h t).1
    rw [simple_two_charpoly (d * t) (ν + e * t) (θ + f * t)
      (1 + a * t) (q * t) (s * t) (fun i ↦ p i * t) (fun i ↦ r i * t)] at hv
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, hl,
      sub_self, zero_pow two_ne_zero, zero_mul, zero_add, zero_sub, neg_eq_zero] at hv
    simp only [Q, ε, w, hl, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    have h2 : d * t - (ν + e * t) = -ν + (d - e) * t := by ring
    rw [h2] at hv
    generalize -ν + (d - e) * t = ee, 1 + a * t = u at hv ⊢
    linear_combination hv
  have hzQ := constant_of_double_vanishing Q hQ
  have hprod : ν * (p 1 * r 0) = 0 := by
    simpa [Q, ε, w] using hzQ
  have hw := (mul_eq_zero.mp hprod).resolve_left hν
  simpa only [mul_comm] using hw

/-- The Hessenberg determinant needed for the length-four fixed family. -/
theorem hessenberg_det {R : Type*} [CommRing R]
    (a b d k u v w f g h : R) :
    (Matrix.det !![a, u, f, h; k, b, v, g; 0, k, b, w; 0, 0, k, d]) =
      a * b ^ 2 * d - a * b * w * k - a * v * k * d + a * g * k ^ 2 -
        u * k * b * d + u * w * k ^ 2 + f * k ^ 2 * d - h * k ^ 3 := by
  rw [det_fin4_col0_two _ rfl rfl]
  change a * (b * b * d - b * k * w - k * v * d + k * k * g + 0 * v * w - 0 * b * g) +
    (-k) * (u * b * d - u * k * w - k * f * d + k * k * h + 0 * f * w - 0 * b * h) = _
  simp only [zero_mul, add_zero, sub_zero]
  ring

private lemma j4_shift_matrix (v : AssemblyVector) (w : Fin 3 → ℂ) (h₀ h₁ k l t : ℂ) :
    step3J4 + t • step3J4FixedFamily v w h₀ h₁ k - (l * t) • 1 =
      !![(v 0 - l) * t, 1 + v 1 * t, v 2 * t, v 3 * t;
        k * t, (h₀ - l) * t, 1 + h₁ * t, w 0 * t;
        0, k * t, (h₀ - l) * t, 1 + w 1 * t;
        0, 0, k * t, (w 2 - l) * t] := by
  ext i j
  cases i using fin4_rec <;> cases j using fin4_rec
  · exact z3 l t (v 0)
  · exact z2 l t (v 1)
  · exact z1 l t (v 2)
  · exact z1 l t (v 3)
  · exact z1 l t k
  · exact z3 l t h₀
  · exact z2 l t h₁
  · exact z1 l t (w 0)
  · exact z0 l t
  · exact z1 l t k
  · exact z3 l t h₀
  · exact z2 l t (w 1)
  · exact z0 l t
  · exact z0 l t
  · exact z1 l t k
  · exact z3 l t (w 2)

/-- Exact persistence eliminates the backward shift in the length-four fixed
family. The coefficient of degree two is `k²`, so a trace assumption is unnecessary. -/
theorem j4_backwardShift_test (v : AssemblyVector) (w : Fin 3 → ℂ)
    (h₀ h₁ k l : ℂ)
    (h : ∀ t : ℂ,
      (step3J4 + t • step3J4FixedFamily v w h₀ h₁ k - (l * t) • 1).det = 0) :
    k = 0 := by
  let V : Polynomial ℂ := C (v 0 - l)
  let H : Polynomial ℂ := C (h₀ - l)
  let W : Polynomial ℂ := C (w 2 - l)
  let U : Polynomial ℂ := 1 + C (v 1) * X
  let S : Polynomial ℂ := 1 + C h₁ * X
  let Z : Polynomial ℂ := 1 + C (w 1) * X
  let q : Polynomial ℂ :=
    X ^ 2 * V * H ^ 2 * W - X * V * H * Z * C k - X * V * S * C k * W +
      X ^ 2 * V * C (w 0) * C k ^ 2 - X * U * C k * H * W + U * Z * C k ^ 2 +
      X ^ 2 * C (v 2) * C k ^ 2 * W - X ^ 2 * C (v 3) * C k ^ 3
  have he (t : ℂ) : t ^ 2 * q.eval t = 0 := by
    have hh := h t
    rw [j4_shift_matrix, hessenberg_det] at hh
    simp only [q, V, H, W, U, S, Z, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one]
    generalize v 0 - l = v0, h₀ - l = hh0, w 2 - l = w2,
      1 + v 1 * t = u, 1 + h₁ * t = s, 1 + w 1 * t = z at hh ⊢
    linear_combination hh
  have hz := constant_of_double_vanishing q he
  exact sq_eq_zero_iff.mp (by simpa [q, V, H, W, U, S, Z] using hz)

/-- On any line based in the repeated plane the selected eigenvalue is exactly
linear, and both equations used by the Schur tests hold for every parameter. -/
theorem line_persistence (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (c a : AssemblyVector) (hc : ell c = 0) (t : ℂ) :
    (assemblyCombination T c + t • assemblyCombination T a).charpoly.eval (ell a * t) = 0 ∧
      (assemblyCombination T c + t • assemblyCombination T a).charpoly.derivative.eval
        (ell a * t) = 0 := by
  have he : assemblyCombination T (c + t • a) =
      assemblyCombination T c + t • assemblyCombination T a := by
    simp only [assemblyCombination, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
  have hl : ell (c + t • a) = ell a * t := by simp [hc, mul_comm]
  simpa only [he, hl] using repeated_root T hT ell hf (c + t • a)

/-- The determinant vanishes identically on the centered line, in the sign
convention used by the length-four fixed-family calculation. -/
theorem centered_line_persistence (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (c a : AssemblyVector) (hc : ell c = 0) (t : ℂ) :
    (assemblyCombination T c + t • assemblyCombination T a - (ell a * t) • 1).det = 0 := by
  have hr := (line_persistence T hT ell hf c a hc t).1
  rw [Matrix.eval_charpoly] at hr
  have hs : Matrix.scalar (Fin 4) (ell a * t) =
      (ell a * t) • (1 : AssemblyMatrix) := by
    ext i j
    simp [Matrix.scalar, Matrix.one_apply, Matrix.diagonal_apply]
  rw [hs, ← neg_sub (assemblyCombination T c + t • assemblyCombination T a),
    Matrix.det_neg] at hr
  norm_num at hr
  exact hr

/-- The backward-shift elimination follows from the actual repeated factor,
with no separate trace or cluster-persistence hypothesis. -/
theorem j4_backwardShift_of_repeated_factor (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (c a : AssemblyVector) (hc : ell c = 0) (hM : assemblyCombination T c = step3J4)
    (v : AssemblyVector) (w : Fin 3 → ℂ) (h₀ h₁ k : ℂ)
    (hA : assemblyCombination T a = step3J4FixedFamily v w h₀ h₁ k) : k = 0 := by
  apply j4_backwardShift_test v w h₀ h₁ k (ell a)
  intro t
  simpa only [hM, hA] using centered_line_persistence T hT ell hf c a hc t

/-- The two independent centered members supplied by the fixed-member argument
give the required orbit bound by rank-nullity. -/
theorem orbit_le_two_of_independent_null_pair (T : Tensor3 ℂ 4 4 4)
    (e b c : AssemblyVector) (hbc : LinearIndependent ℂ ![b, c])
    (hb : (assemblyCombination T b).mulVec e = 0)
    (hc : (assemblyCombination T c).mulVec e = 0) :
    Module.finrank ℂ (step3Orbit T e) ≤ 2 := by
  let f := step3Evaluation T e
  have hs : Submodule.span ℂ (Set.range ![b, c]) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    cases i using fin2_rec
    · exact hb
    · exact hc
  have hd : 2 ≤ Module.finrank ℂ (LinearMap.ker f) := by
    have hm := Submodule.finrank_mono hs
    simpa only [finrank_span_eq_card hbc, Fintype.card_fin] using hm
  have horbit : step3Orbit T e = LinearMap.range f := by
    exact Submodule.span_eq (LinearMap.range f)
  have hr := f.finrank_range_add_finrank_ker
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hr
  rw [horbit]
  omega

/-- In type `J₄`, uniform vanishing of the restriction and the repeated factor
already imply preservation of both specified eigenlines. -/
theorem j4_fixed_eigenlines (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (c a : AssemblyVector) (hc : ell c = 0) (hM : assemblyCombination T c = step3J4)
    (hfixed : ∀ σ, Step3Symmetrizer step3J4 σ →
      step3Restriction step3J4Hyperplane σ (assemblyCombination T a) = 0) :
    ∃ dR dL : ℂ,
      (assemblyCombination T a).mulVec (Pi.single 0 1) = dR • Pi.single 0 1 ∧
        Matrix.vecMul (Pi.single 3 1) (assemblyCombination T a) = dL • Pi.single 3 1 := by
  obtain ⟨v, w, h₀, h₁, k, hA⟩ := (step3J4_fixed_family_iff _).mp hfixed
  have hk := j4_backwardShift_of_repeated_factor T hT ell hf c a hc hM v w h₀ h₁ k hA
  refine ⟨v 0, w 2, ?_, ?_⟩
  · rw [hA, hk, mulVec_single_one]
    ext i
    cases i using fin4_rec <;> simp [step3J4FixedFamily]
  · rw [hA, hk, vecMul_single_one]
    ext i
    cases i using fin4_rec <;> simp [step3J4FixedFamily]

/-- The matrix complement frame also gives an independent coefficient frame.
Only the normalized identity slice is needed for this implication. -/
theorem restricted_coefficient_frame {T c ω} (hT : T 0 = 1)
    (D : Step3RestrictedData T c ω) :
    LinearIndependent ℂ ![Pi.single 0 1, c, D.a, D.b] := by
  let C : AssemblyVector →ₗ[ℂ] AssemblyMatrix :=
    { toFun := assemblyCombination T
      map_add' x y := by simp [assemblyCombination, add_smul, Finset.sum_add_distrib]
      map_smul' a x := by simp [assemblyCombination, mul_smul, Finset.smul_sum] }
  have he : C ∘ ![Pi.single 0 1, c, D.a, D.b] =
      ![1, assemblyCombination T c, assemblyCombination T D.a, assemblyCombination T D.b] := by
    funext i
    cases i using fin4_rec
    · exact identity_combination T hT
    · rfl
    · rfl
    · rfl
  apply LinearIndependent.of_comp C
  rw [he]
  exact D.frame

/-- A nontrivial member of the complementary pencil stays independent of the
cyclic member after both have been centered on an eigenline. -/
theorem centered_pair_independent (e c a b : AssemblyVector)
    (hframe : LinearIndependent ℂ ![e, c, a, b]) (θ d s t : ℂ)
    (hn : s ≠ 0 ∨ t ≠ 0) :
    LinearIndependent ℂ ![c - θ • e, s • a + t • b - d • e] := by
  apply Fintype.linearIndependent_iff.mpr
  intro f hf i
  have hsum : ∑ j : Fin 4,
      ![-(f 0 * θ + f 1 * d), f 0, f 1 * s, f 1 * t] j • ![e, c, a, b] j = 0 := by
    ext n
    have hh := congrFun hf n
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hh
    rw [Finset.sum_apply, Fin.sum_univ_four]
    change -(f 0 * θ + f 1 * d) * e n + f 0 * c n + (f 1 * s) * a n + (f 1 * t) * b n = 0
    linear_combination hh
  have hz := Fintype.linearIndependent_iff.mp hframe _ hsum
  have hf0 : f 0 = 0 := by simpa using hz 1
  have hf1 : f 1 = 0 := by
    rcases hn with hs | ht
    · exact (mul_eq_zero.mp (by simpa using hz 2 : f 1 * s = 0)).resolve_right hs
    · exact (mul_eq_zero.mp (by simpa using hz 3 : f 1 * t = 0)).resolve_right ht
  cases i using fin2_rec
  · exact hf0
  · exact hf1

/-- Sharing a right eigenline with one nontrivial complementary pencil member
is sufficient for the pointwise orbit bound in §2.2. -/
theorem orbit_le_two_of_complement_eigenline {T c ω} (hT : T 0 = 1)
    (D : Step3RestrictedData T c ω) (s t : ℂ) (hn : s ≠ 0 ∨ t ≠ 0)
    (e : AssemblyVector) (θ d : ℂ)
    (hM : (assemblyCombination T c).mulVec e = θ • e)
    (hA : (s • assemblyCombination T D.a + t • assemblyCombination T D.b).mulVec e =
      d • e) : Module.finrank ℂ (step3Orbit T e) ≤ 2 := by
  have hi : step3Evaluation T e (Pi.single 0 1) = e := by
    change (assemblyCombination T (Pi.single 0 1)).mulVec e = e
    rw [identity_combination T hT, Matrix.one_mulVec]
  have ha : s • step3Evaluation T e D.a + t • step3Evaluation T e D.b = d • e := by
    change s • (assemblyCombination T D.a).mulVec e +
      t • (assemblyCombination T D.b).mulVec e = d • e
    simpa only [Matrix.add_mulVec, Matrix.smul_mulVec] using hA
  apply orbit_le_two_of_independent_null_pair T e _ _
    (centered_pair_independent _ _ _ _ (restricted_coefficient_frame hT D) θ d s t hn)
  · change step3Evaluation T e (c - θ • Pi.single 0 1) = 0
    rw [map_sub, map_smul, hi]
    change (assemblyCombination T c).mulVec e - θ • e = 0
    rw [hM, sub_self]
  · change step3Evaluation T e (s • D.a + t • D.b - d • Pi.single 0 1) = 0
    rw [map_sub, map_add, map_smul, map_smul, map_smul, hi, ha, sub_self]

/-- The normalized length-four fixed-member branch already supplies the
pointwise orbit conclusion, using the actual complement frame and repeated factor. -/
theorem j4_fixed_orbit {T c ω} (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell) (hc : ell c = 0)
    (D : Step3RestrictedData T c ω) (hM : assemblyCombination T c = step3J4)
    (hE : D.E = step3J4Hyperplane) (hfixed : Step3FixedMember D) :
    Module.finrank ℂ (step3Orbit T (Pi.single 0 1)) ≤ 2 := by
  obtain ⟨s, t, hn, hrestriction⟩ := step3_fixed_member_restriction D hfixed
  have ha : assemblyCombination T (s • D.a + t • D.b) =
      s • assemblyCombination T D.a + t • assemblyCombination T D.b := by
    simp [assemblyCombination, add_smul, Finset.sum_add_distrib,
      mul_smul, Finset.smul_sum]
  have hrestriction' : ∀ σ, Step3Symmetrizer step3J4 σ →
      step3Restriction step3J4Hyperplane σ
        (assemblyCombination T (s • D.a + t • D.b)) = 0 := by
    intro σ hσ
    rw [ha]
    have hs : Step3Symmetrizer (assemblyCombination T c) σ := by rwa [hM]
    simpa only [hE] using hrestriction σ hs
  obtain ⟨dR, dL, hR, _⟩ :=
    j4_fixed_eigenlines T hT ell hf c (s • D.a + t • D.b) hc hM hrestriction'
  apply orbit_le_two_of_complement_eigenline hT D s t hn (Pi.single 0 1) 0 dR
  · rw [hM, mulVec_single_one, zero_smul]
    ext i
    cases i using fin4_rec <;> rfl
  · simpa only [ha] using hR

end Maxrank444.FixedRepeated
