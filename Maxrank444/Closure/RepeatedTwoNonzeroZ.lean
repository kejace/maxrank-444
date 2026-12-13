module

public import Maxrank444.Closure.Step3Repeated

/-!
# The nonzero z coefficient in the two-row repeated-plane case

The algebraic specialization of §3.1 of `docs/research/step3_final_closure.md`.
All helper names are confined to `RepeatedTwoNonzeroZ`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.RepeatedTwoNonzeroZ

open scoped BigOperators Polynomial
open Polynomial

@[elab_as_elim]
private lemma fin2_rec {motive : Fin 2 → Prop} (h0 : motive 0) (h1 : motive 1) : ∀ i, motive i := by
  rintro ⟨_ | _ | n, hn⟩; exacts [h0, h1, by omega]

@[elab_as_elim]
private lemma fin3_rec {motive : Fin 3 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2) :
    ∀ i, motive i := by
  rintro ⟨_ | _ | _ | n, hn⟩; exacts [h0, h1, h2, by omega]

@[elab_as_elim]
private lemma fin4_rec {motive : Fin 4 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2)
    (h3 : motive 3) : ∀ i, motive i := by
  rintro ⟨_ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, by omega]

private lemma dot_vec2_comm {K : Type*} [CommRing K] (u : Fin 2 → K) (ξ η : K) :
    u ⬝ᵥ ![ξ, η] = ξ * (u ⬝ᵥ ![1, 0]) + η * (u ⬝ᵥ ![0, 1]) := by
  have hv : (![ξ, η] : Fin 2 → K) = ξ • ![1, 0] + η • ![0, 1] := by
    funext i; cases i using fin2_rec <;> simp
  rw [hv, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]

private lemma dot_inv_smul (e : ℂ) (he : e ≠ 0) (u w : Step3Vector2) :
    u ⬝ᵥ w = e * ((e⁻¹ • u) ⬝ᵥ w) := by
  rw [smul_dotProduct, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ he, one_mul]

private lemma dot_inv_smul_right (e : ℂ) (he : e ≠ 0) (u w : Step3Vector2) :
    u ⬝ᵥ w = ((e⁻¹ • u) ⬝ᵥ w) * e := by
  rw [mul_comm, ← dot_inv_smul e he]

private lemma eval_dot_C (u w : Step3Vector2) (t : ℂ) :
    (evalRingHom t) ((fun j ↦ C (u j)) ⬝ᵥ (fun j ↦ C (w j))) = u ⬝ᵥ w := by
  simp [dotProduct, Fin.sum_univ_two]

private lemma block_split_det (a0 b0 c0 d0 a1 b1 c1 d1 e0 f0 e1 f1 : ℂ) :
    (!![a0, b0, c0, d0;
        a1, b1, c1, d1;
        0,  e0, f0, 0;
        0,  e1, f1, 0] : AssemblyMatrix).det =
      (a0 * d1 - a1 * d0) * (e0 * f1 - e1 * f0) := by
  rw [← Matrix.det_transpose, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.val_zero, pow_zero, one_mul,
    Fin.val_one, pow_one, neg_mul, zero_mul, mul_zero, add_zero]
  simp [Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]
  ring

/-- The coefficient of z squared in the row relation. -/
theorem row_z_zero (P : Fin 3 → Step3Matrix2) (r : Fin 3 → Step3Vector2)
    (ell : Fin 3 → ℂ) (hrel : Step3RepeatedRowRelation P r ell)
    (hz : ell 2 ≠ 0) : r 2 = 0 := by
  have he (j : Fin 2) := hrel ![0, 0, 1] j
  exact funext fun j ↦ (mul_eq_zero.mp (by
    simpa [Fin.sum_univ_succ] using (he j).symm)).resolve_left hz

/-- The mixed z coefficients identify the fixed invertible map. -/
theorem mixed_z (P : Fin 3 → Step3Matrix2) (r : Fin 3 → Step3Vector2)
    (ell : Fin 3 → ℂ) (hrel : Step3RepeatedRowRelation P r ell)
    (hz : ell 2 ≠ 0) (i j : Fin 2) : P 2 i j = ell 2 * r i.castSucc j := by
  have hr := row_z_zero P r ell hrel hz
  have h0 := hrel ![1, 0, 0] j
  have h1 := hrel ![0, 1, 0] j
  have h0z := hrel ![1, 0, 1] j
  have h1z := hrel ![0, 1, 1] j
  simp [Fin.sum_univ_succ, hr] at h0 h1 h0z h1z
  cases i using fin2_rec
  · change P 2 0 j = ell 2 * r 0 j
    linear_combination h0z - h0
  · change P 2 1 j = ell 2 * r 1 j
    linear_combination h1z - h1

/-- The two p rows, regarded as a square matrix on U. -/
def rowMatrix (r : Fin 3 → Step3Vector2) : Step3Matrix2 := fun i ↦ r i.castSucc

theorem row_span (r : Fin 3 → Step3Vector2) (hr : r 2 = 0) :
    Submodule.span ℂ (Set.range (rowMatrix r)) =
      Submodule.span ℂ (Set.range r) := by
  apply le_antisymm
  · exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.castSucc, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    cases i using fin3_rec
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
    · simp [hr]

theorem row_det_ne_zero (r : Fin 3 → Step3Vector2) (hr : r 2 = 0)
    (hd : step3RowDimension r = 2) : (rowMatrix r).det ≠ 0 := by
  have hli : LinearIndependent ℂ (rowMatrix r) :=
    linearIndependent_iff_card_eq_finrank_span.mpr (by
      change 2 = Module.finrank ℂ (Submodule.span ℂ (Set.range (rowMatrix r)))
      rw [row_span r hr]
      exact hd.symm)
  exact isUnit_iff_ne_zero.mp ((rowMatrix r).isUnit_iff_isUnit_det.mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hli))

theorem z_det_ne_zero (P : Fin 3 → Step3Matrix2) (r : Fin 3 → Step3Vector2)
    (ell : Fin 3 → ℂ) (hrel : Step3RepeatedRowRelation P r ell)
    (hz : ell 2 ≠ 0) (hd : step3RowDimension r = 2) : (P 2).det ≠ 0 := by
  have he : P 2 = ell 2 • rowMatrix r := funext fun i ↦ funext fun j ↦
    mixed_z P r ell hrel hz i j
  simpa [he, Matrix.det_smul] using
    mul_ne_zero (pow_ne_zero 2 hz) (row_det_ne_zero r (row_z_zero P r ell hrel hz) hd)

/-- The explicit free forms: their determinants have roots ±1 and ±2. -/
def freeA {K : Type*} [CommRing K] (Z : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 2) (Fin 2) K := Z * !![0, 1; 1, 0]

def freeG {K : Type*} [CommRing K] (R : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 2) (Fin 2) K := R * !![0, 1; 4, 0]

/-- Clear the two poles in the scale parameter, one by a row and one by a column.
At t = 0 the residual splits into two regular quadratic pencils. -/
def family {K : Type*} [CommRing K]
    (P : Fin 3 → Matrix (Fin 2) (Fin 2) K)
    (h r : Fin 3 → Fin 2 → K) (a g : Matrix (Fin 2) (Fin 2) K)
    (t : K) (w : Fin 2 → K) : Matrix (Fin 4) (Fin 4) K :=
  !![a 0 ⬝ᵥ w, P 0 0 ⬝ᵥ w, P 1 0 ⬝ᵥ w, P 2 0 ⬝ᵥ w;
     a 1 ⬝ᵥ w, P 0 1 ⬝ᵥ w, P 1 1 ⬝ᵥ w, P 2 1 ⬝ᵥ w;
     t ^ 2 * w 0, g 0 ⬝ᵥ w, g 1 ⬝ᵥ w, t * (h 2 ⬝ᵥ w);
     t * w 1, r 0 ⬝ᵥ w, r 1 ⬝ᵥ w, 0]

private lemma family_row0 {K : Type*} [CommRing K]
    (P : Fin 3 → Matrix (Fin 2) (Fin 2) K)
    (h r : Fin 3 → Fin 2 → K) (a g : Matrix (Fin 2) (Fin 2) K)
    (t : K) (w : Fin 2 → K) :
    family P h r a g t w 0 =
      ![a 0 ⬝ᵥ w, P 0 0 ⬝ᵥ w, P 1 0 ⬝ᵥ w, P 2 0 ⬝ᵥ w] := rfl

private lemma family_row1 {K : Type*} [CommRing K]
    (P : Fin 3 → Matrix (Fin 2) (Fin 2) K)
    (h r : Fin 3 → Fin 2 → K) (a g : Matrix (Fin 2) (Fin 2) K)
    (t : K) (w : Fin 2 → K) :
    family P h r a g t w 1 =
      ![a 1 ⬝ᵥ w, P 0 1 ⬝ᵥ w, P 1 1 ⬝ᵥ w, P 2 1 ⬝ᵥ w] := rfl

private lemma family_row2 {K : Type*} [CommRing K]
    (P : Fin 3 → Matrix (Fin 2) (Fin 2) K)
    (h r : Fin 3 → Fin 2 → K) (a g : Matrix (Fin 2) (Fin 2) K)
    (t : K) (w : Fin 2 → K) :
    family P h r a g t w 2 =
      ![t ^ 2 * w 0, g 0 ⬝ᵥ w, g 1 ⬝ᵥ w, t * (h 2 ⬝ᵥ w)] := rfl

private lemma family_row3 {K : Type*} [CommRing K]
    (P : Fin 3 → Matrix (Fin 2) (Fin 2) K)
    (h r : Fin 3 → Fin 2 → K) (a g : Matrix (Fin 2) (Fin 2) K)
    (t : K) (w : Fin 2 → K) :
    family P h r a g t w 3 =
      ![t * w 1, r 0 ⬝ᵥ w, r 1 ⬝ᵥ w, 0] := rfl

/-- The exact square-free highest quartic in §3.1, including its scalar and sign. -/
theorem limit_quartic (P : Fin 3 → Step3Matrix2) (h r : Fin 3 → Step3Vector2)
    (ξ η : ℂ) :
    (family P h r (freeA (P 2)) (freeG (rowMatrix r)) 0 ![ξ, η]).det =
      (P 2).det * (rowMatrix r).det * (η ^ 2 - ξ ^ 2) * (η ^ 2 - 4 * ξ ^ 2) := by
  have hm : family P h r (freeA (P 2)) (freeG (rowMatrix r)) 0 ![ξ, η] =
      !![freeA (P 2) 0 ⬝ᵥ ![ξ, η], P 0 0 ⬝ᵥ ![ξ, η], P 1 0 ⬝ᵥ ![ξ, η], P 2 0 ⬝ᵥ ![ξ, η];
         freeA (P 2) 1 ⬝ᵥ ![ξ, η], P 0 1 ⬝ᵥ ![ξ, η], P 1 1 ⬝ᵥ ![ξ, η], P 2 1 ⬝ᵥ ![ξ, η];
         0, freeG (rowMatrix r) 0 ⬝ᵥ ![ξ, η], freeG (rowMatrix r) 1 ⬝ᵥ ![ξ, η], 0;
         0, r 0 ⬝ᵥ ![ξ, η], r 1 ⬝ᵥ ![ξ, η], 0] := by
    simp only [family, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
  have h1 : freeA (P 2) 0 ⬝ᵥ ![ξ, η] * (P 2 1 ⬝ᵥ ![ξ, η]) -
      freeA (P 2) 1 ⬝ᵥ ![ξ, η] * (P 2 0 ⬝ᵥ ![ξ, η]) =
      (P 2).det * (η ^ 2 - ξ ^ 2) := by
    simp [freeA, Matrix.mul_apply, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
    ring
  have h2 : freeG (rowMatrix r) 0 ⬝ᵥ ![ξ, η] * (r 1 ⬝ᵥ ![ξ, η]) -
      r 0 ⬝ᵥ ![ξ, η] * (freeG (rowMatrix r) 1 ⬝ᵥ ![ξ, η]) =
      (rowMatrix r).det * (η ^ 2 - 4 * ξ ^ 2) := by
    simp [freeG, rowMatrix, Matrix.mul_apply, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
    ring
  rw [hm, block_split_det, h1, h2]
  ring

theorem family_linear {K : Type*} [CommRing K]
    (P : Fin 3 → Matrix (Fin 2) (Fin 2) K)
    (h r : Fin 3 → Fin 2 → K) (a g : Matrix (Fin 2) (Fin 2) K)
    (t ξ η : K) : family P h r a g t ![ξ, η] =
      ξ • family P h r a g t ![1, 0] + η • family P h r a g t ![0, 1] := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  cases i using fin4_rec
  · rw [family_row0, family_row0, family_row0]
    cases j using fin4_rec
    · exact dot_vec2_comm (a 0) ξ η
    · exact dot_vec2_comm (P 0 0) ξ η
    · exact dot_vec2_comm (P 1 0) ξ η
    · exact dot_vec2_comm (P 2 0) ξ η
  · rw [family_row1, family_row1, family_row1]
    cases j using fin4_rec
    · exact dot_vec2_comm (a 1) ξ η
    · exact dot_vec2_comm (P 0 1) ξ η
    · exact dot_vec2_comm (P 1 1) ξ η
    · exact dot_vec2_comm (P 2 1) ξ η
  · rw [family_row2, family_row2, family_row2]
    cases j using fin4_rec
    · change t ^ 2 * ξ = ξ * (t ^ 2 * 1) + η * (t ^ 2 * 0)
      rw [mul_one, mul_zero, mul_zero, add_zero, mul_comm]
    · exact dot_vec2_comm (g 0) ξ η
    · exact dot_vec2_comm (g 1) ξ η
    · change t * (h 2 ⬝ᵥ ![ξ, η]) = ξ * (t * (h 2 ⬝ᵥ ![1, 0])) + η * (t * (h 2 ⬝ᵥ ![0, 1]))
      rw [dot_vec2_comm, mul_add, mul_left_comm t ξ, mul_left_comm t η]
  · rw [family_row3, family_row3, family_row3]
    cases j using fin4_rec
    · change t * η = ξ * (t * 0) + η * (t * 1)
      rw [mul_zero, mul_zero, zero_add, mul_one, mul_comm]
    · exact dot_vec2_comm (r 0) ξ η
    · exact dot_vec2_comm (r 1) ξ η
    · change (0 : K) = ξ * 0 + η * 0
      rw [mul_zero, mul_zero, add_zero]

/-- Determinants of a regular pencil compute its adjugate characteristic polynomial. -/
theorem adjugate_eval (N M : AssemblyMatrix) (x : ℂ) :
    N.det * (N.adjugate * M).charpoly.eval x = (x • N - N.det • M).det := by
  rw [Matrix.eval_charpoly, ← Matrix.det_mul]
  apply congrArg Matrix.det
  rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.mul_sub,
    Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc N N.adjugate M,
    Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul]

/-- The limit has four explicit eigenvalues; the arbitrary p columns do not matter. -/
theorem limit_charpoly (P : Fin 3 → Step3Matrix2) (h r : Fin 3 → Step3Vector2)
    (hk : (P 2).det * (rowMatrix r).det ≠ 0) :
    let F := family P h r (freeA (P 2)) (freeG (rowMatrix r)) 0
    let k := (P 2).det * (rowMatrix r).det
    ((F ![0, 1]).adjugate * F ![1, 0]).charpoly =
      (X ^ 2 - C (k ^ 2)) * (X ^ 2 - C (4 * k ^ 2)) := by
  dsimp only
  let F := family P h r (freeA (P 2)) (freeG (rowMatrix r)) 0
  let k := (P 2).det * (rowMatrix r).det
  have hN : (F ![0, 1]).det = k := by simp [F, k, limit_quartic]
  apply Polynomial.funext
  intro x
  apply mul_left_cancel₀ hk
  have he := adjugate_eval (F ![0, 1]) (F ![1, 0]) x
  rw [hN] at he
  have hm : x • F ![0, 1] - k • F ![1, 0] = F ![-k, x] := by
    rw [show F ![-k, x] = -k • F ![1, 0] + x • F ![0, 1] from
      family_linear P h r _ _ 0 (-k) x]
    simp [sub_eq_add_neg, add_comm]
  rw [he, hm, show (F ![-k, x]).det = _ from limit_quartic P h r (-k) x]
  simp [k, mul_assoc]

theorem quartic_separable (k : ℂ) (hk : k ≠ 0) :
    ((X ^ 2 - C (k ^ 2)) * (X ^ 2 - C (4 * k ^ 2)) : ℂ[X]).Separable := by
  let d : Fin 4 → ℂ := ![1, -1, 2, -2]
  have hd : Function.Injective d := by
    intro i j hij
    cases i using fin4_rec <;> cases j using fin4_rec <;> norm_num [d] at *
  have hi : Function.Injective (fun i ↦ k * d i) := by
    intro i j hij
    exact hd (mul_left_cancel₀ hk hij)
  have he : (∏ i : Fin 4, (X - C (k * d i))) =
      (X ^ 2 - C (k ^ 2)) * (X ^ 2 - C (4 * k ^ 2)) := by
    norm_num [d, Fin.prod_univ_succ, map_mul, map_pow, C_ofNat]
    ring
  rw [← he]
  exact separable_prod_X_sub_C_iff.mpr hi

theorem limit_spectral (P : Fin 3 → Step3Matrix2) (h r : Fin 3 → Step3Vector2)
    (hk : (P 2).det * (rowMatrix r).det ≠ 0) :
    let F := family P h r (freeA (P 2)) (freeG (rowMatrix r)) 0
    (F ![0, 1]).det ≠ 0 ∧ ((F ![0, 1]).adjugate * F ![1, 0]).charpoly.Separable := by
  exact ⟨by simpa [limit_quartic] using hk,
    by rw [limit_charpoly P h r hk]; exact quartic_separable _ hk⟩

/-- Changing the variable by a nonzero scale preserves separability. -/
theorem separable_comp_scale (f : ℂ[X]) (hf : f.Separable) (c : ℂ) (hc : c ≠ 0) :
    (f.comp (C c * X)).Separable := by
  change IsCoprime _ _
  rw [derivative_comp, derivative_C_mul_X]
  exact (isCoprime_mul_unit_left_right
    ((isUnit_iff_ne_zero.mpr hc).map C) _ _).mpr
      (IsCoprime.map hf (compRingHom (C c * X)))

theorem charpoly_scale_comp (A : AssemblyMatrix) (c : ℂ) :
    (c • A).charpoly.comp (C c * X) = C (c ^ 4) * A.charpoly := by
  apply Polynomial.funext
  intro x
  simp only [eval_comp, eval_mul, eval_C, eval_X, Matrix.eval_charpoly]
  have he : Matrix.scalar (Fin 4) (c * x) - c • A =
      c • (Matrix.scalar (Fin 4) x - A) := by
    simp only [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, smul_sub, smul_smul]
  rw [he, Matrix.det_smul]
  rfl

/-- Remove a nonzero scalar from a matrix with simple spectrum. -/
theorem separable_of_smul (A : AssemblyMatrix) (c : ℂ) (hc : c ≠ 0)
    (hs : (c • A).charpoly.Separable) : A.charpoly.Separable := by
  have he := separable_comp_scale _ hs c hc
  rw [charpoly_scale_comp] at he
  exact he.of_mul_right

/-- Strict equivalence of pencils changes the adjugate spectrum only by a scalar. -/
theorem strict_charpoly (L R N M : AssemblyMatrix) :
    ((L * N * R).adjugate * (L * M * R)).charpoly =
      ((L.det * R.det) • (N.adjugate * M)).charpoly := by
  have he : (L * N * R).adjugate * (L * M * R) =
      R.adjugate * ((L.det • (N.adjugate * M)) * R) := by
    rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc L.adjugate L (M * R), Matrix.adjugate_mul]
    simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_assoc]
  rw [he, Matrix.charpoly_mul_comm, Matrix.mul_assoc, Matrix.mul_adjugate,
    Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_comm R.det L.det]

def leftScale (t : ℂ) : AssemblyMatrix := Matrix.diagonal ![1, 1, t, 1]
def rightScale (t : ℂ) : AssemblyMatrix := Matrix.diagonal ![t, 1, 1, 1]

theorem leftScale_det (t : ℂ) : (leftScale t).det = t := by
  simp [leftScale, Matrix.det_diagonal, Fin.prod_univ_succ]

theorem rightScale_det (t : ℂ) : (rightScale t).det = t := by
  simp [rightScale, Matrix.det_diagonal, Fin.prod_univ_succ]

/-- Undo the polynomial chart with its sole denominator t, explicitly nonzero. -/
theorem family_eq_scales (P : Fin 3 → Step3Matrix2) (h r : Fin 3 → Step3Vector2)
    (a g : Step3Matrix2) (hr : r 2 = 0) (t : ℂ) (ht : t ≠ 0) (w : Step3Vector2) :
    family P h r a g t w = leftScale t *
      step3RepeatedResidual P h r (t⁻¹ • a) (t⁻¹ • g) w * rightScale t := by
  ext i j
  rw [leftScale, rightScale, Matrix.mul_diagonal, Matrix.diagonal_mul]
  cases i using fin4_rec <;> cases j using fin4_rec
  · change a 0 ⬝ᵥ w = 1 * ((t⁻¹ • a) 0 ⬝ᵥ w) * t
    rw [one_mul]; exact dot_inv_smul_right t ht (a 0) w
  · change P 0 0 ⬝ᵥ w = 1 * (P 0 0 ⬝ᵥ w) * 1; rw [one_mul, mul_one]
  · change P 1 0 ⬝ᵥ w = 1 * (P 1 0 ⬝ᵥ w) * 1; rw [one_mul, mul_one]
  · change P 2 0 ⬝ᵥ w = 1 * (P 2 0 ⬝ᵥ w) * 1; rw [one_mul, mul_one]
  · change a 1 ⬝ᵥ w = 1 * ((t⁻¹ • a) 1 ⬝ᵥ w) * t
    rw [one_mul]; exact dot_inv_smul_right t ht (a 1) w
  · change P 0 1 ⬝ᵥ w = 1 * (P 0 1 ⬝ᵥ w) * 1; rw [one_mul, mul_one]
  · change P 1 1 ⬝ᵥ w = 1 * (P 1 1 ⬝ᵥ w) * 1; rw [one_mul, mul_one]
  · change P 2 1 ⬝ᵥ w = 1 * (P 2 1 ⬝ᵥ w) * 1; rw [one_mul, mul_one]
  · change t ^ 2 * w 0 = t * w 0 * t; rw [sq, mul_right_comm]
  · change g 0 ⬝ᵥ w = t * ((t⁻¹ • g) 0 ⬝ᵥ w) * 1
    rw [mul_one]; exact dot_inv_smul t ht (g 0) w
  · change g 1 ⬝ᵥ w = t * ((t⁻¹ • g) 1 ⬝ᵥ w) * 1
    rw [mul_one]; exact dot_inv_smul t ht (g 1) w
  · change t * (h 2 ⬝ᵥ w) = t * (h 2 ⬝ᵥ w) * 1; rw [mul_one]
  · change t * w 1 = 1 * w 1 * t; rw [one_mul, mul_comm]
  · change r 0 ⬝ᵥ w = 1 * (r 0 ⬝ᵥ w) * 1; rw [one_mul, mul_one]
  · change r 1 ⬝ᵥ w = 1 * (r 1 ⬝ᵥ w) * 1; rw [one_mul, mul_one]
  · change (0 : ℂ) = 1 * (r 2 ⬝ᵥ w) * 1; simp [hr]

/-- The chart rescales the binary quartic by exactly t squared. -/
theorem family_det_scale (P : Fin 3 → Step3Matrix2) (h r : Fin 3 → Step3Vector2)
    (a g : Step3Matrix2) (hr : r 2 = 0) (t : ℂ) (ht : t ≠ 0) (w : Step3Vector2) :
    (family P h r a g t w).det = t ^ 2 *
      (step3RepeatedResidual P h r (t⁻¹ • a) (t⁻¹ • g) w).det := by
  rw [family_eq_scales P h r a g hr t ht w, Matrix.det_mul, Matrix.det_mul,
    leftScale_det, rightScale_det]
  ring

/-- The chart is a polynomial matrix family, before any specialization. -/
def polynomialFamily (P : Fin 3 → Step3Matrix2) (h r : Fin 3 → Step3Vector2)
    (a g : Step3Matrix2) (w : Step3Vector2) : Matrix (Fin 4) (Fin 4) ℂ[X] :=
  family (fun u ↦ (P u).map C) (fun u j ↦ C (h u j)) (fun u j ↦ C (r u j))
    (a.map C) (g.map C) X (fun j ↦ C (w j))

theorem polynomialFamily_eval (P : Fin 3 → Step3Matrix2) (h r : Fin 3 → Step3Vector2)
    (a g : Step3Matrix2) (w : Step3Vector2) (t : ℂ) :
    (evalRingHom t).mapMatrix (polynomialFamily P h r a g w) =
      family P h r a g t w := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, polynomialFamily]
  cases i using fin4_rec
  · rw [family_row0, family_row0]
    cases j using fin4_rec
    · exact eval_dot_C (a 0) w t
    · exact eval_dot_C (P 0 0) w t
    · exact eval_dot_C (P 1 0) w t
    · exact eval_dot_C (P 2 0) w t
  · rw [family_row1, family_row1]
    cases j using fin4_rec
    · exact eval_dot_C (a 1) w t
    · exact eval_dot_C (P 0 1) w t
    · exact eval_dot_C (P 1 1) w t
    · exact eval_dot_C (P 2 1) w t
  · rw [family_row2, family_row2]
    cases j using fin4_rec
    · simp; rw [mul_comm]
    · exact eval_dot_C (g 0) w t
    · exact eval_dot_C (g 1) w t
    · change (evalRingHom t) (X * ((fun j ↦ C (h 2 j)) ⬝ᵥ (fun j ↦ C (w j)))) = t * (h 2 ⬝ᵥ w)
      rw [map_mul, coe_evalRingHom, eval_X, ← coe_evalRingHom, eval_dot_C]
  · rw [family_row3, family_row3]
    cases j using fin4_rec
    · simp; rw [mul_comm]
    · exact eval_dot_C (r 0) w t
    · exact eval_dot_C (r 1) w t
    · exact map_zero _

private theorem eval_charpoly_resultant (A : Matrix (Fin 4) (Fin 4) ℂ[X]) (t : ℂ) :
    (evalRingHom t) (A.charpoly.resultant A.charpoly.derivative) =
      ((evalRingHom t).mapMatrix A).charpoly.resultant
        ((evalRingHom t).mapMatrix A).charpoly.derivative := by
  have hmap : (evalRingHom t).mapMatrix A = A.map (evalRingHom t) := rfl
  rw [hmap]
  have he := resultant_map_map A.charpoly A.charpoly.derivative
    A.charpoly.natDegree A.charpoly.derivative.natDegree (evalRingHom t)
  rw [← derivative_map, ← Matrix.charpoly_map] at he
  simpa only [natDegree_derivative, Matrix.charpoly_natDegree_eq_dim] using he.symm

/-- A regular simple-spectrum polynomial pencil has a nonzero exact specialization.
The product X det(N) Res(χ,χ') explicitly lists all forbidden specializations. -/
theorem specialize_matrix (N M : Matrix (Fin 4) (Fin 4) ℂ[X])
    (hd0 : ((evalRingHom (0 : ℂ)).mapMatrix N).det ≠ 0)
    (hs0 : (((evalRingHom (0 : ℂ)).mapMatrix N).adjugate *
      (evalRingHom (0 : ℂ)).mapMatrix M).charpoly.Separable) :
    ∃ t : ℂ, t ≠ 0 ∧ ((evalRingHom t).mapMatrix N).det ≠ 0 ∧
      (((evalRingHom t).mapMatrix N).adjugate *
        (evalRingHom t).mapMatrix M).charpoly.Separable := by
  classical
  let A := N.adjugate * M
  have hA (t : ℂ) : (evalRingHom t).mapMatrix A =
      ((evalRingHom t).mapMatrix N).adjugate * (evalRingHom t).mapMatrix M := by
    rw [show A = N.adjugate * M from rfl, map_mul, (evalRingHom t).map_adjugate]
  let R := A.charpoly.resultant A.charpoly.derivative
  have hR0 : (evalRingHom (0 : ℂ)) R ≠ 0 := by
    rw [show R = A.charpoly.resultant A.charpoly.derivative from rfl,
      eval_charpoly_resultant, hA]
    exact resultant_ne_zero _ _ hs0
  have hR : R ≠ 0 := by
    intro he
    exact hR0 (by rw [he, map_zero])
  have hN : N.det ≠ 0 := by
    intro he
    apply hd0
    rw [← (evalRingHom (0 : ℂ)).map_det N, he, map_zero]
  have hp : X * N.det * R ≠ 0 := mul_ne_zero (mul_ne_zero X_ne_zero hN) hR
  obtain ⟨t, ht⟩ : ∃ t : ℂ, (X * N.det * R).eval t ≠ 0 := by
    by_contra! he
    exact hp (Polynomial.funext fun t ↦ by simpa using he t)
  have ht' : t ≠ 0 ∧ (evalRingHom t) N.det ≠ 0 ∧ (evalRingHom t) R ≠ 0 := by
    simpa only [eval_mul, eval_X, ne_eq, mul_eq_zero, not_or, and_assoc,
      coe_evalRingHom] using ht
  refine ⟨t, ht'.1, ?_, ?_⟩
  · exact (evalRingHom t).map_det N ▸ ht'.2.1
  · have he := ht'.2.2
    rw [show R = A.charpoly.resultant A.charpoly.derivative from rfl,
      eval_charpoly_resultant, hA] at he
    exact (isUnit_resultant_iff_isCoprime (Matrix.charpoly_monic _)).mp
      (isUnit_iff_ne_zero.mpr he)

/-- Specialize the explicit quartic chart, excluding the pole and all collisions. -/
theorem family_specialization (P : Fin 3 → Step3Matrix2) (h r : Fin 3 → Step3Vector2)
    (hk : (P 2).det * (rowMatrix r).det ≠ 0) :
    ∃ t : ℂ, t ≠ 0 ∧
      (family P h r (freeA (P 2)) (freeG (rowMatrix r)) t ![0, 1]).det ≠ 0 ∧
      ((family P h r (freeA (P 2)) (freeG (rowMatrix r)) t ![0, 1]).adjugate *
        family P h r (freeA (P 2)) (freeG (rowMatrix r)) t ![1, 0]).charpoly.Separable := by
  obtain ⟨hd0, hs0⟩ := limit_spectral P h r hk
  simpa only [polynomialFamily_eval] using specialize_matrix
    (polynomialFamily P h r (freeA (P 2)) (freeG (rowMatrix r)) ![0, 1])
    (polynomialFamily P h r (freeA (P 2)) (freeG (rowMatrix r)) ![1, 0])
    (by simpa only [polynomialFamily_eval] using hd0)
    (by simpa only [polynomialFamily_eval] using hs0)

/-- A good specialization of the quartic chart gives the required residual witness.
The parameter basis is the identity, and the free forms are a/t and g/t. -/
theorem spectral_of_family (P : Fin 3 → Step3Matrix2) (h r : Fin 3 → Step3Vector2)
    (a g : Step3Matrix2) (hr : r 2 = 0) (t : ℂ) (ht : t ≠ 0)
    (hd : (family P h r a g t ![0, 1]).det ≠ 0)
    (hs : ((family P h r a g t ![0, 1]).adjugate *
      family P h r a g t ![1, 0]).charpoly.Separable) :
    Step3RepeatedSpectral P h r := by
  have hN : (step3RepeatedResidual P h r (t⁻¹ • a) (t⁻¹ • g) ![0, 1]).det ≠ 0 := by
    intro he
    apply hd
    rw [family_det_scale P h r a g hr t ht ![0, 1], he, mul_zero]
  have hq := hs
  rw [family_eq_scales P h r a g hr t ht ![0, 1],
    family_eq_scales P h r a g hr t ht ![1, 0], strict_charpoly,
    leftScale_det, rightScale_det] at hq
  have hsimple := separable_of_smul _ (t * t) (mul_ne_zero ht ht) hq
  have he0 : (1 : Step3Matrix2ˣ).val 0 = ![1, 0] := by
    ext j
    cases j using fin2_rec <;> rfl
  have he1 : (1 : Step3Matrix2ˣ).val 1 = ![0, 1] := by
    ext j
    cases j using fin2_rec <;> rfl
  exact ⟨t⁻¹ • a, t⁻¹ • g, 1,
    by simpa only [he1] using hN,
    by simpa only [he1, he0] using hsimple⟩

/-- The nonzero z branch needs only the row relation and the two-dimensional row span.
No standing tensor exclusions or additional genericity hypotheses are needed. -/
theorem spectral (P : Fin 3 → Step3Matrix2) (h r : Fin 3 → Step3Vector2)
    (ell : Fin 3 → ℂ) (hd : step3RowDimension r = 2)
    (hrel : Step3RepeatedRowRelation P r ell) (hz : ell 2 ≠ 0) :
    Step3RepeatedSpectral P h r := by
  have hr := row_z_zero P r ell hrel hz
  have hk : (P 2).det * (rowMatrix r).det ≠ 0 :=
    mul_ne_zero (z_det_ne_zero P r ell hrel hz hd) (row_det_ne_zero r hr hd)
  obtain ⟨t, ht, hdet, hs⟩ := family_specialization P h r hk
  exact spectral_of_family P h r (freeA (P 2)) (freeG (rowMatrix r)) hr t ht hdet hs

theorem hasRankLe_eight (P : Fin 3 → Step3Matrix2) (h r : Fin 3 → Step3Vector2)
    (ell : Fin 3 → ℂ) (hd : step3RowDimension r = 2)
    (hrel : Step3RepeatedRowRelation P r ell) (hz : ell 2 ≠ 0) :
    HasRankLe (step3RepeatedTensor P h r) 8 :=
  step3Repeated_hasRankLe_eight P h r (spectral P h r ell hd hrel hz)

end Maxrank444.RepeatedTwoNonzeroZ

namespace Maxrank444

/-- Unconditional closure of §3.1's nonzero z branch. -/
theorem gap_step3RepeatedTwoNonzeroZ : Gap_Step3RepeatedTwoNonzeroZ := by
  intro T P h r ell _hT _hred _hcond hd hrel hz
  exact RepeatedTwoNonzeroZ.spectral P h r ell hd hrel hz

end Maxrank444
