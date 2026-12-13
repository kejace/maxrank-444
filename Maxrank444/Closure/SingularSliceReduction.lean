module

public import Maxrank444.Main
public import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Algebraic steps in the singular-slice reduction

The polynomial calculations in §5 of `references/OMR2026/PROOF.md` are checked here
independently of the external verifier. All indices are zero-based.
-/

@[expose] public section

noncomputable section

namespace Maxrank444

open scoped BigOperators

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

private lemma mul_apply_fin4 {K : Type*} [Semiring K] (A B : Matrix (Fin 4) (Fin 4) K)
    (i j : Fin 4) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]

private lemma vec4_eq {α} {a0 a1 a2 a3 b0 b1 b2 b3 : α}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) :
    (![a0, a1, a2, a3] : Fin 4 → α) = ![b0, b1, b2, b3] := by
  subst_vars; rfl

private lemma mat4_of_eq {K : Type*}
    {a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33
     b00 b01 b02 b03 b10 b11 b12 b13 b20 b21 b22 b23 b30 b31 b32 b33 : K}
    (h00 : a00 = b00) (h01 : a01 = b01) (h02 : a02 = b02) (h03 : a03 = b03)
    (h10 : a10 = b10) (h11 : a11 = b11) (h12 : a12 = b12) (h13 : a13 = b13)
    (h20 : a20 = b20) (h21 : a21 = b21) (h22 : a22 = b22) (h23 : a23 = b23)
    (h30 : a30 = b30) (h31 : a31 = b31) (h32 : a32 = b32) (h33 : a33 = b33) :
    (!![a00, a01, a02, a03; a10, a11, a12, a13; a20, a21, a22, a23; a30, a31, a32, a33] :
      Matrix (Fin 4) (Fin 4) K) =
    !![b00, b01, b02, b03; b10, b11, b12, b13; b20, b21, b22, b23; b30, b31, b32, b33] := by
  subst_vars; rfl

/-- The scalar `vᵀ M u` for `u = (x,y,0)` and `v = (-y,x,z)`. -/
def singularSliceCubic {K : Type*} [CommRing K]
    (M : Matrix (Fin 3) (Fin 3) K) (x y z : K) : K :=
  -y * (M 0 0 * x + M 0 1 * y) +
    x * (M 1 0 * x + M 1 1 * y) + z * (M 2 0 * x + M 2 1 * y)

/-- The scalar `vᵀ adj(M) u`, written as six small cofactors. -/
def singularSliceQuartic {K : Type*} [CommRing K]
    (M : Matrix (Fin 3) (Fin 3) K) (x y z : K) : K :=
  -y * ((M 1 1 * M 2 2 - M 1 2 * M 2 1) * x +
    (M 0 2 * M 2 1 - M 0 1 * M 2 2) * y) +
  x * ((M 1 2 * M 2 0 - M 1 0 * M 2 2) * x +
    (M 0 0 * M 2 2 - M 0 2 * M 2 0) * y) +
  z * ((M 1 0 * M 2 1 - M 1 1 * M 2 0) * x +
    (M 0 1 * M 2 0 - M 0 0 * M 2 1) * y)

private lemma singularSliceQuartic_decomp {K : Type*} [CommRing K]
    (M : Matrix (Fin 3) (Fin 3) K) (x y z : K) :
    singularSliceQuartic M x y z =
      (-y * M 0 2 + x * M 1 2 + z * M 2 2) * (x * M 2 0 + y * M 2 1) -
        M 2 2 * singularSliceCubic M x y z +
        z * ((M 1 0 * x - M 0 0 * y) * M 2 1 + (-M 1 1 * x + M 0 1 * y) * M 2 0) := by
  unfold singularSliceQuartic singularSliceCubic
  ring

/-- Suite 3a before substituting the seven cubic coefficient relations. -/
theorem singularSliceQuartic_zero_factor {K : Type*} [CommRing K]
    (M : Matrix (Fin 3) (Fin 3) K) (x y : K) :
    singularSliceQuartic M x y 0 =
      (-y * M 0 2 + x * M 1 2) * (x * M 2 0 + y * M 2 1) -
        M 2 2 * singularSliceCubic M x y 0 := by
  rw [singularSliceQuartic_decomp]
  simp only [zero_mul, add_zero]

/-- The nine cubic coefficient equations in Suite 3b, solved by substitution. -/
def singularSliceLinearOne {K : Type*} [CommRing K]
    (A : Tensor3 K 3 3 3) (x y z : K) : Matrix (Fin 3) (Fin 3) K :=
  !![x * (A 0 1 1 + A 1 1 0) + y * A 1 0 0 + z * A 2 0 0,
      x * (A 1 1 1 - A 1 0 0) + z * A 2 0 1,
      x * A 0 0 2 + y * A 1 0 2 + z * A 2 0 2;
    y * A 1 1 0 + z * A 2 1 0,
      x * A 0 1 1 + y * A 1 1 1 + z * A 2 1 1,
      x * A 0 1 2 + y * A 1 1 2 + z * A 2 1 2;
    -x * A 2 1 0 + y * A 1 2 0,
      x * (-A 1 2 0 + A 2 0 0 - A 2 1 1) + y * A 2 0 1,
      x * A 0 2 2 + y * A 1 2 2 + z * A 2 2 2]

/-- Substitution of the nine relations annihilates the cubic, over any commutative ring. -/
theorem singularSliceLinearOne_cubic {K : Type*} [CommRing K]
    (A : Tensor3 K 3 3 3) (x y z : K) :
    singularSliceCubic (singularSliceLinearOne A x y z) x y z = 0 := by
  dsimp [singularSliceCubic, singularSliceLinearOne, vec3_0, vec3_1, vec3_2]
  ring

/-- The binary quadratic `q` of §5, Step 3. -/
def singularSliceQ {K : Type*} [CommRing K] (A : Tensor3 K 3 3 3) (x y : K) : K :=
  A 2 1 0 * x ^ 2 - (A 2 0 0 - A 2 1 1) * x * y - A 2 0 1 * y ^ 2

/-- The quadratic `R` of §5, Step 3, including all six coefficients. -/
def singularSliceR {K : Type*} [CommRing K] (A : Tensor3 K 3 3 3) (x y z : K) : K :=
  -A 0 1 2 * x ^ 2 - (A 1 1 2 - A 0 0 2) * x * y + A 1 0 2 * y ^ 2 +
    (A 0 1 1 - A 0 2 2 - A 2 1 2) * x * z +
    (A 1 0 0 - A 1 2 2 + A 2 0 2) * y * z -
    (A 1 2 0 - A 2 0 0 + A 2 2 2) * z ^ 2

private lemma singularSliceQuartic_of_factor {K : Type*} [CommRing K]
    (M : Matrix (Fin 3) (Fin 3) K) (x y z q r u v w c : K)
    (hcub : singularSliceCubic M x y z = 0)
    (h2 : x * M 2 0 + y * M 2 1 = -q)
    (h10 : M 1 0 * x - M 0 0 * y = u * y + z * v)
    (h11 : -M 1 1 * x + M 0 1 * y = u * x + z * w)
    (hz2 : v * M 2 1 + w * M 2 0 = -c * q)
    (hcol : -(-y * M 0 2 + x * M 1 2 + z * M 2 2) - z * u - z ^ 2 * c = r) :
    singularSliceQuartic M x y z = q * r := by
  rw [singularSliceQuartic_decomp, hcub, mul_zero, sub_zero, h10, h11]
  have hmid : (u * y + z * v) * M 2 1 + (u * x + z * w) * M 2 0 =
      u * (x * M 2 0 + y * M 2 1) + z * (v * M 2 1 + w * M 2 0) := by ring
  rw [hmid, h2, hz2, ← hcol]
  ring

private lemma quartic_hz2 {K : Type*} [CommRing K] (a210 a200 a211 a201 a120 x y : K) :
    (a210 * x - a200 * y) * (x * (-a120 + a200 - a211) + y * a201) +
      (-a211 * x + a201 * y) * (-x * a210 + y * a120) =
      -(a120 - a200) * (a210 * x ^ 2 - (a200 - a211) * x * y - a201 * y ^ 2) := by
  ring

/-- Suite 3b: the quartic is the single product `q R`, after the nine substitutions. -/
theorem singularSliceLinearOne_quartic {K : Type*} [CommRing K]
    (A : Tensor3 K 3 3 3) (x y z : K) :
    singularSliceQuartic (singularSliceLinearOne A x y z) x y z =
      singularSliceQ A x y * singularSliceR A x y z :=
  singularSliceQuartic_of_factor (singularSliceLinearOne A x y z) x y z
    (singularSliceQ A x y) (singularSliceR A x y z)
    (-A 0 1 1 * x - A 1 0 0 * y) (A 2 1 0 * x - A 2 0 0 * y)
    (-A 2 1 1 * x + A 2 0 1 * y) (A 1 2 0 - A 2 0 0)
    (singularSliceLinearOne_cubic A x y z)
    (by dsimp [singularSliceLinearOne, singularSliceQ, vec3_0, vec3_1, vec3_2]; ring)
    (by dsimp [singularSliceLinearOne, vec3_0, vec3_1, vec3_2]; ring)
    (by dsimp [singularSliceLinearOne, vec3_0, vec3_1, vec3_2]; ring)
    (quartic_hz2 (A 2 1 0) (A 2 0 0) (A 2 1 1) (A 2 0 1) (A 1 2 0) x y)
    (by dsimp [singularSliceLinearOne, singularSliceR, vec3_0, vec3_1, vec3_2]; ring)

/-- The rank-three bordered matrix in normalized coordinates. -/
def singularSliceBorder {K : Type*} [CommRing K]
    (M : Matrix (Fin 3) (Fin 3) K) (x y z : K) : Matrix (Fin 4) (Fin 4) K :=
  !![M 0 0, M 0 1, M 0 2, x;
    M 1 0, M 1 1, M 1 2, y;
    M 2 0, M 2 1, M 2 2, 0;
    -y, x, z, 0]

private lemma det_fin3_col2_zero {K : Type*} [CommRing K]
    (N : Matrix (Fin 3) (Fin 3) K) (h22 : N 2 2 = 0) :
    N.det = (N 1 0 * N 2 1 - N 1 1 * N 2 0) * N 0 2 +
      (N 0 1 * N 2 0 - N 0 0 * N 2 1) * N 1 2 := by
  rw [Matrix.det_fin_three, h22]; ring

/-- The quartic scalar is the negative determinant, with the sign checked explicitly. -/
theorem singularSliceBorder_det {K : Type*} [CommRing K]
    (M : Matrix (Fin 3) (Fin 3) K) (x y z : K) :
    (singularSliceBorder M x y z).det = -singularSliceQuartic M x y z := by
  rw [Matrix.det_succ_row _ 3, Fin.sum_univ_four]
  have h33 : singularSliceBorder M x y z 3 3 = 0 := rfl
  simp only [h33, zero_mul, mul_zero, add_zero]
  rw [det_fin3_col2_zero _ rfl, det_fin3_col2_zero _ rfl, det_fin3_col2_zero _ rfl]
  dsimp [singularSliceBorder, Fin.succAbove, singularSliceQuartic,
    vec4_0, vec4_1, vec4_2, vec4_3]
  have hp3 : (-1 : K) ^ (3 : ℕ) = -1 := by norm_num
  have hp4 : (-1 : K) ^ (4 : ℕ) = 1 := by norm_num
  have hp5 : (-1 : K) ^ (5 : ℕ) = -1 := by norm_num
  rw [hp3, hp4, hp5]
  have hsub : ∀ a b : K, a - b = -(b - a) := fun a b ↦ (neg_sub b a).symm
  rw [hsub (M 1 0 * M 2 2) (M 1 2 * M 2 0), hsub (M 0 2 * M 2 0) (M 0 0 * M 2 2)]
  simp only [neg_mul, mul_neg, one_mul, neg_neg, ← neg_add]
  abel

/-- An upper shear, used for both the row operation and the change of slice basis. -/
def singularSliceShear {K : Type*} [CommRing K] (a b c : K) :
    Matrix (Fin 4) (Fin 4) K :=
  !![1, 0, 0, a; 0, 1, 0, b; 0, 0, 1, c; 0, 0, 0, 1]

theorem singularSliceShear_mul {K : Type*} [CommRing K] (a b c a' b' c' : K) :
    singularSliceShear a b c * singularSliceShear a' b' c' =
      singularSliceShear (a + a') (b + b') (c + c') := by
  ext i j; rw [mul_apply_fin4]
  cases i using fin4_rec <;> cases j using fin4_rec <;>
    (dsimp [singularSliceShear, vec4_0, vec4_1, vec4_2, vec4_3];
     simp only [zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, add_comm])

theorem singularSliceShear_zero {K : Type*} [CommRing K] :
    singularSliceShear (0 : K) 0 0 = 1 := by
  ext i j
  cases i using fin4_rec <;> cases j using fin4_rec <;> rfl

/-- Every shear is supplied with its actual inverse. -/
def singularSliceShearUnit {K : Type*} [CommRing K] (a b c : K) :
    (Matrix (Fin 4) (Fin 4) K)ˣ where
  val := singularSliceShear a b c
  inv := singularSliceShear (-a) (-b) (-c)
  val_inv := by rw [singularSliceShear_mul]; simp [singularSliceShear_zero]
  inv_val := by rw [singularSliceShear_mul]; simp [singularSliceShear_zero]

/-- The transpose shear used for the column operation. -/
def singularSliceLowerUnit {K : Type*} [CommRing K] (a b c : K) :
    (Matrix (Fin 4) (Fin 4) K)ˣ where
  val := (singularSliceShear a b c).transpose
  inv := (singularSliceShear (-a) (-b) (-c)).transpose
  val_inv := by rw [← Matrix.transpose_mul, singularSliceShear_mul];
                simp [singularSliceShear_zero]
  inv_val := by rw [← Matrix.transpose_mul, singularSliceShear_mul];
                simp [singularSliceShear_zero]

/-- The twelve free coefficients of §5, Subcase 3B, before the final shears. -/
structure SingularSliceResidualData (K : Type*) where
  lam : K
  alpha : K
  beta : K
  gamma : K
  a₁ : K
  a₂ : K
  b₁ : K
  b₂ : K
  c₁ : K
  c₂ : K
  c₃ : K
  m : K

/-- The residual four slices displayed immediately before Suite 3c. -/
def singularSliceResidual {K : Type*} [CommRing K] (p : SingularSliceResidualData K) :
    Tensor3 K 4 4 4 :=
  ![!![p.a₁ + p.b₁, p.b₂ - p.a₂, p.lam, 1;
      0, p.a₁, 0, 0; -p.alpha, p.c₃ - p.m, p.c₁, 0; 0, 1, 0, 0],
    !![p.a₂, 0, 0, 0; p.b₁, p.b₂, p.lam, 1;
      p.m + p.gamma - p.c₃, p.beta, p.c₂, 0; -1, 0, 0, 0],
    !![p.m + p.gamma, p.beta, p.c₂ - p.a₂, 0;
      p.alpha, p.m, p.a₁ - p.c₁, 0; 0, 0, p.c₃, 0; 0, 0, 1, 0],
    !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0]]

/-- The surviving two-by-two parameter after the three coordinate changes. -/
def singularSliceResidualMatrix {K : Type*} [CommRing K]
    (p : SingularSliceResidualData K) : Matrix (Fin 2) (Fin 2) K :=
  !![p.m - p.c₃ + p.gamma, p.beta; p.alpha, p.m - p.c₃]

/-- The inverse row change, directed from the canonical family to the residual tensor. -/
def singularSliceResidualP {K : Type*} [CommRing K] (p : SingularSliceResidualData K) :
    (Matrix (Fin 4) (Fin 4) K)ˣ :=
  singularSliceShearUnit (p.c₂ - p.a₂) (p.a₁ - p.c₁) 0

/-- The inverse column change. -/
def singularSliceResidualQ {K : Type*} [CommRing K] (p : SingularSliceResidualData K) :
    (Matrix (Fin 4) (Fin 4) K)ˣ :=
  singularSliceLowerUnit (p.a₁ + p.b₁ - p.c₁) (p.b₂ - p.c₂) p.lam

/-- The inverse slice change adds back the three multiples of the fourth slice. -/
def singularSliceResidualR {K : Type*} [CommRing K] (p : SingularSliceResidualData K) :
    (Matrix (Fin 4) (Fin 4) K)ˣ :=
  singularSliceShearUnit p.c₁ p.c₂ p.c₃

private lemma shear_mul_apply {K : Type*} [CommRing K] (a b c : K)
    (M : Matrix (Fin 4) (Fin 4) K) (i j : Fin 4) :
    (singularSliceShear a b c * M) i j =
      M i j + ![a, b, c, 0] i * M 3 j := by
  rw [mul_apply_fin4]
  cases i using fin4_rec <;>
    (dsimp [singularSliceShear, vec4_0, vec4_1, vec4_2, vec4_3]; ring)

private lemma shear_conj_apply {K : Type*} [CommRing K] (a b c d e f : K)
    (M : Matrix (Fin 4) (Fin 4) K) (i j : Fin 4) :
    (singularSliceShear a b c * M * (singularSliceShear d e f).transpose) i j =
      (M i j + ![a, b, c, 0] i * M 3 j) +
        (M i 3 + ![a, b, c, 0] i * M 3 3) * ![d, e, f, 0] j := by
  rw [mul_apply_fin4]
  simp only [shear_mul_apply, Matrix.transpose_apply]
  cases j using fin4_rec <;>
    (dsimp [singularSliceShear, vec4_0, vec4_1, vec4_2, vec4_3]; ring)

theorem singularSliceResidual_first {K : Type*} [CommRing K]
    (p : SingularSliceResidualData K) :
    singularSliceResidual p 0 =
      (singularSliceResidualP p).val *
        (singularFamily (singularSliceResidualMatrix p) 0 +
          p.c₁ • singularFamily (singularSliceResidualMatrix p) 3) *
        (singularSliceResidualQ p).val := by
  ext i j
  dsimp only [singularSliceResidualP, singularSliceResidualQ, singularSliceShearUnit,
    singularSliceLowerUnit]
  rw [shear_conj_apply]
  cases i using fin4_rec <;> cases j using fin4_rec <;>
    dsimp [singularSliceResidual, singularSliceResidualMatrix, singularFamily,
      vec4_0, vec4_1, vec4_2, vec4_3] <;>
    simp only [zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add] <;>
    abel

theorem singularSliceResidual_second {K : Type*} [CommRing K]
    (p : SingularSliceResidualData K) :
    singularSliceResidual p 1 =
      (singularSliceResidualP p).val *
        (singularFamily (singularSliceResidualMatrix p) 1 +
          p.c₂ • singularFamily (singularSliceResidualMatrix p) 3) *
        (singularSliceResidualQ p).val := by
  ext i j
  dsimp only [singularSliceResidualP, singularSliceResidualQ, singularSliceShearUnit,
    singularSliceLowerUnit]
  rw [shear_conj_apply]
  cases i using fin4_rec <;> cases j using fin4_rec <;>
    dsimp [singularSliceResidual, singularSliceResidualMatrix, singularFamily,
      vec4_0, vec4_1, vec4_2, vec4_3] <;>
    simp only [zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, mul_neg] <;>
    abel

theorem singularSliceResidual_third {K : Type*} [CommRing K]
    (p : SingularSliceResidualData K) :
    singularSliceResidual p 2 =
      (singularSliceResidualP p).val *
        (singularFamily (singularSliceResidualMatrix p) 2 +
          p.c₃ • singularFamily (singularSliceResidualMatrix p) 3) *
        (singularSliceResidualQ p).val := by
  ext i j
  dsimp only [singularSliceResidualP, singularSliceResidualQ, singularSliceShearUnit,
    singularSliceLowerUnit]
  rw [shear_conj_apply]
  cases i using fin4_rec <;> cases j using fin4_rec <;>
    dsimp [singularSliceResidual, singularSliceResidualMatrix, singularFamily,
      vec4_0, vec4_1, vec4_2, vec4_3] <;>
    simp only [zero_mul, mul_zero, mul_one, add_zero, zero_add] <;>
    abel

theorem singularSliceResidual_fourth {K : Type*} [CommRing K]
    (p : SingularSliceResidualData K) :
    singularSliceResidual p 3 =
      (singularSliceResidualP p).val * singularFamily (singularSliceResidualMatrix p) 3 *
        (singularSliceResidualQ p).val := by
  ext i j
  dsimp only [singularSliceResidualP, singularSliceResidualQ, singularSliceShearUnit,
    singularSliceLowerUnit]
  rw [shear_conj_apply]
  unfold singularSliceResidual singularFamily
  rw [vec4_3, vec4_3]
  have h3 : ∀ k, (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) K) 3 k = 0 := by
    intro k; cases k using fin4_rec <;> rfl
  have hc : ∀ k, (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) K) k 3 = 0 := by
    intro k; cases k using fin4_rec <;> rfl
  rw [h3, hc, h3, mul_zero, add_zero, add_zero, zero_mul, add_zero]

/-- Suite 3c, in the direction used by `AssemblyReducesTo`. -/
theorem singularSliceResidual_transform {K : Type*} [CommRing K]
    (p : SingularSliceResidualData K) :
    singularSliceResidual p = fun k ↦
      (singularSliceResidualP p).val *
        (∑ l : Fin 4, (singularSliceResidualR p).val k l •
          singularFamily (singularSliceResidualMatrix p) l) *
        (singularSliceResidualQ p).val := by
  funext k
  rw [Fin.sum_univ_four]
  cases k using fin4_rec
  · simpa [singularSliceResidualR, singularSliceShearUnit, singularSliceShear,
      vec4_0, vec4_1, vec4_2, vec4_3] using singularSliceResidual_first p
  · simpa [singularSliceResidualR, singularSliceShearUnit, singularSliceShear,
      vec4_0, vec4_1, vec4_2, vec4_3] using singularSliceResidual_second p
  · simpa [singularSliceResidualR, singularSliceShearUnit, singularSliceShear,
      vec4_0, vec4_1, vec4_2, vec4_3] using singularSliceResidual_third p
  · simpa [singularSliceResidualR, singularSliceShearUnit, singularSliceShear,
      vec4_0, vec4_1, vec4_2, vec4_3] using singularSliceResidual_fourth p

/-- No classification hypothesis is needed once the displayed residual form is reached. -/
theorem singularSliceResidual_reduces (p : SingularSliceResidualData ℂ) :
    AssemblyReducesTo (singularSliceResidual p)
      (singularFamily (singularSliceResidualMatrix p)) := by
  refine ⟨singularSliceResidualP p, singularSliceResidualQ p, singularSliceResidualR p,
    0, ?_⟩
  simpa only [assemblyPermute, Matrix.cons_val_zero] using singularSliceResidual_transform p

/-- Moving fixed row and column changes through a contraction. -/
theorem singularSliceCombination_map (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector)
    (P Q : AssemblyMatrix) :
    assemblyCombination (fun k ↦ P * T k * Q) c =
      P * assemblyCombination T c * Q := by
  simp only [assemblyCombination, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul]

/-- Composition of slice changes uses ordinary matrix multiplication. -/
theorem singularSliceCombination_comp (T : Tensor3 ℂ 4 4 4)
    (R S : AssemblyMatrix) (k : Fin 4) :
    assemblyCombination (fun l ↦ assemblyCombination T (S l)) (R k) =
      assemblyCombination T ((R * S) k) := by
  simp only [assemblyCombination, Finset.smul_sum, smul_smul,
    Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

/-- Compose the residual certificate with any earlier normalization, including its permutation. -/
theorem singularSliceResidual_reduces_trans {T : Tensor3 ℂ 4 4 4}
    (p : SingularSliceResidualData ℂ) (h : AssemblyReducesTo T (singularSliceResidual p)) :
    AssemblyReducesTo T (singularFamily (singularSliceResidualMatrix p)) := by
  obtain ⟨P, Q, R, m, hT⟩ := h
  refine ⟨P * singularSliceResidualP p, singularSliceResidualQ p * Q,
    R * singularSliceResidualR p, m, hT.trans ?_⟩
  apply congrArg (assemblyPermute m)
  funext k
  change P.val * assemblyCombination (singularSliceResidual p) (R.val k) * Q.val = _
  rw [singularSliceResidual_transform, singularSliceCombination_map]
  have hc := singularSliceCombination_comp (singularFamily (singularSliceResidualMatrix p))
    R.val (singularSliceResidualR p).val k
  change assemblyCombination
    (fun l ↦ ∑ j, (singularSliceResidualR p).val l j •
      singularFamily (singularSliceResidualMatrix p) j) (R.val k) = _ at hc
  rw [hc]
  simp only [Units.val_mul, Matrix.mul_assoc, assemblyCombination]

/-- The integral-domain argument is on whole polynomials, not a pointwise choice of factor. -/
theorem singularSliceQR_zero_or {K : Type*} [CommRing K] [IsDomain K] [Infinite K]
    (A : Tensor3 K 3 3 3)
    (h : ∀ x y z, singularSliceQ A x y * singularSliceR A x y z = 0) :
    (∀ x y, singularSliceQ A x y = 0) ∨ (∀ x y z, singularSliceR A x y z = 0) := by
  let A' : Tensor3 (MvPolynomial (Fin 3) K) 3 3 3 :=
    fun k i j ↦ MvPolynomial.C (A k i j)
  let q := singularSliceQ A' (MvPolynomial.X 0) (MvPolynomial.X 1)
  let r := singularSliceR A' (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
  have hqe (v : Fin 3 → K) : MvPolynomial.eval v q = singularSliceQ A (v 0) (v 1) := by
    simp [q, A', singularSliceQ]
  have hre (v : Fin 3 → K) : MvPolynomial.eval v r = singularSliceR A (v 0) (v 1) (v 2) := by
    simp [r, A', singularSliceR]
  have hp : q * r = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [map_mul, hqe, hre, map_zero]
    exact h (v 0) (v 1) (v 2)
  rcases mul_eq_zero.mp hp with hq | hr
  · left
    intro x y
    have he := congrArg (MvPolynomial.eval ![x, y, 0]) hq
    rw [hqe, map_zero] at he
    exact he
  · right
    intro x y z
    have he := congrArg (MvPolynomial.eval ![x, y, z]) hr
    rw [hre, map_zero] at he
    exact he

/-- The opening rank split needs only the four displayed slices, rather than a
choice of a maximum-rank point in the whole slice space. -/
theorem singularSlice_opening_cases (T : Tensor3 ℂ 4 4 4)
    (hdet : ∀ c, (assemblyCombination T c).det = 0) :
    (∀ k, (T k).rank ≤ 2) ∨ ∃ k, (T k).rank = 3 := by
  classical
  by_cases htwo : ∀ k, (T k).rank ≤ 2
  · exact Or.inl htwo
  · right
    obtain ⟨k, hk⟩ := not_forall.mp htwo
    have hd : (T k).det = 0 := by
      simpa [assemblyCombination, Pi.single_apply] using hdet (Pi.single k 1)
    have hr := matrix_rank_le_of_det_eq_zero (T k) hd
    exact ⟨k, by omega⟩

/-- The three-by-three linear part in the normalized bordered matrix. -/
def singularSliceLinear {K : Type*} [CommRing K]
    (A : Tensor3 K 3 3 3) (x y z : K) : Matrix (Fin 3) (Fin 3) K :=
  x • A 0 + y • A 1 + z • A 2

/-- The distinguished rank-three slice, in the fourth position. -/
def singularSliceRankThree {K : Type*} [CommRing K] : Matrix (Fin 4) (Fin 4) K :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0]

/-- The two border cases after normalizing `u = (x,y,0)` and `v = (-y,x,dz)`. -/
def singularSliceNormalized {K : Type*} [CommRing K]
    (A : Tensor3 K 3 3 3) (d : K) : Tensor3 K 4 4 4 :=
  ![singularSliceBorder (A 0) 1 0 0, singularSliceBorder (A 1) 0 1 0,
    singularSliceBorder (A 2) 0 0 d, singularSliceRankThree]

/-- Contractions of the normal form retain exactly the displayed border. -/
theorem singularSliceNormalized_combination (A : Tensor3 ℂ 3 3 3)
    (d x y z t : ℂ) :
    assemblyCombination (singularSliceNormalized A d) ![x, y, z, t] =
      singularSliceBorder (singularSliceLinear A x y z + t • 1) x y (d * z) := by
  ext i j
  rw [assemblyCombination, Matrix.sum_apply, Fin.sum_univ_four]
  cases i using fin4_rec <;> cases j using fin4_rec <;>
    dsimp [singularSliceNormalized, singularSliceLinear, singularSliceRankThree,
      singularSliceBorder, Matrix.one_apply, vec4_0, vec4_1, vec4_2, vec4_3] <;>
    simp only [mul_zero, mul_one, add_zero, zero_add, neg_zero, mul_neg, mul_comm z d]

/-- The identity shift isolates the cubic coefficient without a rational-function field. -/
theorem singularSliceQuartic_shift {K : Type*} [CommRing K]
    (M : Matrix (Fin 3) (Fin 3) K) (x y z t : K) :
    singularSliceQuartic (M + t • 1) x y z =
      singularSliceQuartic M x y z - t * singularSliceCubic M x y z := by
  dsimp [singularSliceQuartic, singularSliceCubic, Matrix.one_apply]
  ring

/-- Identical singularity supplies both homogeneous scalar equations, in either border case. -/
theorem singularSliceNormalized_identities (A : Tensor3 ℂ 3 3 3) (d : ℂ)
    (hdet : ∀ c, (assemblyCombination (singularSliceNormalized A d) c).det = 0) :
    (∀ x y z, singularSliceCubic (singularSliceLinear A x y z) x y (d * z) = 0) ∧
      (∀ x y z, singularSliceQuartic (singularSliceLinear A x y z) x y (d * z) = 0) := by
  constructor
  · intro x y z
    have h₀ := hdet ![x, y, z, 0]
    have h₁ := hdet ![x, y, z, 1]
    rw [singularSliceNormalized_combination, singularSliceBorder_det] at h₀ h₁
    simp only [zero_smul, add_zero, neg_eq_zero] at h₀
    rw [singularSliceQuartic_shift] at h₁
    simpa only [h₀, one_mul, zero_sub, neg_neg] using h₁
  · intro x y z
    have h₀ := hdet ![x, y, z, 0]
    rw [singularSliceNormalized_combination, singularSliceBorder_det] at h₀
    simpa only [zero_smul, add_zero, neg_eq_zero] using h₀

/-- Rank-three normalization and the basis changes of §5, Step 1, including transposition. -/
def Gap_SingularSliceBorderNormalization : Prop :=
  ∀ T : Tensor3 ℂ 4 4 4, ¬ AssemblySmallSlice T →
    (∀ c, (assemblyCombination T c).det = 0) → (∃ k, (T k).rank = 3) →
    ∃ (A : Tensor3 ℂ 3 3 3) (d : ℂ), (d = 0 ∨ d = 1) ∧
      AssemblyReducesTo T (singularSliceNormalized A d) ∧
      ¬ AssemblySmallSlice (singularSliceNormalized A d) ∧
      ∀ c, (assemblyCombination (singularSliceNormalized A d) c).det = 0

/-- The two factors in §5, Step 2, each force a small slice. -/
def Gap_SingularSliceZeroBorder : Prop :=
  ∀ A : Tensor3 ℂ 3 3 3,
    (∀ x y z, singularSliceCubic (singularSliceLinear A x y z) x y 0 = 0) →
    (∀ x y z, singularSliceQuartic (singularSliceLinear A x y z) x y 0 = 0) →
    AssemblySmallSlice (singularSliceNormalized A 0)

/-- The `q = 0` small-slice exit and `R = 0` residual form in §5, Step 3. -/
def Gap_SingularSliceOneBorder : Prop :=
  ∀ A : Tensor3 ℂ 3 3 3,
    (∀ x y z, singularSliceCubic (singularSliceLinear A x y z) x y z = 0) →
    (∀ x y z, singularSliceQuartic (singularSliceLinear A x y z) x y z = 0) →
    AssemblySmallSlice (singularSliceNormalized A 1) ∨
      ∃ p : SingularSliceResidualData ℂ,
        singularSliceNormalized A 1 = singularSliceResidual p

/-- The opening rank split and the two normalized cases assemble the original gap. -/
theorem gap_singularSliceReduction_of_subgaps
    (hborder : Gap_SingularSliceBorderNormalization) (hzero : Gap_SingularSliceZeroBorder)
    (hone : Gap_SingularSliceOneBorder) : Gap_SingularSliceReduction := by
  intro T hsmall hdet
  rcases singularSlice_opening_cases T hdet with htwo | hthree
  · exact Or.inl htwo
  · right
    obtain ⟨A, d, hd, hTA, hsmallA, hdetA⟩ := hborder T hsmall hdet hthree
    obtain ⟨hc, hq⟩ := singularSliceNormalized_identities A d hdetA
    rcases hd with rfl | rfl
    · exact False.elim (hsmallA (hzero A (by simpa only [zero_mul] using hc)
        (by simpa only [zero_mul] using hq)))
    · rcases hone A (by simpa only [one_mul] using hc)
        (by simpa only [one_mul] using hq) with hsmallOne | ⟨p, hp⟩
      · exact False.elim (hsmallA hsmallOne)
      · exact ⟨singularSliceResidualMatrix p,
          singularSliceResidual_reduces_trans p (hp ▸ hTA)⟩

/-- The nine coefficient relations in §5, Step 3, with substitution-oriented equalities. -/
structure SingularSliceOneRelations (A : Tensor3 ℂ 3 3 3) : Prop where
  zero₁ : A 0 1 0 = 0
  zero₂ : A 1 0 1 = 0
  zero₃ : A 2 2 0 = 0
  zero₄ : A 2 2 1 = 0
  diag : A 0 0 0 = A 0 1 1 + A 1 1 0
  upper : A 0 0 1 = A 1 1 1 - A 1 0 0
  lower₁ : A 0 2 0 = -A 2 1 0
  lower₂ : A 1 2 1 = A 2 0 1
  lower₃ : A 0 2 1 = -A 1 2 0 + A 2 0 0 - A 2 1 1

private lemma solve_add_sub {a b : ℂ} (h1 : a + b = 0) (h2 : a - b = 0) :
    a = 0 ∧ b = 0 := by
  have h2a : (2 : ℂ) * a = 0 := by
    rw [two_mul]
    calc a + a = (a + b) + (a - b) := by abel
      _ = 0 := by rw [h1, h2, add_zero]
  have ha0 : a = 0 := (mul_eq_zero.mp h2a).resolve_left two_ne_zero
  exact ⟨ha0, by rwa [ha0, zero_add] at h1⟩

/-- Nine exact evaluations recover all nine cubic coefficients. -/
theorem singularSliceOne_relations (A : Tensor3 ℂ 3 3 3)
    (h : ∀ x y z, singularSliceCubic (singularSliceLinear A x y z) x y z = 0) :
    SingularSliceOneRelations A := by
  have h100 := h 1 0 0
  have h010 := h 0 1 0
  have h110 := h 1 1 0
  have h1n10 := h 1 (-1) 0
  have h101 := h 1 0 1
  have hn101 := h (-1) 0 1
  have h011 := h 0 1 1
  have h0n11 := h 0 (-1) 1
  have h111 := h 1 1 1
  simp only [singularSliceCubic, singularSliceLinear, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, zero_mul, mul_zero, one_mul, mul_one,
    neg_one_mul, neg_zero, add_zero, zero_add, mul_neg, neg_neg]
    at h100 h010 h110 h1n10 h101 hn101 h011 h0n11 h111
  have hz1 : A 0 1 0 = 0 := h100
  have hz2 : A 1 0 1 = 0 := neg_eq_zero.mp h010
  simp only [hz1, hz2, add_zero, zero_add, neg_zero] at h110 h1n10 h101 hn101 h011 h0n11 h111
  have ⟨hz3, hl1'⟩ := solve_add_sub (a := A 2 2 0) (b := A 2 1 0 + A 0 2 0)
    (by rw [← h101]; abel) (by rw [← neg_eq_zero.mpr hn101]; abel)
  have hl1 : A 0 2 0 = -A 2 1 0 := eq_neg_of_add_eq_zero_right hl1'
  have ⟨hz4, hl2'⟩ := solve_add_sub (a := A 2 2 1) (b := A 1 2 1 - A 2 0 1)
    (by rw [← h011]; abel) (by rw [← neg_eq_zero.mpr h0n11]; abel)
  have hl2 : A 1 2 1 = A 2 0 1 := sub_eq_zero.mp hl2'
  have ⟨hu', hd'⟩ := solve_add_sub
    (a := A 1 1 1 - A 1 0 0 - A 0 0 1) (b := A 0 1 1 + A 1 1 0 - A 0 0 0)
    (by rw [← h110]; abel) (by rw [← h1n10]; abel)
  have hdiag : A 0 0 0 = A 0 1 1 + A 1 1 0 := (sub_eq_zero.mp hd').symm
  have hupper : A 0 0 1 = A 1 1 1 - A 1 0 0 := (sub_eq_zero.mp hu').symm
  refine ⟨hz1, hz2, hz3, hz4, hdiag, hupper, hl1, hl2, ?_⟩
  rw [hz3, hz4, hdiag, hupper, hl1, hl2] at h111
  apply sub_eq_zero.mp
  rw [← h111]; abel

/-- Read the twelve residual parameters directly from the three small blocks. -/
def singularSliceResidualOf (A : Tensor3 ℂ 3 3 3) : SingularSliceResidualData ℂ where
  lam := A 0 0 2
  alpha := A 2 1 0
  beta := A 2 0 1
  gamma := A 2 0 0 - A 2 1 1
  a₁ := A 0 1 1
  a₂ := A 1 0 0
  b₁ := A 1 1 0
  b₂ := A 1 1 1
  c₁ := A 0 2 2
  c₂ := A 1 2 2
  c₃ := A 2 2 2
  m := A 2 1 1

private lemma singularSliceOne_eq_residual_aux {K : Type*} [CommRing K]
    (A : Tensor3 K 3 3 3)
    (hz1 : A 0 1 0 = 0) (hz2 : A 1 0 1 = 0) (hz3 : A 2 2 0 = 0) (hz4 : A 2 2 1 = 0)
    (hdiag : A 0 0 0 = A 0 1 1 + A 1 1 0) (hupper : A 0 0 1 = A 1 1 1 - A 1 0 0)
    (hl1 : A 0 2 0 = -A 2 1 0) (hl2 : A 1 2 1 = A 2 0 1)
    (hl3 : A 0 2 1 = -A 1 2 0 + A 2 0 0 - A 2 1 1)
    (h₁ : A 0 1 2 = 0) (h₂ : A 1 0 2 = 0) (h₃ : A 1 1 2 = A 0 0 2)
    (h₄ : A 2 1 2 = A 0 1 1 - A 0 2 2) (h₅ : A 2 0 2 = A 1 2 2 - A 1 0 0)
    (h₆ : A 1 2 0 = A 2 0 0 - A 2 2 2) :
    singularSliceNormalized A 1 = singularSliceResidual
      ⟨A 0 0 2, A 2 1 0, A 2 0 1, A 2 0 0 - A 2 1 1, A 0 1 1, A 1 0 0,
       A 1 1 0, A 1 1 1, A 0 2 2, A 1 2 2, A 2 2 2, A 2 1 1⟩ := by
  unfold singularSliceNormalized singularSliceResidual singularSliceBorder singularSliceRankThree
  refine vec4_eq ?_ ?_ ?_ rfl
  · exact mat4_of_eq hdiag hupper rfl rfl hz1 rfl h₁ rfl
      hl1 (by rw [hl3, h₆]; abel) rfl rfl neg_zero rfl rfl rfl
  · exact mat4_of_eq rfl hz2 h₂ rfl rfl rfl h₃ rfl
      (by rw [h₆]; dsimp; abel) hl2 rfl rfl rfl rfl rfl rfl
  · exact mat4_of_eq (by dsimp; abel) rfl h₅ rfl rfl rfl h₄ rfl
      hz3 hz4 rfl rfl neg_zero rfl rfl rfl

/-- Vanishing of `R` recovers the displayed residual tensor, including every coefficient. -/
theorem singularSliceOne_eq_residual (A : Tensor3 ℂ 3 3 3)
    (h : SingularSliceOneRelations A) (hr : ∀ x y z, singularSliceR A x y z = 0) :
    singularSliceNormalized A 1 = singularSliceResidual (singularSliceResidualOf A) := by
  have h100 := hr 1 0 0
  have h010 := hr 0 1 0
  have h001 := hr 0 0 1
  have h110 := hr 1 1 0
  have h101 := hr 1 0 1
  have h011 := hr 0 1 1
  simp only [singularSliceR, one_pow, zero_pow two_ne_zero, mul_zero,
    mul_one, add_zero, zero_add, sub_zero] at h100 h010 h001 h110 h101 h011
  have h₁ : A 0 1 2 = 0 := neg_eq_zero.mp h100
  have h₂ : A 1 0 2 = 0 := h010
  rw [zero_sub, neg_eq_zero] at h001
  have h₆ : A 1 2 0 = A 2 0 0 - A 2 2 2 := by
    apply sub_eq_zero.mp; rw [← h001]; abel
  have h₃ : A 1 1 2 = A 0 0 2 := by
    rw [h₁, h₂, neg_zero, zero_sub, add_zero, neg_eq_zero] at h110
    exact sub_eq_zero.mp h110
  have h₄ : A 2 1 2 = A 0 1 1 - A 0 2 2 := by
    rw [h₁, neg_zero, zero_add, h₆] at h101
    apply sub_eq_zero.mp; rw [← neg_eq_zero.mpr h101]; abel
  have h₅ : A 2 0 2 = A 1 2 2 - A 1 0 0 := by
    rw [h₂, zero_add, h₆] at h011
    apply sub_eq_zero.mp; rw [← h011]; abel
  exact singularSliceOne_eq_residual_aux A h.zero₁ h.zero₂ h.zero₃ h.zero₄ h.diag h.upper
    h.lower₁ h.lower₂ h.lower₃ h₁ h₂ h₃ h₄ h₅ h₆

private lemma assemblyCombination_001 (T : Tensor3 ℂ 4 4 4) (α : ℂ) :
    assemblyCombination T ![0, 0, 1, α] = T 2 + α • T 3 := by
  rw [assemblyCombination, Fin.sum_univ_four]
  simp only [vec4_0, vec4_1, vec4_2, vec4_3, zero_smul, zero_add, one_smul]

private lemma zero_add_mul_zero (a : ℂ) : (0 : ℂ) + a * 0 = 0 := by simp

private lemma vecMulVec_e2 (v : AssemblyVector) :
    Matrix.vecMulVec ![0, 0, 1, 0] v =
      !![0, 0, 0, 0; 0, 0, 0, 0; v 0, v 1, v 2, v 3; 0, 0, 0, 0] := by
  ext i j
  cases i using fin4_rec <;> cases j using fin4_rec <;>
    dsimp [Matrix.vecMulVec, vec4_0, vec4_1, vec4_2, vec4_3] <;>
    simp only [zero_mul, one_mul]

/-- The `q = 0` exit uses the explicit nonzero row vector `(0,0,1,m₂₃₁)`. -/
theorem singularSliceOne_small_of_q (A : Tensor3 ℂ 3 3 3)
    (h : SingularSliceOneRelations A) (hq : ∀ x y, singularSliceQ A x y = 0) :
    AssemblySmallSlice (singularSliceNormalized A 1) := by
  have h10 := hq 1 0
  have h01 := hq 0 1
  have h11 := hq 1 1
  simp only [singularSliceQ, one_pow, zero_pow two_ne_zero, mul_zero, mul_one,
    sub_zero, zero_sub] at h10 h01 h11
  have hα : A 2 1 0 = 0 := h10
  have hβ : A 2 0 1 = 0 := neg_eq_zero.mp h01
  have hγ : A 2 0 0 = A 2 1 1 := by
    rw [hα, hβ, zero_sub, sub_zero, neg_eq_zero] at h11
    exact sub_eq_zero.mp h11
  let c : AssemblyVector := ![0, 0, 1, A 1 2 0]
  have hc : c ≠ 0 := by
    intro hz
    have hz₂ := congrFun hz 2
    norm_num [c] at hz₂
  refine ⟨1, c, hc, ?_⟩
  have he : assemblyCombination (assemblyView 1 (singularSliceNormalized A 1)) c =
      Matrix.vecMulVec ![0, 0, 1, 0]
        ![A 0 2 2, A 1 2 2, A 2 2 2 + A 1 2 0, 1] := by
    rw [assemblyCombination_001, vecMulVec_e2]
    ext i j
    cases i using fin4_rec <;> cases j using fin4_rec <;>
      dsimp [assemblyView, modeA, singularSliceNormalized, singularSliceBorder,
        singularSliceRankThree, vec4_0, vec4_1, vec4_2, vec4_3]
    · rw [h.lower₁, hα, neg_zero]; exact zero_add_mul_zero _
    · rw [mul_neg, mul_one, add_neg_cancel]
    · rw [h.zero₃, neg_zero]; exact zero_add_mul_zero _
    · exact zero_add_mul_zero _
    · rw [h.lower₃, hγ, mul_one]; abel
    · rw [h.lower₂, hβ]; exact zero_add_mul_zero _
    · rw [h.zero₄]; exact zero_add_mul_zero _
    · exact zero_add_mul_zero _
    · simp only [mul_zero, add_zero]
    · simp only [mul_zero, add_zero]
    · simp only [mul_one]
    · simp only [mul_zero, add_zero]
    · exact zero_add_mul_zero _
    · exact zero_add_mul_zero _
    · exact zero_add_mul_zero _
    · exact zero_add_mul_zero _
  change (assemblyCombination (assemblyView 1 (singularSliceNormalized A 1)) c).rank ≤ 1
  rw [he]
  exact Matrix.rank_vecMulVec_le _ _

/-- The complete nonzero-border case is independent of any classification gap. -/
theorem gap_singularSliceOneBorder : Gap_SingularSliceOneBorder := by
  intro A hc hq
  have h := singularSliceOne_relations A hc
  have hlin (x y z : ℂ) : singularSliceLinear A x y z = singularSliceLinearOne A x y z := by
    ext i j
    cases i using fin3_rec <;> cases j using fin3_rec <;>
      dsimp [singularSliceLinear, singularSliceLinearOne, vec3_0, vec3_1, vec3_2] <;>
      simp only [h.zero₁, h.zero₂, h.zero₃, h.zero₄, h.diag, h.upper,
        h.lower₁, h.lower₂, h.lower₃, mul_zero, zero_add, add_zero, mul_neg, neg_mul]
  have hprod (x y z : ℂ) : singularSliceQ A x y * singularSliceR A x y z = 0 := by
    rw [← singularSliceLinearOne_quartic, ← hlin x y z]
    exact hq x y z
  rcases singularSliceQR_zero_or A hprod with hzero | hzero
  · exact Or.inl (singularSliceOne_small_of_q A h hzero)
  · exact Or.inr ⟨singularSliceResidualOf A, singularSliceOne_eq_residual A h hzero⟩

/-- The column factor in the zero-border quartic. -/
def singularSliceColumnFactor {K : Type*} [CommRing K]
    (A : Tensor3 K 3 3 3) (x y z : K) : K :=
  -y * singularSliceLinear A x y z 0 2 + x * singularSliceLinear A x y z 1 2

/-- The row factor in the zero-border quartic. -/
def singularSliceRowFactor {K : Type*} [CommRing K]
    (A : Tensor3 K 3 3 3) (x y z : K) : K :=
  x * singularSliceLinear A x y z 2 0 + y * singularSliceLinear A x y z 2 1

/-- The zero-border factorization is split in the polynomial ring, before evaluation. -/
theorem singularSliceZero_factor_zero_or (A : Tensor3 ℂ 3 3 3)
    (hc : ∀ x y z, singularSliceCubic (singularSliceLinear A x y z) x y 0 = 0)
    (hq : ∀ x y z, singularSliceQuartic (singularSliceLinear A x y z) x y 0 = 0) :
    (∀ x y z, singularSliceColumnFactor A x y z = 0) ∨
      (∀ x y z, singularSliceRowFactor A x y z = 0) := by
  let m (i j : Fin 3) : MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.X 0 * MvPolynomial.C (A 0 i j) +
      MvPolynomial.X 1 * MvPolynomial.C (A 1 i j) +
      MvPolynomial.X 2 * MvPolynomial.C (A 2 i j)
  let f := -MvPolynomial.X 1 * m 0 2 + MvPolynomial.X 0 * m 1 2
  let g := MvPolynomial.X 0 * m 2 0 + MvPolynomial.X 1 * m 2 1
  have hfe (v : Fin 3 → ℂ) : MvPolynomial.eval v f = singularSliceColumnFactor A (v 0) (v 1) (v 2) := by
    simp [f, m, singularSliceColumnFactor, singularSliceLinear]
  have hge (v : Fin 3 → ℂ) : MvPolynomial.eval v g = singularSliceRowFactor A (v 0) (v 1) (v 2) := by
    simp [g, m, singularSliceRowFactor, singularSliceLinear]
  have hp : f * g = 0 := by
    apply MvPolynomial.funext
    intro v
    have he := singularSliceQuartic_zero_factor
      (singularSliceLinear A (v 0) (v 1) (v 2)) (v 0) (v 1)
    rw [hc (v 0) (v 1) (v 2), hq (v 0) (v 1) (v 2), mul_zero, sub_zero] at he
    rw [map_mul, hfe, hge, map_zero]
    exact he.symm
  rcases mul_eq_zero.mp hp with hf | hg
  · left
    intro x y z
    have he := congrArg (MvPolynomial.eval ![x, y, z]) hf
    rw [hfe, map_zero] at he
    exact he
  · right
    intro x y z
    have he := congrArg (MvPolynomial.eval ![x, y, z]) hg
    rw [hge, map_zero] at he
    exact he

/-- Each vanishing zero-border factor supplies a nonzero contraction of rank at most one. -/
theorem singularSliceZero_small_of_factors (A : Tensor3 ℂ 3 3 3)
    (h : (∀ x y z, singularSliceColumnFactor A x y z = 0) ∨
      (∀ x y z, singularSliceRowFactor A x y z = 0)) :
    AssemblySmallSlice (singularSliceNormalized A 0) := by
  rcases h with h | h
  · have h100 := h 1 0 0
    have h010 := h 0 1 0
    have h110 := h 1 1 0
    have h101 := h 1 0 1
    have h011 := h 0 1 1
    simp only [singularSliceColumnFactor, singularSliceLinear, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, zero_mul, one_mul, neg_one_mul,
      neg_zero, add_zero, zero_add] at h100 h010 h110 h101 h011
    have h₁ : A 0 1 2 = 0 := h100
    have h₂ : A 1 0 2 = 0 := neg_eq_zero.mp h010
    have h₃ : A 1 1 2 = A 0 0 2 := by
      rw [h₁, h₂, add_zero, zero_add] at h110
      exact (neg_add_eq_zero.mp h110).symm
    have h₄ : A 2 1 2 = 0 := by rwa [h₁, zero_add] at h101
    have h₅ : A 2 0 2 = 0 := by rwa [h₂, zero_add, neg_eq_zero] at h011
    let c : AssemblyVector := ![0, 0, 1, -A 0 0 2]
    have hc : c ≠ 0 := by
      intro hz
      have hz₂ := congrFun hz 2
      norm_num [c] at hz₂
    refine ⟨2, c, hc, ?_⟩
    have he : assemblyCombination (assemblyView 2 (singularSliceNormalized A 0)) c =
        Matrix.vecMulVec ![0, 0, 1, 0] ![A 0 2 2, A 1 2 2, A 2 2 2, 1] := by
      rw [assemblyCombination_001, vecMulVec_e2]
      ext i j
      cases i using fin4_rec <;> cases j using fin4_rec <;>
        dsimp [assemblyView, modeB, singularSliceNormalized, singularSliceBorder,
          singularSliceRankThree, vec4_0, vec4_1, vec4_2, vec4_3]
      · rw [mul_one, add_neg_cancel]
      · rw [h₂]; exact zero_add_mul_zero _
      · rw [h₅]; exact zero_add_mul_zero _
      · exact zero_add_mul_zero _
      · rw [h₁]; exact zero_add_mul_zero _
      · rw [h₃, mul_one, add_neg_cancel]
      · rw [h₄]; exact zero_add_mul_zero _
      · exact zero_add_mul_zero _
      · simp only [mul_zero, add_zero]
      · simp only [mul_zero, add_zero]
      · simp only [mul_zero, add_zero]
      · simp only [mul_zero, add_zero]
      · exact zero_add_mul_zero _
      · exact zero_add_mul_zero _
      · exact zero_add_mul_zero _
      · exact zero_add_mul_zero _
    change (assemblyCombination (assemblyView 2 (singularSliceNormalized A 0)) c).rank ≤ 1
    rw [he]
    exact Matrix.rank_vecMulVec_le _ _
  · have h100 := h 1 0 0
    have h010 := h 0 1 0
    have h110 := h 1 1 0
    have h101 := h 1 0 1
    have h011 := h 0 1 1
    simp only [singularSliceRowFactor, singularSliceLinear, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, zero_mul, one_mul,
      add_zero, zero_add] at h100 h010 h110 h101 h011
    have h₁ : A 0 2 0 = 0 := h100
    have h₂ : A 1 2 1 = 0 := h010
    have h₃ : A 1 2 0 = -A 0 2 1 := by
      rw [h₁, h₂, zero_add, add_zero] at h110
      exact eq_neg_of_add_eq_zero_left h110
    have h₄ : A 2 2 0 = 0 := by rwa [h₁, zero_add] at h101
    have h₅ : A 2 2 1 = 0 := by rwa [h₂, zero_add] at h011
    let c : AssemblyVector := ![0, 0, 1, -A 0 2 1]
    have hc : c ≠ 0 := by
      intro hz
      have hz₂ := congrFun hz 2
      norm_num [c] at hz₂
    refine ⟨1, c, hc, ?_⟩
    have he : assemblyCombination (assemblyView 1 (singularSliceNormalized A 0)) c =
        Matrix.vecMulVec ![0, 0, 1, 0] ![A 0 2 2, A 1 2 2, A 2 2 2, 1] := by
      rw [assemblyCombination_001, vecMulVec_e2]
      ext i j
      cases i using fin4_rec <;> cases j using fin4_rec <;>
        dsimp [assemblyView, modeA, singularSliceNormalized, singularSliceBorder,
          singularSliceRankThree, vec4_0, vec4_1, vec4_2, vec4_3]
      · rw [h₁, neg_zero]; exact zero_add_mul_zero _
      · rw [h₃, mul_neg, mul_one, neg_neg, neg_add_cancel]
      · rw [h₄, neg_zero]; exact zero_add_mul_zero _
      · exact zero_add_mul_zero _
      · rw [mul_one, add_neg_cancel]
      · rw [h₂]; exact zero_add_mul_zero _
      · rw [h₅]; exact zero_add_mul_zero _
      · exact zero_add_mul_zero _
      · simp only [mul_zero, add_zero]
      · simp only [mul_zero, add_zero]
      · simp only [mul_zero, add_zero]
      · simp only [mul_zero, add_zero]
      · exact zero_add_mul_zero _
      · exact zero_add_mul_zero _
      · exact zero_add_mul_zero _
      · exact zero_add_mul_zero _
    change (assemblyCombination (assemblyView 1 (singularSliceNormalized A 0)) c).rank ≤ 1
    rw [he]
    exact Matrix.rank_vecMulVec_le _ _

/-- The complete zero-border case needs no remaining classification hypothesis. -/
theorem gap_singularSliceZeroBorder : Gap_SingularSliceZeroBorder := by
  intro A hc hq
  exact singularSliceZero_small_of_factors A (singularSliceZero_factor_zero_or A hc hq)

/-- Only the coordinate-normalization stage remains after the opening rank split. -/
theorem gap_singularSliceReduction_of_borderNormalization
    (hborder : Gap_SingularSliceBorderNormalization) : Gap_SingularSliceReduction :=
  gap_singularSliceReduction_of_subgaps hborder
    gap_singularSliceZeroBorder gap_singularSliceOneBorder

end Maxrank444
