module

public import Maxrank444.Closure.Step3Repeated

/-!
# The zero-z quotient in the two-row repeated-plane case

Exact shear and determinant calculations for §3.1 of
`docs/research/step3_final_closure.md`, including the proportional-factor case.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.RepeatedTwoZeroZ

open scoped BigOperators Polynomial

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

private lemma dot_lin (u v w : Step3Vector2) (x y : ℂ) :
    u ⬝ᵥ (x • v + y • w) = x * (u ⬝ᵥ v) + y * (u ⬝ᵥ w) := by
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]

private lemma dot_vec2 (u : Step3Vector2) (x y : ℂ) :
    u ⬝ᵥ ![x, y] = x * (u ⬝ᵥ ![1, 0]) + y * (u ⬝ᵥ ![0, 1]) := by
  have hv : (![x, y] : Step3Vector2) = x • ![1, 0] + y • ![0, 1] := by
    funext i; cases i using fin2_rec <;> simp
  rw [hv, dot_lin]

private lemma dot_sub_smul (u v : Step3Vector2) (c : ℂ) (w : Step3Vector2) :
    (fun j ↦ u j - c * v j) ⬝ᵥ w = u ⬝ᵥ w - c * (v ⬝ᵥ w) := by
  simp only [dotProduct, Fin.sum_univ_two, sub_mul, mul_assoc]
  ring

private lemma neg_lin_zero (x y : ℂ) : -(x : ℂ) = x * (-1) + y * (-0) := by
  rw [neg_zero, mul_zero, add_zero, mul_neg_one]

private lemma zero_lin (x y : ℂ) : (0 : ℂ) = x * 0 + y * 0 := by
  rw [mul_zero, mul_zero, add_zero]

private lemma id0_lin (x y : ℂ) : x = x * 1 + y * 0 := by
  rw [mul_one, mul_zero, add_zero]

private lemma id1_lin (x y : ℂ) : y = x * 0 + y * 1 := by
  rw [mul_zero, mul_one, zero_add]

private lemma scale0_lin (k x y : ℂ) : k * x = x * (k * 1) + y * (k * 0) := by
  rw [mul_one, mul_zero, mul_zero, add_zero, mul_comm]

private lemma residual_row0 (P : Fin 3 → Step3Matrix2) (h r : Fin 3 → Step3Vector2)
    (a g : Step3Matrix2) (w : Step3Vector2) :
    step3RepeatedResidual P h r a g w 0 =
      ![a 0 ⬝ᵥ w, P 0 0 ⬝ᵥ w, P 1 0 ⬝ᵥ w, P 2 0 ⬝ᵥ w] := rfl

private lemma residual_row1 (P : Fin 3 → Step3Matrix2) (h r : Fin 3 → Step3Vector2)
    (a g : Step3Matrix2) (w : Step3Vector2) :
    step3RepeatedResidual P h r a g w 1 =
      ![a 1 ⬝ᵥ w, P 0 1 ⬝ᵥ w, P 1 1 ⬝ᵥ w, P 2 1 ⬝ᵥ w] := rfl

private lemma residual_row2 (P : Fin 3 → Step3Matrix2) (h r : Fin 3 → Step3Vector2)
    (a g : Step3Matrix2) (w : Step3Vector2) :
    step3RepeatedResidual P h r a g w 2 =
      ![w 0, g 0 ⬝ᵥ w, g 1 ⬝ᵥ w, h 2 ⬝ᵥ w] := rfl

private lemma residual_row3 (P : Fin 3 → Step3Matrix2) (h r : Fin 3 → Step3Vector2)
    (a g : Step3Matrix2) (w : Step3Vector2) :
    step3RepeatedResidual P h r a g w 3 =
      ![w 1, r 0 ⬝ᵥ w, r 1 ⬝ᵥ w, r 2 ⬝ᵥ w] := rfl

private lemma vec4_apply0 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
private lemma vec4_apply1 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
private lemma vec4_apply2 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
private lemma vec4_apply3 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

/-- Subtract the quotient times the last row from the first two rows. -/
def shearP (P : Fin 3 → Step3Matrix2) (r : Fin 3 → Step3Vector2)
    (ell : Fin 3 → ℂ) : Fin 3 → Step3Matrix2 :=
  fun u i j ↦ P u i j - ell i.castSucc * r u j

/-- The coefficients of `Jp d`, with `J(p₁,p₂)=(-p₂,p₁)`. -/
def normalP (d : Step3Vector2) : Fin 3 → Step3Matrix2 :=
  ![!![0, 0; d 0, d 1], !![-d 0, -d 1; 0, 0], 0]

/-- The syzygy `pᵀ(P-lr)=0` is the constant row times `Jp`. -/
theorem shearP_normal_form (P : Fin 3 → Step3Matrix2)
    (r : Fin 3 → Step3Vector2) (ell : Fin 3 → ℂ)
    (hrel : Step3RepeatedRowRelation P r ell) (hz : ell 2 = 0) :
    ∃ d : Step3Vector2, shearP P r ell = normalP d := by
  have he (x : Fin 3 → ℂ) (j : Fin 2) :
      x 0 * (x 0 * P 0 0 j + (x 1 * P 1 0 j + x 2 * P 2 0 j)) +
        x 1 * (x 0 * P 0 1 j + (x 1 * P 1 1 j + x 2 * P 2 1 j)) =
      (x 0 * ell 0 + x 1 * ell 1) *
        (x 0 * r 0 j + (x 1 * r 1 j + x 2 * r 2 j)) := by
    simpa [Fin.sum_univ_succ, hz] using hrel x j
  have h0 (j : Fin 2) : P 0 0 j = ell 0 * r 0 j := by
    simpa using he ![1, 0, 0] j
  have h1 (j : Fin 2) : P 1 1 j = ell 1 * r 1 j := by
    simpa using he ![0, 1, 0] j
  have h01 (j : Fin 2) : P 1 0 j + P 0 1 j =
      ell 0 * r 1 j + ell 1 * r 0 j := by
    have hs := he ![1, 1, 0] j
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      one_mul, zero_mul, add_zero] at hs
    linear_combination hs - h0 j - h1 j
  have h20 (j : Fin 2) : P 2 0 j = ell 0 * r 2 j := by
    have hs := he ![1, 0, 1] j
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      one_mul, zero_mul, zero_add, add_zero] at hs
    linear_combination hs - h0 j
  have h21 (j : Fin 2) : P 2 1 j = ell 1 * r 2 j := by
    have hs := he ![0, 1, 1] j
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      one_mul, zero_mul, zero_add] at hs
    linear_combination hs - h1 j
  refine ⟨fun j ↦ P 0 1 j - ell 1 * r 0 j, ?_⟩
  ext u i j
  cases u using fin3_rec
  · cases i using fin2_rec <;> cases j using fin2_rec
    · exact sub_eq_zero.mpr (h0 0)
    · exact sub_eq_zero.mpr (h0 1)
    · rfl
    · rfl
  · cases i using fin2_rec <;> cases j using fin2_rec
    · change P 1 0 0 - ell 0 * r 1 0 = -(P 0 1 0 - ell 1 * r 0 0)
      linear_combination h01 0
    · change P 1 0 1 - ell 0 * r 1 1 = -(P 0 1 1 - ell 1 * r 0 1)
      linear_combination h01 1
    · exact sub_eq_zero.mpr (h1 0)
    · exact sub_eq_zero.mpr (h1 1)
  · cases i using fin2_rec
    · exact sub_eq_zero.mpr (h20 j)
    · exact sub_eq_zero.mpr (h21 j)

/-- The unipotent row operation implementing the shear in the residual pencil. -/
def shear (ell : Fin 3 → ℂ) : AssemblyMatrix :=
  !![1, 0, 0, -ell 0; 0, 1, 0, -ell 1; 0, 0, 1, 0; 0, 0, 0, 1]

/-- Only the first column's free entries change under the shear. -/
def shearA (a : Step3Matrix2) (ell : Fin 3 → ℂ) : Step3Matrix2 :=
  fun i j ↦ a i j - if j = 1 then ell i.castSucc else 0

private lemma shear_mul_row0 (ell : Fin 3 → ℂ) (M : AssemblyMatrix) (j : Fin 4) :
    (shear ell * M) 0 j = M 0 j - ell 0 * M 3 j := by
  simp [shear, Matrix.mul_apply, Fin.sum_univ_four, sub_eq_add_neg]

private lemma shear_mul_row1 (ell : Fin 3 → ℂ) (M : AssemblyMatrix) (j : Fin 4) :
    (shear ell * M) 1 j = M 1 j - ell 1 * M 3 j := by
  simp [shear, Matrix.mul_apply, Fin.sum_univ_four, sub_eq_add_neg]

private lemma shear_mul_row2 (ell : Fin 3 → ℂ) (M : AssemblyMatrix) (j : Fin 4) :
    (shear ell * M) 2 j = M 2 j := by
  simp [shear, Matrix.mul_apply, Fin.sum_univ_four]

private lemma shear_mul_row3 (ell : Fin 3 → ℂ) (M : AssemblyMatrix) (j : Fin 4) :
    (shear ell * M) 3 j = M 3 j := by
  simp [shear, Matrix.mul_apply, Fin.sum_univ_four]

private lemma dot_shearA (a : Step3Matrix2) (ell : Fin 3 → ℂ) (i : Fin 2) (w : Step3Vector2) :
    shearA a ell i ⬝ᵥ w = a i ⬝ᵥ w - ell i.castSucc * w 1 := by
  simp [shearA, dotProduct, Fin.sum_univ_two]
  ring

theorem residual_shear (P : Fin 3 → Step3Matrix2) (h r : Fin 3 → Step3Vector2)
    (a g : Step3Matrix2) (ell : Fin 3 → ℂ) (w : Step3Vector2) :
    step3RepeatedResidual (shearP P r ell) h r (shearA a ell) g w =
      shear ell * step3RepeatedResidual P h r a g w := by
  ext i j
  cases i using fin4_rec
  · rw [shear_mul_row0, residual_row0, residual_row0, residual_row3]
    cases j using fin4_rec
    · rw [vec4_apply0, vec4_apply0, vec4_apply0]; exact dot_shearA a ell 0 w
    · rw [vec4_apply1, vec4_apply1, vec4_apply1]; exact dot_sub_smul (P 0 0) (r 0) (ell 0) w
    · rw [vec4_apply2, vec4_apply2, vec4_apply2]; exact dot_sub_smul (P 1 0) (r 1) (ell 0) w
    · rw [vec4_apply3, vec4_apply3, vec4_apply3]; exact dot_sub_smul (P 2 0) (r 2) (ell 0) w
  · rw [shear_mul_row1, residual_row1, residual_row1, residual_row3]
    cases j using fin4_rec
    · rw [vec4_apply0, vec4_apply0, vec4_apply0]; exact dot_shearA a ell 1 w
    · rw [vec4_apply1, vec4_apply1, vec4_apply1]; exact dot_sub_smul (P 0 1) (r 0) (ell 1) w
    · rw [vec4_apply2, vec4_apply2, vec4_apply2]; exact dot_sub_smul (P 1 1) (r 1) (ell 1) w
    · rw [vec4_apply3, vec4_apply3, vec4_apply3]; exact dot_sub_smul (P 2 1) (r 2) (ell 1) w
  · rw [shear_mul_row2, residual_row2, residual_row2]
  · rw [shear_mul_row3, residual_row3, residual_row3]

theorem det_shear (ell : Fin 3 → ℂ) : (shear ell).det = 1 := by
  have hu : (shear ell).BlockTriangular id := by
    intro i j hij
    cases i using fin4_rec <;> cases j using fin4_rec <;>
      first | exact absurd hij (by decide) | rfl
  rw [Matrix.det_of_isUpperTriangular hu, Fin.prod_univ_four]
  simp [shear]

theorem adjugate_shear_cancel (ell : Fin 3 → ℂ) (B C : AssemblyMatrix) :
    (shear ell * C).adjugate * (shear ell * B) = C.adjugate * B := by
  rw [Matrix.adjugate_mul_distrib, Matrix.mul_assoc,
    ← Matrix.mul_assoc (shear ell).adjugate, Matrix.adjugate_mul,
    det_shear, one_smul, Matrix.one_mul]

theorem spectral_shear_forward (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2) (ell : Fin 3 → ℂ)
    (hs : Step3RepeatedSpectral P h r) :
    Step3RepeatedSpectral (shearP P r ell) h r := by
  obtain ⟨a, g, S, hC, hsep⟩ := hs
  refine ⟨shearA a ell, g, S, ?_, ?_⟩
  · simpa only [residual_shear, Matrix.det_mul, det_shear, one_mul] using hC
  · simpa only [residual_shear, adjugate_shear_cancel] using hsep

theorem shearP_inverse (P : Fin 3 → Step3Matrix2)
    (r : Fin 3 → Step3Vector2) (ell : Fin 3 → ℂ) :
    shearP (shearP P r ell) r (-ell) = P := by
  ext u i j
  simp [shearP]

theorem spectral_shear_iff (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2) (ell : Fin 3 → ℂ) :
    Step3RepeatedSpectral (shearP P r ell) h r ↔
      Step3RepeatedSpectral P h r := by
  constructor
  · intro hs
    simpa only [shearP_inverse] using
      spectral_shear_forward (shearP P r ell) h r (-ell) hs
  · exact spectral_shear_forward P h r ell

/-- Formula (7), over an arbitrary commutative ring. -/
theorem block_det {R : Type*} [CommRing R]
    (α β δ ξ η a₀ a₁ g₀ g₁ r₀ r₁ : R) :
    ( !![a₀, 0, -α, 0; a₁, α, 0, 0;
         ξ, g₀, g₁, β; η, r₀, r₁, δ] : Matrix (Fin 4) (Fin 4) R).det =
      α * (α * (ξ * δ - η * β) - δ * (g₀ * a₁ - g₁ * a₀) +
        β * (r₀ * a₁ - r₁ * a₀)) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.val_zero, pow_zero, one_mul, Fin.val_two, even_two, Even.neg_one_pow,
    zero_mul, mul_zero, add_zero]
  simp [Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]
  ring

/-- The sheared residual, before expanding its determinant. -/
theorem residual_normal_entries (d : Step3Vector2) (h r : Fin 3 → Step3Vector2)
    (a g : Step3Matrix2) (w : Step3Vector2) :
    step3RepeatedResidual (normalP d) h r a g w =
      !![a 0 ⬝ᵥ w, 0, -(d ⬝ᵥ w), 0;
         a 1 ⬝ᵥ w, d ⬝ᵥ w, 0, 0;
         w 0, g 0 ⬝ᵥ w, g 1 ⬝ᵥ w, h 2 ⬝ᵥ w;
         w 1, r 0 ⬝ᵥ w, r 1 ⬝ᵥ w, r 2 ⬝ᵥ w] := by
  ext i j
  cases i using fin4_rec
  · rw [residual_row0, show (!![a 0 ⬝ᵥ w, 0, -(d ⬝ᵥ w), 0;
        a 1 ⬝ᵥ w, d ⬝ᵥ w, 0, 0;
        w 0, g 0 ⬝ᵥ w, g 1 ⬝ᵥ w, h 2 ⬝ᵥ w;
        w 1, r 0 ⬝ᵥ w, r 1 ⬝ᵥ w, r 2 ⬝ᵥ w] : AssemblyMatrix) 0 =
        ![a 0 ⬝ᵥ w, 0, -(d ⬝ᵥ w), 0] from rfl]
    cases j using fin4_rec
    · rfl
    · simp [normalP, dotProduct]
    · simp only [vec4_apply2, normalP, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    · simp [normalP]
  · rw [residual_row1, show (!![a 0 ⬝ᵥ w, 0, -(d ⬝ᵥ w), 0;
        a 1 ⬝ᵥ w, d ⬝ᵥ w, 0, 0;
        w 0, g 0 ⬝ᵥ w, g 1 ⬝ᵥ w, h 2 ⬝ᵥ w;
        w 1, r 0 ⬝ᵥ w, r 1 ⬝ᵥ w, r 2 ⬝ᵥ w] : AssemblyMatrix) 1 =
        ![a 1 ⬝ᵥ w, d ⬝ᵥ w, 0, 0] from rfl]
    cases j using fin4_rec
    · rfl
    · simp [normalP, dotProduct, Fin.sum_univ_two]
    · simp [normalP, dotProduct]
    · simp [normalP]
  · rw [residual_row2]; rfl
  · rw [residual_row3]; rfl

/-- Formula (7) for the actual residual pencil after the shear. -/
theorem residual_det (d : Step3Vector2) (h r : Fin 3 → Step3Vector2)
    (a g : Step3Matrix2) (w : Step3Vector2) :
    (step3RepeatedResidual (normalP d) h r a g w).det =
      (d ⬝ᵥ w) * ((d ⬝ᵥ w) * (w 0 * (r 2 ⬝ᵥ w) - w 1 * (h 2 ⬝ᵥ w)) -
        (r 2 ⬝ᵥ w) * ((g 0 ⬝ᵥ w) * (a 1 ⬝ᵥ w) - (g 1 ⬝ᵥ w) * (a 0 ⬝ᵥ w)) +
        (h 2 ⬝ᵥ w) * ((r 0 ⬝ᵥ w) * (a 1 ⬝ᵥ w) -
          (r 1 ⬝ᵥ w) * (a 0 ⬝ᵥ w))) := by
  rw [residual_normal_entries, block_det]

/-- A spanning two-row family has no common nonzero annihilator. -/
theorem rows_detect (r : Fin 3 → Step3Vector2) (hd : step3RowDimension r = 2)
    (w : Step3Vector2) (hr : ∀ u, r u ⬝ᵥ w = 0) : w = 0 := by
  let R := Fintype.linearCombination ℂ r
  have htop : Submodule.span ℂ (Set.range r) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by simpa [step3RowDimension] using hd)
  have hR : Function.Surjective R :=
    (span_range_eq_top_iff_surjective_fintypeLinearCombination ℂ r).mp htop
  funext j
  obtain ⟨x, hx⟩ := hR (Pi.single j 1)
  have he := congrArg (fun v : Step3Vector2 ↦ v ⬝ᵥ w) hx
  change (∑ u, x u • r u) ⬝ᵥ w = _ at he
  simpa [sum_dotProduct, smul_dotProduct, hr] using he.symm

/-- At the fixed zero of `α`, proportionality of `δ` forces the `p`-row
to be nonzero. This is the row-span step in the proportional-factor case. -/
theorem proportional_rp_ne_zero (r : Fin 3 → Step3Vector2)
    (hd : step3RowDimension r = 2) (w : Step3Vector2) (hw : w ≠ 0)
    (hz : r 2 ⬝ᵥ w = 0) : ![r 0 ⬝ᵥ w, r 1 ⬝ᵥ w] ≠ 0 := by
  intro he
  apply hw
  apply rows_detect r hd w
  intro u
  cases u using fin3_rec
  · simpa using congrFun he 0
  · simpa using congrFun he 1
  · exact hz

/-- Coefficients of a homogeneous cubic in the normalized binary coordinates. -/
def cubic (c : Fin 4 → ℂ) (x y : ℂ) : ℂ :=
  c 0 * x ^ 3 + c 1 * x ^ 2 * y + c 2 * x * y ^ 2 + c 3 * y ^ 3

/-- The free row that replaces the cubic by `c₃(y³-x³)` when `δ=kα`.
The only denominator is the explicitly nonzero proportionality constant. -/
def proportionalG (k : ℂ) (c : Fin 4 → ℂ) : Step3Matrix2 :=
  !![(c 0 + c 3) / k, c 1 / k; 0, c 2 / k]

theorem proportional_cubic_prescription (k : ℂ) (hk : k ≠ 0)
    (c : Fin 4 → ℂ) (x y : ℂ) :
    cubic c x y - (k * x) *
      ((proportionalG k c 0 ⬝ᵥ ![x, y]) * x +
        (proportionalG k c 1 ⬝ᵥ ![x, y]) * y) =
      c 3 * (y ^ 3 - x ^ 3) := by
  have h0 : k * (proportionalG k c 0 ⬝ᵥ ![x, y]) = (c 0 + c 3) * x + c 1 * y := by
    simp only [proportionalG, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hk, ← mul_assoc, mul_div_cancel₀ _ hk]
  have h1 : k * (proportionalG k c 1 ⬝ᵥ ![x, y]) = c 2 * y := by
    simp only [proportionalG, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add]
    rw [← mul_assoc, mul_div_cancel₀ _ hk]
  have hmul : (k * x) * ((proportionalG k c 0 ⬝ᵥ ![x, y]) * x +
      (proportionalG k c 1 ⬝ᵥ ![x, y]) * y) =
      x * ((k * (proportionalG k c 0 ⬝ᵥ ![x, y])) * x +
        (k * (proportionalG k c 1 ⬝ᵥ ![x, y])) * y) := by ring
  rw [hmul, h0, h1, cubic]
  ring

/-- The resulting affine spectral polynomial has a simple zero at zero and
three further simple zeros. This includes all nonzero proportional scales. -/
theorem binomial_quartic_separable (k : ℂ) (hk : k ≠ 0) :
    (Polynomial.X * (Polynomial.X ^ 3 - Polynomial.C (k ^ 3)) : ℂ[X]).Separable := by
  have hc := Polynomial.separable_X_pow_sub_C (n := 3) (k ^ 3)
    (by norm_num : (3 : ℂ) ≠ 0) (pow_ne_zero 3 hk)
  apply Polynomial.separable_X.mul hc
  refine ⟨Polynomial.C ((k ^ 3)⁻¹) * Polynomial.X ^ 2,
    -Polynomial.C ((k ^ 3)⁻¹), ?_⟩
  calc
    _ = Polynomial.C ((k ^ 3)⁻¹) * Polynomial.C (k ^ 3) := by ring
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ (pow_ne_zero 3 hk), map_one]

/-- A prescribed homogeneous determinant gives the adjugate spectral polynomial
without eigenvalue choices or numerical specialization. -/
theorem binomial_charpoly (B C : AssemblyMatrix) (k : ℂ) (hk : k ≠ 0)
    (hdet : ∀ x y : ℂ, (x • C + y • B).det = k * x * (y ^ 3 - x ^ 3)) :
    (C.adjugate * B).charpoly =
      Polynomial.X * (Polynomial.X ^ 3 - Polynomial.C (k ^ 3)) := by
  have hC : C.det = -k := by simpa using hdet 1 0
  have hCne : C.det ≠ 0 := by simpa only [hC, neg_ne_zero] using hk
  have hm (t : ℂ) : C * (Matrix.scalar (Fin 4) t - C.adjugate * B) =
      t • C + (-C.det) • B := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.mul_adjugate,
      Matrix.smul_mul, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
      Matrix.mul_smul, Matrix.mul_one]
    simp only [sub_eq_add_neg, neg_smul, Matrix.one_mul]
  have he (t : ℂ) : C.det * (C.adjugate * B).charpoly.eval t =
      k * t * ((-C.det) ^ 3 - t ^ 3) := by
    rw [Matrix.eval_charpoly, ← Matrix.det_mul, hm]
    exact hdet t (-C.det)
  apply Polynomial.funext
  intro t
  apply mul_left_cancel₀ hCne
  rw [he, hC]
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_C]
  ring

/-- The binomial determinant prescription is already an exact spectral witness
for its two displayed matrix slices. -/
theorem binomial_pencil_spectral (B C : AssemblyMatrix) (k : ℂ) (hk : k ≠ 0)
    (hdet : ∀ x y : ℂ, (x • C + y • B).det = k * x * (y ^ 3 - x ^ 3)) :
    C.det ≠ 0 ∧ (C.adjugate * B).charpoly.Separable := by
  constructor
  · have hC : C.det = -k := by simpa using hdet 1 0
    simpa only [hC, neg_ne_zero] using hk
  · rw [binomial_charpoly B C k hk hdet]
    exact binomial_quartic_separable k hk

/-- The two surviving rows when the normal-form direction is zero. -/
def rowEmbedding (ell : Fin 3 → ℂ) : Matrix (Fin 4) (Fin 2) ℂ :=
  !![0, ell 0; 0, ell 1; 1, 0; 0, 1]

private lemma rowEmbedding_mul_row0 (ell : Fin 3 → ℂ) (F : Matrix (Fin 2) (Fin 4) ℂ) (j : Fin 4) :
    (rowEmbedding ell * F) 0 j = ell 0 * F 1 j := by
  simp [rowEmbedding, Matrix.mul_apply, Fin.sum_univ_two]

private lemma rowEmbedding_mul_row1 (ell : Fin 3 → ℂ) (F : Matrix (Fin 2) (Fin 4) ℂ) (j : Fin 4) :
    (rowEmbedding ell * F) 1 j = ell 1 * F 1 j := by
  simp [rowEmbedding, Matrix.mul_apply, Fin.sum_univ_two]

private lemma rowEmbedding_mul_row2 (ell : Fin 3 → ℂ) (F : Matrix (Fin 2) (Fin 4) ℂ) (j : Fin 4) :
    (rowEmbedding ell * F) 2 j = F 0 j := by
  simp [rowEmbedding, Matrix.mul_apply, Fin.sum_univ_two]

private lemma rowEmbedding_mul_row3 (ell : Fin 3 → ℂ) (F : Matrix (Fin 2) (Fin 4) ℂ) (j : Fin 4) :
    (rowEmbedding ell * F) 3 j = F 1 j := by
  simp [rowEmbedding, Matrix.mul_apply, Fin.sum_univ_two]

private lemma sum_mul_const_left {α : Type*} [Fintype α] (c : ℂ) (f g : α → ℂ) :
    ∑ u, f u * (c * g u) = c * ∑ u, f u * g u := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [mul_left_comm]

theorem rank_le_two_of_zero_direction (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2) (ell : Fin 3 → ℂ)
    (hP : ∀ u i j, P u i j = ell i.castSucc * r u j)
    (c : AssemblyVector) (hc : c 0 = 0) :
    (assemblyCombination (step3RepeatedTensor P h r) c).rank ≤ 2 := by
  let F : Matrix (Fin 2) (Fin 4) ℂ :=
    !![c 1, c 2, ∑ u : Fin 3, c u.succ * h u 0,
        ∑ u : Fin 3, c u.succ * h u 1;
       0, 0, ∑ u : Fin 3, c u.succ * r u 0,
        ∑ u : Fin 3, c u.succ * r u 1]
  have hasm (i j : Fin 4) :
      assemblyCombination (step3RepeatedTensor P h r) c i j =
        ∑ u : Fin 3, c u.succ * step3RepeatedB P h r u i j := by
    simp [assemblyCombination, step3RepeatedTensor, Fin.sum_univ_succ, hc]
  have he : assemblyCombination (step3RepeatedTensor P h r) c = rowEmbedding ell * F := by
    ext i j
    rw [hasm]
    cases i using fin4_rec
    · rw [rowEmbedding_mul_row0]
      cases j using fin4_rec
      · simp [step3RepeatedB, F]
      · simp [step3RepeatedB, F]
      · simpa [step3RepeatedB, F, hP] using
          sum_mul_const_left (ell 0) (fun u : Fin 3 ↦ c u.succ) (fun u ↦ r u 0)
      · simpa [step3RepeatedB, F, hP] using
          sum_mul_const_left (ell 0) (fun u : Fin 3 ↦ c u.succ) (fun u ↦ r u 1)
    · rw [rowEmbedding_mul_row1]
      cases j using fin4_rec
      · simp [step3RepeatedB, F]
      · simp [step3RepeatedB, F]
      · simpa [step3RepeatedB, F, hP] using
          sum_mul_const_left (ell 1) (fun u : Fin 3 ↦ c u.succ) (fun u ↦ r u 0)
      · simpa [step3RepeatedB, F, hP] using
          sum_mul_const_left (ell 1) (fun u : Fin 3 ↦ c u.succ) (fun u ↦ r u 1)
    · rw [rowEmbedding_mul_row2]
      cases j using fin4_rec
      · simp [step3RepeatedB, F, Fin.sum_univ_three]
      · simp [step3RepeatedB, F, Fin.sum_univ_three]
      · simp [step3RepeatedB, F]
      · simp [step3RepeatedB, F]
    · rw [rowEmbedding_mul_row3]
      cases j using fin4_rec <;> simp [step3RepeatedB, F]
  rw [he]
  exact (Matrix.rank_mul_le_right _ _).trans (by simpa using Matrix.rank_le_card_height F)

/-- Generic rank three excludes the zero syzygy direction, without a
change-of-basis assumption on the standing tensor. -/
theorem normal_form_nonzero (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2) (ell : Fin 3 → ℂ)
    (hrel : Step3RepeatedRowRelation P r ell) (hz : ell 2 = 0)
    (hcond : Step3RepeatedConditions P h r) :
    ∃ d : Step3Vector2, d ≠ 0 ∧ shearP P r ell = normalP d := by
  obtain ⟨d, hd⟩ := shearP_normal_form P r ell hrel hz
  refine ⟨d, ?_, hd⟩
  intro hd0
  have hP (u : Fin 3) (i j : Fin 2) : P u i j = ell i.castSucc * r u j := by
    have he := congrFun (congrFun (congrFun hd u) i) j
    rw [hd0] at he
    have hzP : normalP 0 = 0 := by
      ext u i j
      cases u using fin3_rec <;> cases i using fin2_rec <;> cases j using fin2_rec <;>
        simp [normalP]
    simpa only [hzP, shearP, Pi.zero_apply, Matrix.zero_apply, sub_eq_zero] using he
  obtain ⟨q, ⟨c, hc, hq⟩, hgeneral⟩ := hcond.2.2.1
  have hrank := hgeneral c hc hq
  have hle := rank_le_two_of_zero_direction P h r ell hP c hc
  omega

/-- The two lower rows in the z-column of the normal form. -/
def bottomBlock (h r : Fin 3 → Step3Vector2) : Step3Matrix2 := ![h 2, r 2]

theorem bottom_det_ne_zero (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2) (ell : Fin 3 → ℂ)
    (hrel : Step3RepeatedRowRelation P r ell) (hz : ell 2 = 0)
    (hcond : Step3RepeatedConditions P h r) : (bottomBlock h r).det ≠ 0 := by
  obtain ⟨d, hd⟩ := shearP_normal_form P r ell hrel hz
  have hP2 (i j : Fin 2) : P 2 i j = ell i.castSucc * r 2 j := by
    have he := congrFun (congrFun (congrFun hd 2) i) j
    simpa [shearP, normalP, sub_eq_zero] using he
  have hbi : bottomBlock h r * step3RepeatedInclusion =
      !![0, 0, h 2 0, h 2 1; 0, 0, r 2 0, r 2 1] := by
    ext i j
    rw [Matrix.mul_apply]
    cases i using fin2_rec <;> cases j using fin4_rec <;>
      simp [bottomBlock, step3RepeatedInclusion, Fin.sum_univ_two]
  have he : step3RepeatedB P h r 2 =
      rowEmbedding ell * bottomBlock h r * step3RepeatedInclusion := by
    ext i j
    rw [Matrix.mul_assoc, hbi]
    cases i using fin4_rec
    · rw [rowEmbedding_mul_row0]; cases j using fin4_rec <;> simp [step3RepeatedB, hP2]
    · rw [rowEmbedding_mul_row1]; cases j using fin4_rec <;> simp [step3RepeatedB, hP2]
    · rw [rowEmbedding_mul_row2]; cases j using fin4_rec <;> simp [step3RepeatedB]
    · rw [rowEmbedding_mul_row3]; cases j using fin4_rec <;> simp [step3RepeatedB]
  have hle : (step3RepeatedB P h r 2).rank ≤ (bottomBlock h r).rank := by
    rw [he]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hD : (bottomBlock h r).rank = 2 :=
    Nat.le_antisymm (by simpa using Matrix.rank_le_card_width (bottomBlock h r))
      (by simpa only [hcond.1] using hle)
  have hunit : IsUnit (bottomBlock h r) :=
    Matrix.mulVec_surjective_iff_isUnit.mp
      (Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hD))
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit)

/-- The other bottom-row factor cannot vanish at a nonzero zero of `δ`. -/
theorem beta_ne_zero (h r : Fin 3 → Step3Vector2)
    (hD : (bottomBlock h r).det ≠ 0) (w : Step3Vector2)
    (hw : w ≠ 0) (hδ : r 2 ⬝ᵥ w = 0) : h 2 ⬝ᵥ w ≠ 0 := by
  intro hβ
  apply hw
  have hi : Function.Injective (bottomBlock h r).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hD))
  apply hi
  ext j
  cases j using fin2_rec
  · simpa [bottomBlock, Matrix.mulVec] using hβ
  · simpa [bottomBlock, Matrix.mulVec] using hδ

/-- An invertible free column lets the other free row prescribe any binary
quadratic. The explicit formula has only the denominator `det a`. -/
theorem exists_quadratic_g (a : Step3Matrix2) (ha : a.det ≠ 0)
    (q : Fin 3 → ℂ) :
    ∃ g : Step3Matrix2, ∀ w : Step3Vector2,
      (g 0 ⬝ᵥ w) * (a 1 ⬝ᵥ w) - (g 1 ⬝ᵥ w) * (a 0 ⬝ᵥ w) =
        q 0 * w 0 ^ 2 + q 1 * w 0 * w 1 + q 2 * w 1 ^ 2 := by
  let g0 : Step3Matrix2 :=
    !![-a 0 1 * q 0, -a 0 1 * q 1 + a 0 0 * q 2;
       -a 1 1 * q 0, -a 1 1 * q 1 + a 1 0 * q 2]
  refine ⟨a.det⁻¹ • g0, fun w ↦ ?_⟩
  have hnum : (g0 0 ⬝ᵥ w) * (a 1 ⬝ᵥ w) - (g0 1 ⬝ᵥ w) * (a 0 ⬝ᵥ w) =
      a.det * (q 0 * w 0 ^ 2 + q 1 * w 0 * w 1 + q 2 * w 1 ^ 2) := by
    simp only [g0, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.det_fin_two]
    ring
  change (a.det⁻¹ • g0 0 ⬝ᵥ w) * (a 1 ⬝ᵥ w) - (a.det⁻¹ • g0 1 ⬝ᵥ w) * (a 0 ⬝ᵥ w) = _
  simp only [smul_dotProduct, smul_eq_mul]
  rw [mul_assoc, mul_assoc, ← mul_sub, hnum, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]

/-- The proportional case can prescribe the entire cubic while holding its
value at `x=0` fixed, for every invertible choice of the first free column. -/
theorem exists_proportional_cubic_g (a : Step3Matrix2) (ha : a.det ≠ 0)
    (k : ℂ) (hk : k ≠ 0) (c : Fin 4 → ℂ) :
    ∃ g : Step3Matrix2, ∀ x y : ℂ,
      cubic c x y - (k * x) *
        ((g 0 ⬝ᵥ ![x, y]) * (a 1 ⬝ᵥ ![x, y]) -
          (g 1 ⬝ᵥ ![x, y]) * (a 0 ⬝ᵥ ![x, y])) =
        c 3 * (y ^ 3 - x ^ 3) := by
  obtain ⟨g, hg⟩ := exists_quadratic_g a ha ![c 0 + c 3, c 1, c 2]
  refine ⟨k⁻¹ • g, fun x y ↦ ?_⟩
  have hsc : (k * x) * (((k⁻¹ • g) 0 ⬝ᵥ ![x, y]) * (a 1 ⬝ᵥ ![x, y]) -
      ((k⁻¹ • g) 1 ⬝ᵥ ![x, y]) * (a 0 ⬝ᵥ ![x, y])) =
      x * ((g 0 ⬝ᵥ ![x, y]) * (a 1 ⬝ᵥ ![x, y]) - (g 1 ⬝ᵥ ![x, y]) * (a 0 ⬝ᵥ ![x, y])) := by
    change (k * x) * ((k⁻¹ • g 0 ⬝ᵥ ![x, y]) * (a 1 ⬝ᵥ ![x, y]) -
      (k⁻¹ • g 1 ⬝ᵥ ![x, y]) * (a 0 ⬝ᵥ ![x, y])) = _
    simp only [smul_dotProduct, smul_eq_mul]
    rw [mul_assoc k⁻¹, mul_assoc k⁻¹, ← mul_sub, mul_comm k x, mul_assoc x k,
      ← mul_assoc k k⁻¹, mul_inv_cancel₀ hk, one_mul]
  rw [hsc, hg]
  simp only [cubic, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- When `α=x` and `δ=y`, prescribe a binomial cubic with the fixed value
at `y=0`. Its coefficient `c₀` is chosen nonzero in the spectral construction. -/
theorem exists_independent_cubic_g (a : Step3Matrix2) (ha : a.det ≠ 0)
    (c : Fin 4 → ℂ) :
    ∃ g : Step3Matrix2, ∀ x y : ℂ,
      cubic c x y - y *
        ((g 0 ⬝ᵥ ![x, y]) * (a 1 ⬝ᵥ ![x, y]) -
          (g 1 ⬝ᵥ ![x, y]) * (a 0 ⬝ᵥ ![x, y])) =
        c 0 * (x ^ 3 - y ^ 3) := by
  obtain ⟨g, hg⟩ := exists_quadratic_g a ha ![c 1, c 2, c 3 + c 0]
  refine ⟨g, ?_⟩
  intro x y
  rw [hg]
  simp [cubic]
  ring

theorem residual_linear (P : Fin 3 → Step3Matrix2) (h r : Fin 3 → Step3Vector2)
    (a g : Step3Matrix2) (v w : Step3Vector2) (x y : ℂ) :
    step3RepeatedResidual P h r a g (x • v + y • w) =
      x • step3RepeatedResidual P h r a g v +
        y • step3RepeatedResidual P h r a g w := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  cases i using fin4_rec
  · rw [residual_row0, residual_row0, residual_row0]
    cases j using fin4_rec
    · exact dot_lin (a 0) v w x y
    · exact dot_lin (P 0 0) v w x y
    · exact dot_lin (P 1 0) v w x y
    · exact dot_lin (P 2 0) v w x y
  · rw [residual_row1, residual_row1, residual_row1]
    cases j using fin4_rec
    · exact dot_lin (a 1) v w x y
    · exact dot_lin (P 0 1) v w x y
    · exact dot_lin (P 1 1) v w x y
    · exact dot_lin (P 2 1) v w x y
  · rw [residual_row2, residual_row2, residual_row2]
    cases j using fin4_rec
    · rfl
    · exact dot_lin (g 0) v w x y
    · exact dot_lin (g 1) v w x y
    · exact dot_lin (h 2) v w x y
  · rw [residual_row3, residual_row3, residual_row3]
    cases j using fin4_rec
    · rfl
    · exact dot_lin (r 0) v w x y
    · exact dot_lin (r 1) v w x y
    · exact dot_lin (r 2) v w x y

/-- Adapter from the exact binomial determinant to the project's spectral
predicate. The unit `S` records the original, rather than normalized, parameters. -/
theorem spectral_of_binomial_determinant (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2) (a g : Step3Matrix2) (S : Step3Matrix2ˣ)
    (k : ℂ) (hk : k ≠ 0)
    (hdet : ∀ x y : ℂ,
      (step3RepeatedResidual P h r a g (x • S.val 1 + y • S.val 0)).det =
        k * x * (y ^ 3 - x ^ 3)) : Step3RepeatedSpectral P h r := by
  refine ⟨a, g, S, binomial_pencil_spectral _ _ k hk ?_⟩
  intro x y
  rw [← residual_linear]
  exact hdet x y

/-- One of two elementary invertible columns makes the pairing at `(0,1)`
nonzero. This is the first free-column choice in the proportional case. -/
theorem exists_a_second_axis (u : Step3Vector2) (hu : u ≠ 0) :
    ∃ a : Step3Matrix2, a.det = 1 ∧ u 0 * a 1 1 - u 1 * a 0 1 ≠ 0 := by
  by_cases h0 : u 0 = 0
  · have h1 : u 1 ≠ 0 := by
      intro h1
      apply hu
      ext j
      cases j using fin2_rec <;> simp [h0, h1]
    refine ⟨!![1, 1; 0, 1], by norm_num [Matrix.det_fin_two], ?_⟩
    simpa [h0] using neg_ne_zero.mpr h1
  · refine ⟨1, by simp, ?_⟩
    simpa [Matrix.one_apply] using h0

/-- In coordinates `α=x, δ=kx`, the two first-column coordinates may be
arbitrary linear forms; they have no effect on the fixed cubic's value at `x=0`. -/
def proportionalChart (v : Step3Matrix2) (β : Step3Vector2)
    (rho a g : Step3Matrix2) (k : ℂ) (w : Step3Vector2) : AssemblyMatrix :=
  !![a 0 ⬝ᵥ w, 0, -w 0, 0;
     a 1 ⬝ᵥ w, w 0, 0, 0;
     v 0 ⬝ᵥ w, g 0 ⬝ᵥ w, g 1 ⬝ᵥ w, β ⬝ᵥ w;
     v 1 ⬝ᵥ w, rho 0 ⬝ᵥ w, rho 1 ⬝ᵥ w, k * w 0]

/-- Coefficients of the quadratic `rho·J⁻¹a`. -/
def pairingCoeffs (rho a : Step3Matrix2) : Fin 3 → ℂ :=
  ![rho 0 0 * a 1 0 - rho 1 0 * a 0 0,
    rho 0 0 * a 1 1 + rho 0 1 * a 1 0 - rho 1 0 * a 0 1 - rho 1 1 * a 0 0,
    rho 0 1 * a 1 1 - rho 1 1 * a 0 1]

/-- Coefficients of the fixed cubic in (7) in the proportional chart. -/
def proportionalCoeffs (v : Step3Matrix2) (β : Step3Vector2)
    (rho a : Step3Matrix2) (k : ℂ) : Fin 4 → ℂ :=
  let q := pairingCoeffs rho a
  ![k * v 0 0 - v 1 0 * β 0 + β 0 * q 0,
    k * v 0 1 - (v 1 0 * β 1 + v 1 1 * β 0) + β 0 * q 1 + β 1 * q 0,
    -v 1 1 * β 1 + β 0 * q 2 + β 1 * q 1,
    β 1 * q 2]

private lemma pairing_eval (rho a : Step3Matrix2) (x y : ℂ) :
    (rho 0 ⬝ᵥ ![x, y]) * (a 1 ⬝ᵥ ![x, y]) -
      (rho 1 ⬝ᵥ ![x, y]) * (a 0 ⬝ᵥ ![x, y]) =
      pairingCoeffs rho a 0 * x ^ 2 + pairingCoeffs rho a 1 * x * y +
        pairingCoeffs rho a 2 * y ^ 2 := by
  simp only [pairingCoeffs, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem proportional_fixed_cubic (v : Step3Matrix2) (β : Step3Vector2)
    (rho a : Step3Matrix2) (k x y : ℂ) :
    cubic (proportionalCoeffs v β rho a k) x y =
      x * ((v 0 ⬝ᵥ ![x, y]) * (k * x) - (v 1 ⬝ᵥ ![x, y]) * (β ⬝ᵥ ![x, y])) +
        (β ⬝ᵥ ![x, y]) *
          ((rho 0 ⬝ᵥ ![x, y]) * (a 1 ⬝ᵥ ![x, y]) -
            (rho 1 ⬝ᵥ ![x, y]) * (a 0 ⬝ᵥ ![x, y])) := by
  rw [pairing_eval]
  simp only [cubic, proportionalCoeffs, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Exact spectral closure of the proportional-factor chart. The first-column
coordinates `v` remain arbitrary, so this can be transported from any basis of `U`. -/
theorem proportional_chart_spectral (v : Step3Matrix2) (β : Step3Vector2)
    (rho : Step3Matrix2) (k : ℂ) (hk : k ≠ 0) (hβ : β 1 ≠ 0)
    (hrho : ![rho 0 1, rho 1 1] ≠ 0) :
    ∃ a g : Step3Matrix2,
      (proportionalChart v β rho a g k ![1, 0]).det ≠ 0 ∧
        ((proportionalChart v β rho a g k ![1, 0]).adjugate *
          proportionalChart v β rho a g k ![0, 1]).charpoly.Separable := by
  obtain ⟨a, ha, hm⟩ := exists_a_second_axis ![rho 0 1, rho 1 1] hrho
  have ha' : a.det ≠ 0 := by rw [ha]; exact one_ne_zero
  let c := proportionalCoeffs v β rho a k
  have hc : c 3 ≠ 0 := by
    simpa [c, proportionalCoeffs, pairingCoeffs] using mul_ne_zero hβ hm
  obtain ⟨g, hg⟩ := exists_proportional_cubic_g a ha' k hk c
  have hlin (x y : ℂ) : proportionalChart v β rho a g k ![x, y] =
      x • proportionalChart v β rho a g k ![1, 0] +
        y • proportionalChart v β rho a g k ![0, 1] := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    cases i using fin4_rec
    · change (![a 0 ⬝ᵥ ![x, y], 0, -x, 0] : Fin 4 → ℂ) j =
        x * (![a 0 ⬝ᵥ ![1, 0], 0, -(1 : ℂ), 0] : Fin 4 → ℂ) j +
          y * (![a 0 ⬝ᵥ ![0, 1], 0, -(0 : ℂ), 0] : Fin 4 → ℂ) j
      cases j using fin4_rec
      · exact dot_vec2 (a 0) x y
      · exact zero_lin x y
      · exact neg_lin_zero x y
      · exact zero_lin x y
    · change (![a 1 ⬝ᵥ ![x, y], x, 0, 0] : Fin 4 → ℂ) j =
        x * (![a 1 ⬝ᵥ ![1, 0], 1, 0, 0] : Fin 4 → ℂ) j +
          y * (![a 1 ⬝ᵥ ![0, 1], 0, 0, 0] : Fin 4 → ℂ) j
      cases j using fin4_rec
      · exact dot_vec2 (a 1) x y
      · exact id0_lin x y
      · exact zero_lin x y
      · exact zero_lin x y
    · change (![v 0 ⬝ᵥ ![x, y], g 0 ⬝ᵥ ![x, y], g 1 ⬝ᵥ ![x, y], β ⬝ᵥ ![x, y]] : Fin 4 → ℂ) j =
        x * (![v 0 ⬝ᵥ ![1, 0], g 0 ⬝ᵥ ![1, 0], g 1 ⬝ᵥ ![1, 0], β ⬝ᵥ ![1, 0]] : Fin 4 → ℂ) j +
          y * (![v 0 ⬝ᵥ ![0, 1], g 0 ⬝ᵥ ![0, 1], g 1 ⬝ᵥ ![0, 1], β ⬝ᵥ ![0, 1]] : Fin 4 → ℂ) j
      cases j using fin4_rec
      · exact dot_vec2 (v 0) x y
      · exact dot_vec2 (g 0) x y
      · exact dot_vec2 (g 1) x y
      · exact dot_vec2 β x y
    · change (![v 1 ⬝ᵥ ![x, y], rho 0 ⬝ᵥ ![x, y], rho 1 ⬝ᵥ ![x, y], k * x] : Fin 4 → ℂ) j =
        x * (![v 1 ⬝ᵥ ![1, 0], rho 0 ⬝ᵥ ![1, 0], rho 1 ⬝ᵥ ![1, 0], k * 1] : Fin 4 → ℂ) j +
          y * (![v 1 ⬝ᵥ ![0, 1], rho 0 ⬝ᵥ ![0, 1], rho 1 ⬝ᵥ ![0, 1], k * 0] : Fin 4 → ℂ) j
      cases j using fin4_rec
      · exact dot_vec2 (v 1) x y
      · exact dot_vec2 (rho 0) x y
      · exact dot_vec2 (rho 1) x y
      · exact scale0_lin k x y
  refine ⟨a, g, binomial_pencil_spectral _ _ (c 3) hc ?_⟩
  intro x y
  rw [← hlin]
  change ( !![a 0 ⬝ᵥ ![x, y], 0, -x, 0;
              a 1 ⬝ᵥ ![x, y], x, 0, 0;
              v 0 ⬝ᵥ ![x, y], g 0 ⬝ᵥ ![x, y], g 1 ⬝ᵥ ![x, y], β ⬝ᵥ ![x, y];
              v 1 ⬝ᵥ ![x, y], rho 0 ⬝ᵥ ![x, y], rho 1 ⬝ᵥ ![x, y], k * x] :
            AssemblyMatrix).det = c 3 * x * (y ^ 3 - x ^ 3)
  rw [block_det]
  have hp := hg x y
  rw [show c = proportionalCoeffs v β rho a k from rfl,
    proportional_fixed_cubic] at hp
  linear_combination x * hp

/-- In the independent chart the pairing at `(1,0)` must avoid one prescribed
value. A column swap and, if necessary, a scale of two suffice. -/
theorem exists_a_first_axis_avoid (u : Step3Vector2) (hu : u ≠ 0) (t : ℂ) :
    ∃ a : Step3Matrix2, a.det ≠ 0 ∧ u 0 * a 1 0 - u 1 * a 0 0 ≠ t := by
  obtain ⟨a, ha, hm⟩ := exists_a_second_axis u hu
  let b : Step3Matrix2 := !![a 0 1, a 0 0; a 1 1, a 1 0]
  have hb : b.det = -1 := by
    have he : a 0 0 * a 1 1 - a 0 1 * a 1 0 = 1 := by
      simpa [Matrix.det_fin_two] using ha
    simp [b, Matrix.det_fin_two]
    linear_combination -he
  have hbm : u 0 * b 1 0 - u 1 * b 0 0 ≠ 0 := by simpa [b] using hm
  by_cases he : u 0 * b 1 0 - u 1 * b 0 0 = t
  · refine ⟨(2 : ℂ) • b, ?_, ?_⟩
    · rw [Matrix.det_smul, hb]
      norm_num
    · simp only [Matrix.smul_apply, smul_eq_mul]
      intro hbad
      apply hbm
      linear_combination hbad - he
  · exact ⟨b, by rw [hb]; norm_num, he⟩

/-- The independent chart `α=x, δ=y`. -/
def independentChart (v : Step3Matrix2) (β : Step3Vector2)
    (rho a g : Step3Matrix2) (w : Step3Vector2) : AssemblyMatrix :=
  !![a 0 ⬝ᵥ w, 0, -w 0, 0;
     a 1 ⬝ᵥ w, w 0, 0, 0;
     v 0 ⬝ᵥ w, g 0 ⬝ᵥ w, g 1 ⬝ᵥ w, β ⬝ᵥ w;
     v 1 ⬝ᵥ w, rho 0 ⬝ᵥ w, rho 1 ⬝ᵥ w, w 1]

def independentCoeffs (v : Step3Matrix2) (β : Step3Vector2)
    (rho a : Step3Matrix2) : Fin 4 → ℂ :=
  let q := pairingCoeffs rho a
  ![-v 1 0 * β 0 + β 0 * q 0,
    v 0 0 - (v 1 0 * β 1 + v 1 1 * β 0) + β 0 * q 1 + β 1 * q 0,
    v 0 1 - v 1 1 * β 1 + β 0 * q 2 + β 1 * q 1,
    β 1 * q 2]

theorem independent_fixed_cubic (v : Step3Matrix2) (β : Step3Vector2)
    (rho a : Step3Matrix2) (x y : ℂ) :
    cubic (independentCoeffs v β rho a) x y =
      x * ((v 0 ⬝ᵥ ![x, y]) * y - (v 1 ⬝ᵥ ![x, y]) * (β ⬝ᵥ ![x, y])) +
        (β ⬝ᵥ ![x, y]) *
          ((rho 0 ⬝ᵥ ![x, y]) * (a 1 ⬝ᵥ ![x, y]) -
            (rho 1 ⬝ᵥ ![x, y]) * (a 0 ⬝ᵥ ![x, y])) := by
  rw [pairing_eval]
  simp only [cubic, independentCoeffs, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Exact spectral closure of the independent-factor chart. -/
theorem independent_chart_spectral (v : Step3Matrix2) (β : Step3Vector2)
    (rho : Step3Matrix2) (hβ : β 0 ≠ 0) (hrho : ![rho 0 0, rho 1 0] ≠ 0) :
    ∃ a g : Step3Matrix2,
      (independentChart v β rho a g ![1, 0]).det ≠ 0 ∧
        ((independentChart v β rho a g ![1, 0]).adjugate *
          independentChart v β rho a g ![0, 1]).charpoly.Separable := by
  obtain ⟨a, ha, hm⟩ := exists_a_first_axis_avoid ![rho 0 0, rho 1 0] hrho (v 1 0)
  let c := independentCoeffs v β rho a
  have hc : c 0 ≠ 0 := by
    have he : c 0 = β 0 * (rho 0 0 * a 1 0 - rho 1 0 * a 0 0 - v 1 0) := by
      simp [c, independentCoeffs, pairingCoeffs]
      ring
    rw [he]
    exact mul_ne_zero hβ (sub_ne_zero.mpr hm)
  obtain ⟨g, hg⟩ := exists_independent_cubic_g a ha c
  have hlin (x y : ℂ) : independentChart v β rho a g ![x, y] =
      x • independentChart v β rho a g ![1, 0] +
        y • independentChart v β rho a g ![0, 1] := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    cases i using fin4_rec
    · change (![a 0 ⬝ᵥ ![x, y], 0, -x, 0] : Fin 4 → ℂ) j =
        x * (![a 0 ⬝ᵥ ![1, 0], 0, -(1 : ℂ), 0] : Fin 4 → ℂ) j +
          y * (![a 0 ⬝ᵥ ![0, 1], 0, -(0 : ℂ), 0] : Fin 4 → ℂ) j
      cases j using fin4_rec
      · exact dot_vec2 (a 0) x y
      · exact zero_lin x y
      · exact neg_lin_zero x y
      · exact zero_lin x y
    · change (![a 1 ⬝ᵥ ![x, y], x, 0, 0] : Fin 4 → ℂ) j =
        x * (![a 1 ⬝ᵥ ![1, 0], 1, 0, 0] : Fin 4 → ℂ) j +
          y * (![a 1 ⬝ᵥ ![0, 1], 0, 0, 0] : Fin 4 → ℂ) j
      cases j using fin4_rec
      · exact dot_vec2 (a 1) x y
      · exact id0_lin x y
      · exact zero_lin x y
      · exact zero_lin x y
    · change (![v 0 ⬝ᵥ ![x, y], g 0 ⬝ᵥ ![x, y], g 1 ⬝ᵥ ![x, y], β ⬝ᵥ ![x, y]] : Fin 4 → ℂ) j =
        x * (![v 0 ⬝ᵥ ![1, 0], g 0 ⬝ᵥ ![1, 0], g 1 ⬝ᵥ ![1, 0], β ⬝ᵥ ![1, 0]] : Fin 4 → ℂ) j +
          y * (![v 0 ⬝ᵥ ![0, 1], g 0 ⬝ᵥ ![0, 1], g 1 ⬝ᵥ ![0, 1], β ⬝ᵥ ![0, 1]] : Fin 4 → ℂ) j
      cases j using fin4_rec
      · exact dot_vec2 (v 0) x y
      · exact dot_vec2 (g 0) x y
      · exact dot_vec2 (g 1) x y
      · exact dot_vec2 β x y
    · change (![v 1 ⬝ᵥ ![x, y], rho 0 ⬝ᵥ ![x, y], rho 1 ⬝ᵥ ![x, y], y] : Fin 4 → ℂ) j =
        x * (![v 1 ⬝ᵥ ![1, 0], rho 0 ⬝ᵥ ![1, 0], rho 1 ⬝ᵥ ![1, 0], 0] : Fin 4 → ℂ) j +
          y * (![v 1 ⬝ᵥ ![0, 1], rho 0 ⬝ᵥ ![0, 1], rho 1 ⬝ᵥ ![0, 1], 1] : Fin 4 → ℂ) j
      cases j using fin4_rec
      · exact dot_vec2 (v 1) x y
      · exact dot_vec2 (rho 0) x y
      · exact dot_vec2 (rho 1) x y
      · exact id1_lin x y
  refine ⟨a, g, binomial_pencil_spectral _ _ (-c 0) (neg_ne_zero.mpr hc) ?_⟩
  intro x y
  rw [← hlin]
  change ( !![a 0 ⬝ᵥ ![x, y], 0, -x, 0;
              a 1 ⬝ᵥ ![x, y], x, 0, 0;
              v 0 ⬝ᵥ ![x, y], g 0 ⬝ᵥ ![x, y], g 1 ⬝ᵥ ![x, y], β ⬝ᵥ ![x, y];
              v 1 ⬝ᵥ ![x, y], rho 0 ⬝ᵥ ![x, y], rho 1 ⬝ᵥ ![x, y], y] :
            AssemblyMatrix).det = (-c 0) * x * (y ^ 3 - x ^ 3)
  rw [block_det]
  have hp := hg x y
  rw [show c = independentCoeffs v β rho a from rfl, independent_fixed_cubic] at hp
  linear_combination x * hp

/-- General chart, with both lower z-entries still arbitrary linear forms. -/
def binaryChart (v : Step3Matrix2) (β : Step3Vector2)
    (rho a g : Step3Matrix2) (δ w : Step3Vector2) : AssemblyMatrix :=
  !![a 0 ⬝ᵥ w, 0, -w 0, 0;
     a 1 ⬝ᵥ w, w 0, 0, 0;
     v 0 ⬝ᵥ w, g 0 ⬝ᵥ w, g 1 ⬝ᵥ w, β ⬝ᵥ w;
     v 1 ⬝ᵥ w, rho 0 ⬝ᵥ w, rho 1 ⬝ᵥ w, δ ⬝ᵥ w]

theorem binaryChart_proportional (v : Step3Matrix2) (β : Step3Vector2)
    (rho a g : Step3Matrix2) (k : ℂ) (w : Step3Vector2) :
    binaryChart v β rho a g ![k, 0] w = proportionalChart v β rho a g k w := by
  simp [binaryChart, proportionalChart, dotProduct, Fin.sum_univ_succ]

theorem binaryChart_independent (v : Step3Matrix2) (β : Step3Vector2)
    (rho a g : Step3Matrix2) (w : Step3Vector2) :
    binaryChart v β rho a g ![0, 1] w = independentChart v β rho a g w := by
  simp [binaryChart, independentChart, dotProduct, Fin.sum_univ_succ]

theorem row_mul_unit (M : Step3Matrix2ˣ) (i : Fin 2) :
    Matrix.vecMul (M.val i) M.inv = Pi.single i 1 := by
  ext j
  change (M.val * M.inv) i j = _
  rw [M.val_inv]
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

/-- Transport every entry of the normal residual through an arbitrary
invertible parameter matrix whose first row is `d`. -/
theorem residual_coordinates (d : Step3Vector2) (h r : Fin 3 → Step3Vector2)
    (M : Step3Matrix2ˣ) (hM : M.val 0 = d) (a g : Step3Matrix2) (w : Step3Vector2) :
    step3RepeatedResidual (normalP d) h r (a * M.val) (g * M.val) (M.inv.mulVec w) =
      binaryChart M.inv (Matrix.vecMul (h 2) M.inv)
        ![Matrix.vecMul (r 0) M.inv, Matrix.vecMul (r 1) M.inv]
        a g (Matrix.vecMul (r 2) M.inv) w := by
  have hA (A : Step3Matrix2) (i : Fin 2) :
      (A * M.val) i ⬝ᵥ M.inv.mulVec w = A i ⬝ᵥ w := by
    have he : (A * M.val).mulVec (M.inv.mulVec w) = A.mulVec w := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, M.val_inv, Matrix.mul_one]
    exact congrFun he i
  have hD : d ⬝ᵥ M.inv.mulVec w = w 0 := by
    rw [Matrix.dotProduct_mulVec, ← hM, row_mul_unit]
    simp
  rw [residual_normal_entries]
  simp_rw [hA, hD]
  have hrow0 : (!![a 0 ⬝ᵥ w, 0, -w 0, 0;
      a 1 ⬝ᵥ w, w 0, 0, 0;
      M.inv.mulVec w 0, g 0 ⬝ᵥ w, g 1 ⬝ᵥ w, h 2 ⬝ᵥ M.inv.mulVec w;
      M.inv.mulVec w 1, r 0 ⬝ᵥ M.inv.mulVec w, r 1 ⬝ᵥ M.inv.mulVec w,
        r 2 ⬝ᵥ M.inv.mulVec w] : AssemblyMatrix) 0 = ![a 0 ⬝ᵥ w, 0, -w 0, 0] := rfl
  have hrow1 : (!![a 0 ⬝ᵥ w, 0, -w 0, 0;
      a 1 ⬝ᵥ w, w 0, 0, 0;
      M.inv.mulVec w 0, g 0 ⬝ᵥ w, g 1 ⬝ᵥ w, h 2 ⬝ᵥ M.inv.mulVec w;
      M.inv.mulVec w 1, r 0 ⬝ᵥ M.inv.mulVec w, r 1 ⬝ᵥ M.inv.mulVec w,
        r 2 ⬝ᵥ M.inv.mulVec w] : AssemblyMatrix) 1 = ![a 1 ⬝ᵥ w, w 0, 0, 0] := rfl
  have hrow2 : (!![a 0 ⬝ᵥ w, 0, -w 0, 0;
      a 1 ⬝ᵥ w, w 0, 0, 0;
      M.inv.mulVec w 0, g 0 ⬝ᵥ w, g 1 ⬝ᵥ w, h 2 ⬝ᵥ M.inv.mulVec w;
      M.inv.mulVec w 1, r 0 ⬝ᵥ M.inv.mulVec w, r 1 ⬝ᵥ M.inv.mulVec w,
        r 2 ⬝ᵥ M.inv.mulVec w] : AssemblyMatrix) 2 =
      ![M.inv.mulVec w 0, g 0 ⬝ᵥ w, g 1 ⬝ᵥ w, h 2 ⬝ᵥ M.inv.mulVec w] := rfl
  have hrow3 : (!![a 0 ⬝ᵥ w, 0, -w 0, 0;
      a 1 ⬝ᵥ w, w 0, 0, 0;
      M.inv.mulVec w 0, g 0 ⬝ᵥ w, g 1 ⬝ᵥ w, h 2 ⬝ᵥ M.inv.mulVec w;
      M.inv.mulVec w 1, r 0 ⬝ᵥ M.inv.mulVec w, r 1 ⬝ᵥ M.inv.mulVec w,
        r 2 ⬝ᵥ M.inv.mulVec w] : AssemblyMatrix) 3 =
      ![M.inv.mulVec w 1, r 0 ⬝ᵥ M.inv.mulVec w, r 1 ⬝ᵥ M.inv.mulVec w,
        r 2 ⬝ᵥ M.inv.mulVec w] := rfl
  ext i j
  cases i using fin4_rec
  · rw [hrow0]; rfl
  · rw [hrow1]; rfl
  · rw [hrow2]
    change (![M.inv 0 ⬝ᵥ w, g 0 ⬝ᵥ w, g 1 ⬝ᵥ w, h 2 ⬝ᵥ M.inv.mulVec w] : Fin 4 → ℂ) j =
      (![M.inv 0 ⬝ᵥ w, g 0 ⬝ᵥ w, g 1 ⬝ᵥ w, Matrix.vecMul (h 2) M.inv ⬝ᵥ w] : Fin 4 → ℂ) j
    rw [Matrix.dotProduct_mulVec]
  · rw [hrow3]
    change (![M.inv 1 ⬝ᵥ w, r 0 ⬝ᵥ M.inv.mulVec w, r 1 ⬝ᵥ M.inv.mulVec w,
        r 2 ⬝ᵥ M.inv.mulVec w] : Fin 4 → ℂ) j =
      (![M.inv 1 ⬝ᵥ w, Matrix.vecMul (r 0) M.inv ⬝ᵥ w, Matrix.vecMul (r 1) M.inv ⬝ᵥ w,
        Matrix.vecMul (r 2) M.inv ⬝ᵥ w] : Fin 4 → ℂ) j
    rw [Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]

/-- Transport a chart witness, including its parameter unit, to the original
residual. No determinant or separability is lost in this coordinate change. -/
theorem coordinate_spectral (d : Step3Vector2) (h r : Fin 3 → Step3Vector2)
    (M : Step3Matrix2ˣ) (hM : M.val 0 = d)
    (hs : ∃ a g : Step3Matrix2,
      (binaryChart M.inv (Matrix.vecMul (h 2) M.inv)
        ![Matrix.vecMul (r 0) M.inv, Matrix.vecMul (r 1) M.inv]
        a g (Matrix.vecMul (r 2) M.inv) ![1, 0]).det ≠ 0 ∧
      ((binaryChart M.inv (Matrix.vecMul (h 2) M.inv)
        ![Matrix.vecMul (r 0) M.inv, Matrix.vecMul (r 1) M.inv]
        a g (Matrix.vecMul (r 2) M.inv) ![1, 0]).adjugate *
        binaryChart M.inv (Matrix.vecMul (h 2) M.inv)
          ![Matrix.vecMul (r 0) M.inv, Matrix.vecMul (r 1) M.inv]
          a g (Matrix.vecMul (r 2) M.inv) ![0, 1]).charpoly.Separable) :
    Step3RepeatedSpectral (normalP d) h r := by
  obtain ⟨a, g, hs⟩ := hs
  let Sval : Step3Matrix2 := !![M.inv 0 1, M.inv 1 1; M.inv 0 0, M.inv 1 0]
  have hSdet : Sval.det ≠ 0 := by
    have he : Sval.det = -M.inv.det := by
      simp only [Matrix.det_fin_two]
      change M.inv 0 1 * M.inv 1 0 - M.inv 1 1 * M.inv 0 0 =
        -(M.inv 0 0 * M.inv 1 1 - M.inv 0 1 * M.inv 1 0)
      ring
    rw [he]
    exact neg_ne_zero.mpr (isUnit_iff_ne_zero.mp (Matrix.isUnits_det_units (M⁻¹)))
  obtain ⟨S, hS⟩ := (Matrix.isUnit_iff_isUnit_det Sval).mpr
    (isUnit_iff_ne_zero.mpr hSdet)
  have h0 : S.val 0 = M.inv.mulVec ![0, 1] := by
    rw [hS]
    ext j
    cases j using fin2_rec <;> simp [Sval, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1 : S.val 1 = M.inv.mulVec ![1, 0] := by
    rw [hS]
    ext j
    cases j using fin2_rec <;> simp [Sval, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨a * M.val, g * M.val, S, ?_⟩
  simpa only [h0, h1, residual_coordinates d h r M hM] using hs

/-- At any coordinate axis annihilated by the transformed z-row, the other
bottom entry and the transformed p-row are both nonzero. -/
theorem transformed_axis_data (h r : Fin 3 → Step3Vector2)
    (hD : (bottomBlock h r).det ≠ 0) (hd : step3RowDimension r = 2)
    (M : Step3Matrix2ˣ) (j : Fin 2) (hz : Matrix.vecMul (r 2) M.inv j = 0) :
    Matrix.vecMul (h 2) M.inv j ≠ 0 ∧
      ![Matrix.vecMul (r 0) M.inv j, Matrix.vecMul (r 1) M.inv j] ≠ 0 := by
  let w := M.inv.mulVec (Pi.single j 1)
  have hw : w ≠ 0 := by
    intro hw
    have hi : Function.Injective M.inv.mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr (M⁻¹).isUnit
    have hh : Pi.single j (1 : ℂ) = 0 := hi (by simpa [w] using hw)
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun hh j)
  have he (u : Step3Vector2) : u ⬝ᵥ w = Matrix.vecMul u M.inv j := by
    dsimp only [w]
    rw [Matrix.dotProduct_mulVec]
    simp
  have hz' : r 2 ⬝ᵥ w = 0 := by rw [he]; exact hz
  constructor
  · simpa only [he] using beta_ne_zero h r hD w hw hz'
  · simpa only [he] using proportional_rp_ne_zero r hd w hw hz'

/-- A nonzero row extends to an invertible two-by-two coordinate matrix. -/
theorem exists_first_row_unit (d : Step3Vector2) (hd : d ≠ 0) :
    ∃ M : Step3Matrix2ˣ, M.val 0 = d := by
  by_cases h0 : d 0 = 0
  · have h1 : d 1 ≠ 0 := by
      intro h1
      apply hd
      ext j
      cases j using fin2_rec <;> simp [h0, h1]
    let A : Step3Matrix2 := !![d 0, d 1; 1, 0]
    have hA : A.det ≠ 0 := by
      simpa [A, Matrix.det_fin_two] using neg_ne_zero.mpr h1
    obtain ⟨M, hM⟩ := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA)
    refine ⟨M, ?_⟩
    rw [hM]
    ext j
    cases j using fin2_rec <;> rfl
  · let A : Step3Matrix2 := !![d 0, d 1; 0, 1]
    have hA : A.det ≠ 0 := by simpa [A, Matrix.det_fin_two] using h0
    obtain ⟨M, hM⟩ := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA)
    refine ⟨M, ?_⟩
    rw [hM]
    ext j
    cases j using fin2_rec <;> rfl

/-- Both factor cases give an exact spectral witness in the sheared normal
form. The hypotheses are precisely the three nondegeneracy facts already derived. -/
theorem normalized_spectral (d : Step3Vector2) (hd : d ≠ 0)
    (h r : Fin 3 → Step3Vector2) (hD : (bottomBlock h r).det ≠ 0)
    (hr : step3RowDimension r = 2) : Step3RepeatedSpectral (normalP d) h r := by
  have hr2 : r 2 ≠ 0 := by
    intro hz
    apply hD
    rw [Matrix.det_fin_two]
    simp [bottomBlock, hz]
  let A : Step3Matrix2 := ![d, r 2]
  by_cases hA : A.det = 0
  · obtain ⟨M, hM⟩ := exists_first_row_unit d hd
    let δ := Matrix.vecMul (r 2) M.inv
    have hfirst : Matrix.vecMul d M.inv = ![1, 0] := by
      rw [← hM, row_mul_unit]
      ext j
      cases j using fin2_rec <;> simp
    have hz : δ 1 = 0 := by
      have he : (A * M.inv).det = 0 := by rw [Matrix.det_mul, hA, zero_mul]
      rw [Matrix.det_fin_two] at he
      change Matrix.vecMul d M.inv 0 * δ 1 - Matrix.vecMul d M.inv 1 * δ 0 = 0 at he
      simpa only [hfirst, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_mul, zero_mul, sub_zero] using he
    have hδne : δ ≠ 0 := by
      intro hδ0
      apply hr2
      have he := congrArg (fun u : Step3Vector2 ↦ Matrix.vecMul u M.val) hδ0
      simpa [δ, Matrix.vecMul_vecMul, M.inv_val] using he
    have hk : δ 0 ≠ 0 := by
      intro hk
      apply hδne
      ext j
      cases j using fin2_rec
      · exact hk
      · exact hz
    have hδ : Matrix.vecMul (r 2) M.inv = ![δ 0, 0] := by
      change δ = _
      ext j
      cases j using fin2_rec <;> simp [hz]
    obtain ⟨hβ, hrho⟩ := transformed_axis_data h r hD hr M 1 hz
    apply coordinate_spectral d h r M hM
    have hchart (a g : Step3Matrix2) (w : Step3Vector2) :
        binaryChart M.inv (Matrix.vecMul (h 2) M.inv)
          ![Matrix.vecMul (r 0) M.inv, Matrix.vecMul (r 1) M.inv]
          a g (Matrix.vecMul (r 2) M.inv) w =
        proportionalChart M.inv (Matrix.vecMul (h 2) M.inv)
          ![Matrix.vecMul (r 0) M.inv, Matrix.vecMul (r 1) M.inv] a g (δ 0) w := by
      exact (congrArg (fun t ↦ binaryChart M.inv (Matrix.vecMul (h 2) M.inv)
        ![Matrix.vecMul (r 0) M.inv, Matrix.vecMul (r 1) M.inv] a g t w) hδ).trans
          (binaryChart_proportional _ _ _ _ _ _ _)
    obtain ⟨a, g, hs⟩ := proportional_chart_spectral M.inv
      (Matrix.vecMul (h 2) M.inv)
      ![Matrix.vecMul (r 0) M.inv, Matrix.vecMul (r 1) M.inv] (δ 0) hk hβ hrho
    refine ⟨a, g, ?_⟩
    simpa only [hchart a g ![1, 0], hchart a g ![0, 1]] using hs
  · obtain ⟨M, hM⟩ := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA)
    have hM0 : M.val 0 = d := by rw [hM]; rfl
    have hM1 : M.val 1 = r 2 := by rw [hM]; rfl
    have hδ : Matrix.vecMul (r 2) M.inv = ![0, 1] := by
      rw [← hM1, row_mul_unit]
      ext j
      cases j using fin2_rec <;> simp
    have hz : Matrix.vecMul (r 2) M.inv 0 = 0 := by rw [hδ]; rfl
    obtain ⟨hβ, hrho⟩ := transformed_axis_data h r hD hr M 0 hz
    apply coordinate_spectral d h r M hM0
    have hchart (a g : Step3Matrix2) (w : Step3Vector2) :
        binaryChart M.inv (Matrix.vecMul (h 2) M.inv)
          ![Matrix.vecMul (r 0) M.inv, Matrix.vecMul (r 1) M.inv]
          a g (Matrix.vecMul (r 2) M.inv) w =
        independentChart M.inv (Matrix.vecMul (h 2) M.inv)
          ![Matrix.vecMul (r 0) M.inv, Matrix.vecMul (r 1) M.inv] a g w := by
      exact (congrArg (fun t ↦ binaryChart M.inv (Matrix.vecMul (h 2) M.inv)
        ![Matrix.vecMul (r 0) M.inv, Matrix.vecMul (r 1) M.inv] a g t w) hδ).trans
          (binaryChart_independent _ _ _ _ _ _)
    obtain ⟨a, g, hs⟩ := independent_chart_spectral M.inv
      (Matrix.vecMul (h 2) M.inv)
      ![Matrix.vecMul (r 0) M.inv, Matrix.vecMul (r 1) M.inv] hβ hrho
    refine ⟨a, g, ?_⟩
    simpa only [hchart a g ![1, 0], hchart a g ![0, 1]] using hs

end Maxrank444.RepeatedTwoZeroZ

namespace Maxrank444

/-- Unconditional closure of the zero-z quotient in the two-row repeated-plane case. -/
theorem gap_step3RepeatedTwoZeroZ : Gap_Step3RepeatedTwoZeroZ := by
  intro T P h r ell _ _ hcond hr hrel hz
  obtain ⟨d, hd, hnormal⟩ := RepeatedTwoZeroZ.normal_form_nonzero P h r ell hrel hz hcond
  have hD := RepeatedTwoZeroZ.bottom_det_ne_zero P h r ell hrel hz hcond
  apply (RepeatedTwoZeroZ.spectral_shear_iff P h r ell).mp
  rw [hnormal]
  exact RepeatedTwoZeroZ.normalized_spectral d hd h r hD hr

end Maxrank444
