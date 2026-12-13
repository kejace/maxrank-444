module

public import Maxrank444.Closure.Step3Repeated

/-!
# The nonzero z coefficient in the one-row repeated-plane case

Coordinate calculations for §3.2 of `docs/research/step3_final_closure.md`
and the repeated-plane section of `docs/paper/maxrank444.tex`.

The coordinate syzygy, its nonzero constant, the leading-factor identities,
and the spectral specialization and transport are proved below. The final
construction of a special-fiber witness from the full gap hypotheses is
not yet assembled in this module.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.RepeatedLineNonzeroZ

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

private lemma sum_mul_const_right {α : Type*} [Fintype α] (d : ℂ) (f g : α → ℂ) :
    ∑ u, f u * (d * g u) = (∑ u, f u * g u) * d := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [mul_comm d (g u), mul_assoc]

private lemma dot_inv_smul (e : ℂ) (he : e ≠ 0) (u w : Step3Vector2) :
    u ⬝ᵥ w = e * ((e⁻¹ • u) ⬝ᵥ w) := by
  rw [smul_dotProduct, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ he, one_mul]

private lemma dot_inv_smul_right (e : ℂ) (he : e ≠ 0) (u w : Step3Vector2) :
    u ⬝ᵥ w = ((e⁻¹ • u) ⬝ᵥ w) * e := by
  rw [mul_comm, ← dot_inv_smul e he]

/-- A nonzero z row forces a nonzero z coefficient in its scalar factor. -/
theorem tau_z_ne_zero (r : Fin 3 → Step3Vector2) (tau : Fin 3 → ℂ)
    (v : Step3Vector2) (hr : ∀ u, r u = tau u • v) (hz : r 2 ≠ 0) :
    tau 2 ≠ 0 := by
  intro h
  exact hz (by simp [hr, h])

/-- The canonical vector annihilated by the common row direction. -/
def kernelVector (v : Step3Vector2) : Step3Vector2 := ![-v 1, v 0]

theorem row_kernel (v : Step3Vector2) : v ⬝ᵥ kernelVector v = 0 := by
  simp [kernelVector, dotProduct, Fin.sum_univ_succ]
  ring

/-- Cancellation in a quadratic polynomial in the z coordinate. -/
private theorem cancel_z (a b c d : ℂ) (hb : b ≠ 0)
    (h0 : a * c = 0) (hp : (a + b) * (c + d) = 0)
    (hm : (a - b) * (c - d) = 0) : c = 0 ∧ d = 0 := by
  have hd : b * d = 0 := by
    linear_combination (hp + hm) / 2 - h0
  have hd' := (mul_eq_zero.mp hd).resolve_left hb
  subst d
  have hc : b * c = 0 := by
    linear_combination (hp - hm) / 2
  exact ⟨(mul_eq_zero.mp hc).resolve_left hb, rfl⟩

/-- The wedge constraint after inserting the common row factor. -/
theorem kernel_wedge (P : Fin 3 → Step3Matrix2) (r : Fin 3 → Step3Vector2)
    (tau : Fin 3 → ℂ) (v : Step3Vector2)
    (hr : ∀ u, r u = tau u • v)
    (hw : ∀ x : Fin 3 → ℂ,
      let A := ∑ u, x u • P u
      let b := ∑ u, x u • r u
      (x 0 * A 0 0 + x 1 * A 1 0) * b 1 =
        (x 0 * A 0 1 + x 1 * A 1 1) * b 0)
    (x : Fin 3 → ℂ) :
    (∑ u, x u * tau u) *
      (x 0 * (∑ u, x u * ((P u).mulVec (kernelVector v)) 0) +
        x 1 * (∑ u, x u * ((P u).mulVec (kernelVector v)) 1)) = 0 := by
  let A := ∑ u, x u • P u
  have hA (i j : Fin 2) : A i j = ∑ u, x u * P u i j := by
    simp [A, Matrix.sum_apply]
  have hb (j : Fin 2) : (∑ u, x u • r u) j = (∑ u, x u * tau u) * v j := by
    simp [hr, Finset.sum_mul, mul_assoc]
  have hS (i : Fin 2) :
      (∑ u, x u * ((P u).mulVec (kernelVector v)) i) = A i 1 * v 0 - A i 0 * v 1 := by
    simp only [Matrix.mulVec, kernelVector, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, hA, Finset.sum_mul]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  have he := hw x
  dsimp only at he
  rw [hb 0, hb 1] at he
  rw [hS 0, hS 1]
  linear_combination -he

/-- The linear syzygy in §3.2, in the original coordinates on U. -/
theorem kernel_column (P : Fin 3 → Step3Matrix2) (h r : Fin 3 → Step3Vector2)
    (tau : Fin 3 → ℂ) (v : Step3Vector2)
    (hcond : Step3RepeatedConditions P h r)
    (hr : ∀ u, r u = tau u • v) (hz : r 2 ≠ 0) :
    ∃ kappa : ℂ,
      (P 0).mulVec (kernelVector v) = ![0, kappa] ∧
      (P 1).mulVec (kernelVector v) = ![-kappa, 0] ∧
      (P 2).mulVec (kernelVector v) = 0 := by
  let M (u : Fin 3) := (P u).mulVec (kernelVector v)
  have he (x : Fin 3 → ℂ) :
      (∑ u, x u * tau u) *
        (x 0 * (∑ u, x u * M u 0) + x 1 * (∑ u, x u * M u 1)) = 0 :=
    kernel_wedge P r tau v hr hcond.2.2.2 x
  have ht := tau_z_ne_zero r tau v hr hz
  have h0 : M 0 0 = 0 ∧ M 2 0 = 0 :=
    cancel_z (tau 0) (tau 2) (M 0 0) (M 2 0) ht
      (by simpa [Fin.sum_univ_succ] using he ![1, 0, 0])
      (by simpa [Fin.sum_univ_succ] using he ![1, 0, 1])
      (by simpa [Fin.sum_univ_succ, sub_eq_add_neg] using he ![1, 0, -1])
  have h1 : M 1 1 = 0 ∧ M 2 1 = 0 :=
    cancel_z (tau 1) (tau 2) (M 1 1) (M 2 1) ht
      (by simpa [Fin.sum_univ_succ] using he ![0, 1, 0])
      (by simpa [Fin.sum_univ_succ] using he ![0, 1, 1])
      (by simpa [Fin.sum_univ_succ, sub_eq_add_neg] using he ![0, 1, -1])
  have h01 : M 1 0 + M 0 1 = 0 :=
    (cancel_z (tau 0 + tau 1) (tau 2) (M 1 0 + M 0 1) 0 ht
      (by simpa [Fin.sum_univ_succ, h0.1, h0.2, h1.1, h1.2] using he ![1, 1, 0])
      (by simpa [Fin.sum_univ_succ, h0.1, h0.2, h1.1, h1.2, add_assoc]
        using he ![1, 1, 1])
      (by simpa [Fin.sum_univ_succ, h0.1, h0.2, h1.1, h1.2, add_assoc,
        sub_eq_add_neg] using he ![1, 1, -1])).1
  refine ⟨M 0 1, ?_, ?_, ?_⟩
  · ext i
    cases i using fin2_rec <;> simp [← show M 0 = (P 0).mulVec (kernelVector v) from rfl, h0.1]
  · ext i
    cases i using fin2_rec
    · change M 1 0 = -M 0 1
      exact eq_neg_of_add_eq_zero_left h01
    · exact h1.1
  · ext i
    cases i using fin2_rec
    · exact h0.2
    · exact h1.2

/-- The last row would be a common left eigenline if its b coordinate vanished. -/
theorem first_coordinate_ne_zero (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2) (tau : Fin 3 → ℂ) (v : Step3Vector2)
    (hr : ∀ u, r u = tau u • v)
    (hsmall : ¬ AssemblySmallSlice (step3RepeatedTensor P h r)) : v 0 ≠ 0 := by
  intro hv
  apply hsmall
  refine ⟨1, Pi.single 3 1, by simp, ?_⟩
  have hsum (j k : Fin 4) :
      assemblyCombination (assemblyView 1 (step3RepeatedTensor P h r)) (Pi.single 3 1) j k =
        assemblyView 1 (step3RepeatedTensor P h r) 3 j k := by
    simp [assemblyCombination, Pi.single_apply, Fin.sum_univ_four]
  have he : assemblyCombination (assemblyView 1 (step3RepeatedTensor P h r))
      (Pi.single 3 1) = Matrix.vecMulVec (Pi.single 3 1)
        ![1, tau 0 * v 1, tau 1 * v 1, tau 2 * v 1] := by
    ext j k
    rw [hsum]
    cases k using fin4_rec <;> cases j using fin4_rec <;>
      simp [assemblyView, modeA, step3RepeatedTensor, step3RepeatedB, hr, hv,
        Matrix.vecMulVec, Pi.single_apply]
  rw [he]
  exact Matrix.rank_vecMulVec_le _ _

/-- A determinant-one change of coordinates fixing b and putting c in ker(v). -/
def frame (v : Step3Vector2) : Step3Matrix2 := !![1, -v 1 / v 0; 0, 1]

theorem frame_det (v : Step3Vector2) : (frame v).det = 1 := by
  simp [frame, Matrix.det_fin_two]

theorem frame_row (v : Step3Vector2) (hv : v 0 ≠ 0) :
    Matrix.vecMul v (frame v) = ![v 0, 0] := by
  ext j
  cases j using fin2_rec
  · simp [frame, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · simp [frame, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    field_simp
    ring

/-- The normalized second column is the old kernel column divided by v(b). -/
theorem frame_second_column (A : Step3Matrix2) (v : Step3Vector2)
    (hv : v 0 ≠ 0) (i : Fin 2) :
    (A * frame v) i 1 = (A.mulVec (kernelVector v)) i / v 0 := by
  simp [frame, kernelVector, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ]
  field_simp

/-- Proportional U columns force rank at most two on the repeated plane. -/
theorem rank_le_two_of_proportional_columns (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2) (d : ℂ)
    (hP : ∀ u i, P u i 1 = d * P u i 0)
    (hr : ∀ u, r u 1 = d * r u 0) (x : Fin 3 → ℂ) :
    (assemblyCombination (step3RepeatedTensor P h r) (Fin.cons 0 x)).rank ≤ 2 := by
  let C : Matrix (Fin 4) (Fin 2) ℂ :=
    !![∑ u, x u * P u 0 0, 0;
       ∑ u, x u * P u 1 0, 0;
       0, 1;
       ∑ u, x u * r u 0, 0]
  let D : Matrix (Fin 2) (Fin 4) ℂ :=
    !![0, 0, 1, d; x 0, x 1, ∑ u, x u * h u 0, ∑ u, x u * h u 1]
  have hasm (i j : Fin 4) :
      assemblyCombination (step3RepeatedTensor P h r) (Fin.cons 0 x) i j =
        ∑ u : Fin 3, x u * step3RepeatedB P h r u i j := by
    simp [assemblyCombination, step3RepeatedTensor, Fin.sum_univ_succ]
  have hmul (i j : Fin 4) : (C * D) i j = C i 0 * D 0 j + C i 1 * D 1 j := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have he : assemblyCombination (step3RepeatedTensor P h r) (Fin.cons 0 x) =
      C * D := by
    ext i j
    rw [hasm, hmul]
    cases i using fin4_rec
    · cases j using fin4_rec
      · simp [step3RepeatedB, C, D]
      · simp [step3RepeatedB, C, D]
      · simp [step3RepeatedB, C, D]
      · simpa [step3RepeatedB, C, D, hP] using
          sum_mul_const_right d x (fun u ↦ P u 0 0)
    · cases j using fin4_rec
      · simp [step3RepeatedB, C, D]
      · simp [step3RepeatedB, C, D]
      · simp [step3RepeatedB, C, D]
      · simpa [step3RepeatedB, C, D, hP] using
          sum_mul_const_right d x (fun u ↦ P u 1 0)
    · cases j using fin4_rec
      · simp [step3RepeatedB, C, D, Fin.sum_univ_three]
      · simp [step3RepeatedB, C, D, Fin.sum_univ_three]
      · simp [step3RepeatedB, C, D]
      · simp [step3RepeatedB, C, D]
    · cases j using fin4_rec
      · simp [step3RepeatedB, C, D]
      · simp [step3RepeatedB, C, D]
      · simp [step3RepeatedB, C, D]
      · simpa [step3RepeatedB, C, D, hr] using
          sum_mul_const_right d x (fun u ↦ r u 0)
  rw [he]
  exact (Matrix.rank_mul_le_left C D).trans (by simpa using Matrix.rank_le_card_width C)

/-- The rank-three open rules out a zero kernel column. -/
theorem kernel_column_not_all_zero (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2) (tau : Fin 3 → ℂ) (v : Step3Vector2)
    (hcond : Step3RepeatedConditions P h r) (hr : ∀ u, r u = tau u • v)
    (hv : v 0 ≠ 0) : ¬ ∀ u, (P u).mulVec (kernelVector v) = 0 := by
  intro hzero
  have hP (u : Fin 3) (i : Fin 2) : P u i 1 = (v 1 / v 0) * P u i 0 := by
    have he := congrFun (hzero u) i
    simp [Matrix.mulVec, kernelVector, dotProduct, Fin.sum_univ_succ] at he
    rw [div_mul_eq_mul_div, eq_div_iff hv]
    linear_combination he
  have hr' (u : Fin 3) : r u 1 = (v 1 / v 0) * r u 0 := by
    simp only [hr, Pi.smul_apply, smul_eq_mul]
    field_simp
  obtain ⟨q, ⟨c, hc, hq⟩, hgeneral⟩ := hcond.2.2.1
  have hrank := hgeneral c hc hq
  have hc0 : c 0 = 0 := hc
  have hec : c = Fin.cons 0 (Fin.tail c) := by
    ext i
    cases i using fin4_rec
    · exact hc0
    · rfl
    · rfl
    · rfl
  rw [hec] at hrank
  have hle := rank_le_two_of_proportional_columns P h r (v 1 / v 0) hP hr'
    (Fin.tail c)
  rw [hrank] at hle
  omega

/-- The constant in the syzygy is nonzero, as required in §3.2. -/
theorem kernel_column_nonzero (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2) (tau : Fin 3 → ℂ) (v : Step3Vector2)
    (hcond : Step3RepeatedConditions P h r) (hr : ∀ u, r u = tau u • v)
    (hz : r 2 ≠ 0) (hv : v 0 ≠ 0) :
    ∃ kappa : ℂ, kappa ≠ 0 ∧
      (P 0).mulVec (kernelVector v) = ![0, kappa] ∧
      (P 1).mulVec (kernelVector v) = ![-kappa, 0] ∧
      (P 2).mulVec (kernelVector v) = 0 := by
  obtain ⟨kappa, h0, h1, h2⟩ := kernel_column P h r tau v hcond hr hz
  refine ⟨kappa, ?_, h0, h1, h2⟩
  intro hk
  apply kernel_column_not_all_zero P h r tau v hcond hr hv
  intro u
  cases u using fin3_rec
  · rw [h0, hk]
    ext i
    cases i using fin2_rec <;> rfl
  · rw [h1, hk]
    ext i
    cases i using fin2_rec <;> simp
  · exact h2

/-- The normalized upper blocks are exactly the ones used in (8). -/
theorem normalized_upper_blocks (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2) (tau : Fin 3 → ℂ) (v : Step3Vector2)
    (hcond : Step3RepeatedConditions P h r) (hr : ∀ u, r u = tau u • v)
    (hz : r 2 ≠ 0) (hv : v 0 ≠ 0) :
    ∃ kappa : ℂ, kappa ≠ 0 ∧ (fun u ↦ P u * frame v) =
      ![!![P 0 0 0, 0; P 0 1 0, kappa],
        !![P 1 0 0, -kappa; P 1 1 0, 0],
        !![P 2 0 0, 0; P 2 1 0, 0]] := by
  obtain ⟨kappa, hk, h0, h1, h2⟩ := kernel_column_nonzero P h r tau v hcond hr hz hv
  have hfirst (u : Fin 3) (i : Fin 2) : (P u * frame v) i 0 = P u i 0 := by
    simp [frame, Matrix.mul_apply, Fin.sum_univ_succ]
  refine ⟨kappa / v 0, div_ne_zero hk hv, ?_⟩
  ext u i j
  cases u using fin3_rec <;> cases i using fin2_rec <;> cases j using fin2_rec <;>
    simp [hfirst, frame_second_column, hv, h0, h1, h2, neg_div]

/-- In the independent-column case the free column produces three prescribed
finite simple zeros, besides the projective zero xi = 0. -/
theorem independent_leading_factor (u v : Step3Vector2) (xi eta : ℂ) :
    (eta - 3 * xi) *
      ( !![(2 * xi - 3 * eta) * u 0 - eta * v 0,
             xi * (eta * u 0 + xi * v 0);
           (2 * xi - 3 * eta) * u 1 - eta * v 1,
             xi * (eta * u 1 + xi * v 1)] : Step3Matrix2).det =
      ( !![u 0, v 0; u 1, v 1] : Step3Matrix2).det * xi *
        (eta - xi) * (eta - 2 * xi) * (eta - 3 * xi) := by
  have hm : ( !![(2 * xi - 3 * eta) * u 0 - eta * v 0,
             xi * (eta * u 0 + xi * v 0);
           (2 * xi - 3 * eta) * u 1 - eta * v 1,
             xi * (eta * u 1 + xi * v 1)] : Step3Matrix2) =
      !![u 0, v 0; u 1, v 1] * !![2 * xi - 3 * eta, xi * eta; -eta, xi ^ 2] := by
    ext i j
    cases i using fin2_rec <;> cases j using fin2_rec <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [hm, Matrix.det_mul, Matrix.det_fin_two !![2 * xi - 3 * eta, xi * eta; -eta, xi ^ 2]]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- In the dependent-column case shifting the two free linear factors by
one and two gives disjoint simple zeros for every value of c. -/
theorem dependent_leading_factor (u z : Step3Vector2) (c xi eta : ℂ) :
    (eta + (c + 2) * xi) *
      ( !![(eta + (c + 1) * xi) * z 0, xi * (eta + c * xi) * u 0;
           (eta + (c + 1) * xi) * z 1, xi * (eta + c * xi) * u 1] :
        Step3Matrix2).det =
      ( !![z 0, u 0; z 1, u 1] : Step3Matrix2).det * xi *
        (eta + c * xi) * (eta + (c + 1) * xi) * (eta + (c + 2) * xi) := by
  have hm : ( !![(eta + (c + 1) * xi) * z 0, xi * (eta + c * xi) * u 0;
           (eta + (c + 1) * xi) * z 1, xi * (eta + c * xi) * u 1] : Step3Matrix2) =
      !![z 0, u 0; z 1, u 1] * Matrix.diagonal ![eta + (c + 1) * xi, xi * (eta + c * xi)] := by
    ext i j
    rw [Matrix.mul_diagonal]
    cases i using fin2_rec <;> cases j using fin2_rec <;> simp [mul_comm]
  rw [hm, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The three finite factors in the preceding construction are separable. -/
theorem three_factors_separable (c : ℂ) :
    (∏ i : Fin 3, (Polynomial.X - Polynomial.C (c + (i.val : ℂ)))).Separable := by
  rw [Polynomial.separable_prod_X_sub_C_iff]
  intro i j hij
  apply Fin.ext
  exact_mod_cast add_left_cancel hij

/-- The adjugate formulation of the binary determinant/characteristic-polynomial
identity, valid even before the chosen member is known to be invertible. -/
theorem adjugate_charpoly_eval {n : Type*} [Fintype n] [DecidableEq n]
    (A C : Matrix n n ℂ) (t : ℂ) :
    C.det * (C.adjugate * A).charpoly.eval t =
      (t • C - C.det • A).det := by
  rw [Matrix.eval_charpoly, ← Matrix.det_mul]
  apply congrArg (fun Z : Matrix n n ℂ ↦ Z.det)
  have hscalar : Matrix.scalar n t = t • (1 : Matrix n n ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
  rw [hscalar, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
    ← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul]

/-- Four prescribed projective factors give an explicit adjugate spectral
witness. Choosing eta = alpha - 1 avoids all four zeros. -/
theorem spectral_of_four_factors (A B : AssemblyMatrix) (c alpha : ℂ)
    (hc : c ≠ 0)
    (hdet : ∀ xi eta : ℂ, (xi • A + eta • B).det =
      c * xi * (eta - alpha * xi) * (eta - (alpha + 1) * xi) *
        (eta - (alpha + 2) * xi)) :
    (A + (alpha - 1) • B).det ≠ 0 ∧
      ((A + (alpha - 1) • B).adjugate * B).charpoly.Separable := by
  let C := A + (alpha - 1) • B
  have hC : C.det = -6 * c := by
    have he := hdet 1 (alpha - 1)
    simp only [one_smul, mul_one] at he
    change (A + (alpha - 1) • B).det = _
    linear_combination he
  have hCne : C.det ≠ 0 := by
    rw [hC]
    exact mul_ne_zero (by norm_num) hc
  refine ⟨hCne, ?_⟩
  let k : Fin 4 → ℕ := ![0, 6, 3, 2]
  have hk : Function.Injective k := by decide +kernel
  have hroots : Function.Injective (fun i : Fin 4 ↦ c * (k i : ℂ)) := by
    intro i j hij
    apply hk
    exact_mod_cast mul_left_cancel₀ hc hij
  have hpoly : (C.adjugate * B).charpoly =
      ∏ i : Fin 4, (Polynomial.X - Polynomial.C (c * (k i : ℂ))) := by
    apply Polynomial.funext
    intro t
    apply mul_left_cancel₀ hCne
    rw [adjugate_charpoly_eval]
    have he : t • C - C.det • B =
        t • A + (t * (alpha - 1) - C.det) • B := by
      ext i j
      simp [C, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [he, hdet]
    have hf0 : t * (alpha - 1) - C.det - alpha * t = 6 * c - t := by rw [hC]; ring
    have hf1 : t * (alpha - 1) - C.det - (alpha + 1) * t = 6 * c - 2 * t := by rw [hC]; ring
    have hf2 : t * (alpha - 1) - C.det - (alpha + 2) * t = 6 * c - 3 * t := by rw [hC]; ring
    rw [hf0, hf1, hf2, hC]
    simp [k, Fin.prod_univ_four]
    ring
  rw [show A + (alpha - 1) • B = C from rfl, hpoly,
    Polynomial.separable_prod_X_sub_C_iff]
  exact hroots

/-- Row and column rescaling, extended polynomially to the special fiber.
For nonzero e this is the residual pencil with free entries scaled by 1/e. -/
def deformation {K : Type*} [CommRing K] (e : K)
    (D : Matrix (Fin 4) (Fin 4) K) : Matrix (Fin 4) (Fin 4) K :=
  !![D 0 0, D 0 1, D 0 2, D 0 3;
     D 1 0, D 1 1, D 1 2, D 1 3;
     e ^ 2 * D 2 0, D 2 1, D 2 2, e * D 2 3;
     e * D 3 0, D 3 1, D 3 2, D 3 3]

private lemma deformation_row0 {K : Type*} [CommRing K] (e : K)
    (D : Matrix (Fin 4) (Fin 4) K) :
    deformation e D 0 = ![D 0 0, D 0 1, D 0 2, D 0 3] := rfl

private lemma deformation_row1 {K : Type*} [CommRing K] (e : K)
    (D : Matrix (Fin 4) (Fin 4) K) :
    deformation e D 1 = ![D 1 0, D 1 1, D 1 2, D 1 3] := rfl

private lemma deformation_row2 {K : Type*} [CommRing K] (e : K)
    (D : Matrix (Fin 4) (Fin 4) K) :
    deformation e D 2 = ![e ^ 2 * D 2 0, D 2 1, D 2 2, e * D 2 3] := rfl

private lemma deformation_row3 {K : Type*} [CommRing K] (e : K)
    (D : Matrix (Fin 4) (Fin 4) K) :
    deformation e D 3 = ![e * D 3 0, D 3 1, D 3 2, D 3 3] := rfl

/-- Evaluation commutes with the polynomial deformation. -/
theorem deformation_eval (D : Matrix (Fin 4) (Fin 4) ℂ[X]) (t : ℂ) :
    (Polynomial.evalRingHom t).mapMatrix (deformation Polynomial.X D) =
      deformation t ((Polynomial.evalRingHom t).mapMatrix D) := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
  cases i using fin4_rec
  · rw [deformation_row0, deformation_row0]
    cases j using fin4_rec <;> rfl
  · rw [deformation_row1, deformation_row1]
    cases j using fin4_rec <;> rfl
  · rw [deformation_row2, deformation_row2]
    cases j using fin4_rec
    · simp
    · rfl
    · rfl
    · simp
  · rw [deformation_row3, deformation_row3]
    cases j using fin4_rec
    · simp
    · rfl
    · rfl
    · rfl

/-- The determinant of the special fiber is precisely the s-squared
coefficient in `step3_residual_scale_expansion`. -/
theorem deformation_zero_det {K : Type*} [CommRing K]
    (D : Matrix (Fin 4) (Fin 4) K) :
    (deformation 0 D).det =
      D 2 2 * (D 0 0 * (D 3 3 * D 1 1 - D 3 1 * D 1 3) -
        D 1 0 * (D 3 3 * D 0 1 - D 3 1 * D 0 3)) -
      D 2 1 * (D 0 0 * (D 3 3 * D 1 2 - D 3 2 * D 1 3) -
        D 1 0 * (D 3 3 * D 0 2 - D 3 2 * D 0 3)) := by
  rw [← Matrix.det_transpose, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.transpose_apply, deformation, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.val_zero, pow_zero, one_mul,
    Fin.val_one, pow_one, neg_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, mul_zero, add_zero]
  simp [Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]
  ring

/-- The polynomial family agrees with the scaled residual pencil away from
the special fiber, with explicit invertible diagonal row and column factors. -/
theorem deformation_scaled_residual (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2) (a g : Step3Matrix2)
    (e : ℂ) (he : e ≠ 0) (w : Step3Vector2) :
    deformation e (step3RepeatedResidual P h r a g w) =
      Matrix.diagonal ![1, 1, e, 1] *
        step3RepeatedResidual P h r (e⁻¹ • a) (e⁻¹ • g) w *
        Matrix.diagonal ![e, 1, 1, 1] := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  cases i using fin4_rec <;> cases j using fin4_rec
  · change a 0 ⬝ᵥ w = 1 * ((e⁻¹ • a) 0 ⬝ᵥ w) * e
    rw [one_mul]; exact dot_inv_smul_right e he (a 0) w
  · change P 0 0 ⬝ᵥ w = 1 * (P 0 0 ⬝ᵥ w) * 1; rw [one_mul, mul_one]
  · change P 1 0 ⬝ᵥ w = 1 * (P 1 0 ⬝ᵥ w) * 1; rw [one_mul, mul_one]
  · change P 2 0 ⬝ᵥ w = 1 * (P 2 0 ⬝ᵥ w) * 1; rw [one_mul, mul_one]
  · change a 1 ⬝ᵥ w = 1 * ((e⁻¹ • a) 1 ⬝ᵥ w) * e
    rw [one_mul]; exact dot_inv_smul_right e he (a 1) w
  · change P 0 1 ⬝ᵥ w = 1 * (P 0 1 ⬝ᵥ w) * 1; rw [one_mul, mul_one]
  · change P 1 1 ⬝ᵥ w = 1 * (P 1 1 ⬝ᵥ w) * 1; rw [one_mul, mul_one]
  · change P 2 1 ⬝ᵥ w = 1 * (P 2 1 ⬝ᵥ w) * 1; rw [one_mul, mul_one]
  · change e ^ 2 * w 0 = e * w 0 * e; rw [sq, mul_right_comm]
  · change g 0 ⬝ᵥ w = e * ((e⁻¹ • g) 0 ⬝ᵥ w) * 1
    rw [mul_one]; exact dot_inv_smul e he (g 0) w
  · change g 1 ⬝ᵥ w = e * ((e⁻¹ • g) 1 ⬝ᵥ w) * 1
    rw [mul_one]; exact dot_inv_smul e he (g 1) w
  · change e * (h 2 ⬝ᵥ w) = e * (h 2 ⬝ᵥ w) * 1; rw [mul_one]
  · change e * w 1 = 1 * w 1 * e; rw [one_mul, mul_comm]
  · change r 0 ⬝ᵥ w = 1 * (r 0 ⬝ᵥ w) * 1; rw [one_mul, mul_one]
  · change r 1 ⬝ᵥ w = 1 * (r 1 ⬝ᵥ w) * 1; rw [one_mul, mul_one]
  · change r 2 ⬝ᵥ w = 1 * (r 2 ⬝ᵥ w) * 1; rw [one_mul, mul_one]

/-- A nonzero scaling of the polynomial variable preserves separability. -/
theorem separable_comp_scale {K : Type*} [Field K] (p : K[X]) (hp : p.Separable)
    (s : K) (hs : s ≠ 0) :
    (p.comp (Polynomial.C s * Polynomial.X)).Separable := by
  have hm := (show IsCoprime p p.derivative from hp).map
    (Polynomial.compRingHom (Polynomial.C s * Polynomial.X))
  simp only [Polynomial.coe_compRingHom_apply] at hm
  change IsCoprime _ _
  rw [Polynomial.derivative_comp]
  simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
    Polynomial.derivative_X, mul_one, zero_add]
  have hu : IsCoprime (p.comp (Polynomial.C s * Polynomial.X)) (Polynomial.C s) :=
    ⟨0, Polynomial.C s⁻¹, by simp [← Polynomial.C_mul, hs]⟩
  exact hu.mul_right hm

/-- The characteristic polynomial under scalar multiplication, in the form
needed to undo the row and column factors of the deformation. -/
theorem charpoly_smul_formula {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℂ) (s : ℂ) (hs : s ≠ 0) :
    (s • Q).charpoly = Polynomial.C (s ^ Fintype.card n) *
      Q.charpoly.comp (Polynomial.C s⁻¹ * Polynomial.X) := by
  have hscalar (t : ℂ) : Matrix.scalar n t = t • (1 : Matrix n n ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
  have he (t : ℂ) : Matrix.scalar n t - s • Q =
      s • (Matrix.scalar n (s⁻¹ * t) - Q) := by
    rw [hscalar, hscalar]
    simp [smul_sub, smul_smul, hs]
  apply Polynomial.funext
  intro t
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [Matrix.eval_charpoly, he, Matrix.det_smul, Matrix.eval_charpoly]

theorem charpoly_smul_separable {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℂ) (hQ : Q.charpoly.Separable) (s : ℂ) (hs : s ≠ 0) :
    (s • Q).charpoly.Separable := by
  rw [charpoly_smul_formula Q s hs]
  exact Polynomial.Separable.unit_mul
    (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero _ hs)))
    (separable_comp_scale Q.charpoly hQ s⁻¹ (inv_ne_zero hs))

/-- Undo invertible row and column operations on a separable pencil. -/
theorem separable_of_row_column_change {n : Type*} [Fintype n] [DecidableEq n]
    (A C : Matrix n n ℂ) (L R : (Matrix n n ℂ)ˣ)
    (hsep : ((L.val * C * R.val).adjugate *
      (L.val * A * R.val)).charpoly.Separable) :
    (C.adjugate * A).charpoly.Separable := by
  have hadj (U : (Matrix n n ℂ)ˣ) : U.val.adjugate = U.val.det • U.inv := by
    calc
      U.val.adjugate = (U.inv * U.val) * U.val.adjugate := by
        rw [U.inv_val, Matrix.one_mul]
      _ = U.inv * (U.val * U.val.adjugate) := Matrix.mul_assoc _ _ _
      _ = U.val.det • U.inv := by
        rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have hdet : R.val.det * L.val.det ≠ 0 :=
    mul_ne_zero (isUnit_iff_ne_zero.mp (Matrix.isUnits_det_units R))
      (isUnit_iff_ne_zero.mp (Matrix.isUnits_det_units L))
  have he : (L.val * C * R.val).adjugate * (L.val * A * R.val) =
      (R.val.det * L.val.det) • (R.inv * (C.adjugate * A) * R.val) := by
    rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, hadj R, hadj L]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc L.inv L.val, L.inv_val, Matrix.one_mul]
    rw [mul_comm L.val.det R.val.det]
  have hh := charpoly_smul_separable _ hsep (R.val.det * L.val.det)⁻¹
    (inv_ne_zero hdet)
  rw [he, smul_smul, inv_mul_cancel₀ hdet, one_smul] at hh
  rw [Matrix.charpoly_mul_comm (R.inv * (C.adjugate * A)) R.val,
    ← Matrix.mul_assoc, R.val_inv, Matrix.one_mul] at hh
  exact hh

/-- A spectral witness for a nonzero fiber of the deformation is a witness
for the original residual pencil with explicitly rescaled free entries. -/
theorem spectral_of_deformation (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2) (a g : Step3Matrix2) (S : Step3Matrix2ˣ)
    (e : ℂ) (he : e ≠ 0)
    (hdet : (deformation e (step3RepeatedResidual P h r a g (S.val 1))).det ≠ 0)
    (hsep : ((deformation e (step3RepeatedResidual P h r a g (S.val 1))).adjugate *
      deformation e (step3RepeatedResidual P h r a g (S.val 0))).charpoly.Separable) :
    Step3RepeatedSpectral P h r := by
  classical
  let L0 : AssemblyMatrix := Matrix.diagonal ![1, 1, e, 1]
  let R0 : AssemblyMatrix := Matrix.diagonal ![e, 1, 1, 1]
  have hL : L0.det ≠ 0 := by
    simpa [L0, Matrix.det_diagonal, Fin.prod_univ_succ] using he
  have hR : R0.det ≠ 0 := by
    simpa [R0, Matrix.det_diagonal, Fin.prod_univ_succ] using he
  let L := Matrix.nonsingInvUnit L0 (isUnit_iff_ne_zero.mpr hL)
  let R := Matrix.nonsingInvUnit R0 (isUnit_iff_ne_zero.mpr hR)
  have hval (w : Step3Vector2) : deformation e (step3RepeatedResidual P h r a g w) =
      L.val * step3RepeatedResidual P h r (e⁻¹ • a) (e⁻¹ • g) w * R.val :=
    deformation_scaled_residual P h r a g e he w
  refine ⟨e⁻¹ • a, e⁻¹ • g, S, ?_, ?_⟩
  · intro hz
    apply hdet
    rw [hval, Matrix.det_mul, Matrix.det_mul, hz, mul_zero, zero_mul]
  · apply separable_of_row_column_change _ _ L R
    simpa only [hval] using hsep

/-- The exact resultant specializes along with the characteristic polynomial. -/
private theorem eval_charpoly_resultant
    (A : Matrix (Fin 4) (Fin 4) ℂ[X]) (t : ℂ) :
    (Polynomial.evalRingHom t) (A.charpoly.resultant A.charpoly.derivative) =
      ((Polynomial.evalRingHom t).mapMatrix A).charpoly.resultant
        ((Polynomial.evalRingHom t).mapMatrix A).charpoly.derivative := by
  have hmap : (Polynomial.evalRingHom t).mapMatrix A = A.map (Polynomial.evalRingHom t) := rfl
  rw [hmap]
  have h := Polynomial.resultant_map_map A.charpoly A.charpoly.derivative
    A.charpoly.natDegree A.charpoly.derivative.natDegree (Polynomial.evalRingHom t)
  rw [← Polynomial.derivative_map, ← Matrix.charpoly_map] at h
  simpa only [Polynomial.natDegree_derivative, Matrix.charpoly_natDegree_eq_dim] using h.symm

/-- A separable polynomial special fiber gives an exact nonzero complex
specialization. This is the resultant argument, with no analytic limiting step. -/
theorem spectral_specialization (M N : Matrix (Fin 4) (Fin 4) ℂ[X])
    (hN : ((Polynomial.evalRingHom (0 : ℂ)).mapMatrix N).det ≠ 0)
    (hsep : (((Polynomial.evalRingHom (0 : ℂ)).mapMatrix N).adjugate *
      (Polynomial.evalRingHom (0 : ℂ)).mapMatrix M).charpoly.Separable) :
    ∃ t : ℂ, t ≠ 0 ∧ ((Polynomial.evalRingHom t).mapMatrix N).det ≠ 0 ∧
      (((Polynomial.evalRingHom t).mapMatrix N).adjugate *
        (Polynomial.evalRingHom t).mapMatrix M).charpoly.Separable := by
  classical
  let A := N.adjugate * M
  have hA (t : ℂ) : (Polynomial.evalRingHom t).mapMatrix A =
      ((Polynomial.evalRingHom t).mapMatrix N).adjugate *
        (Polynomial.evalRingHom t).mapMatrix M := by
    rw [show A = N.adjugate * M from rfl, map_mul,
      (Polynomial.evalRingHom t).map_adjugate]
  let R := A.charpoly.resultant A.charpoly.derivative
  have hR0 : (Polynomial.evalRingHom (0 : ℂ)) R ≠ 0 := by
    rw [show R = A.charpoly.resultant A.charpoly.derivative from rfl,
      eval_charpoly_resultant, hA]
    exact Polynomial.resultant_ne_zero _ _ hsep
  have hR : R ≠ 0 := by
    intro hz
    exact hR0 (by rw [hz, map_zero])
  have hdet : N.det ≠ 0 := by
    intro hz
    have he := (Polynomial.evalRingHom (0 : ℂ)).map_det N
    rw [hz, map_zero] at he
    exact hN he.symm
  have hp : Polynomial.X * N.det * R ≠ 0 :=
    mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero hdet) hR
  obtain ⟨t, ht⟩ : ∃ t : ℂ, (Polynomial.X * N.det * R).eval t ≠ 0 := by
    by_contra! he
    exact hp (Polynomial.funext fun t ↦ by simpa using he t)
  have ht' : t ≠ 0 ∧ (Polynomial.evalRingHom t) N.det ≠ 0 ∧
      (Polynomial.evalRingHom t) R ≠ 0 := by
    simpa only [Polynomial.eval_mul, Polynomial.eval_X, ne_eq, mul_eq_zero,
      not_or, and_assoc, Polynomial.coe_evalRingHom] using ht
  refine ⟨t, ht'.1, ?_, ?_⟩
  · have he := (Polynomial.evalRingHom t).map_det N
    exact he ▸ ht'.2.1
  · have he := ht'.2.2
    rw [show R = A.charpoly.resultant A.charpoly.derivative from rfl,
      eval_charpoly_resultant, hA] at he
    exact (Polynomial.isUnit_resultant_iff_isCoprime (Matrix.charpoly_monic _)).mp
      (isUnit_iff_ne_zero.mpr he)

/-- Evaluation of the deformation of a constant matrix. -/
theorem deformation_eval_constant (D : AssemblyMatrix) (t : ℂ) :
    (Polynomial.evalRingHom t).mapMatrix
        (deformation Polynomial.X (Polynomial.C.mapMatrix D)) = deformation t D := by
  have hc : (Polynomial.evalRingHom t).mapMatrix (Polynomial.C.mapMatrix D) = D := by
    ext i j
    simp [RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [deformation_eval, hc]

/-- The remaining constructive task is solely to supply the two special-fiber
matrices. Once supplied, exact specialization and transport give the required
spectral witness for the original residual pencil. -/
theorem spectral_of_special_fiber (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2) (a g : Step3Matrix2) (S : Step3Matrix2ˣ)
    (hdet : (deformation 0 (step3RepeatedResidual P h r a g (S.val 1))).det ≠ 0)
    (hsep : ((deformation 0 (step3RepeatedResidual P h r a g (S.val 1))).adjugate *
      deformation 0 (step3RepeatedResidual P h r a g (S.val 0))).charpoly.Separable) :
    Step3RepeatedSpectral P h r := by
  let M := deformation Polynomial.X
    (Polynomial.C.mapMatrix (step3RepeatedResidual P h r a g (S.val 0)))
  let N := deformation Polynomial.X
    (Polynomial.C.mapMatrix (step3RepeatedResidual P h r a g (S.val 1)))
  have hN : ((Polynomial.evalRingHom (0 : ℂ)).mapMatrix N).det ≠ 0 := by
    simpa only [N, deformation_eval_constant] using hdet
  have hS : (((Polynomial.evalRingHom (0 : ℂ)).mapMatrix N).adjugate *
      (Polynomial.evalRingHom (0 : ℂ)).mapMatrix M).charpoly.Separable := by
    simpa only [M, N, deformation_eval_constant] using hsep
  obtain ⟨e, he, hn, hs⟩ := spectral_specialization M N hN hS
  apply spectral_of_deformation P h r a g S e he
  · simpa only [N, deformation_eval_constant] using hn
  · simpa only [M, N, deformation_eval_constant] using hs

end Maxrank444.RepeatedLineNonzeroZ
