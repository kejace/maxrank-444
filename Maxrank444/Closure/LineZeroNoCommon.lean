module

public import Maxrank444.Closure.RepeatedLineZeroZ
public import Maxrank444.Closure.BorderNormalization

/-!
# No common projective zero in the zero-z row-line case

The geometric input in §3.2 of `docs/research/step3_final_closure.md`,
checked in §3 of `docs/research/step3_audit.md`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.LineZeroNoCommon

open scoped BigOperators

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

private lemma dot_smul_right (u w : Step3Vector2) (c : ℂ) :
    u ⬝ᵥ (c • w) = c * (u ⬝ᵥ w) := by
  rw [dotProduct_smul, smul_eq_mul]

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

private lemma sum_mul_const_right {α : Type*} [Fintype α] (d : ℂ) (f g : α → ℂ) :
    ∑ u, f u * (d * g u) = (∑ u, f u * g u) * d := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [mul_comm d (g u), mul_assoc]

def kernelVector (v : Step3Vector2) : Step3Vector2 := ![-v 1, v 0]

/-- Cancel the nonzero common linear row factor in the quadratic wedge identity. -/
theorem cancel_row_factor (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2) (tau : Fin 3 → ℂ) (v : Step3Vector2)
    (hcond : Step3RepeatedConditions P h r) (htau : tau ≠ 0)
    (hr : ∀ u, r u = tau u • v) :
    ∀ x : Fin 3 → ℂ,
      x 0 * (∑ u, x u * ((P u).mulVec (kernelVector v)) 0) +
        x 1 * (∑ u, x u * ((P u).mulVec (kernelVector v)) 1) = 0 := by
  let M (u : Fin 3) := (P u).mulVec (kernelVector v)
  let L (x : Fin 3 → ℂ) := ∑ u, x u * tau u
  let S (i : Fin 2) (x : Fin 3 → ℂ) := ∑ u, x u * M u i
  let Q (x : Fin 3 → ℂ) := x 0 * S 0 x + x 1 * S 1 x
  have he (x : Fin 3 → ℂ) : L x * Q x = 0 := by
    let A := ∑ u, x u • P u
    have hA (i j : Fin 2) : A i j = ∑ u, x u * P u i j := by
      simp [A, Matrix.sum_apply]
    have hb (j : Fin 2) : (∑ u, x u • r u) j = L x * v j := by
      simp [L, hr, Finset.sum_mul, mul_assoc]
    have hS (i : Fin 2) : S i x = A i 1 * v 0 - A i 0 * v 1 := by
      simp only [S, M, Matrix.mulVec, kernelVector, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, hA, Finset.sum_mul]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ by ring
    have hw := hcond.2.2.2 x
    dsimp only at hw
    rw [hb 0, hb 1] at hw
    change L x * (x 0 * S 0 x + x 1 * S 1 x) = 0
    rw [hS 0, hS 1]
    linear_combination -hw
  have hq (x : Fin 3 → ℂ) (hx : L x ≠ 0) : Q x = 0 :=
    (mul_eq_zero.mp (he x)).resolve_left hx
  have hSadd (i : Fin 2) (x y : Fin 3 → ℂ) : S i (x + y) = S i x + S i y := by
    simp only [S, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hSsub (i : Fin 2) (x y : Fin 3 → ℂ) : S i (x - y) = S i x - S i y := by
    simp only [S, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  obtain ⟨u, hu⟩ := Function.ne_iff.mp htau
  let y : Fin 3 → ℂ := Pi.single u 1
  have hy : L y ≠ 0 := by simpa [L, y, Pi.single_apply] using hu
  intro x
  change Q x = 0
  by_cases hx : L x = 0
  · have hp : L (x + y) ≠ 0 := by
      simpa [L, Pi.add_apply, add_mul, Finset.sum_add_distrib, ← show L x = _ from rfl,
        ← show L y = _ from rfl, hx] using hy
    have hm : L (x - y) ≠ 0 := by
      simpa [L, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
        ← show L x = _ from rfl, ← show L y = _ from rfl, hx] using neg_ne_zero.mpr hy
    have h1 := hq (x + y) hp
    have h2 := hq (x - y) hm
    have h3 := hq y hy
    simp only [Q, Pi.add_apply, Pi.sub_apply, hSadd, hSsub] at h1 h2 h3 ⊢
    linear_combination (h1 + h2) / 2 - h3
  · exact hq x hx

/-- The upper kernel columns have the alternating syzygy, including zero z column. -/
theorem kernel_columns (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2) (tau : Fin 3 → ℂ) (v : Step3Vector2)
    (hcond : Step3RepeatedConditions P h r) (htau : tau ≠ 0)
    (hr : ∀ u, r u = tau u • v) :
    ∃ k : ℂ,
      (P 0).mulVec (kernelVector v) = ![0, k] ∧
      (P 1).mulVec (kernelVector v) = ![-k, 0] ∧
      (P 2).mulVec (kernelVector v) = 0 := by
  let M (u : Fin 3) := (P u).mulVec (kernelVector v)
  have he (x : Fin 3 → ℂ) :
      x 0 * (∑ u, x u * M u 0) + x 1 * (∑ u, x u * M u 1) = 0 :=
    cancel_row_factor P h r tau v hcond htau hr x
  have h00 : M 0 0 = 0 := by simpa [Fin.sum_univ_succ] using he ![1, 0, 0]
  have h11 : M 1 1 = 0 := by simpa [Fin.sum_univ_succ] using he ![0, 1, 0]
  have h01 : M 1 0 + M 0 1 = 0 := by
    simpa [Fin.sum_univ_succ, h00, h11] using he ![1, 1, 0]
  have h20 : M 2 0 = 0 := by
    simpa [Fin.sum_univ_succ, h00] using he ![1, 0, 1]
  have h21 : M 2 1 = 0 := by
    simpa [Fin.sum_univ_succ, h11] using he ![0, 1, 1]
  refine ⟨M 0 1, ?_, ?_, ?_⟩
  · ext i
    cases i using fin2_rec
    · exact h00
    · rfl
  · ext i
    cases i using fin2_rec
    · exact eq_neg_of_add_eq_zero_left h01
    · exact h11
  · ext i
    cases i using fin2_rec
    · exact h20
    · exact h21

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

/-- The generic rank-three condition forces a nonzero alternating coefficient. -/
theorem kernel_columns_nonzero (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2) (tau : Fin 3 → ℂ) (v : Step3Vector2)
    (hcond : Step3RepeatedConditions P h r) (htau : tau ≠ 0)
    (hr : ∀ u, r u = tau u • v) (hv : v 0 ≠ 0) :
    ∃ k : ℂ, k ≠ 0 ∧
      (P 0).mulVec (kernelVector v) = ![0, k] ∧
      (P 1).mulVec (kernelVector v) = ![-k, 0] ∧
      (P 2).mulVec (kernelVector v) = 0 := by
  obtain ⟨k, h0, h1, h2⟩ := kernel_columns P h r tau v hcond htau hr
  refine ⟨k, ?_, h0, h1, h2⟩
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

/-- A row killing the kernel direction is proportional to v. -/
theorem row_proportional (b v : Step3Vector2) (hv : v 0 ≠ 0)
    (hb : b ⬝ᵥ kernelVector v = 0) :
    b 1 = (v 1 / v 0) * b 0 := by
  simp [kernelVector, dotProduct, Fin.sum_univ_succ] at hb
  rw [div_mul_eq_mul_div, eq_div_iff hv]
  linear_combination hb

/-- The rank-two z slice has a nonzero upper block when its last row vanishes. -/
theorem z_upper_ne_zero (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2) (hcond : Step3RepeatedConditions P h r)
    (hz : r 2 = 0) : P 2 ≠ 0 := by
  intro hP
  have he : step3RepeatedB P h r 2 = Matrix.vecMulVec (Pi.single 2 1)
      ![0, 0, h 2 0, h 2 1] := by
    ext i j
    cases i using fin4_rec <;> cases j using fin4_rec <;>
      simp [step3RepeatedB, hP, hz, Matrix.vecMulVec, Pi.single_apply]
  have hle : (step3RepeatedB P h r 2).rank ≤ 1 := by
    rw [he]
    exact Matrix.rank_vecMulVec_le _ _
  rw [hcond.1] at hle
  omega

/-- The z slice cannot kill the common kernel direction in its lower row too. -/
theorem z_lower_kernel_ne_zero (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2) (v : Step3Vector2)
    (hcond : Step3RepeatedConditions P h r) (hz : r 2 = 0)
    (hv : v 0 ≠ 0) (hP : (P 2).mulVec (kernelVector v) = 0) :
    h 2 ⬝ᵥ kernelVector v ≠ 0 := by
  intro hh
  have hpc (i : Fin 2) : P 2 i 1 = (v 1 / v 0) * P 2 i 0 :=
    row_proportional (P 2 i) v hv (congrFun hP i)
  have hhc := row_proportional (h 2) v hv hh
  have he : step3RepeatedB P h r 2 =
      Matrix.vecMulVec ![P 2 0 0, P 2 1 0, h 2 0, 0]
        ![0, 0, 1, v 1 / v 0] := by
    ext i j
    cases i using fin4_rec <;> cases j using fin4_rec <;>
      simp [step3RepeatedB, hz, Matrix.vecMulVec, hpc, hhc, mul_comm]
  have hle : (step3RepeatedB P h r 2).rank ≤ 1 := by
    rw [he]
    exact Matrix.rank_vecMulVec_le _ _
  rw [hcond.1] at hle
  omega

/-- Evaluation of a free row form can be prescribed at any nonzero vector. -/
theorem exists_free_evaluation (w b : Step3Vector2) (hw : w ≠ 0) :
    ∃ a : Step3Matrix2, a.mulVec w = b := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
  refine ⟨fun i ↦ Pi.single j (b i / w j), ?_⟩
  ext i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, ite_mul] using
    div_mul_cancel₀ (b i) (show w j ≠ 0 from hj)

/-- The matrix completion at one fixed point of the projective pencil. -/
def completionMatrix (u b z a g : Step3Vector2) (xi eta c q s : ℂ) : AssemblyMatrix :=
  !![a 0, u 0, b 0, z 0;
     a 1, u 1, b 1, z 1;
     xi, g 0, g 1, c;
     eta, q, s, 0]

private lemma completion_det (u b z a g : Step3Vector2) (xi eta c q s : ℂ) :
    (completionMatrix u b z a g xi eta c q s).det =
      (a 0 * z 1 - a 1 * z 0) * (g 0 * s - g 1 * q) -
      a 0 * (c * (u 1 * s - b 1 * q)) +
      a 1 * (c * (u 0 * s - b 0 * q)) +
      xi * (z 0 * (u 1 * s - b 1 * q) - z 1 * (u 0 * s - b 0 * q)) -
      eta * (c * (u 0 * b 1 - u 1 * b 0) + z 0 * (u 1 * g 1 - b 1 * g 0) -
        z 1 * (u 0 * g 1 - b 0 * g 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp [completionMatrix, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove,
    Fin.sum_univ_succ]
  ring

/-- The mixed free coefficient is the product of two alternating pairings. -/
theorem completion_mixed (u b z a g : Step3Vector2) (xi eta c q s : ℂ) :
    (completionMatrix u b z a g xi eta c q s).det -
      (completionMatrix u b z a 0 xi eta c q s).det -
      (completionMatrix u b z 0 g xi eta c q s).det +
      (completionMatrix u b z 0 0 xi eta c q s).det =
        (a 0 * z 1 - a 1 * z 0) * (g 0 * s - g 1 * q) := by
  rw [completion_det, completion_det, completion_det, completion_det]
  simp only [Pi.zero_apply]
  ring

/-- Every nonzero two-vector has a nonzero alternating pairing. -/
theorem exists_companion (z : Step3Vector2) (hz : z ≠ 0) :
    ∃ a : Step3Vector2, a 0 * z 1 - a 1 * z 0 ≠ 0 := by
  by_cases h1 : z 1 = 0
  · have h0 : z 0 ≠ 0 := by
      intro h0
      apply hz
      ext i
      cases i using fin2_rec <;> assumption
    exact ⟨![0, 1], by simpa using neg_ne_zero.mpr h0⟩
  · exact ⟨![1, 0], by simpa using h1⟩

/-- A nonzero fixed z column and nonzero bottom middle row admit an invertible
completion. The mixed identity proves existence without choosing a limit. -/
theorem exists_completion (u b z : Step3Vector2) (xi eta c q s : ℂ)
    (hz : z ≠ 0) (hqs : q ≠ 0 ∨ s ≠ 0) :
    ∃ a g : Step3Vector2, (completionMatrix u b z a g xi eta c q s).det ≠ 0 := by
  by_contra! hall
  obtain ⟨a, ha⟩ := exists_companion z hz
  have hrow : (![q, s] : Step3Vector2) ≠ 0 := by
    intro he
    rcases hqs with hq | hs
    · exact hq (congrFun he 0)
    · exact hs (congrFun he 1)
  obtain ⟨g, hg⟩ := exists_companion ![q, s] hrow
  have he := completion_mixed u b z a g xi eta c q s
  rw [hall a g, hall a 0, hall 0 g, hall 0 0] at he
  exact mul_ne_zero ha hg (by simpa using he.symm)

private lemma residual_eq_completion (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2) (a g : Step3Matrix2) (w : Step3Vector2)
    (hz : r 2 = 0) :
    step3RepeatedResidual P h r a g w =
      completionMatrix ((P 0).mulVec w) ((P 1).mulVec w) ((P 2).mulVec w)
        (a.mulVec w) (g.mulVec w) (w 0) (w 1) (h 2 ⬝ᵥ w)
          (r 0 ⬝ᵥ w) (r 1 ⬝ᵥ w) := by
  ext i j
  cases i using fin4_rec
  · rw [residual_row0]; rfl
  · rw [residual_row1]; rfl
  · rw [residual_row2]; rfl
  · rw [residual_row3]
    change (![w 1, r 0 ⬝ᵥ w, r 1 ⬝ᵥ w, r 2 ⬝ᵥ w] : Fin 4 → ℂ) j =
      (![w 1, r 0 ⬝ᵥ w, r 1 ⬝ᵥ w, 0] : Fin 4 → ℂ) j
    rw [hz, zero_dotProduct]

/-- Away from the kernel line, the mixed coefficient gives the desired free
linear forms in the actual residual matrix. -/
theorem residual_of_mixed (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2) (w : Step3Vector2) (hw : w ≠ 0)
    (hz : r 2 = 0) (hP : (P 2).mulVec w ≠ 0)
    (hrw : r 0 ⬝ᵥ w ≠ 0 ∨ r 1 ⬝ᵥ w ≠ 0) :
    ∃ a g : Step3Matrix2, (step3RepeatedResidual P h r a g w).det ≠ 0 := by
  obtain ⟨av, gv, hd⟩ := exists_completion ((P 0).mulVec w) ((P 1).mulVec w)
    ((P 2).mulVec w) (w 0) (w 1) (h 2 ⬝ᵥ w) (r 0 ⬝ᵥ w) (r 1 ⬝ᵥ w) hP hrw
  obtain ⟨a, ha⟩ := exists_free_evaluation w av hw
  obtain ⟨g, hg⟩ := exists_free_evaluation w gv hw
  refine ⟨a, g, ?_⟩
  rw [residual_eq_completion P h r a g w hz, ha, hg]
  exact hd

/-- Evaluation of a row proportional to v, with denominators cleared. -/
theorem row_evaluation (b v w : Step3Vector2) (hv : v 0 ≠ 0)
    (hb : b ⬝ᵥ kernelVector v = 0) :
    v 0 * (b ⬝ᵥ w) = b 0 * (v ⬝ᵥ w) := by
  have hc := row_proportional b v hv hb
  simp [dotProduct, Fin.sum_univ_succ]
  rw [hc]
  field_simp

/-- A nonzero matrix killing ker(v) cannot vanish away from ker(v). -/
theorem upper_evaluation_ne_zero (A : Step3Matrix2) (v w : Step3Vector2)
    (hv : v 0 ≠ 0) (hA : A ≠ 0)
    (hker : A.mulVec (kernelVector v) = 0) (hw : v ⬝ᵥ w ≠ 0) :
    A.mulVec w ≠ 0 := by
  intro he
  apply hA
  ext i j
  have hki : A i ⬝ᵥ kernelVector v = 0 := congrFun hker i
  have hei : A i ⬝ᵥ w = 0 := congrFun he i
  have hp := row_evaluation (A i) v w hv hki
  rw [hei, mul_zero] at hp
  have hi0 : A i 0 = 0 := (mul_eq_zero.mp hp.symm).resolve_right hw
  cases j using fin2_rec
  · exact hi0
  · simpa [hi0] using row_proportional (A i) v hv hki

/-- Every nonzero point on the kernel line is a nonzero scalar multiple of
its canonical representative. This also keeps both projective charts visible. -/
theorem kernel_direction (v w : Step3Vector2) (hv : v 0 ≠ 0)
    (hw : w ≠ 0) (hvw : v ⬝ᵥ w = 0) :
    ∃ c : ℂ, c ≠ 0 ∧ w = c • kernelVector v := by
  have he : v 0 * w 0 + v 1 * w 1 = 0 := by
    simpa [dotProduct, Fin.sum_univ_succ] using hvw
  have hw1 : w 1 ≠ 0 := by
    intro h1
    have h0 : w 0 = 0 := (mul_eq_zero.mp (by simpa [h1] using he)).resolve_left hv
    apply hw
    ext i
    cases i using fin2_rec <;> assumption
  refine ⟨w 1 / v 0, div_ne_zero hw1 hv, ?_⟩
  ext i
  cases i using fin2_rec
  · simp [kernelVector, Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination he
  · simp [kernelVector, Pi.smul_apply, smul_eq_mul, hv]

/-- Rewrite the actual residual as the pointwise matrix completion. -/
theorem residual_as_completion (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2) (a g : Step3Matrix2) (w : Step3Vector2)
    (hz : r 2 = 0) :
    step3RepeatedResidual P h r a g w =
      completionMatrix ((P 0).mulVec w) ((P 1).mulVec w) ((P 2).mulVec w)
        (a.mulVec w) (g.mulVec w) (w 0) (w 1) (h 2 ⬝ᵥ w)
          (r 0 ⬝ᵥ w) (r 1 ⬝ᵥ w) :=
  residual_eq_completion P h r a g w hz

/-- The residual matrix is homogeneous in the projective pencil coordinate. -/
theorem residual_smul (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2) (a g : Step3Matrix2) (w : Step3Vector2) (c : ℂ) :
    step3RepeatedResidual P h r a g (c • w) = c • step3RepeatedResidual P h r a g w := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  cases i using fin4_rec
  · rw [residual_row0, residual_row0]
    cases j using fin4_rec
    · exact dot_smul_right (a 0) w c
    · exact dot_smul_right (P 0 0) w c
    · exact dot_smul_right (P 1 0) w c
    · exact dot_smul_right (P 2 0) w c
  · rw [residual_row1, residual_row1]
    cases j using fin4_rec
    · exact dot_smul_right (a 1) w c
    · exact dot_smul_right (P 0 1) w c
    · exact dot_smul_right (P 1 1) w c
    · exact dot_smul_right (P 2 1) w c
  · rw [residual_row2, residual_row2]
    cases j using fin4_rec
    · rfl
    · exact dot_smul_right (g 0) w c
    · exact dot_smul_right (g 1) w c
    · exact dot_smul_right (h 2) w c
  · rw [residual_row3, residual_row3]
    cases j using fin4_rec
    · rfl
    · exact dot_smul_right (r 0) w c
    · exact dot_smul_right (r 1) w c
    · exact dot_smul_right (r 2) w c

/-- On the kernel line the determinant is nonzero for the zero free forms:
the alternating upper block, lower z entry, and v(b) are all nonzero. -/
theorem kernel_residual_det (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2) (tau : Fin 3 → ℂ) (v : Step3Vector2) (k : ℂ)
    (hr : ∀ u, r u = tau u • v) (hz : r 2 = 0)
    (h0 : (P 0).mulVec (kernelVector v) = ![0, k])
    (h1 : (P 1).mulVec (kernelVector v) = ![-k, 0])
    (h2 : (P 2).mulVec (kernelVector v) = 0) :
    (step3RepeatedResidual P h r 0 0 (kernelVector v)).det =
      -v 0 * k ^ 2 * (h 2 ⬝ᵥ kernelVector v) := by
  have hrw (u : Fin 3) : r u ⬝ᵥ kernelVector v = 0 := by
    simp [hr, kernelVector, dotProduct, Fin.sum_univ_succ]
    ring
  rw [residual_as_completion P h r 0 0 (kernelVector v) hz, h0, h1, h2,
    hrw 0, hrw 1, completion_det]
  simp [kernelVector]
  ring

/-- The geometric no-common-zero statement, before transporting the standing
exclusion through the recorded change of coordinates. -/
theorem no_common_projective_zero_of_small_slice_exclusion
    (P : Fin 3 → Step3Matrix2) (h r : Fin 3 → Step3Vector2)
    (tau : Fin 3 → ℂ) (v : Step3Vector2)
    (hsmall : ¬ AssemblySmallSlice (step3RepeatedTensor P h r))
    (hcond : Step3RepeatedConditions P h r) (htau : tau ≠ 0) (hv : v ≠ 0)
    (hr : ∀ u, r u = tau u • v) (hz : r 2 = 0) :
    ∀ w : Step3Vector2, w ≠ 0 → ∃ a g : Step3Matrix2,
      (step3RepeatedResidual P h r a g w).det ≠ 0 := by
  have hv0 := first_coordinate_ne_zero P h r tau v hr hsmall
  obtain ⟨k, hk, h0, h1, h2⟩ := kernel_columns_nonzero P h r tau v hcond htau hr hv0
  have hh := z_lower_kernel_ne_zero P h r v hcond hz hv0 h2
  have hPz := z_upper_ne_zero P h r hcond hz
  have ht2 : tau 2 = 0 :=
    (smul_eq_zero.mp ((hr 2).symm.trans hz)).resolve_right hv
  have ht01 : tau 0 ≠ 0 ∨ tau 1 ≠ 0 := by
    by_contra! he
    apply htau
    ext i
    cases i using fin3_rec
    · exact he.1
    · exact he.2
    · exact ht2
  intro w hw
  by_cases hvw : v ⬝ᵥ w = 0
  · obtain ⟨c, hc, rfl⟩ := kernel_direction v w hv0 hw hvw
    refine ⟨0, 0, ?_⟩
    rw [residual_smul, Matrix.det_smul,
      kernel_residual_det P h r tau v k hr hz h0 h1 h2]
    exact mul_ne_zero (pow_ne_zero _ hc)
      (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hv0) (pow_ne_zero _ hk)) hh)
  · refine residual_of_mixed P h r w hw hz
      (upper_evaluation_ne_zero (P 2) v w hv0 hPz h2 hvw) ?_
    rcases ht01 with ht0 | ht1
    · left
      rw [hr 0, smul_dotProduct, smul_eq_mul]
      exact mul_ne_zero ht0 hvw
    · right
      rw [hr 1, smul_dotProduct, smul_eq_mul]
      exact mul_ne_zero ht1 hvw

/-- From exactly the hypotheses of `Gap_Step3RepeatedLineZeroZ`, every
projective point admits a nonvanishing residual determinant. In particular the
point at infinity `![1,0]` is included, without any affine-chart hypothesis. -/
theorem no_common_projective_zero
    (T : Tensor3 ℂ 4 4 4) (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2) (tau : Fin 3 → ℂ) (v : Step3Vector2)
    (hT : AssemblyStanding T) (hred : AssemblyReducesTo T (step3RepeatedTensor P h r))
    (hcond : Step3RepeatedConditions P h r) (htau : tau ≠ 0) (hv : v ≠ 0)
    (hr : ∀ u, r u = tau u • v) (hz : r 2 = 0) :
    ∀ w : Step3Vector2, w ≠ 0 → ∃ a g : Step3Matrix2,
      (step3RepeatedResidual P h r a g w).det ≠ 0 := by
  have hsmall : ¬ AssemblySmallSlice (step3RepeatedTensor P h r) :=
    fun hs ↦ hT.2.1 ((borderSmallSlice_reduces_iff hred).mpr hs)
  exact no_common_projective_zero_of_small_slice_exclusion P h r tau v
    hsmall hcond htau hv hr hz

end Maxrank444.LineZeroNoCommon
