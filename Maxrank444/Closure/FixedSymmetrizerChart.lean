module

public import Maxrank444.Closure.FixedLiftRationalSelection

/-!
# Polynomial charts for fixed-root symmetrizers

The cyclic-frame chart used in §6 of `step1_omega_pfaffian.md` preserves
an arbitrary polynomial witness on the cyclic/symmetrizer locus. Its four
auxiliary coordinates are the image of a fixed cyclic generator under the form.
The frame identities follow the construction in `CommutingCentralReduction`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step1Closure.FixedSymmetrizerChart

open scoped BigOperators Matrix

/-- The columns of the cyclic frame, without choosing a basis nonconstructively. -/
def frame (M : AssemblyMatrix) (x : AssemblyVector) : AssemblyMatrix :=
  fun i j ↦ ((M ^ j.val).mulVec x) i

theorem frame_col (M : AssemblyMatrix) (x : AssemblyVector) (j : Fin 4) :
    (frame M x).col j = (M ^ j.val).mulVec x := rfl

/-- Two Krylov frames have a Hankel pairing. The optional extra power is useful
for proving self-adjointness as well as symmetry of the continued form. -/
theorem frame_pairing (M : AssemblyMatrix) (x y : AssemblyVector) (n : ℕ)
    (i j : Fin 4) :
    ((frame M x).transpose * (M.transpose ^ n * frame M.transpose y)) i j =
      x ⬝ᵥ (M.transpose ^ (i.val + n + j.val)).mulVec y := by
  change ((M ^ i.val).mulVec x) ⬝ᵥ
    (M.transpose ^ n).mulVec ((M.transpose ^ j.val).mulVec y) = _
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_pow, dotProduct_comm, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, ← pow_add, ← pow_add]

theorem frame_pairing_symmetric (M : AssemblyMatrix) (x y : AssemblyVector) (n : ℕ) :
    ((frame M x).transpose * (M.transpose ^ n * frame M.transpose y)).transpose =
      (frame M x).transpose * (M.transpose ^ n * frame M.transpose y) := by
  ext i j
  simp only [Matrix.transpose_apply, frame_pairing]
  rw [show j.val + n + i.val = i.val + n + j.val by omega]

/-- A rational symmetrizer on a cyclic-frame chart. -/
def form (M : AssemblyMatrix) (x y : AssemblyVector) : AssemblyMatrix :=
  frame M.transpose y * (frame M x)⁻¹

theorem form_symmetric_and_selfadjoint (M : AssemblyMatrix) (x y : AssemblyVector)
    (hV : IsUnit (frame M x)) :
    (form M x y).transpose = form M x y ∧
      form M x y * M = M.transpose * form M x y := by
  let V := frame M x
  let U := frame M.transpose y
  let ω := form M x y
  have hd : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det _).mp hV
  have he : ω * V = U := Matrix.nonsing_inv_mul_cancel_right _ _ hd
  have hs₀ : (V.transpose * U).transpose = V.transpose * U := by
    simpa [V, U] using frame_pairing_symmetric M x y 0
  have hs₁ : (V.transpose * M.transpose * U).transpose =
      V.transpose * M.transpose * U := by
    simpa [V, U, Matrix.mul_assoc] using frame_pairing_symmetric M x y 1
  have hs : ω.transpose = ω := by
    apply ((Matrix.isUnit_transpose _).mpr hV).mul_left_cancel
    apply hV.mul_right_cancel
    simpa [Matrix.transpose_mul, ← he, Matrix.mul_assoc] using hs₀
  refine ⟨hs, ?_⟩
  apply ((Matrix.isUnit_transpose _).mpr hV).mul_left_cancel
  apply hV.mul_right_cancel
  simpa [Matrix.transpose_mul, ← he, hs, Matrix.mul_assoc] using hs₁

theorem frame_isUnit (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) : IsUnit (frame M x) :=
  Matrix.linearIndependent_col_iff_isUnit.mp hx

/-- The chart passes through any specified symmetrizer, not just a specially
chosen Frobenius form. This preserves the polynomial witness in `AssemblyGeneral`. -/
theorem form_at (M ω : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) (hM : ω * M = M.transpose * ω) :
    form M x (ω.mulVec x) = ω := by
  have hp (n : ℕ) : ω * M ^ n = M.transpose ^ n * ω := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hM,
        ← Matrix.mul_assoc, ← pow_succ]
  have he : frame M.transpose (ω.mulVec x) = ω * frame M x := by
    ext i j
    change (M.transpose ^ j.val).mulVec (ω.mulVec x) i =
      ω.mulVec ((M ^ j.val).mulVec x) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hp]
  rw [form, he]
  exact Matrix.mul_nonsing_inv_cancel_right _ _
    ((Matrix.isUnit_iff_isUnit_det _).mp (frame_isUnit M x hx))

abbrev Coordinate := Fin 4 ⊕ Fin 4
abbrev Polynomial := MvPolynomial Coordinate ℂ

/-- The universal slice matrix in slice and auxiliary coordinates. -/
def slice (T : Tensor3 ℂ 4 4 4) : Matrix (Fin 4) (Fin 4) Polynomial :=
  ∑ k : Fin 4, (MvPolynomial.X (Sum.inl k) : Polynomial) • (T k).map (MvPolynomial.C : ℂ →+* Polynomial)

def polynomialFrame (M : Matrix (Fin 4) (Fin 4) Polynomial)
    (x : Fin 4 → Polynomial) : Matrix (Fin 4) (Fin 4) Polynomial :=
  fun i j ↦ ((M ^ j.val).mulVec x) i

/-- The cyclic-frame determinant is the common denominator. -/
def denominator (T : Tensor3 ℂ 4 4 4) (x : AssemblyVector) : Polynomial :=
  (polynomialFrame (slice T) (fun i ↦ MvPolynomial.C (x i))).det

/-- Adjugates keep every entry of the chart numerator polynomial. -/
def numerator (T : Tensor3 ℂ 4 4 4) (x : AssemblyVector) :
    Matrix (Fin 4) (Fin 4) Polynomial :=
  polynomialFrame (slice T).transpose (fun i ↦ MvPolynomial.X (Sum.inr i)) *
    (polynomialFrame (slice T) (fun i ↦ MvPolynomial.C (x i))).adjugate

def chart (T : Tensor3 ℂ 4 4 4) (x c s : AssemblyVector) : AssemblyMatrix :=
  fun i j ↦ MvPolynomial.eval (Sum.elim c s) (numerator T x i j) /
    MvPolynomial.eval (Sum.elim c s) (denominator T x)

theorem eval_slice (T : Tensor3 ℂ 4 4 4) (c s : AssemblyVector) :
    (slice T).map (MvPolynomial.eval (Sum.elim c s)) = assemblyCombination T c := by
  ext i j
  simp [slice, assemblyCombination, Matrix.sum_apply, Matrix.smul_apply]

theorem eval_polynomialFrame (M : Matrix (Fin 4) (Fin 4) Polynomial)
    (x : Fin 4 → Polynomial) (z : Coordinate → ℂ) :
    (polynomialFrame M x).map (MvPolynomial.eval z) =
      frame (M.map (MvPolynomial.eval z)) (fun i ↦ MvPolynomial.eval z (x i)) := by
  ext i j
  change MvPolynomial.eval z (((M ^ j.val).mulVec x) i) = _
  rw [RingHom.map_mulVec]
  exact congrFun (congrArg (fun N : AssemblyMatrix ↦
    N.mulVec (fun k ↦ MvPolynomial.eval z (x k)))
      (map_pow (MvPolynomial.eval z).mapMatrix M j.val)) i

theorem eval_denominator (T : Tensor3 ℂ 4 4 4) (x c s : AssemblyVector) :
    MvPolynomial.eval (Sum.elim c s) (denominator T x) =
      (frame (assemblyCombination T c) x).det := by
  simp only [denominator, RingHom.map_det, RingHom.mapMatrix_apply,
    eval_polynomialFrame, eval_slice, MvPolynomial.eval_C]

theorem eval_numerator (T : Tensor3 ℂ 4 4 4) (x c s : AssemblyVector) :
    (numerator T x).map (MvPolynomial.eval (Sum.elim c s)) =
      frame (assemblyCombination T c).transpose s *
        (frame (assemblyCombination T c) x).adjugate := by
  have ha :
      (polynomialFrame (slice T) (fun i ↦ MvPolynomial.C (x i))).adjugate.map
        (MvPolynomial.eval (Sum.elim c s)) =
      ((polynomialFrame (slice T) (fun i ↦ MvPolynomial.C (x i))).map
        (MvPolynomial.eval (Sum.elim c s))).adjugate :=
    (MvPolynomial.eval (Sum.elim c s)).map_adjugate _
  simp only [numerator, Matrix.map_mul, ha, Matrix.transpose_map,
    eval_polynomialFrame, eval_slice, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Sum.elim_inr]

theorem chart_eq_form (T : Tensor3 ℂ 4 4 4) (x c s : AssemblyVector) :
    chart T x c s = form (assemblyCombination T c) x s := by
  ext i j
  have hn := congrFun (congrFun (eval_numerator T x c s) i) j
  simp only [Matrix.map_apply] at hn
  rw [chart, hn, eval_denominator, form, Matrix.inv_def, Ring.inverse_eq_inv]
  simp [Matrix.mul_apply, Matrix.smul_apply, div_eq_mul_inv, Finset.mul_sum,
    mul_left_comm, mul_comm, mul_assoc]

/-- Clearing the common denominator recovers the polynomial matrix exactly. -/
theorem eval_numerator_eq_smul (T : Tensor3 ℂ 4 4 4) (x c s : AssemblyVector)
    (hd : MvPolynomial.eval (Sum.elim c s) (denominator T x) ≠ 0) :
    (numerator T x).map (MvPolynomial.eval (Sum.elim c s)) =
      MvPolynomial.eval (Sum.elim c s) (denominator T x) • chart T x c s := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, chart,
    mul_div_cancel₀ _ hd]

theorem eval_det_numerator (T : Tensor3 ℂ 4 4 4) (x c s : AssemblyVector)
    (hd : MvPolynomial.eval (Sum.elim c s) (denominator T x) ≠ 0) :
    MvPolynomial.eval (Sum.elim c s) (numerator T x).det =
      MvPolynomial.eval (Sum.elim c s) (denominator T x) ^ 4 *
        (chart T x c s).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, eval_numerator_eq_smul T x c s hd,
    Matrix.det_smul, Fintype.card_fin]

/-- Every point on the chart with nonzero frame and numerator determinant is
actual nonsingular cyclic/symmetrizer data. Cyclicity follows from the pivot. -/
theorem chart_cyclicData (T : Tensor3 ℂ 4 4 4) (x c s : AssemblyVector)
    (hd : MvPolynomial.eval (Sum.elim c s) (denominator T x) ≠ 0)
    (hN : MvPolynomial.eval (Sum.elim c s) (numerator T x).det ≠ 0) :
    AssemblyCyclicData T c (chart T x c s) := by
  have hV : IsUnit (frame (assemblyCombination T c) x) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr ((eval_denominator T x c s) ▸ hd))
  have hs := form_symmetric_and_selfadjoint (assemblyCombination T c) x s hV
  have hdet : (chart T x c s).det ≠ 0 :=
    (mul_ne_zero_iff.mp ((eval_det_numerator T x c s hd) ▸ hN)).2
  exact ⟨⟨x, Matrix.linearIndependent_col_iff_isUnit.mpr hV⟩,
    (chart_eq_form T x c s).symm ▸ hs.1, hdet,
    (chart_eq_form T x c s).symm ▸ hs.2⟩

/-- An arbitrary prescribed form is reached by taking its value at the
chosen cyclic vector as the four auxiliary parameters. -/
theorem chart_at (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector) (ω : AssemblyMatrix)
    (x : AssemblyVector) (hx : AssemblyCyclicVector (assemblyCombination T c) x)
    (hM : ω * assemblyCombination T c = (assemblyCombination T c).transpose * ω) :
    chart T x c (ω.mulVec x) = ω :=
  (chart_eq_form T x c (ω.mulVec x)).trans (form_at _ _ _ hx hM)

/-- The four auxiliary parameters are recovered as the value of the form
at the cyclic generator; the parametrization has no redundant coordinates. -/
theorem form_mulVec_generator (M : AssemblyMatrix) (x y : AssemblyVector)
    (hx : AssemblyCyclicVector M x) : (form M x y).mulVec x = y := by
  have he : form M x y * frame M x = frame M.transpose y :=
    Matrix.nonsing_inv_mul_cancel_right _ _
      ((Matrix.isUnit_iff_isUnit_det _).mp (frame_isUnit M x hx))
  have hecol := congrArg (fun N : AssemblyMatrix ↦ N.col (0 : Fin 4)) he
  rw [Matrix.col_mul_eq_mulVec_col, frame_col, frame_col] at hecol
  simpa only [Fin.val_zero, pow_zero, Matrix.one_mulVec] using hecol

theorem chart_injective (T : Tensor3 ℂ 4 4 4) (x c : AssemblyVector)
    (hx : AssemblyCyclicVector (assemblyCombination T c) x) :
    Function.Injective (chart T x c) := by
  intro s t h
  simpa only [chart_eq_form, form_mulVec_generator _ _ _ hx] using
    congrArg (fun ω : AssemblyMatrix ↦ ω.mulVec x) h

/-- Every self-adjoint form, including singular forms used in polynomial
tests, has exactly one tuple of chart coordinates. -/
theorem chart_existsUnique (T : Tensor3 ℂ 4 4 4) (x c : AssemblyVector)
    (hx : AssemblyCyclicVector (assemblyCombination T c) x) (ω : AssemblyMatrix)
    (hM : ω * assemblyCombination T c = (assemblyCombination T c).transpose * ω) :
    ∃! s : AssemblyVector, chart T x c s = ω :=
  ⟨ω.mulVec x, chart_at T c ω x hx hM, fun _s hs ↦
    chart_injective T x c hx (hs.trans (chart_at T c ω x hx hM).symm)⟩

/-- Rational substitution into any polynomial admits a polynomial numerator
and a power of the specified common denominator. No degree or rank oracle is used. -/
theorem clear_substitution {σ τ : Type*} (d : MvPolynomial τ ℂ)
    (a : σ → MvPolynomial τ ℂ) (q : MvPolynomial σ ℂ) :
    ∃ (k : ℕ) (p : MvPolynomial τ ℂ), ∀ z : τ → ℂ,
      MvPolynomial.eval z d ≠ 0 →
      MvPolynomial.eval z p = MvPolynomial.eval z d ^ k *
        MvPolynomial.eval (fun i ↦ MvPolynomial.eval z (a i) / MvPolynomial.eval z d) q := by
  induction q using MvPolynomial.induction_on with
  | C b => exact ⟨0, MvPolynomial.C b, fun z _ ↦ by simp⟩
  | add q₁ q₂ h₁ h₂ =>
    obtain ⟨k₁, p₁, hp₁⟩ := h₁
    obtain ⟨k₂, p₂, hp₂⟩ := h₂
    refine ⟨k₁ + k₂, p₁ * d ^ k₂ + p₂ * d ^ k₁, fun z hz ↦ ?_⟩
    simp only [map_add, map_mul, map_pow, hp₁ z hz, hp₂ z hz, pow_add]
    ring
  | mul_X q i h =>
    obtain ⟨k, p, hp⟩ := h
    refine ⟨k + 1, p * a i, fun z hz ↦ ?_⟩
    simp only [map_mul, hp z hz, MvPolynomial.eval_X, pow_succ]
    field_simp

/-- Polynomial numerators for both the slice entries and the form entries,
with precisely the same denominator. -/
def coordinateNumerator (T : Tensor3 ℂ 4 4 4) (x : AssemblyVector) :
    Fin 4 ⊕ (Fin 4 × Fin 4) → Polynomial :=
  Sum.elim (fun i ↦ denominator T x * MvPolynomial.X (Sum.inl i))
    (fun ij ↦ numerator T x ij.1 ij.2)

theorem eval_coordinateRatio (T : Tensor3 ℂ 4 4 4) (x c s : AssemblyVector)
    (hd : MvPolynomial.eval (Sum.elim c s) (denominator T x) ≠ 0) :
    (fun i ↦ MvPolynomial.eval (Sum.elim c s) (coordinateNumerator T x i) /
      MvPolynomial.eval (Sum.elim c s) (denominator T x)) =
    Sum.elim c (fun ij ↦ chart T x c s ij.1 ij.2) := by
  funext i
  cases i with
  | inl i => simp [coordinateNumerator, hd]
  | inr ij => rfl

/-- Pullback of any original algebraic test, after clearing a finite power
of the cyclic-frame determinant. -/
theorem polynomial_pullback (T : Tensor3 ℂ 4 4 4) (x : AssemblyVector)
    (q : MvPolynomial (Fin 4 ⊕ (Fin 4 × Fin 4)) ℂ) :
    ∃ (k : ℕ) (p : Polynomial), ∀ c s : AssemblyVector,
      MvPolynomial.eval (Sum.elim c s) (denominator T x) ≠ 0 →
      MvPolynomial.eval (Sum.elim c s) p =
        MvPolynomial.eval (Sum.elim c s) (denominator T x) ^ k *
          MvPolynomial.eval (Sum.elim c (fun ij ↦ chart T x c s ij.1 ij.2)) q := by
  obtain ⟨k, p, hp⟩ := clear_substitution (denominator T x) (coordinateNumerator T x) q
  exact ⟨k, p, fun c s hd ↦ (hp (Sum.elim c s) hd).trans
    (congrArg (fun z ↦ MvPolynomial.eval (Sum.elim c s) (denominator T x) ^ k *
      MvPolynomial.eval z q) (eval_coordinateRatio T x c s hd))⟩

/-- Every nonempty open of the original cyclic/symmetrizer data pulls back
to a nonempty polynomial basic open of this rational chart. The resulting
points satisfy the original property, including all its nonvanishing tests. -/
theorem general_chart (T : Tensor3 ℂ 4 4 4)
    (P : AssemblyVector → AssemblyMatrix → Prop) (h : AssemblyGeneral T P) :
    ∃ (x : AssemblyVector) (r : Polynomial),
      (∃ c s : AssemblyVector, MvPolynomial.eval (Sum.elim c s) r ≠ 0) ∧
      ∀ c s : AssemblyVector, MvPolynomial.eval (Sum.elim c s) r ≠ 0 →
        AssemblyCyclicData T c (chart T x c s) ∧ P c (chart T x c s) := by
  obtain ⟨q, ⟨c₀, ω₀, hc₀, hq₀⟩, hq⟩ := h
  obtain ⟨x, hx⟩ := hc₀.1
  obtain ⟨k, p, hp⟩ := polynomial_pullback T x q
  let r := denominator T x * ((numerator T x).det * p)
  have hd₀ : MvPolynomial.eval (Sum.elim c₀ (ω₀.mulVec x)) (denominator T x) ≠ 0 :=
    (eval_denominator T x c₀ (ω₀.mulVec x)).trans_ne
      ((Matrix.isUnit_iff_isUnit_det _).mp (frame_isUnit _ _ hx)).ne_zero
  have hchart₀ := chart_at T c₀ ω₀ x hx hc₀.2.2.2
  have hN₀ : MvPolynomial.eval (Sum.elim c₀ (ω₀.mulVec x)) (numerator T x).det ≠ 0 := by
    rw [eval_det_numerator T x c₀ (ω₀.mulVec x) hd₀, hchart₀]
    exact mul_ne_zero (pow_ne_zero _ hd₀) hc₀.2.2.1
  have hp₀ : MvPolynomial.eval (Sum.elim c₀ (ω₀.mulVec x)) p ≠ 0 := by
    rw [hp c₀ (ω₀.mulVec x) hd₀, hchart₀]
    exact mul_ne_zero (pow_ne_zero _ hd₀) hq₀
  refine ⟨x, r, ⟨c₀, ω₀.mulVec x, ?_⟩, fun c s hr ↦ ?_⟩
  · exact (map_mul (MvPolynomial.eval (Sum.elim c₀ (ω₀.mulVec x))) _ _).trans_ne
      (mul_ne_zero hd₀ ((map_mul _ _ _).trans_ne (mul_ne_zero hN₀ hp₀)))
  · have hf : MvPolynomial.eval (Sum.elim c s) (denominator T x) ≠ 0 ∧
        MvPolynomial.eval (Sum.elim c s) (numerator T x).det ≠ 0 ∧
        MvPolynomial.eval (Sum.elim c s) p ≠ 0 := by
      simpa only [r, map_mul, mul_ne_zero_iff] using hr
    have hc := chart_cyclicData T x c s hf.1 hf.2.1
    exact ⟨hc, hq c (chart T x c s) hc
      ((mul_ne_zero_iff.mp ((hp c s hf.1) ▸ hf.2.2)).2)⟩

/-- The particular chart needed by fixed-root lift selection: its domain is
nonempty, every slice there is cyclic, and every point has a rank-two lift
satisfying all the invariant-plane and annihilator conditions. This makes no
choice of an algebraic branch or of normalized lift coefficients. -/
theorem fixedLift_chart (T : Tensor3 ℂ 4 4 4)
    (h : AssemblyGeneral T (fun c _ ↦ ∃ b, InvariantLiftAt T c b)) :
    ∃ (x : AssemblyVector) (r : Polynomial),
      (∃ c s : AssemblyVector,
        AssemblyCyclic (assemblyCombination T c) ∧ MvPolynomial.eval (Sum.elim c s) r ≠ 0) ∧
      ∀ c s : AssemblyVector, MvPolynomial.eval (Sum.elim c s) r ≠ 0 →
        AssemblyCyclicData T c (chart T x c s) ∧ ∃ b, InvariantLiftAt T c b := by
  obtain ⟨x, r, ⟨c₀, s₀, hr₀⟩, hr⟩ := general_chart T _ h
  exact ⟨x, r, ⟨c₀, s₀, (hr c₀ s₀ hr₀).1.1, hr₀⟩, hr⟩

/-- Once the normalized fixed-root equations have been supplied as a
consistent polynomial linear system of full column rank at one chart point,
freezing its four auxiliary coordinates gives the required rational lift
family. The common denominator and polynomial numerators are then provided
by the previously checked Cramer construction. -/
theorem rankTwoLiftFamily_of_chart_system {m : Type*} [Fintype m]
    (T : Tensor3 ℂ 4 4 4) (r : Polynomial)
    (A : Matrix m (Fin 4) Polynomial) (v : m → Polynomial)
    (hnonempty : ∃ c s : AssemblyVector,
      AssemblyCyclic (assemblyCombination T c) ∧
        MvPolynomial.eval (Sum.elim c s) r ≠ 0 ∧
        Function.Injective (A.map (MvPolynomial.eval (Sum.elim c s))).mulVec)
    (hconsistent : ∀ c s : AssemblyVector, AssemblyCyclic (assemblyCombination T c) →
      MvPolynomial.eval (Sum.elim c s) r ≠ 0 → ∃ b : AssemblyVector,
        (A.map (MvPolynomial.eval (Sum.elim c s))).mulVec b =
          (fun i ↦ MvPolynomial.eval (Sum.elim c s) (v i)) ∧ InvariantLiftAt T c b) :
    RankTwoLiftFamily T := by
  obtain ⟨c₀, s₀, hc₀, hr₀, hA₀⟩ := hnonempty
  let B : Matrix m (Fin 4) FixedLiftRationalSelection.Coeff :=
    fun i j ↦ FixedLiftRationalSelection.freezeAux s₀ (A i j)
  let w : m → FixedLiftRationalSelection.Coeff :=
    fun i ↦ FixedLiftRationalSelection.freezeAux s₀ (v i)
  have hB (c : AssemblyVector) :
      B.map (MvPolynomial.eval c) = A.map (MvPolynomial.eval (Sum.elim c s₀)) := by
    ext i j
    exact FixedLiftRationalSelection.eval_freezeAux s₀ (A i j) c
  apply FixedLiftRationalSelection.rankTwoLiftFamily_of_polynomial_system T
    (FixedLiftRationalSelection.freezeAux s₀ r) B w
  · exact ⟨c₀, hc₀,
      (FixedLiftRationalSelection.eval_freezeAux s₀ r c₀).trans_ne hr₀,
      (hB c₀).symm ▸ hA₀⟩
  · intro c hc hr
    simpa only [hB, w, FixedLiftRationalSelection.eval_freezeAux] using
      hconsistent c s₀ hc ((FixedLiftRationalSelection.eval_freezeAux s₀ r c) ▸ hr)

end Maxrank444.Step1Closure.FixedSymmetrizerChart
