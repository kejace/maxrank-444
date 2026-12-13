module

public import Maxrank444.Closure.C3RankReduction

/-!
# Rank-two leading families in Step 2

Standalone linear algebra for §6 of `docs/research/step2_c2c3_proof.md`,
through (10). The passage from the spectral chart to a persistent collision
for the leading family is not assumed implicitly in these lemmas.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3RankTwo

open scoped BigOperators

section Pairing

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Two nonproportional linear forms can be separated on the first kernel. -/
theorem kernel_witness (f g : E →ₗ[ℂ] ℂ) (hf : f ≠ 0)
    (hg : ∀ c : ℂ, g ≠ c • f) : ∃ v, f v = 0 ∧ g v ≠ 0 := by
  have hv : ∃ v, f v ≠ 0 := by
    by_contra h
    apply hf
    ext v
    simpa using not_exists.mp h v
  obtain ⟨v, hv⟩ := hv
  by_contra h
  apply hg (g v / f v)
  ext w
  have hw : f (w - (f w / f v) • v) = 0 := by
    simp [map_sub, map_smul, div_mul_cancel₀ _ hv]
  have hz : g (w - (f w / f v) • v) = 0 := by
    by_contra hn
    exact h ⟨_, hw, hn⟩
  simp only [map_sub, map_smul, smul_eq_mul] at hz
  simp only [LinearMap.smul_apply, smul_eq_mul]
  field_simp at hz ⊢
  linear_combination hz

/-- A hyperplane cannot be covered by two proper hyperplanes. This also covers
audit P4: the fourth form is allowed to be zero. -/
theorem pairing_determinant_nonzero (f g h k : E →ₗ[ℂ] ℂ)
    (hf : f ≠ 0) (hg : ∀ c : ℂ, g ≠ c • f)
    (hh : ∀ c : ℂ, h ≠ c • f) :
    ∃ v, f v * k v - g v * h v ≠ 0 := by
  obtain ⟨v, hfv, hgv⟩ := kernel_witness f g hf hg
  obtain ⟨w, hfw, hhw⟩ := kernel_witness f h hf hh
  by_cases hhv : h v = 0
  · by_cases hgw : g w = 0
    · refine ⟨v + w, ?_⟩
      simpa [map_add, hfv, hfw, hhv, hgw] using mul_ne_zero hgv hhw
    · refine ⟨w, ?_⟩
      simpa [hfw] using mul_ne_zero hgw hhw
  · refine ⟨v, ?_⟩
    simpa [hfv] using mul_ne_zero hgv hhv

end Pairing

section AlgebraPairing

variable {D : Type*} [CommRing D] [Algebra ℂ D] [Nontrivial D]

/-- For a perfect pairing, multiplication by a unit preserves the
nonproportionality needed in the rank-two pairing determinant. No condition on
`w * y` is needed; in particular this includes audit P4. -/
theorem unit_pairing_determinant_nonzero
    (pair : D →ₗ[ℂ] (D →ₗ[ℂ] ℂ)) (hpair : Function.Injective pair)
    (x : Dˣ) (y w : D)
    (hy : ∀ c : ℂ, y ≠ c • (x : D))
    (hw : ∀ c : ℂ, w ≠ c • (x : D)) :
    ∃ s, pair ((x : D) * x) s * pair (w * y) s -
      pair ((x : D) * y) s * pair ((x : D) * w) s ≠ 0 := by
  apply pairing_determinant_nonzero
  · intro hz
    have he : (x : D) * x = 0 := hpair (hz.trans (map_zero pair).symm)
    exact x.ne_zero ((x.mul_right_inj).mp (by simp at he))
  · intro c he
    apply hy c
    apply x.mul_right_inj.mp
    apply hpair
    simpa only [map_smul, mul_smul_comm] using he
  · intro c he
    apply hw c
    apply x.mul_right_inj.mp
    apply hpair
    simpa only [map_smul, mul_smul_comm] using he

end AlgebraPairing

abbrev TwoMatrix := Matrix (Fin 2) (Fin 2) ℂ

/-- A separable quadratic and a nonzero constant term make the quotient cubic
separable. The contrapositive transfers a leading collision to the quadratic. -/
theorem quadratic_collision (B : TwoMatrix) (hdet : B.det ≠ 0)
    (hcollision : ¬ ((Polynomial.X : Polynomial ℂ) * B.charpoly).Separable) :
    B.trace ^ 2 - 4 * B.det = 0 := by
  by_contra hn
  apply hcollision
  apply Polynomial.separable_X.mul
  · rw [Polynomial.separable_def', Matrix.charpoly_fin_two]
    refine ⟨Polynomial.C (4 / (4 * B.det - B.trace ^ 2)),
      -Polynomial.C ((4 * B.det - B.trace ^ 2)⁻¹) *
        (2 * Polynomial.X - Polynomial.C B.trace), ?_⟩
    have hd : 4 * B.det - B.trace ^ 2 ≠ 0 := by
      intro h
      apply hn
      linear_combination -h
    simp only [Polynomial.derivative_add, Polynomial.derivative_sub,
      Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.derivative_C,
      Polynomial.derivative_mul]
    simp only [div_eq_mul_inv, map_mul, Nat.cast_ofNat, map_ofNat]
    have hi := congrArg (Polynomial.C : ℂ → Polynomial ℂ) (inv_mul_cancel₀ hd)
    simp only [map_mul, map_sub, map_pow, map_ofNat, map_one] at hi
    linear_combination hi
  · rw [Matrix.charpoly_fin_two]
    refine ⟨-Polynomial.C B.det⁻¹ * (Polynomial.X - Polynomial.C B.trace),
      Polynomial.C B.det⁻¹, ?_⟩
    have hd : Polynomial.C B.det * Polynomial.C B.det⁻¹ = (1 : Polynomial ℂ) := by
      rw [← map_mul, mul_inv_cancel₀ hdet, map_one]
    linear_combination hd

/-- The rectangular determinant identity retains exactly one zero root after
passing to the three-dimensional quotient of a rank-two factorization. -/
theorem rank_two_quotient_charpoly
    (S : AssemblyMatrix)
    (U : Matrix (Fin 4) (Fin 2) ℂ) (V : Matrix (Fin 2) (Fin 4) ℂ) :
    (S * U * V).charpoly.divX = Polynomial.X * (V * S * U).charpoly := by
  have hh := Matrix.charpoly_mul_comm_of_le (S * U) V
    (show Fintype.card (Fin 2) ≤ Fintype.card (Fin 4) by decide)
  norm_num only [Fintype.card_fin, Nat.reduceSub] at hh
  rw [hh, ← Matrix.mul_assoc]
  ext n
  simp only [Polynomial.coeff_divX]
  rw [pow_two, mul_assoc, Polynomial.coeff_X_mul]

/-- Persistence and one nondegenerate pairing force a repeated root throughout
the linear two-dimensional family, including its singular specializations. -/
theorem linear_family_discriminant
    {E : Type*} [AddCommGroup E] [Module ℂ E]
    (F : E →ₗ[ℂ] TwoMatrix)
    (hcollision : ∀ s, ¬ ((Polynomial.X : Polynomial ℂ) * (F s).charpoly).Separable)
    (hregular : ∃ s, (F s).det ≠ 0) :
    ∀ s, (F s).trace ^ 2 - 4 * (F s).det = 0 := by
  obtain ⟨s₀, hs₀⟩ := hregular
  intro s
  let P : Matrix (Fin 2) (Fin 2) (Polynomial ℂ) :=
    fun i j ↦ Polynomial.C (F s₀ i j) + Polynomial.X * Polynomial.C (F s i j)
  let p := P.det
  let q := P.trace ^ 2 - 4 * p
  have hP (t : ℂ) : P.map (Polynomial.evalRingHom t) = F (s₀ + t • s) := by
    ext i j
    change (Polynomial.C (F s₀ i j) + Polynomial.X * Polynomial.C (F s i j)).eval t = _
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, map_add, map_smul, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
  have hp (t : ℂ) : p.eval t = (F (s₀ + t • s)).det := by
    exact ((Polynomial.evalRingHom t).map_det P).trans (congrArg Matrix.det (hP t))
  have hq (t : ℂ) : q.eval t =
      (F (s₀ + t • s)).trace ^ 2 - 4 * (F (s₀ + t • s)).det := by
    have ht := AddMonoidHom.map_trace (Polynomial.evalRingHom t) P
    rw [hP t] at ht
    change P.trace.eval t = (F (s₀ + t • s)).trace at ht
    simp only [q, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_mul, Polynomial.eval_ofNat, hp, ht]
  have hprod : p * q = 0 := by
    apply Polynomial.funext
    intro t
    simp only [Polynomial.eval_mul, Polynomial.eval_zero, hp, hq]
    by_cases hd : (F (s₀ + t • s)).det = 0
    · rw [hd, zero_mul]
    · rw [quadratic_collision _ hd (hcollision _), mul_zero]
  have hpne : p ≠ 0 := by
    intro hz
    apply hs₀
    simpa [hz] using (hp 0).symm
  have hqzero : q = 0 := (mul_eq_zero.mp hprod).resolve_left hpne
  have hvanish (t : ℂ) := (hq t).symm.trans
    (show q.eval t = 0 by rw [hqzero, Polynomial.eval_zero])
  have h₁ := hvanish 1
  have h₂ := hvanish (-1)
  have h₀ := hvanish 0
  simp only [map_add, map_smul, Matrix.trace_fin_two, Matrix.det_fin_two,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h₁ h₂ h₀ ⊢
  linear_combination (h₁ + h₂ - 2 * h₀) / 2

/-- An invertible intertwiner is a normalized Jordan frame. -/
theorem frame_of_intertwiner (N P : TwoMatrix) (hP : P.det ≠ 0)
    (hNP : N * P = P * !![0, 1; 0, 0]) :
    ∃ S : TwoMatrixˣ, S.inv * N * S.val = !![0, 1; 0, 0] := by
  have hu : IsUnit P := P.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hP)
  let S := hu.unit
  have he : N * S.val = S.val * !![0, 1; 0, 0] := by
    simpa only [S, hu.unit_spec] using hNP
  refine ⟨S, ?_⟩
  rw [Matrix.mul_assoc, he, ← Matrix.mul_assoc, S.inv_val, Matrix.one_mul]

/-- A nonzero traceless singular two-by-two matrix admits the frame used in
`nilpotent_line`. This construction does not require a spectral theorem. -/
theorem nilpotent_frame (N : TwoMatrix) (hne : N ≠ 0)
    (htrace : N.trace = 0) (hdet : N.det = 0) :
    ∃ S : TwoMatrixˣ, S.inv * N * S.val = !![0, 1; 0, 0] := by
  have ht : N 0 0 + N 1 1 = 0 := by simpa only [Matrix.trace_fin_two] using htrace
  have hd : N 0 0 * N 1 1 - N 0 1 * N 1 0 = 0 := by
    simpa only [Matrix.det_fin_two] using hdet
  by_cases hb : N 0 1 = 0
  · have ha : N 0 0 = 0 := sq_eq_zero_iff.mp (show N 0 0 ^ 2 = 0 from by
      linear_combination N 0 0 * ht - hd - N 1 0 * hb)
    have hd' : N 1 1 = 0 := by linear_combination ht - ha
    have hc : N 1 0 ≠ 0 := by
      intro hc
      apply hne
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd']
    let P : TwoMatrix := !![0, 1; N 1 0, 0]
    apply frame_of_intertwiner N P
    · simpa [P, Matrix.det_fin_two] using hc
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P, Matrix.mul_apply, Fin.sum_univ_two, ha, hb, hd']
  · let P : TwoMatrix := !![N 0 1, 0; N 1 1, 1]
    apply frame_of_intertwiner N P
    · simpa [P, Matrix.det_fin_two] using hb
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination N 0 1 * ht
      · linear_combination N 1 1 * ht - hd

/-- A traceless singular linear family admits one frame for all parameters.
The nonzero case reuses `C3RankReduction.nilpotent_line`. -/
theorem nilpotent_family_frame
    {E : Type*} [AddCommGroup E] [Module ℂ E]
    (N : E →ₗ[ℂ] TwoMatrix) (ht : ∀ s, (N s).trace = 0)
    (hd : ∀ s, (N s).det = 0) :
    ∃ (P : TwoMatrixˣ) (ν : E →ₗ[ℂ] ℂ),
      ∀ s, P.inv * N s * P.val = ν s • !![0, 1; 0, 0] := by
  by_cases hz : ∀ s, N s = 0
  · refine ⟨1, 0, ?_⟩
    intro s
    simp [hz s]
  · push Not at hz
    obtain ⟨s₀, hs₀⟩ := hz
    obtain ⟨P, hP⟩ := nilpotent_frame (N s₀) hs₀ (ht s₀) (hd s₀)
    let H : E →ₗ[ℂ] TwoMatrix :=
      { toFun := fun s ↦ P.inv * N s * P.val
        map_add' := fun s t ↦ by simp only [map_add, Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c s ↦ by
          simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
    have hHt (s : E) : (H s).trace = 0 :=
      (Matrix.trace_units_conj' P (N s)).trans (ht s)
    have hHd (s : E) : (H s).det = 0 :=
      (Matrix.det_units_conj' P (N s)).trans (hd s)
    have hbase : H s₀ = !![0, 1; 0, 0] := hP
    refine ⟨P, (Matrix.entryLinearMap ℂ ℂ 0 1).comp H, ?_⟩
    intro s
    exact C3RankReduction.nilpotent_line (H s) (hHt s) (hHd s) (by
      rw [← hbase, ← map_add]
      exact hHd (s₀ + s))

/-- Removing half the trace is linear, so its image remains a linear family. -/
def tracelessPart : TwoMatrix →ₗ[ℂ] TwoMatrix where
  toFun B := B - (B.trace / 2) • 1
  map_add' A B := by
    simp only [Matrix.trace_add, add_div, add_smul, sub_add_sub_comm]
  map_smul' c B := by
    simp only [Matrix.trace_smul, smul_eq_mul, mul_div_assoc, smul_sub, smul_smul,
      RingHom.id_apply]

theorem tracelessPart_trace (B : TwoMatrix) : (tracelessPart B).trace = 0 := by
  simp [tracelessPart, Matrix.trace_fin_two]

theorem tracelessPart_det (B : TwoMatrix) :
    (tracelessPart B).det = -(B.trace ^ 2 - 4 * B.det) / 4 := by
  simp [tracelessPart, Matrix.trace_fin_two, Matrix.det_fin_two]
  ring

/-- A vanishing quadratic discriminant gives the simultaneous frame in (10).
The scalar family is included. -/
theorem discriminant_frame
    {E : Type*} [AddCommGroup E] [Module ℂ E]
    (F : E →ₗ[ℂ] TwoMatrix)
    (hdisc : ∀ s, (F s).trace ^ 2 - 4 * (F s).det = 0) :
    ∃ (P : TwoMatrixˣ) (ν : E →ₗ[ℂ] ℂ),
      ∀ s, P.inv * F s * P.val =
        ((F s).trace / 2) • (1 : TwoMatrix) + ν s • !![0, 1; 0, 0] := by
  obtain ⟨P, ν, hP⟩ := nilpotent_family_frame (tracelessPart.comp F)
    (fun s ↦ tracelessPart_trace (F s)) (fun s ↦ by
      change (tracelessPart (F s)).det = 0
      rw [tracelessPart_det, hdisc s]
      simp)
  refine ⟨P, ν, ?_⟩
  intro s
  have he := hP s
  change P.inv * (F s - ((F s).trace / 2) • 1) * P.val =
    ν s • !![0, 1; 0, 0] at he
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, P.inv_val] at he
  exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)

/-- Persistent leading collision and a nondegenerate specialization give a
simultaneous triangular frame, with linear upper right entry. -/
theorem leading_collision_frame
    {E : Type*} [AddCommGroup E] [Module ℂ E]
    (F : E →ₗ[ℂ] TwoMatrix)
    (hcollision : ∀ s, ¬ ((Polynomial.X : Polynomial ℂ) * (F s).charpoly).Separable)
    (hregular : ∃ s, (F s).det ≠ 0) :
    ∃ (P : TwoMatrixˣ) (ν : E →ₗ[ℂ] ℂ),
      ∀ s, P.inv * F s * P.val =
        ((F s).trace / 2) • (1 : TwoMatrix) + ν s • !![0, 1; 0, 0] :=
  discriminant_frame F (linear_family_discriminant F hcollision hregular)

/-- The nondegenerate kernel pairing used in §6 forces the compression to be
invertible. `X` spans the right kernel and `W` annihilates the image; no choice
of complements or orthonormal basis is needed. -/
theorem compression_det_of_kernel_pairing
    (U X : Matrix (Fin 4) (Fin 2) ℂ) (V W : Matrix (Fin 2) (Fin 4) ℂ)
    (S : AssemblyMatrixˣ) (hU : Function.Injective U.mulVec)
    (hX : ∀ v, V.mulVec v = 0 → ∃ c, X.mulVec c = v)
    (hWU : W * U = 0) (hpair : (W * S.inv * X).det ≠ 0) :
    (V * S.val * U).det ≠ 0 := by
  have hB : IsUnit (W * S.inv * X) :=
    (W * S.inv * X).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hpair)
  have hk : ∀ z, (V * S.val * U).mulVec z = 0 → z = 0 := by
    intro z hz
    have hv : V.mulVec (S.val.mulVec (U.mulVec z)) = 0 := by
      simpa only [Matrix.mulVec_mulVec, Matrix.mul_assoc] using hz
    obtain ⟨c, hc⟩ := hX _ hv
    have hBc : (W * S.inv * X).mulVec c = 0 := by
      rw [← Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec (U.mulVec z) S.inv S.val, S.inv_val, Matrix.one_mulVec,
        Matrix.mulVec_mulVec, hWU, Matrix.zero_mulVec]
    have hczero : c = 0 := Matrix.mulVec_injective_of_isUnit hB
      (hBc.trans (Matrix.mulVec_zero _).symm)
    have hvzero : S.val.mulVec (U.mulVec z) = 0 := by
      rw [← hc, hczero, Matrix.mulVec_zero]
    have huz : U.mulVec z = 0 := by
      exact Matrix.mulVec_injective_of_isUnit S.isUnit
        (hvzero.trans (Matrix.mulVec_zero S.val).symm)
    exact hU (huz.trans (Matrix.mulVec_zero U).symm)
  have hinj : Function.Injective (V * S.val * U).mulVec :=
    LinearMap.ker_eq_bot.mp (Matrix.ker_mulVecLin_eq_bot_iff.mpr hk)
  exact ((V * S.val * U).isUnit_iff_isUnit_det.mp
    (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero

/-- The contragredient change of factors preserves `G` and conjugates every
compression in the same frame. -/
theorem factor_frame_transport
    (U : Matrix (Fin 4) (Fin 2) ℂ) (V : Matrix (Fin 2) (Fin 4) ℂ)
    (P : TwoMatrixˣ) (S : AssemblyMatrix) :
    (U * P.val) * (P.inv * V) = U * V ∧
      (P.inv * V) * S * (U * P.val) = P.inv * (V * S * U) * P.val := by
  constructor
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P.val P.inv V, P.val_inv,
      Matrix.one_mul]
  · simp only [Matrix.mul_assoc]

/-- Reading the lower entry and the two diagonal entries in a perfect pairing
gives the product identities of (10). A regular specialization ensures `g ≠ 0`.
The upper right entry is permitted to vanish identically at this stage. -/
theorem triangular_products
    {D : Type*} [CommRing D] [Algebra ℂ D]
    (pair : D →ₗ[ℂ] (D →ₗ[ℂ] ℂ)) (hpair : Function.Injective pair)
    (a h b d : D)
    (hlower : ∀ s, pair (a * d) s = 0)
    (hdiag : ∀ s, pair (a * b) s = pair (h * d) s)
    (hregular : ∃ s,
      (!![pair (a * b) s, pair (h * b) s; pair (a * d) s, pair (h * d) s] :
        TwoMatrix).det ≠ 0) :
    a * d = 0 ∧ a * b = h * d ∧ a * b ≠ 0 := by
  have had : a * d = 0 := hpair (by
    rw [map_zero]
    ext s
    exact hlower s)
  have hab : a * b = h * d := hpair (by
    ext s
    exact hdiag s)
  refine ⟨had, hab, ?_⟩
  obtain ⟨s, hs⟩ := hregular
  intro hz
  apply hs
  simp [Matrix.det_fin_two, hz, hlower s]

/-- Evaluate a matrix pencil before taking its determinant. -/
theorem affine_pencil_eval {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (t : ℂ) :
    (((Polynomial.X : Polynomial ℂ) • A.map Polynomial.C +
      B.map Polynomial.C).det).eval t = (t • A + B).det := by
  change (Polynomial.evalRingHom t)
    (((Polynomial.X : Polynomial ℂ) • A.map Polynomial.C + B.map Polynomial.C).det) = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  change (Polynomial.X * Polynomial.C (A i j) + Polynomial.C (B i j)).eval t =
    t * A i j + B i j
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C]

/-- Two nonempty determinant opens in a linear family meet. This places the
nondegenerate pairing on the unit chart without assuming its witness is a unit. -/
theorem common_regular_parameter
    {E m n : Type*} [AddCommGroup E] [Module ℂ E]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (F : E →ₗ[ℂ] Matrix m m ℂ) (H : E →ₗ[ℂ] Matrix n n ℂ)
    (hF : ∃ a, (F a).det ≠ 0) (hH : ∃ b, (H b).det ≠ 0) :
    ∃ s, (F s).det ≠ 0 ∧ (H s).det ≠ 0 := by
  obtain ⟨a, ha⟩ := hF
  obtain ⟨b, hb⟩ := hH
  let p := ((Polynomial.X : Polynomial ℂ) • (F b).map Polynomial.C +
    (F a).map Polynomial.C).det
  let q := ((Polynomial.X : Polynomial ℂ) • (H b).map Polynomial.C +
    (H a).map Polynomial.C).det
  have hp : p ≠ 0 := by
    intro hz
    apply ha
    have he := Polynomial.coeff_det_X_add_C_zero (F b) (F a)
    change p.coeff 0 = (F a).det at he
    simpa [hz] using he.symm
  have hq : q ≠ 0 := by
    intro hz
    apply hb
    have he := Polynomial.coeff_det_X_add_C_card (H b) (H a)
    change q.coeff (Fintype.card n) = (H b).det at he
    simpa [hz] using he.symm
  have hprod : p * q ≠ 0 := mul_ne_zero hp hq
  have hex : ∃ t : ℂ, (p * q).eval t ≠ 0 := by
    by_contra hn
    apply hprod
    apply Polynomial.funext
    intro t
    simpa only [Polynomial.eval_zero] using not_ne_iff.mp (not_exists.mp hn t)
  obtain ⟨t, ht⟩ := hex
  have he : (t • F b + F a).det ≠ 0 ∧ (t • H b + H a).det ≠ 0 := by
    simpa only [Polynomial.eval_mul, p, q, affine_pencil_eval, mul_ne_zero_iff] using ht
  refine ⟨a + t • b, ?_⟩
  simpa only [map_add, map_smul, add_comm] using he

/-- Both kernels of a full rank factorization pass to the factors. In bilinear
coordinates these are exactly the four perpendicularity assertions in (10). -/
theorem factor_kernels
    (U : Matrix (Fin 4) (Fin 2) ℂ) (V : Matrix (Fin 2) (Fin 4) ℂ)
    (x l : AssemblyVector) (hU : Function.Injective U.mulVec)
    (hV : Function.Injective V.transpose.mulVec)
    (hright : (U * V).mulVec x = 0)
    (hleft : (U * V).transpose.mulVec l = 0) :
    V.mulVec x = 0 ∧ U.transpose.mulVec l = 0 := by
  constructor
  · apply hU
    simpa only [Matrix.mulVec_mulVec, Matrix.mulVec_zero] using hright
  · apply hV
    simpa only [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.mulVec_zero]
      using hleft

/-- Collisions need only be known on the unit chart of the multiplier family.
The polynomial argument extends the discriminant identity across its boundary. -/
theorem discriminant_on_unit_chart
    {E n : Type*} [AddCommGroup E] [Module ℂ E] [Fintype n] [DecidableEq n]
    (F : E →ₗ[ℂ] TwoMatrix) (L : E →ₗ[ℂ] Matrix n n ℂ)
    (hcollision : ∀ s, (L s).det ≠ 0 →
      ¬ ((Polynomial.X : Polynomial ℂ) * (F s).charpoly).Separable)
    (hF : ∃ s, (F s).det ≠ 0) (hL : ∃ s, (L s).det ≠ 0) :
    ∀ s, (F s).trace ^ 2 - 4 * (F s).det = 0 := by
  obtain ⟨s₀, hsF, hsL⟩ := common_regular_parameter F L hF hL
  intro s
  let p := ((Polynomial.X : Polynomial ℂ) • (F s).map Polynomial.C +
    (F s₀).map Polynomial.C).det
  let r := ((Polynomial.X : Polynomial ℂ) • (L s).map Polynomial.C +
    (L s₀).map Polynomial.C).det
  let q := (Polynomial.C (F s₀).trace + Polynomial.X * Polynomial.C (F s).trace) ^ 2 -
    4 * p
  have hp (t : ℂ) : p.eval t = (F (s₀ + t • s)).det := by
    simpa only [p, map_add, map_smul, add_comm] using
      affine_pencil_eval (F s) (F s₀) t
  have hr (t : ℂ) : r.eval t = (L (s₀ + t • s)).det := by
    simpa only [r, map_add, map_smul, add_comm] using
      affine_pencil_eval (L s) (L s₀) t
  have hq (t : ℂ) : q.eval t =
      (F (s₀ + t • s)).trace ^ 2 - 4 * (F (s₀ + t • s)).det := by
    simp only [q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_ofNat, hp, map_add, map_smul, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul]
  have hprod : (r * p) * q = 0 := by
    apply Polynomial.funext
    intro t
    simp only [Polynomial.eval_mul, Polynomial.eval_zero, hp, hr, hq]
    by_cases hl : (L (s₀ + t • s)).det = 0
    · rw [hl, zero_mul, zero_mul]
    · by_cases hf : (F (s₀ + t • s)).det = 0
      · rw [hf, mul_zero, zero_mul]
      · rw [quadratic_collision _ hf (hcollision _ hl), mul_zero]
  have hpne : p ≠ 0 := by
    intro hz
    apply hsF
    simpa [hz] using (hp 0).symm
  have hrne : r ≠ 0 := by
    intro hz
    apply hsL
    simpa [hz] using (hr 0).symm
  have hqzero := (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hrne hpne)
  have hvanish (t : ℂ) := (hq t).symm.trans
    (show q.eval t = 0 by rw [hqzero, Polynomial.eval_zero])
  have h₁ := hvanish 1
  have h₂ := hvanish (-1)
  have h₀ := hvanish 0
  simp only [map_add, map_smul, Matrix.trace_fin_two, Matrix.det_fin_two,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h₁ h₂ h₀ ⊢
  linear_combination (h₁ + h₂ - 2 * h₀) / 2

-- The following theorem is the entry point when the leading collision and a
-- rank-two factorization have already been transported to a linear family.
-- `compression_det_of_kernel_pairing` supplies its regularity hypothesis.

/-- Starting with persistent leading collision for `L_s (U V)`, choose one
contragredient frame for the two factors. This is the matrix part of (10),
valid simultaneously for every parameter, including nonunits. -/
theorem leading_rank_two_frame
    {E : Type*} [AddCommGroup E] [Module ℂ E]
    (L : E →ₗ[ℂ] AssemblyMatrix)
    (U : Matrix (Fin 4) (Fin 2) ℂ) (V : Matrix (Fin 2) (Fin 4) ℂ)
    (hleading : ∀ s, (L s).det ≠ 0 →
      ¬ (L s * U * V).charpoly.divX.Separable)
    (hL : ∃ s, (L s).det ≠ 0)
    (hregular : ∃ s, (V * L s * U).det ≠ 0) :
    ∃ (P : TwoMatrixˣ) (ν : E →ₗ[ℂ] ℂ),
      (U * P.val) * (P.inv * V) = U * V ∧
      ∀ s, (P.inv * V) * L s * (U * P.val) =
        ((V * L s * U).trace / 2) • (1 : TwoMatrix) + ν s • !![0, 1; 0, 0] := by
  let F : E →ₗ[ℂ] TwoMatrix :=
    { toFun := fun s ↦ V * L s * U
      map_add' := fun s t ↦ by simp only [map_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c s ↦ by
        simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  have hcollision (s : E) (hs : (L s).det ≠ 0) :
      ¬ ((Polynomial.X : Polynomial ℂ) * (F s).charpoly).Separable := by
    have hh := hleading s hs
    rw [rank_two_quotient_charpoly] at hh
    exact hh
  obtain ⟨P, ν, hP⟩ := discriminant_frame F
    (discriminant_on_unit_chart F L hcollision hregular hL)
  refine ⟨P, ν, (factor_frame_transport U V P 1).1, ?_⟩
  intro s
  rw [(factor_frame_transport U V P (L s)).2]
  exact hP s

end Maxrank444.C3RankTwo
