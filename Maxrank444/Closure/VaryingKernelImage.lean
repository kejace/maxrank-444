module

public import Maxrank444.Closure.Step0Reduction

/-!
# The varying-image branch of the rank-two classification

The construction follows Theorem C(ii) of `docs/research/step0_audit.md`.
Only a common left kernel is needed, rather than an identification of the skew form.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.VaryingKernelImage

open scoped BigOperators
open Matrix

abbrev Two := Fin 2
abbrev Four := Two ⊕ Two
abbrev BlockMatrix := Matrix Four Four ℂ

/-- The selected rank-two member in adapted coordinates. -/
def pivot : BlockMatrix := Matrix.fromBlocks 1 0 0 0

/-- A bordering minor, with the last row and column in the complementary blocks. -/
theorem bordering_minor (B : BlockMatrix) (i j : Two) (t : ℂ) :
    (t • pivot + B).submatrix ![Sum.inl 0, Sum.inl 1, Sum.inr i]
      ![Sum.inl 0, Sum.inl 1, Sum.inr j] =
    step0CompressionMinor (B.submatrix Sum.inl Sum.inl)
      (fun k ↦ B (Sum.inl k) (Sum.inr j))
      (fun k ↦ B (Sum.inr i) (Sum.inl k)) (B (Sum.inr i) (Sum.inr j)) t := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pivot, step0CompressionMinor]

/-- The minor equations M1 and M2, valid at every member of the space. -/
theorem block_conditions (B : BlockMatrix)
    (hr : ∀ t : ℂ, (t • pivot + B).rank ≤ 2) (i j : Two) :
    B (Sum.inr i) (Sum.inr j) = 0 ∧
      (fun k ↦ B (Sum.inr i) (Sum.inl k)) ⬝ᵥ
        (fun k ↦ B (Sum.inl k) (Sum.inr j)) = 0 :=
  (step0CompressionMinor_conditions _ _ _ _ (fun t ↦ by
    rw [← bordering_minor]
    exact (Matrix.rank_submatrix_le _ _ _).trans (hr t))).imp_right And.left

/-- Extracting any of the four blocks is linear. -/
def block (r c : Two → Four) : BlockMatrix →ₗ[ℂ] Matrix Two Two ℂ where
  toFun B := B.submatrix r c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The off-diagonal blocks multiply to zero. -/
theorem off_diagonal_product (B : BlockMatrix)
    (hr : ∀ t : ℂ, (t • pivot + B).rank ≤ 2) :
    B.submatrix Sum.inr Sum.inl * B.submatrix Sum.inl Sum.inr = 0 :=
  Matrix.ext fun i j ↦ (block_conditions B hr i j).2

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A quadratic identity holding away from the kernel of a nonzero linear form
holds everywhere. Evaluations at `x + y`, `x - y`, and `y` suffice. -/
theorem quadratic_cancel (a b c d e : V →ₗ[ℂ] ℂ) (ha : a ≠ 0)
    (h : ∀ x, a x * (b x * e x - c x * d x) = 0) :
    ∀ x, b x * e x - c x * d x = 0 := by
  obtain ⟨y, hy⟩ : ∃ y, a y ≠ 0 := by
    by_contra! hz
    exact ha (LinearMap.ext hz)
  intro x
  by_cases hx : a x = 0
  · have hp := (mul_eq_zero.mp (h (x + y))).resolve_left
      (by simpa only [map_add, hx, zero_add] using hy)
    have hm := (mul_eq_zero.mp (h (x - y))).resolve_left
      (by simpa only [map_sub, hx, zero_sub, neg_ne_zero] using hy)
    have hq := (mul_eq_zero.mp (h y)).resolve_left hy
    simp only [map_add, map_sub] at hp hm
    linear_combination (hp + hm - 2 * hq) / 2
  · exact (mul_eq_zero.mp (h x)).resolve_left hx

/-- An entry of a linear matrix family, as a linear form. -/
def entry (F : V →ₗ[ℂ] Matrix Two Two ℂ) (i j : Two) : V →ₗ[ℂ] ℂ :=
  (LinearMap.proj j).comp ((LinearMap.proj i).comp F)

/-- For a two-by-two matrix, a vanishing determinant means rank at most one. -/
theorem rank_le_one_of_det_zero (P : Matrix Two Two ℂ) (hP : P.det = 0) :
    P.rank ≤ 1 := by
  by_contra hn
  have hr : P.rank = Fintype.card Two := by
    have := P.rank_le_card_width
    simp only [Fintype.card_fin] at this ⊢
    omega
  exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det P).mp
    (Matrix.mulVec_surjective_iff_isUnit.mp
      (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hr)))) hP

/-- A nonzero lower-left block forces every upper-right block to have rank at
most one. The extension across its zero locus uses exact polarization. -/
theorem upper_rank_le_one (P Q : V →ₗ[ℂ] Matrix Two Two ℂ)
    (hPQ : ∀ x, Q x * P x = 0) (hQ : Q ≠ 0) : ∀ x, (P x).rank ≤ 1 := by
  obtain ⟨y, i, j, hy⟩ : ∃ y i j, Q y i j ≠ 0 := by
    by_contra! hz
    exact hQ (LinearMap.ext fun x ↦ Matrix.ext fun i j ↦ hz x i j)
  have ha : entry Q i j ≠ 0 := by
    intro hz
    exact hy (congrArg (fun f : V →ₗ[ℂ] ℂ ↦ f y) hz)
  have hh (x : V) : entry Q i j x *
      (entry P 0 0 x * entry P 1 1 x - entry P 0 1 x * entry P 1 0 x) = 0 := by
    change Q x i j * (P x 0 0 * P x 1 1 - P x 0 1 * P x 1 0) = 0
    have hm := congrArg (fun M ↦ M * (P x).adjugate) (hPQ x)
    rw [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul,
      Matrix.mul_one, Matrix.zero_mul] at hm
    have he := congrFun (congrFun hm i) j
    simpa [Matrix.det_fin_two, mul_comm] using he
  intro x
  apply rank_le_one_of_det_zero
  have hc := quadratic_cancel (entry Q i j) (entry P 0 0) (entry P 0 1)
    (entry P 1 0) (entry P 1 1) ha hh x
  change P x 0 0 * P x 1 1 - P x 0 1 * P x 1 0 = 0 at hc
  simpa only [Matrix.det_fin_two] using hc

/-- A linear map to a plane whose image is not contained in any line is onto. -/
theorem surjective_of_no_common_line (s : V →ₗ[ℂ] (Two → ℂ))
    (h : ¬ ∃ u : Two → ℂ, ∀ x, ∃ c : ℂ, s x = c • u) :
    Function.Surjective s := by
  by_contra hn
  have hlt := Submodule.finrank_lt (s := LinearMap.range s)
    (fun hz ↦ hn (LinearMap.range_eq_top.mp hz))
  have hle : Module.finrank ℂ (LinearMap.range s) ≤ 1 := by
    have hd : Module.finrank ℂ (Two → ℂ) = 2 := Module.finrank_fin_fun ℂ
    omega
  obtain ⟨u, hu⟩ := (finrank_le_one_iff.mp hle)
  apply h
  refine ⟨u.val, fun x ↦ ?_⟩
  obtain ⟨c, hc⟩ := hu ⟨s x, LinearMap.mem_range_self s x⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-- Lemma R1 in its varying-image branch, with the varying column factor made
linear and its surjectivity proved rather than assumed. -/
theorem varying_row_factor (P : V →ₗ[ℂ] Matrix Two Two ℂ)
    (hr : ∀ x, (P x).rank ≤ 1)
    (hn : ¬ ∃ u : Two → ℂ, ∀ x, ∃ w : Two → ℂ, P x = Matrix.vecMulVec u w) :
    ∃ (w : Two → ℂ) (s : V →ₗ[ℂ] (Two → ℂ)),
      w ≠ 0 ∧ Function.Surjective s ∧ ∀ x, P x = Matrix.vecMulVec (s x) w := by
  have hrange : ∀ M ∈ LinearMap.range P, M.rank ≤ 1 :=
    fun _ ⟨x, hx⟩ ↦ hx ▸ hr x
  rcases rank_le_one_space (LinearMap.range P) hrange with ⟨u, hu⟩ | ⟨w, hw⟩
  · exact (hn ⟨u, fun x ↦ hu _ (LinearMap.mem_range_self P x)⟩).elim
  · have hw0 : w ≠ 0 := by
      intro hz
      apply hn
      refine ⟨0, fun x ↦ ⟨0, ?_⟩⟩
      obtain ⟨v, hv⟩ := hw _ (LinearMap.mem_range_self P x)
      simp only [hz, Matrix.vecMulVec_zero] at hv
      simpa using hv
    obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := Function.ne_iff.mp hw0
    let s : V →ₗ[ℂ] (Two → ℂ) := (w j)⁻¹ • LinearMap.pi (fun i ↦ entry P i j)
    have hs (x : V) : P x = Matrix.vecMulVec (s x) w := by
      obtain ⟨v, hv⟩ := hw _ (LinearMap.mem_range_self P x)
      ext i k
      change P x i k = ((w j)⁻¹ * P x i j) * w k
      rw [hv]
      simp [Matrix.vecMulVec_apply, mul_left_comm, hj]
    refine ⟨w, s, hw0, surjective_of_no_common_line s ?_, hs⟩
    rintro ⟨u, hu⟩
    apply hn
    refine ⟨u, fun x ↦ ?_⟩
    obtain ⟨c, hc⟩ := hu x
    exact ⟨c • w, by rw [hs, hc, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul]⟩

/-- The alternating identification of a plane with its dual. -/
def rotate : (Two → ℂ) →ₗ[ℂ] (Two → ℂ) where
  toFun v := ![v 1, -v 0]
  map_add' _ _ := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' _ _ := by ext i; fin_cases i <;> simp

/-- In the varying-image branch, the lower-left blocks have a fixed image line.
This is the common-kernel construction from audit Theorem C(ii). -/
theorem lower_common_image (P Q : V →ₗ[ℂ] Matrix Two Two ℂ)
    (hPQ : ∀ x, Q x * P x = 0)
    (hn : ¬ ∃ u : Two → ℂ, ∀ x, ∃ w : Two → ℂ, P x = Matrix.vecMulVec u w) :
    ∃ z : Two → ℂ, ∀ x, ∃ r : Two → ℂ, Q x = Matrix.vecMulVec z r := by
  classical
  by_cases hQ : Q = 0
  · exact ⟨0, fun x ↦ ⟨0, by simp [hQ]⟩⟩
  obtain ⟨w, s, hw, hs, hP⟩ := varying_row_factor P (upper_rank_le_one P Q hPQ hQ) hn
  let g := rotate.comp s
  have hg : Function.Surjective g := by
    intro v
    obtain ⟨x, hx⟩ := hs ![-v 1, v 0]
    refine ⟨x, ?_⟩
    change rotate (s x) = v
    rw [hx]
    ext i
    fin_cases i <;> simp [rotate]
  let f (i : Two) : V →ₗ[ℂ] (Two → ℂ) := LinearMap.pi fun j ↦ entry Q i j
  have hf (i : Two) : ∃ c : ℂ, f i = c • g := by
    apply step0_parallel_linear_maps (f i) g hg
    intro x
    have hz := hPQ x
    rw [hP, Matrix.mul_vecMulVec, Matrix.vecMulVec_eq_zero] at hz
    have hi := congrFun (hz.resolve_right hw) i
    have hi' : Q x i 0 * s x 0 + Q x i 1 * s x 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using hi
    change Q x i 0 * (-s x 0) = Q x i 1 * s x 1
    linear_combination -hi'
  choose z hz using hf
  refine ⟨z, fun x ↦ ⟨g x, ?_⟩⟩
  ext i j
  exact congrArg (fun h : V →ₗ[ℂ] (Two → ℂ) ↦ h x j) (hz i)

/-- Every vector in a plane has a nonzero annihilator, including the zero vector. -/
theorem plane_annihilator (z : Two → ℂ) : ∃ y : Two → ℂ, y ≠ 0 ∧ y ⬝ᵥ z = 0 := by
  by_cases hz : z = 0
  · exact ⟨![1, 0], by simp, by simp [hz]⟩
  refine ⟨![-z 1, z 0], ?_, ?_⟩
  · intro hy
    apply hz
    ext i
    fin_cases i
    · simpa using congrFun hy 1
    · simpa using congrFun hy 0
  · simp [dotProduct, Fin.sum_univ_succ]
    ring

/-- A fixed image for the lower-left blocks and a zero lower-right block
supply a common left kernel of the full family. -/
theorem common_kernel_of_lower_image (F : V →ₗ[ℂ] BlockMatrix)
    (hz : ∀ x i j, F x (Sum.inr i) (Sum.inr j) = 0)
    (z : Two → ℂ)
    (hQ : ∀ x, ∃ r : Two → ℂ, (F x).submatrix Sum.inr Sum.inl = Matrix.vecMulVec z r) :
    ∃ w : Four → ℂ, w ≠ 0 ∧ ∀ x, Matrix.vecMul w (F x) = 0 := by
  obtain ⟨y, hy, hyz⟩ := plane_annihilator z
  let w : Four → ℂ := Sum.elim 0 y
  refine ⟨w, ?_, ?_⟩
  · intro hw
    exact hy (funext fun i ↦ congrFun hw (Sum.inr i))
  · intro x
    obtain ⟨r, hr⟩ := hQ x
    have hleft : Matrix.vecMul y ((F x).submatrix Sum.inr Sum.inl) = 0 := by
      rw [hr, Matrix.vecMul_vecMulVec, hyz, zero_smul]
    ext j
    cases j with
    | inl j =>
      simpa [Matrix.vecMul, dotProduct, w, Fintype.sum_sum_type] using congrFun hleft j
    | inr j => simp [Matrix.vecMul, dotProduct, w, Fintype.sum_sum_type, hz]

/-- The varying-image case in adapted coordinates. No dimension restriction on
its parameter space is needed. -/
theorem normalized_common_kernel (F : V →ₗ[ℂ] BlockMatrix)
    (hr : ∀ (x : V) (t : ℂ), (t • pivot + F x).rank ≤ 2)
    (hn : ¬ ∃ u : Two → ℂ, ∀ x, ∃ w : Two → ℂ,
      (F x).submatrix Sum.inl Sum.inr = Matrix.vecMulVec u w) :
    ∃ w : Four → ℂ, w ≠ 0 ∧ ∀ x, Matrix.vecMul w (F x) = 0 := by
  let P := (block Sum.inl Sum.inr).comp F
  let Q := (block Sum.inr Sum.inl).comp F
  obtain ⟨z, hz⟩ := lower_common_image P Q (fun x ↦ off_diagonal_product (F x) (hr x)) hn
  exact common_kernel_of_lower_image F
    (fun x i j ↦ (block_conditions (F x) (hr x) i j).1) z hz

/-- A fixed upper-right image gives a fixed image on the kernel of the pivot.
The image vector is allowed to vanish in this intermediate transport lemma. -/
theorem fixed_image_on_pivot_kernel (B : BlockMatrix)
    (h22 : ∀ i j, B (Sum.inr i) (Sum.inr j) = 0)
    (u r : Two → ℂ) (h12 : B.submatrix Sum.inl Sum.inr = Matrix.vecMulVec u r)
    (y : Four → ℂ) (hy : pivot.mulVec y = 0) :
    ∃ c : ℂ, B.mulVec y = c • Sum.elim u (0 : Two → ℂ) := by
  have hy0 : y ∘ Sum.inl = 0 := by
    ext i
    have hi := congrFun hy (Sum.inl i)
    simpa [pivot, Matrix.fromBlocks_mulVec] using hi
  have hd : B.toBlocks₂₂ = 0 := Matrix.ext h22
  have hu : B.toBlocks₁₂ = Matrix.vecMulVec u r := h12
  have hm := Matrix.fromBlocks_mulVec B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂ y
  rw [Matrix.fromBlocks_toBlocks, hy0, hd, hu, Matrix.vecMulVec_mulVec] at hm
  simp only [Matrix.mulVec_zero, Matrix.zero_mulVec, zero_add, add_zero] at hm
  refine ⟨r ⬝ᵥ (y ∘ Sum.inr), ?_⟩
  rw [hm]
  ext i
  cases i <;> simp [mul_comm]

/-- The normalized family, retaining its original parameter space. -/
def changeFamily (L : Submodule ℂ AssemblyMatrix)
    (P : Matrix Four (Fin 4) ℂ) (Q : Matrix (Fin 4) Four ℂ) : L →ₗ[ℂ] BlockMatrix where
  toFun B := P * B.val * Q
  map_add' B C := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c B := by simp [Matrix.mul_smul, Matrix.smul_mul]

/-- Transport the fixed-image alternative through independent row and column
changes. This also handles the case where its intermediate image vector is zero. -/
theorem fixed_image_transport (L : Submodule ℂ AssemblyMatrix) (A : AssemblyMatrix)
    (P : Matrix Four (Fin 4) ℂ) (Pinv : Matrix (Fin 4) Four ℂ)
    (Q : Matrix (Fin 4) Four ℂ) (Qinv : Matrix Four (Fin 4) ℂ)
    (hP : Pinv * P = 1) (hQ : Q * Qinv = 1) (hA : P * A * Q = pivot)
    (h22 : ∀ (B : L) i j, changeFamily L P Q B (Sum.inr i) (Sum.inr j) = 0)
    (hu : ∃ u : Two → ℂ, ∀ B : L, ∃ r : Two → ℂ,
      (changeFamily L P Q B).submatrix Sum.inl Sum.inr = Matrix.vecMulVec u r) :
    Step0FixedKernelImage L A := by
  obtain ⟨u, hu⟩ := hu
  have himage (B : AssemblyMatrix) (hB : B ∈ L) (y : AssemblyVector)
      (hy : A.mulVec y = 0) : ∃ c : ℂ, B.mulVec y = c • Pinv.mulVec (Sum.elim u 0) := by
    have hy' : pivot.mulVec (Qinv.mulVec y) = 0 := by
      rw [← hA, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec y Q Qinv, hQ, Matrix.one_mulVec, hy, Matrix.mulVec_zero]
    obtain ⟨r, hr⟩ := hu ⟨B, hB⟩
    obtain ⟨c, hc⟩ := fixed_image_on_pivot_kernel
      (changeFamily L P Q ⟨B, hB⟩) (h22 ⟨B, hB⟩) u r hr (Qinv.mulVec y) hy'
    have hback : Pinv * (P * B * Q) * Qinv = B := by
      calc
        _ = (Pinv * P) * B * (Q * Qinv) := by simp only [Matrix.mul_assoc]
        _ = B := by rw [hP, hQ, Matrix.one_mul, Matrix.mul_one]
    refine ⟨c, ?_⟩
    calc
      B.mulVec y = (Pinv * (P * B * Q) * Qinv).mulVec y := by rw [hback]
      _ = Pinv.mulVec ((changeFamily L P Q ⟨B, hB⟩).mulVec (Qinv.mulVec y)) := by
        simp only [changeFamily, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Pinv.mulVec (c • Sum.elim u 0) := by rw [hc]
      _ = c • Pinv.mulVec (Sum.elim u 0) := Matrix.mulVec_smul _ _ _
  by_cases hz : Pinv.mulVec (Sum.elim u 0) = 0
  · refine ⟨Pi.single 0 1, by simp, ?_⟩
    intro B hB y hy
    obtain ⟨c, hc⟩ := himage B hB y hy
    exact ⟨0, by simpa [hz] using hc⟩
  · exact ⟨_, hz, himage⟩

/-- Independent row and column frames putting a rank-two matrix in pivot form.
Rectangular matrices avoid identifying the original coordinates with a sum type. -/
theorem rank_two_frames (A : AssemblyMatrix) (hA : A.rank = 2) :
    ∃ (P : Matrix Four (Fin 4) ℂ) (Pinv : Matrix (Fin 4) Four ℂ)
      (Q : Matrix (Fin 4) Four ℂ) (Qinv : Matrix Four (Fin 4) ℂ),
      P * Pinv = 1 ∧ Pinv * P = 1 ∧ Q * Qinv = 1 ∧ P * A * Q = pivot := by
  have normal (r : ℕ) (hr : A.rank = r) :
      ∃ (V U : AssemblyMatrix) (e : Fin 4 ≃ Fin r ⊕ Fin (4 - r)),
        IsUnit V ∧ IsUnit U ∧
          V * A * U = (Matrix.fromBlocks 1 0 0 0).submatrix e e := by
    subst r
    exact Matrix.exists_rank_normal_form A
  obtain ⟨V₀, U₀, e, hV, hU, hn⟩ := normal 2 hA
  obtain ⟨V, rfl⟩ := hV
  obtain ⟨U, rfl⟩ := hU
  let P := V.val.submatrix e.symm id
  let Pinv := V.inv.submatrix id e.symm
  let Q := U.val.submatrix id e.symm
  let Qinv := U.inv.submatrix e.symm id
  refine ⟨P, Pinv, Q, Qinv, ?_, ?_, ?_, ?_⟩
  · calc
      P * Pinv = (V.val * V.inv).submatrix e.symm e.symm :=
        Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl _) _
      _ = 1 := by simp
  · calc
      Pinv * P = (V.inv * V.val).submatrix id id :=
        Matrix.submatrix_mul_equiv _ _ _ e.symm _
      _ = 1 := by simp
  · calc
      Q * Qinv = (U.val * U.inv).submatrix id id :=
        Matrix.submatrix_mul_equiv _ _ _ e.symm _
      _ = 1 := by simp
  · calc
      P * A * Q = (V.val * A).submatrix e.symm id * U.val.submatrix id e.symm := by
        exact congrArg (fun M ↦ M * U.val.submatrix id e.symm)
          (Matrix.submatrix_mul_equiv V.val A e.symm (Equiv.refl _) id)
      _ = (V.val * A * U.val).submatrix e.symm e.symm :=
        Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl _) _
      _ = pivot := by
        rw [hn]
        ext i j
        change pivot (e (e.symm i)) (e (e.symm j)) = pivot i j
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end Maxrank444.VaryingKernelImage

namespace Maxrank444

open VaryingKernelImage

/-- Audit Theorem C(ii): varying images of the chosen rank-two member's kernel
force a common nonzero left kernel for the entire space. -/
theorem gap_step0RankTwoVaryingKernelImage : Gap_Step0RankTwoVaryingKernelImage := by
  classical
  intro L _hdim hr A hA hArank hnf
  obtain ⟨P, Pinv, Q, Qinv, hPPinv, hPinvP, hQQinv, hApivot⟩ := rank_two_frames A hArank
  let F := changeFamily L P Q
  have hFrank (B : L) : (F B).rank ≤ 2 :=
    (Matrix.rank_mul_le_left (P * B.val) Q).trans
      ((Matrix.rank_mul_le_right P B.val).trans (hr B.val B.property))
  have hFa : F ⟨A, hA⟩ = pivot := hApivot
  have hpencil (B : L) (t : ℂ) : (t • pivot + F B).rank ≤ 2 := by
    calc
      _ = (F (t • (⟨A, hA⟩ : L) + B)).rank := by rw [map_add, map_smul, hFa]
      _ ≤ 2 := hFrank _
  have hupper : ¬ ∃ u : Two → ℂ, ∀ B : L, ∃ r : Two → ℂ,
      (F B).submatrix Sum.inl Sum.inr = Matrix.vecMulVec u r := by
    intro hu
    exact hnf (fixed_image_transport L A P Pinv Q Qinv hPinvP hQQinv hApivot
      (fun B i j ↦ (block_conditions (F B) (hpencil B) i j).1) hu)
  obtain ⟨w, hw, hker⟩ := normalized_common_kernel F hpencil hupper
  refine ⟨Matrix.vecMul w P, ?_, ?_⟩
  · intro hz
    have hh := congrArg (fun v : AssemblyVector ↦ Matrix.vecMul v Pinv) hz
    exact hw (by simpa only [Matrix.vecMul_vecMul, hPPinv,
      Matrix.vecMul_one, Matrix.zero_vecMul] using hh)
  · intro B hB
    have hh := congrArg (fun v : Four → ℂ ↦ Matrix.vecMul v Qinv) (hker ⟨B, hB⟩)
    change Matrix.vecMul (Matrix.vecMul w (P * B * Q)) Qinv = Matrix.vecMul 0 Qinv at hh
    simpa only [Matrix.vecMul_vecMul, Matrix.mul_assoc, hQQinv,
      Matrix.mul_one, Matrix.zero_vecMul] using hh

end Maxrank444
