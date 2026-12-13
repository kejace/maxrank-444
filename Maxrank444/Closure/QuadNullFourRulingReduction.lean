module

public import Maxrank444.Closure.QuadPencilPerturbation

/-!
# Exact choices for the smooth fixed-null ruling construction

The simultaneous nonvanishing choices and rank-one splitting in §4.2 of
`docs/research/step3_final_closure.md`, checked in §4 of `step3_audit.md`.

The opposite ruling and complementary general points are still required as
geometric input; this file does not yet discharge the ruling-reduction gap.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.QuadNullFourRulingReduction

open scoped BigOperators

/-- Finitely many nonzero linear tests can be met by one exact vector.
The proof avoids the finitely many bad parameters on an affine line. -/
theorem simultaneous_nonzero {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    (s : Finset ι) (f : ι → V →ₗ[ℂ] ℂ) (hf : ∀ i ∈ s, ∃ x, f i x ≠ 0) :
    ∃ x, ∀ i ∈ s, f i x ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨x, hx⟩ := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    obtain ⟨y, hy⟩ := hf i (Finset.mem_insert_self i s)
    let bad := (insert i s).image (fun j ↦ -f j x / f j y)
    obtain ⟨t, ht⟩ := bad.exists_notMem
    refine ⟨x + t • y, ?_⟩
    intro j hj hz
    have heq : f j x + t * f j y = 0 := by simpa using hz
    by_cases hjy : f j y = 0
    · have hjx : f j x = 0 := by simpa [hjy] using heq
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · exact hy hjy
      · exact hx j hjs hjx
    · apply ht
      refine Finset.mem_image.mpr ⟨j, hj, ?_⟩
      apply (div_eq_iff hjy).mpr
      linear_combination -heq

/-- The finite-choice argument also applies to vector-valued linear tests. -/
theorem simultaneous_vector_maps {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (f : ι → V →ₗ[ℂ] (Fin n → ℂ)) (hf : ∀ i, ∃ x, f i x ≠ 0) :
    ∃ x, ∀ i, f i x ≠ 0 := by
  classical
  choose x hx using hf
  choose j hj using fun i ↦ Function.ne_iff.mp (hx i)
  obtain ⟨v, hv⟩ := simultaneous_nonzero Finset.univ
    (fun i ↦ (LinearMap.proj (j i)).comp (f i)) (fun i _ ↦ ⟨x i, hj i⟩)
  exact ⟨v, fun i h ↦ hv i (Finset.mem_univ i) (congrFun h (j i))⟩

/-- All right and left tests in (9) can be imposed on the same member of `H`.
Each hypothesis only asks that its own test be nonzero somewhere on `H`. -/
theorem choose_ruling_member {ι : Type*} [Fintype ι]
    (H : Submodule ℂ AssemblyMatrix) (e l : ι → AssemblyVector)
    (he : ∀ i, ∃ C : H, C.val.mulVec (e i) ≠ 0)
    (hl : ∀ i, ∃ C : H, Matrix.vecMul (l i) C.val ≠ 0) :
    ∃ C : H, ∀ i, C.val.mulVec (e i) ≠ 0 ∧ Matrix.vecMul (l i) C.val ≠ 0 := by
  let f : ι ⊕ ι → H →ₗ[ℂ] AssemblyVector := Sum.elim
    (fun i ↦ ((Matrix.mulVecBilin ℂ ℂ).flip (e i)).domRestrict H)
    (fun i ↦ (Matrix.vecMulBilin ℂ ℂ (l i)).domRestrict H)
  have hf (i : ι ⊕ ι) : ∃ C : H, f i C ≠ 0 := by
    cases i with
    | inl i => exact he i
    | inr i => exact hl i
  obtain ⟨C, hC⟩ := simultaneous_vector_maps f hf
  exact ⟨C, fun i ↦ ⟨hC (Sum.inl i), hC (Sum.inr i)⟩⟩

/-- Nonzero rows admit a common column on which none of them vanishes. -/
theorem simultaneous_dot {ι : Type*} [Fintype ι] {n : ℕ}
    (v : ι → Fin n → ℂ) (hv : ∀ i, v i ≠ 0) :
    ∃ x, ∀ i, v i ⬝ᵥ x ≠ 0 := by
  classical
  have hf (i : ι) : ∃ x, dotProductBilin ℂ ℂ (v i) x ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (hv i)
    exact ⟨Pi.single j 1, by simpa using hj⟩
  obtain ⟨x, hx⟩ := simultaneous_nonzero Finset.univ
    (fun i ↦ dotProductBilin ℂ ℂ (v i)) (fun i _ ↦ hf i)
  exact ⟨x, fun i ↦ hx i (Finset.mem_univ i)⟩

/-- Nonzero matrices have a common vector outside all their kernels. -/
theorem simultaneous_mulVec {ι : Type*} [Fintype ι] {m n : ℕ}
    (A : ι → Matrix (Fin m) (Fin n) ℂ) (hA : ∀ i, A i ≠ 0) :
    ∃ x, ∀ i, (A i).mulVec x ≠ 0 := by
  classical
  have hentry (i : ι) : ∃ r c, A i r c ≠ 0 := by
    by_contra! h
    exact hA i (by ext r c; exact h r c)
  choose r c hc using hentry
  obtain ⟨x, hx⟩ := simultaneous_dot (fun i ↦ A i (r i))
    (fun i h ↦ hc i (congrFun h (c i)))
  exact ⟨x, fun i h ↦ hx i (congrFun h (r i))⟩

/-- The two adjugate contractions and the denominator can be chosen
simultaneously. The identity test makes the chosen column nonzero. -/
theorem simultaneous_bilinear (A B : Step3Matrix2) (hA : A ≠ 0) (hB : B ≠ 0) :
    ∃ a b : Step3Vector2, b ⬝ᵥ a ≠ 0 ∧
      b ⬝ᵥ A.mulVec a ≠ 0 ∧ b ⬝ᵥ B.mulVec a ≠ 0 := by
  obtain ⟨a, ha⟩ := simultaneous_mulVec (![1, A, B] : Fin 3 → Step3Matrix2)
    (by intro i; fin_cases i <;> simp [hA, hB])
  have ha0 : a ≠ 0 := by simpa using ha 0
  obtain ⟨b, hb⟩ := simultaneous_dot
    (![a, A.mulVec a, B.mulVec a] : Fin 3 → Step3Vector2)
    (by
      intro i
      fin_cases i
      · exact ha0
      · simpa using ha 1
      · simpa using ha 2)
  exact ⟨a, b, by simpa [dotProduct_comm] using hb 0,
    by simpa [dotProduct_comm] using hb 1, by simpa [dotProduct_comm] using hb 2⟩

/-- The complementary projector in dimension two is another outer product.
The denominator is precisely the nonzero pairing required in §4.2. -/
theorem projector_split (a b : Step3Vector2) (hab : b ⬝ᵥ a ≠ 0) :
    (1 : Step3Matrix2) =
      Matrix.vecMulVec a ((b ⬝ᵥ a)⁻¹ • b) +
      Matrix.vecMulVec ![-b 1, b 0] ((b ⬝ᵥ a)⁻¹ • ![-a 1, a 0]) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_two] at hab ⊢ <;>
    field_simp <;> ring

/-- An image basis factors a rank-two matrix through a two-dimensional space. -/
theorem rank_two_factor (C : AssemblyMatrix) (hC : C.rank = 2) :
    ∃ (U : Matrix (Fin 4) (Fin 2) ℂ) (V : Matrix (Fin 2) (Fin 4) ℂ), C = U * V := by
  classical
  let S := Submodule.span ℂ (Set.range C.col)
  have hd : Module.finrank ℂ S = 2 := (Matrix.rank_eq_finrank_span_cols C).symm.trans hC
  let b := (Module.finBasis ℂ S).reindex (finCongr hd)
  let x (j : Fin 4) : S := ⟨C.col j, Submodule.subset_span ⟨j, rfl⟩⟩
  let U : Matrix (Fin 4) (Fin 2) ℂ := fun i k ↦ (b k).val i
  let V : Matrix (Fin 2) (Fin 4) ℂ := fun k j ↦ b.repr (x j) k
  refine ⟨U, V, ?_⟩
  ext i j
  have h := congrArg (fun z : S ↦ z.val i) (b.sum_repr (x j))
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at h
  change (∑ k, b.repr (x j) k * (b k).val i) = C i j at h
  change C i j = ∑ k, (b k).val i * b.repr (x j) k
  simpa only [mul_comm] using h.symm

/-- A rank-two slice has a two-term split whose first term passes both
prescribed tests. The hypotheses are the invariant matrix versions of (9). -/
theorem rank_two_split_with_tests (C A B : AssemblyMatrix) (hC : C.rank = 2)
    (hA : C * A * C ≠ 0) (hB : C * B * C ≠ 0) :
    ∃ u v x y : AssemblyVector,
      C = Matrix.vecMulVec u v + Matrix.vecMulVec x y ∧
      v ⬝ᵥ A.mulVec u ≠ 0 ∧ v ⬝ᵥ B.mulVec u ≠ 0 := by
  obtain ⟨U, V, hUV⟩ := rank_two_factor C hC
  have htest (M : AssemblyMatrix) (hM : C * M * C ≠ 0) : V * M * U ≠ 0 := by
    intro hz
    apply hM
    rw [hUV]
    simpa only [Matrix.mul_assoc, Matrix.mul_zero, Matrix.zero_mul] using
      congrArg (fun Z ↦ U * Z * V) hz
  obtain ⟨a, b, hab, ha, hb⟩ :=
    simultaneous_bilinear (V * A * U) (V * B * U) (htest A hA) (htest B hB)
  let r := (b ⬝ᵥ a)⁻¹ • b
  let s := (b ⬝ᵥ a)⁻¹ • (![-a 1, a 0] : Step3Vector2)
  refine ⟨U.mulVec a, Matrix.vecMul r V,
    U.mulVec ![-b 1, b 0], Matrix.vecMul s V, ?_, ?_, ?_⟩
  · calc
      C = U * (1 : Step3Matrix2) * V := by rw [Matrix.mul_one, ← hUV]
      _ = _ := by
        rw [projector_split a b hab, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_vecMulVec, Matrix.mul_vecMulVec,
          Matrix.vecMulVec_mul, Matrix.vecMulVec_mul]
  · rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    change ((b ⬝ᵥ a)⁻¹ • b) ⬝ᵥ (V * A * U).mulVec a ≠ 0
    rw [smul_dotProduct]
    exact mul_ne_zero (inv_ne_zero hab) ha
  · rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    change ((b ⬝ᵥ a)⁻¹ • b) ⬝ᵥ (V * B * U).mulVec a ≠ 0
    rw [smul_dotProduct]
    exact mul_ne_zero (inv_ne_zero hab) hb

/-- Both null-vector tests imply the invariant product test used in the split. -/
theorem product_test_of_null_vectors (C A : AssemblyMatrix) (e l : AssemblyVector)
    (hA : A = Matrix.vecMulVec e l)
    (he : C.mulVec e ≠ 0) (hl : Matrix.vecMul l C ≠ 0) : C * A * C ≠ 0 := by
  rw [hA, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  exact Matrix.vecMulVec_ne_zero he hl

/-- Once the opposite ruling and the complementary points are chosen, no
further generic choice is needed to construct the exact perturbation seed. -/
theorem seed_of_ruling_slices (W : Tensor3 ℂ 4 4 4)
    (hC : (W 0).rank = 2) (hC' : (W 1).rank = 2)
    (c₀ : ℂ) (hc₀ : c₀ ≠ 0)
    (hdet : ∀ s t : ℂ, (s • W 2 + t • W 3).det = c₀ * s ^ 2 * t ^ 2)
    (hB : W 0 * (W 2).adjugate * W 0 ≠ 0)
    (hD : W 0 * (W 3).adjugate * W 0 ≠ 0) :
    Nonempty (Step3QuadraticPencilSeed W) := by
  obtain ⟨u, v, x, y, hsplit, hfirst, hsecond⟩ :=
    rank_two_split_with_tests (W 0) (W 2).adjugate (W 3).adjugate hC hB hD
  obtain ⟨U, V, hUV⟩ := rank_two_factor (W 1) hC'
  have hsplit' : W 1 = Matrix.vecMulVec (fun i ↦ U i 0) (V 0) +
      Matrix.vecMulVec (fun i ↦ U i 1) (V 1) := by
    rw [hUV]
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.vecMulVec_apply]
  exact ⟨{
    left := ![u, x, fun i ↦ U i 0, fun i ↦ U i 1]
    right := ![v, y, V 0, V 1]
    slice_zero := hsplit
    slice_one := hsplit'
    leading := c₀
    leading_ne := hc₀
    determinant := hdet
    first_test := hfirst
    second_test := hsecond }⟩

/-- Polarization in the exact coordinates of the quadratic gap. -/
theorem quadratic_translate (Q : AssemblyMatrix) (hQ : Q.transpose = Q)
    (x c : AssemblyVector) (t : ℂ) :
    (x + t • c) ⬝ᵥ Q.mulVec (x + t • c) =
      x ⬝ᵥ Q.mulVec x + 2 * t * (x ⬝ᵥ Q.mulVec c) +
        t ^ 2 * (c ⬝ᵥ Q.mulVec c) := by
  have hsym : c ⬝ᵥ Q.mulVec x = x ⬝ᵥ Q.mulVec c := by
    simpa only [hQ] using Matrix.dotProduct_transpose_mulVec Q c x
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym]
  ring

/-- The projection calculation in (9): a nonorthogonal isotropic direction
allows an exact translation onto the quadric. -/
theorem translate_onto_quadric (Q : AssemblyMatrix) (hQ : Q.transpose = Q)
    (x c : AssemblyVector) (hc : c ⬝ᵥ Q.mulVec c = 0)
    (hpair : x ⬝ᵥ Q.mulVec c ≠ 0) :
    ∃ t : ℂ, (x + t • c) ⬝ᵥ Q.mulVec (x + t • c) = 0 := by
  refine ⟨-(x ⬝ᵥ Q.mulVec x) / (2 * (x ⬝ᵥ Q.mulVec c)), ?_⟩
  rw [quadratic_translate Q hQ, hc, mul_zero, add_zero]
  field_simp
  ring

/-- Rank-two points lie on the determinant quadric. -/
theorem quadratic_zero_of_rank_two (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hQ : Step3Quadratic T Q) (a : AssemblyVector)
    (ha : (assemblyCombination T a).rank = 2) : a ⬝ᵥ Q.mulVec a = 0 := by
  apply sq_eq_zero_iff.mp
  rw [← hQ.2.2 a]
  by_contra hd
  have hr := Matrix.rank_of_det_ne_zero hd
  rw [ha] at hr
  norm_num at hr

/-- Any two rank-two points have zero polar pairing: otherwise their sum
is a regular pencil and the proved projection theorem violates standingness. -/
theorem rank_two_pair_polar_zero (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : AssemblyStanding T) (hQ : Step3Quadratic T Q) (a b : AssemblyVector)
    (ha : (assemblyCombination T a).rank = 2)
    (hb : (assemblyCombination T b).rank = 2) : a ⬝ᵥ Q.mulVec b = 0 := by
  have hd : (assemblyCombination T a + assemblyCombination T b).det = 0 := by
    by_contra hh
    exact hT.2.2 (gap_step3RankTwoPairDiagonalizable T ⟨a, b, ha, hb, hh⟩)
  have hsum : (a + b) ⬝ᵥ Q.mulVec (a + b) = 0 := by
    apply sq_eq_zero_iff.mp
    rw [← hQ.2.2 (a + b)]
    simpa only [assemblyCombination, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      using hd
  have h := quadratic_translate Q hQ.1 a b 1
  rw [one_smul, hsum, quadratic_zero_of_rank_two T Q hQ a ha,
    quadratic_zero_of_rank_two T Q hQ b hb] at h
  linear_combination -h / 2

/-- Two null points give a quadratic-square pencil whose leading coefficient
is the square of their polar pairing. -/
theorem quadratic_pencil_determinant (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hQ : Step3Quadratic T Q) (a b : AssemblyVector)
    (ha : a ⬝ᵥ Q.mulVec a = 0) (hb : b ⬝ᵥ Q.mulVec b = 0) (s t : ℂ) :
    (s • assemblyCombination T a + t • assemblyCombination T b).det =
      (2 * (a ⬝ᵥ Q.mulVec b)) ^ 2 * s ^ 2 * t ^ 2 := by
  have hcomb : assemblyCombination T (s • a + t • b) =
      s • assemblyCombination T a + t • assemblyCombination T b := by
    simp only [assemblyCombination, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  rw [← hcomb, hQ.2.2, quadratic_translate Q hQ.1 (s • a) b t]
  simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, ha, hb, mul_zero, add_zero, zero_add]
  ring

/-- A totally isotropic plane for a nondegenerate four-dimensional form
equals its orthogonal complement, as used in the proof of (9). -/
theorem isotropic_plane_self_orthogonal (Q : AssemblyMatrix) (hQ : Q.transpose = Q)
    (hrank : Q.rank = 4) (H : Submodule ℂ AssemblyVector)
    (hdim : Module.finrank ℂ H = 2)
    (hH : ∀ x ∈ H, ∀ y ∈ H, x ⬝ᵥ Q.mulVec y = 0)
    (x : AssemblyVector) (hx : ∀ y ∈ H, x ⬝ᵥ Q.mulVec y = 0) : x ∈ H := by
  let F : AssemblyVector →ₗ[ℂ] Module.Dual ℂ AssemblyVector :=
    (dotProductBilin ℂ ℂ).comp Q.mulVecLin
  have hiQ : Function.Injective Q.mulVec := Matrix.mulVec_injective_of_isUnit
    (Matrix.mulVec_surjective_iff_isUnit.mp
      (Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hrank)))
  have hiF : Function.Injective F := by
    intro a b hab
    apply hiQ
    ext i
    simpa [F] using congrArg
      (fun f : Module.Dual ℂ AssemblyVector ↦ f (Pi.single i 1)) hab
  have hsF : Function.Surjective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp hiF
  let G := H.dualRestrict.comp F
  have hsG : Function.Surjective G :=
    (Subspace.dualRestrict_surjective (W := H)).comp hsF
  have hker : Module.finrank ℂ (LinearMap.ker G) = 2 := by
    have hd := G.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsG, finrank_top, Subspace.dual_finrank_eq, hdim] at hd
    have hv : Module.finrank ℂ AssemblyVector = 4 := by simp
    rw [hv] at hd
    omega
  have hle : H ≤ LinearMap.ker G := by
    intro y hy
    apply LinearMap.mem_ker.mpr
    ext z
    change Q.mulVec y ⬝ᵥ z.val = 0
    rw [dotProduct_comm]
    exact hH z.val z.property y hy
  have heq : H = LinearMap.ker G :=
    Submodule.eq_of_le_of_finrank_le hle (by rw [hker, hdim])
  rw [heq]
  apply LinearMap.mem_ker.mpr
  ext y
  change Q.mulVec x ⬝ᵥ y.val = 0
  have hs : y.val ⬝ᵥ Q.mulVec x = x ⬝ᵥ Q.mulVec y.val := by
    simpa only [hQ] using Matrix.dotProduct_transpose_mulVec Q y.val x
  rw [dotProduct_comm, hs]
  exact hx y.val y.property

/-- The exact projection statement used in (9): every coset outside the
isotropic plane has a representative on the quadratic cone. -/
theorem quadric_representative (Q : AssemblyMatrix) (hQ : Q.transpose = Q)
    (hrank : Q.rank = 4) (H : Submodule ℂ AssemblyVector)
    (hdim : Module.finrank ℂ H = 2)
    (hH : ∀ x ∈ H, ∀ y ∈ H, x ⬝ᵥ Q.mulVec y = 0)
    (x : AssemblyVector) (hx : x ∉ H) :
    ∃ c ∈ H, (x + c) ⬝ᵥ Q.mulVec (x + c) = 0 := by
  have hex : ∃ c ∈ H, x ⬝ᵥ Q.mulVec c ≠ 0 := by
    by_contra! h
    exact hx (isotropic_plane_self_orthogonal Q hQ hrank H hdim hH x h)
  obtain ⟨c, hc, hpair⟩ := hex
  obtain ⟨t, ht⟩ := translate_onto_quadric Q hQ x c (hH c hc c hc) hpair
  exact ⟨t • c, H.smul_mem t hc, ht⟩

end Maxrank444.QuadNullFourRulingReduction
