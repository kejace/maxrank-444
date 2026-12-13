module

public import Maxrank444.Closure.Step3Repeated
public import Mathlib.Algebra.MvPolynomial.Polynomial

/-!
# Common image of the repeated-plane restrictions

The argument follows paper §7 and `docs/research/step3_final_closure.md`, §3.
The continuation below concerns polynomial identities, never tensor-rank closure.
-/

@[expose] public section

noncomputable section

namespace Maxrank444

open scoped BigOperators

/-- Slice combination as a linear map. -/
def repeatedImageCombination (T : Tensor3 ℂ 4 4 4) :
    AssemblyVector →ₗ[ℂ] AssemblyMatrix where
  toFun := assemblyCombination T
  map_add' c d := by
    simp [assemblyCombination, add_smul, Finset.sum_add_distrib]
  map_smul' a c := by
    simp [assemblyCombination, mul_smul, Finset.smul_sum]

/-- A common right eigenline contradicts the standing small-slice exclusion. -/
theorem repeatedImage_smallSlice_of_eigenline (T : Tensor3 ℂ 4 4 4)
    (b : AssemblyVector) (hb : b ≠ 0)
    (h : ∀ k, (T k).mulVec b ∈ Submodule.span ℂ {b}) : AssemblySmallSlice T := by
  have hf (k) : ∃ a : ℂ, (T k).mulVec b = a • b := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (h k)
    exact ⟨a, ha.symm⟩
  choose a ha using hf
  refine ⟨2, b, hb, ?_⟩
  have he : assemblyCombination (assemblyView 2 T) b = Matrix.vecMulVec b a := by
    ext i k
    simpa [assemblyCombination, assemblyView, modeB, Matrix.vecMulVec,
      Matrix.mulVec, dotProduct, mul_comm] using congrFun (ha k) i
  rw [he]
  exact Matrix.rank_vecMulVec_le b a

/-- Adding back the identity slice extends a hyperplane eigenline to all slices. -/
theorem repeatedImage_eigenline_of_hyperplane (T : Tensor3 ℂ 4 4 4)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hT : T 0 = 1)
    (hell : ell (Pi.single 0 1) = 1) (b : AssemblyVector)
    (h : ∀ c, ell c = 0 →
      (assemblyCombination T c).mulVec b ∈ Submodule.span ℂ {b}) :
    ∀ k, (T k).mulVec b ∈ Submodule.span ℂ {b} := by
  intro k
  let c : AssemblyVector := Pi.single k 1
  have hc : ell (c - ell c • Pi.single 0 1) = 0 := by simp [hell]
  have hm := h _ hc
  have he : assemblyCombination T (c - ell c • Pi.single 0 1) =
      T k - ell c • 1 := by
    change repeatedImageCombination T (c - ell c • Pi.single 0 1) = _
    rw [map_sub, map_smul]
    change assemblyCombination T c - ell c • assemblyCombination T (Pi.single 0 1) = _
    simp [assemblyCombination, c, hT, Pi.single_apply]
  rw [he, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hm
  simpa only [sub_add_cancel] using
    (Submodule.span ℂ {b}).add_mem hm
      ((Submodule.span ℂ {b}).smul_mem (ell c) (Submodule.mem_span_singleton_self b))

/-- A common image generator cannot lie in the kernel plane. -/
theorem repeatedImage_generator_outside (T : Tensor3 ℂ 4 4 4)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (K : Submodule ℂ AssemblyVector)
    (hT : AssemblyStanding T) (hell : ell (Pi.single 0 1) = 1)
    (b : AssemblyVector) (hb : b ≠ 0)
    (himage : ∀ c, ell c = 0 → ∀ x ∈ K,
      (assemblyCombination T c).mulVec x ∈ Submodule.span ℂ {b}) : b ∉ K := by
  intro hbK
  exact hT.2.1 (repeatedImage_smallSlice_of_eigenline T b hb
    (repeatedImage_eigenline_of_hyperplane T ell hT.1 hell b
      (fun c hc ↦ himage c hc b hbK)))

/-- The other branch of the rank-one-space dichotomy is excluded as well. -/
theorem repeatedImage_no_fixed_kernel (T : Tensor3 ℂ 4 4 4)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hT : AssemblyStanding T)
    (hell : ell (Pi.single 0 1) = 1) (b : AssemblyVector) (hb : b ≠ 0) :
    ¬ (∀ c, ell c = 0 → (assemblyCombination T c).mulVec b = 0) := by
  intro h
  apply hT.2.1
  apply repeatedImage_smallSlice_of_eigenline T b hb
  apply repeatedImage_eigenline_of_hyperplane T ell hT.1 hell b
  intro c hc
  rw [h c hc]
  exact Submodule.zero_mem _

/-- Restrict a multivariate polynomial to an affine line. -/
def repeatedImageAlong (p : MvPolynomial (Fin 4) ℂ) (d c : AssemblyVector) :
    Polynomial ℂ :=
  p.eval₂ Polynomial.C (fun i ↦ Polynomial.C (d i) +
    Polynomial.X * Polynomial.C (c i - d i))

theorem repeatedImageAlong_eval (p : MvPolynomial (Fin 4) ℂ)
    (d c : AssemblyVector) (t : ℂ) :
    (repeatedImageAlong p d c).eval t = MvPolynomial.eval (d + t • (c - d)) p := by
  rw [repeatedImageAlong, MvPolynomial.polynomial_eval_eval₂]
  have he : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ := by
    ext z
    simp
  rw [he, MvPolynomial.eval₂_id]
  apply congrArg (fun v : AssemblyVector ↦ MvPolynomial.eval v p)
  funext i
  simp

/-- A polynomial identity on a nonempty basic open of a linear hyperplane
holds on the whole hyperplane. Cancellation takes place in `ℂ[t]`. -/
theorem repeatedImage_polynomial_continuation (ell : AssemblyVector →ₗ[ℂ] ℂ)
    (p : MvPolynomial (Fin 4) ℂ)
    (hgeneral : Step3GeneralOn (ell.ker : Set AssemblyVector)
      (fun c ↦ MvPolynomial.eval c p = 0)) :
    ∀ c, ell c = 0 → MvPolynomial.eval c p = 0 := by
  obtain ⟨q, ⟨d, hd, hq⟩, h⟩ := hgeneral
  change ell d = 0 at hd
  intro c hc
  have hline (t : ℂ) : d + t • (c - d) ∈ ell.ker := by
    change ell (d + t • (c - d)) = 0
    simp [hd, hc]
  have hprod : repeatedImageAlong p d c * repeatedImageAlong q d c = 0 := by
    apply Polynomial.funext
    intro t
    simp only [Polynomial.eval_mul, Polynomial.eval_zero, repeatedImageAlong_eval]
    by_cases ht : MvPolynomial.eval (d + t • (c - d)) q = 0
    · simp [ht]
    · rw [h _ (hline t) ht, zero_mul]
  have hn : repeatedImageAlong q d c ≠ 0 := by
    intro hz
    have he := congrArg (Polynomial.eval 0) hz
    exact hq (by simpa [repeatedImageAlong_eval] using he)
  have hp := (mul_eq_zero.mp hprod).resolve_right hn
  have he := congrArg (Polynomial.eval 1) hp
  simpa [repeatedImageAlong_eval] using he

/-- At a rank-three point, containment of the kernel in a plane forces its
restriction to that plane to have image dimension at most one. -/
theorem repeatedImage_restriction_dimension (B : AssemblyMatrix)
    (K : Submodule ℂ AssemblyVector) (hK : Module.finrank ℂ K = 2)
    (hB : B.rank = 3) (hker : LinearMap.ker B.mulVecLin ≤ K) :
    Module.finrank ℂ (K.map B.mulVecLin) ≤ 1 := by
  by_contra! hn
  have hle : Module.finrank ℂ K ≤ Module.finrank ℂ (K.map B.mulVecLin) := by omega
  have hz := (K.disjoint_ker_of_finrank_le B.mulVecLin hle).symm.eq_bot_of_le hker
  have hd := B.mulVecLin.finrank_range_add_finrank_ker
  change B.rank + Module.finrank ℂ (LinearMap.ker B.mulVecLin) =
    Module.finrank ℂ AssemblyVector at hd
  rw [hB, hz] at hd
  norm_num [AssemblyVector] at hd

/-- The minors formulation of the rank-three restriction argument. -/
theorem repeatedImage_minors_at_rank_three (B : AssemblyMatrix)
    (K : Submodule ℂ AssemblyVector) (hK : Module.finrank ℂ K = 2)
    (hB : B.rank = 3) (hker : LinearMap.ker B.mulVecLin ≤ K)
    (x y : AssemblyVector) (hx : x ∈ K) (hy : y ∈ K) (i j : Fin 4) :
    B.mulVec x i * B.mulVec y j = B.mulVec y i * B.mulVec x j := by
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp
    (repeatedImage_restriction_dimension B K hK hB hker)
  obtain ⟨a, ha⟩ := hv ⟨B.mulVec x, ⟨x, hx, rfl⟩⟩
  obtain ⟨b, hb⟩ := hv ⟨B.mulVec y, ⟨y, hy, rfl⟩⟩
  have hax : a • (v : AssemblyVector) = B.mulVec x := congrArg Subtype.val ha
  have hby : b • (v : AssemblyVector) = B.mulVec y := congrArg Subtype.val hb
  rw [← hax, ← hby]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- A coordinate of a slice combination applied to a fixed vector, as a polynomial. -/
def repeatedImageEntry (T : Tensor3 ℂ 4 4 4) (x : AssemblyVector) (i : Fin 4) :
    MvPolynomial (Fin 4) ℂ :=
  ∑ k, MvPolynomial.C ((T k).mulVec x i) * MvPolynomial.X k

theorem repeatedImageEntry_eval (T : Tensor3 ℂ 4 4 4)
    (x c : AssemblyVector) (i : Fin 4) :
    MvPolynomial.eval c (repeatedImageEntry T x i) =
      (assemblyCombination T c).mulVec x i := by
  simp only [repeatedImageEntry, map_sum, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, assemblyCombination, Matrix.sum_mulVec,
    Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [mul_comm]

/-- Polynomial continuation of every two-by-two restriction minor. -/
theorem repeatedImage_minors (T : Tensor3 ℂ 4 4 4)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (K : Submodule ℂ AssemblyVector)
    (hK : Step3KernelPlane T ell K)
    (x y : AssemblyVector) (hx : x ∈ K) (hy : y ∈ K)
    (c : AssemblyVector) (hc : ell c = 0) (i j : Fin 4) :
    (assemblyCombination T c).mulVec x i * (assemblyCombination T c).mulVec y j =
      (assemblyCombination T c).mulVec y i * (assemblyCombination T c).mulVec x j := by
  let p := repeatedImageEntry T x i * repeatedImageEntry T y j -
    repeatedImageEntry T y i * repeatedImageEntry T x j
  have hp : Step3GeneralOn (ell.ker : Set AssemblyVector)
      (fun d ↦ MvPolynomial.eval d p = 0) := by
    obtain ⟨q, hq, h⟩ := hK.2
    refine ⟨q, hq, ?_⟩
    intro d hd hne
    obtain ⟨hrank, hker⟩ := h d hd hne
    simp only [p, map_sub, map_mul, repeatedImageEntry_eval, sub_eq_zero]
    exact repeatedImage_minors_at_rank_three _ K hK.1 hrank hker x y hx hy i j
  have he := repeatedImage_polynomial_continuation ell p hp c hc
  simpa only [p, map_sub, map_mul, repeatedImageEntry_eval, sub_eq_zero] using he

/-- Vanishing minors imply rank at most one, including at the zero matrix. -/
theorem repeatedImage_rank_le_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (h : ∀ i k j l, A i j * A k l = A i l * A k j) : A.rank ≤ 1 := by
  classical
  by_cases hz : A = 0
  · simp [hz]
  obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! hzero
    exact hz (by ext i j; exact hzero i j)
  have he : A = Matrix.vecMulVec (fun k ↦ A k j) (fun l ↦ A i l / A i j) := by
    ext k l
    change A k l = A k j * (A i l / A i j)
    rw [← mul_div_assoc]
    apply (eq_div_iff hij).mpr
    linear_combination h k i l j
  rw [he]
  exact Matrix.rank_vecMulVec_le _ _

/-- Restriction to two fixed columns, as a linear family on `ker ell`. -/
def repeatedImageRestrictions (T : Tensor3 ℂ 4 4 4)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (E : Matrix (Fin 4) (Fin 2) ℂ) :
    ell.ker →ₗ[ℂ] Matrix (Fin 4) (Fin 2) ℂ where
  toFun c := repeatedImageCombination T c * E
  map_add' c d := by
    change repeatedImageCombination T ((c : AssemblyVector) + d) * E = _
    rw [map_add, Matrix.add_mul]
  map_smul' a c := by
    change repeatedImageCombination T (a • (c : AssemblyVector)) * E = _
    rw [map_smul, Matrix.smul_mul]
    rfl

/-- Every restriction has rank at most one, including nongeneral points. -/
theorem repeatedImage_restrictions_rank (T : Tensor3 ℂ 4 4 4)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (K : Submodule ℂ AssemblyVector)
    (hK : Step3KernelPlane T ell K) (E : Matrix (Fin 4) (Fin 2) ℂ)
    (hE : ∀ j, E.col j ∈ K) (c : ell.ker) :
    (repeatedImageRestrictions T ell E c).rank ≤ 1 := by
  apply repeatedImage_rank_le_one
  intro i k j l
  exact repeatedImage_minors T ell K hK (E.col j) (E.col l)
    (hE j) (hE l) c c.property i k

/-- Every row on a two-dimensional space has a nonzero null vector. -/
theorem repeatedImage_row_kernel (w : Fin 2 → ℂ) :
    ∃ u : Fin 2 → ℂ, u ≠ 0 ∧ w ⬝ᵥ u = 0 := by
  by_cases hw : w 0 = 0
  · refine ⟨![1, 0], by simp, ?_⟩
    simp [dotProduct, Fin.sum_univ_succ, hw]
  · refine ⟨![-w 1, w 0], ?_, ?_⟩
    · intro hz
      exact hw (by simpa using congrFun hz 1)
    · simp [dotProduct, Fin.sum_univ_succ]
      ring

/-- The repeated-plane restrictions have a common image line outside the plane. -/
theorem gap_step3RepeatedCommonImage : Gap_Step3RepeatedCommonImage := by
  intro T ell K hT hfactor hK
  let e : (Fin 2 → ℂ) ≃ₗ[ℂ] K :=
    (Module.finBasisOfFinrankEq ℂ K hK.1).equivFun.symm
  let f : (Fin 2 → ℂ) →ₗ[ℂ] AssemblyVector := K.subtype.comp e.toLinearMap
  let E : Matrix (Fin 4) (Fin 2) ℂ := LinearMap.toMatrix' f
  have hE (u : Fin 2 → ℂ) : E.mulVec u = (e u : AssemblyVector) :=
    LinearMap.toMatrix'_mulVec f u
  have hEinj : Function.Injective E.mulVec := by
    intro u v huv
    apply e.injective
    apply Subtype.ext
    simpa only [hE] using huv
  have hEn (u : Fin 2 → ℂ) (hu : u ≠ 0) : E.mulVec u ≠ 0 := by
    intro hz
    apply hu
    apply hEinj
    simpa only [Matrix.mulVec_zero] using hz
  have hcol (j : Fin 2) : E.col j ∈ K := by
    rw [← Matrix.mulVec_single_one, hE]
    exact (e _).property
  have hL : ∀ A ∈ LinearMap.range (repeatedImageRestrictions T ell E), A.rank ≤ 1 := by
    rintro A ⟨c, rfl⟩
    exact repeatedImage_restrictions_rank T ell K hK E hcol c
  rcases rank_le_one_space _ hL with ⟨b, hb⟩ | ⟨w, hw⟩
  · have himage : ∀ c, ell c = 0 → ∀ x ∈ K,
        (assemblyCombination T c).mulVec x ∈ Submodule.span ℂ {b} := by
      intro c hc x hx
      let u := e.symm ⟨x, hx⟩
      have hxE : E.mulVec u = x := by simp [hE, u]
      obtain ⟨w, hw⟩ := hb _ ⟨⟨c, hc⟩, rfl⟩
      change assemblyCombination T c * E = Matrix.vecMulVec b w at hw
      rw [← hxE, Matrix.mulVec_mulVec, hw, Matrix.vecMulVec_mulVec,
        op_smul_eq_smul]
      exact (Submodule.span ℂ {b}).smul_mem _ (Submodule.mem_span_singleton_self b)
    have hbn : b ≠ 0 := by
      intro hz
      let u : Fin 2 → ℂ := Pi.single 0 1
      have hu : u ≠ 0 := by simp [u]
      apply repeatedImage_no_fixed_kernel T ell hT hfactor.1 (E.mulVec u) (hEn u hu)
      intro c hc
      have hx : E.mulVec u ∈ K := by
        rw [hE]
        exact (e u).property
      simpa [hz] using himage c hc (E.mulVec u) hx
    exact ⟨b, repeatedImage_generator_outside T ell K hT hfactor.1 b hbn himage,
      himage⟩
  · obtain ⟨u, hu, hwu⟩ := repeatedImage_row_kernel w
    exfalso
    apply repeatedImage_no_fixed_kernel T ell hT hfactor.1 (E.mulVec u) (hEn u hu)
    intro c hc
    obtain ⟨b, hb⟩ := hw _ ⟨⟨c, hc⟩, rfl⟩
    change assemblyCombination T c * E = Matrix.vecMulVec b w at hb
    rw [Matrix.mulVec_mulVec, hb, Matrix.vecMulVec_mulVec, hwu]
    simp

end Maxrank444
