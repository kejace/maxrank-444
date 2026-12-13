module

public import Maxrank444.Closure.Step3Quadratic
public import Maxrank444.Closure.QuadFrameTransport
public import Maxrank444.Closure.QuadDeterminants

/-!
# Ruling points for the smooth invariant-plane quadric

The exact linear algebra behind §4.1 of `docs/research/step3_final_closure.md`,
as checked in §4 of `docs/research/step3_audit.md`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.QuadInvariantFourRulingPoints

open scoped BigOperators

/-- A full-rank quadratic determinant representation has no kernel. -/
theorem block_injective (P : AssemblyVector →ₗ[ℂ] Step3Matrix2)
    (Q : AssemblyMatrix) (hQ : Q.transpose = Q) (hrank : Q.rank = 4)
    (hdet : ∀ c, (P c).det = c ⬝ᵥ Q.mulVec c) : Function.Injective P := by
  apply LinearMap.ker_eq_bot.mp
  exact le_antisymm ((quadBlock_ker_le_radical P Q hQ hdet).trans
    (le_of_eq (LinearMap.ker_eq_bot.mpr
      (Matrix.mulVec_injective_of_isUnit
        (Matrix.mulVec_surjective_iff_isUnit.mp
          (Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hrank))))))) bot_le

/-- The block determinants agree with the normalized smooth quadratic.
The coefficient argument also excludes a product of two linear forms. -/
theorem normalized_determinants (P Z : AssemblyVector →ₗ[ℂ] Step3Matrix2)
    (Q : AssemblyMatrix) (hQ : Q.transpose = Q) (hrank : Q.rank = 4)
    (e : AssemblyVector) (hPe : P e = 1) (hZe : Z e = 1)
    (hnorm : e ⬝ᵥ Q.mulVec e = 1)
    (hprod : ∀ c, (P c).det * (Z c).det = (c ⬝ᵥ Q.mulVec c) ^ 2) :
    ∀ c, (P c).det = c ⬝ᵥ Q.mulVec c ∧ (Z c).det = c ⬝ᵥ Q.mulVec c := by
  have hcoeff := QuadDeterminants.block_coefficients P Z Q hQ e hPe hZe hnorm hprod
  have htrace (v : AssemblyVector) : (P v).trace = (Z v).trace := by
    by_contra hv
    let f : AssemblyVector →ₗ[ℂ] ℂ := (Matrix.traceLinearMap (Fin 2) ℂ ℂ).comp P
    let g : AssemblyVector →ₗ[ℂ] ℂ := (Matrix.traceLinearMap (Fin 2) ℂ ℂ).comp Z
    have hlocal : ∀ c, f c ≠ g c → 4 * (c ⬝ᵥ Q.mulVec c) = f c * g c := by
      intro c hc
      obtain ⟨h1, h2, h3, h4⟩ := hcoeff c
      exact QuadDeterminants.unequal_linear_coefficients _ _ _ _ _ _ h1 h2 h3 h4 hc
    have hr := QuadDeterminants.factorization_rank_le_two Q hQ f g
      (QuadDeterminants.extend_factorization Q f g hlocal v hv)
    rw [hrank] at hr
    omega
  exact fun c ↦ QuadDeterminants.equal_linear_coefficients _ _ _ _ _ _
    (hcoeff c).1 (hcoeff c).2.1 (hcoeff c).2.2.2 (htrace c)

/-- The identity fixes the sign of the quadratic, and both block maps are
isomorphisms in the smooth case. -/
theorem normalized_block_equivalences (P Z : AssemblyVector →ₗ[ℂ] Step3Matrix2)
    (Q : AssemblyMatrix) (hQ : Q.transpose = Q) (hrank : Q.rank = 4)
    (e : AssemblyVector) (hPe : P e = 1) (hZe : Z e = 1)
    (hprod : ∀ c, (P c).det * (Z c).det = (c ⬝ᵥ Q.mulVec c) ^ 2) :
    ∃ R : AssemblyMatrix, R.transpose = R ∧ R.rank = 4 ∧
      (∀ c, (P c).det = c ⬝ᵥ R.mulVec c ∧ (Z c).det = c ⬝ᵥ R.mulVec c) ∧
      Function.Bijective P ∧ Function.Bijective Z := by
  let s : ℂ := e ⬝ᵥ Q.mulVec e
  have hs : s ^ 2 = 1 := by
    simpa only [s, hPe, hZe, Matrix.det_one, one_mul] using (hprod e).symm
  have hs0 : s ≠ 0 := by
    intro hz
    simp [hz] at hs
  let R : AssemblyMatrix := s • Q
  have hRQ : R.transpose = R := by simp only [R, Matrix.transpose_smul, hQ]
  have hRrank : R.rank = 4 := by
    rw [show R = s • Q from rfl, Matrix.rank_smul_of_mem_nonZeroDivisors Q
      (mem_nonZeroDivisors_of_ne_zero hs0), hrank]
  have hRe : e ⬝ᵥ R.mulVec e = 1 := by
    change e ⬝ᵥ (s • Q).mulVec e = 1
    rw [Matrix.smul_mulVec, dotProduct_smul]
    change s * s = 1
    simpa only [pow_two] using hs
  have hprodR : ∀ c, (P c).det * (Z c).det = (c ⬝ᵥ R.mulVec c) ^ 2 := by
    intro c
    rw [hprod]
    change (c ⬝ᵥ Q.mulVec c) ^ 2 = (c ⬝ᵥ (s • Q).mulVec c) ^ 2
    rw [Matrix.smul_mulVec, dotProduct_smul]
    change (c ⬝ᵥ Q.mulVec c) ^ 2 = (s * (c ⬝ᵥ Q.mulVec c)) ^ 2
    rw [mul_pow, hs, one_mul]
  have hn := normalized_determinants P Z R hRQ hRrank e hPe hZe hRe hprodR
  have hiP := block_injective P R hRQ hRrank (fun c ↦ (hn c).1)
  have hiZ := block_injective Z R hRQ hRrank (fun c ↦ (hn c).2)
  have hd : Module.finrank ℂ AssemblyVector = Module.finrank ℂ Step3Matrix2 := by
    simp [AssemblyVector, Step3Matrix2, Module.finrank_matrix]
  exact ⟨R, hRQ, hRrank, hn,
    ⟨hiP, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hiP⟩,
    ⟨hiZ, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hiZ⟩⟩

/-- The smooth invariant-plane problem in exact block coordinates. -/
theorem normalized_frame (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : AssemblyStanding T) (hQ : Step3Quadratic T Q) (hrank : Q.rank = 4)
    (hinv : Step3InvariantPlane T) :
    ∃ (S : AssemblyMatrixˣ) (P Z : AssemblyVector ≃ₗ[ℂ] Step3Matrix2)
      (Y : AssemblyVector →ₗ[ℂ] Step3Matrix2) (R : AssemblyMatrix),
      R.transpose = R ∧ R.rank = 4 ∧
      (∀ c, (P c).det = c ⬝ᵥ R.mulVec c ∧ (Z c).det = c ⬝ᵥ R.mulVec c) ∧
      (∀ c, assemblyCombination T c = S.val *
        QuadFrameTransport.upperBlock (P c) (Z c) (Y c) * S.inv) ∧
      ∀ c, (assemblyCombination T c).det = (P c).det ^ 2 := by
  obtain ⟨S, P, Z, Y, e, _, hPe, hZe, _, hf, hp⟩ :=
    QuadFrameTransport.invariant_frame T Q hT hQ hinv
  obtain ⟨R, hR, hr, hd, hP, hZ⟩ :=
    normalized_block_equivalences P Z Q hQ.1 hrank e hPe hZe hp
  refine ⟨S, LinearEquiv.ofBijective P hP, LinearEquiv.ofBijective Z hZ,
    Y, R, hR, hr, hd, hf, ?_⟩
  intro c
  change (assemblyCombination T c).det = (P c).det ^ 2
  calc
    (assemblyCombination T c).det = (P c).det * (Z c).det :=
      (hQ.2.2 c).trans (hp c).symm
    _ = (P c).det ^ 2 := by rw [(hd c).2, ← (hd c).1, pow_two]

/-- The two rulings have the usual determinant pairing. -/
theorem rank_one_det_add (u v x y : Step3Vector2) :
    (Matrix.vecMulVec u v + Matrix.vecMulVec x y).det =
      (u 0 * x 1 - u 1 * x 0) * (v 0 * y 1 - v 1 * y 0) := by
  simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.vecMulVec_apply]
  ring

/-- A vector of length two is zero if its two coordinates vanish. -/
private theorem vector_eq_zero (x : Step3Vector2) (h0 : x 0 = 0) (h1 : x 1 = 0) :
    x = 0 := by
  ext i
  fin_cases i <;> assumption

/-- Four ruling points suffice: an isotropic line cannot meet both coordinate
lines in both rulings of the smooth determinant quadric. -/
theorem four_ruling_obstruction (v w x y : Step3Vector2)
    (hv : v ≠ 0) (hw : w ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hab : v 0 * w 1 - v 1 * w 0 = 0)
    (hac : x 1 * v 1 = 0) (hbc : x 0 * w 1 = 0)
    (had : y 1 * v 0 = 0) (hbd : y 0 * w 0 = 0) : False := by
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := fun h ↦ hv (vector_eq_zero v hv0 h)
    have hw0 : w 0 = 0 := by
      have h : v 1 * w 0 = 0 := by simpa [hv0] using hab
      exact (mul_eq_zero.mp h).resolve_left hv1
    have hw1 : w 1 ≠ 0 := fun h ↦ hw (vector_eq_zero w hw0 h)
    exact hx (vector_eq_zero x ((mul_eq_zero.mp hbc).resolve_right hw1)
      ((mul_eq_zero.mp hac).resolve_right hv1))
  · by_cases hw0 : w 0 = 0
    · have hw1 : w 1 ≠ 0 := fun h ↦ hw (vector_eq_zero w hw0 h)
      have hz : v 0 * w 1 = 0 := by simpa [hw0] using hab
      exact (mul_ne_zero hv0 hw1) hz
    · exact hy (vector_eq_zero y ((mul_eq_zero.mp hbd).resolve_right hw0)
        ((mul_eq_zero.mp had).resolve_right hv0))

/-- Rank-two points on the two coordinate lines of each ruling give the
required pair. No genericity or density assertion is used. -/
theorem pair_of_ruling_points (T : Tensor3 ℂ 4 4 4)
    (P : AssemblyVector ≃ₗ[ℂ] Step3Matrix2)
    (hdet : ∀ c, (assemblyCombination T c).det = (P c).det ^ 2)
    (hleft : ∀ u : Step3Vector2, u ≠ 0 → ∃ v : Step3Vector2, v ≠ 0 ∧
      (assemblyCombination T (P.symm (Matrix.vecMulVec u v))).rank = 2)
    (hright : ∀ v : Step3Vector2, v ≠ 0 → ∃ u : Step3Vector2, u ≠ 0 ∧
      (assemblyCombination T (P.symm (Matrix.vecMulVec u v))).rank = 2) :
    Step3RankTwoPair T := by
  by_contra hpair
  have hsum (A B : Step3Matrix2)
      (hA : (assemblyCombination T (P.symm A)).rank = 2)
      (hB : (assemblyCombination T (P.symm B)).rank = 2) : (A + B).det = 0 := by
    have hz : (assemblyCombination T (P.symm A) +
        assemblyCombination T (P.symm B)).det = 0 := by
      by_contra h
      exact hpair ⟨P.symm A, P.symm B, hA, hB, h⟩
    have ha : assemblyCombination T (P.symm A) + assemblyCombination T (P.symm B) =
        assemblyCombination T (P.symm (A + B)) := by
      simp only [map_add, assemblyCombination, Pi.add_apply, add_smul,
        Finset.sum_add_distrib]
    rw [ha, hdet, P.apply_symm_apply] at hz
    exact sq_eq_zero_iff.mp hz
  have he0 : (![1, 0] : Step3Vector2) ≠ 0 := by
    intro h
    have := congrFun h 0
    norm_num at this
  have he1 : (![0, 1] : Step3Vector2) ≠ 0 := by
    intro h
    have := congrFun h 1
    norm_num at this
  obtain ⟨v, hv, ha⟩ := hleft ![1, 0] he0
  obtain ⟨w, hw, hb⟩ := hleft ![0, 1] he1
  obtain ⟨x, hx, hc⟩ := hright ![1, 0] he0
  obtain ⟨y, hy, hd⟩ := hright ![0, 1] he1
  have hab := hsum _ _ ha hb
  have hac := hsum _ _ ha hc
  have hbc := hsum _ _ hb hc
  have had := hsum _ _ ha hd
  have hbd := hsum _ _ hb hd
  simp only [rank_one_det_add, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_mul, zero_mul, mul_one, mul_zero,
    sub_zero, zero_sub] at hab hac hbc had hbd
  exact four_ruling_obstruction v w x y hv hw hx hy hab
    (by simpa [mul_comm] using hac) (by simpa [mul_comm] using hbc)
    (by simpa [mul_comm] using had) (by simpa [mul_comm] using hbd)

/-- A positive-degree binary form has a projective zero, including a zero at
infinity when its affine chart is constant. -/
theorem binary_chart_zero (f : Step3Vector2 → ℂ) (p : Polynomial ℂ)
    (n : ℕ) (hn : 0 < n)
    (hchart : ∀ t : ℂ, f ![t, 1] = p.eval t)
    (hinfty : f ![1, 0] = p.coeff n) : ∃ x : Step3Vector2, x ≠ 0 ∧ f x = 0 := by
  by_cases hd : p.natDegree = 0
  · refine ⟨![1, 0], ?_, ?_⟩
    · intro h
      have := congrFun h 0
      norm_num at this
    · rw [hinfty]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · obtain ⟨t, ht⟩ := IsAlgClosed.exists_root p (Polynomial.degree_ne_of_natDegree_ne hd)
    refine ⟨![t, 1], ?_, ?_⟩
    · intro h
      have := congrFun h 1
      norm_num at this
    · rw [hchart]
      exact ht

/-- A singular two-by-two matrix has rank at most one. -/
theorem rank_le_one_of_det_zero (A : Step3Matrix2) (hdet : A.det = 0) : A.rank ≤ 1 := by
  by_contra h
  have hr : A.rank = 2 := by have := Matrix.rank_le_width A; omega
  have hs : Function.Surjective A.mulVec :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hr)
  have hu := (Matrix.isUnit_iff_isUnit_det A).mp
    (Matrix.mulVec_surjective_iff_isUnit.mp hs)
  exact (isUnit_iff_ne_zero.mp hu) hdet

/-- A zero determinant is exactly proportionality in a two-dimensional space. -/
theorem wedge_zero_factor (u x : Step3Vector2) (hu : u ≠ 0)
    (h : u 0 * x 1 - u 1 * x 0 = 0) : ∃ a : ℂ, x = a • u := by
  by_cases h0 : u 0 = 0
  · have h1 : u 1 ≠ 0 := fun hz ↦ hu (vector_eq_zero u h0 hz)
    have hx0 : x 0 = 0 := by
      have hz : u 1 * x 0 = 0 := by simpa [h0] using h
      exact (mul_eq_zero.mp hz).resolve_left h1
    refine ⟨x 1 / u 1, ?_⟩
    ext i
    fin_cases i <;> simp [Pi.smul_apply, h0, hx0, h1]
  · refine ⟨x 0 / u 0, ?_⟩
    ext i
    fin_cases i
    · simp [Pi.smul_apply, h0]
    · change x 1 = (x 0 / u 0) * u 1
      rw [← mul_div_right_comm]
      apply (eq_div_iff h0).mpr
      linear_combination h

/-- A primitive annihilator in dimension two. -/
def rotate (u : Step3Vector2) : Step3Vector2 := ![-u 1, u 0]

theorem rotate_ne_zero (u : Step3Vector2) (hu : u ≠ 0) : rotate u ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  exact hu (vector_eq_zero u (by simpa [rotate] using h1) (by simpa [rotate] using h0))

/-- The compatibility scalar splits the corner into the two allowed image
directions. This is the exact meaning of `Y (ker Z) ⊆ im P`. -/
theorem corner_split (u w : Step3Vector2) (hu : u ≠ 0) (hw : w ≠ 0)
    (Y : Step3Matrix2) (h : rotate u ⬝ᵥ Y.mulVec (rotate w) = 0) :
    ∃ r s : Step3Vector2, Y = Matrix.vecMulVec u r + Matrix.vecMulVec s w := by
  obtain ⟨a, ha⟩ := wedge_zero_factor u (Y.mulVec (rotate w)) hu (by
    simpa [rotate, dotProduct, Fin.sum_univ_two, sub_eq_add_neg, mul_comm, add_comm] using h)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp (rotate_ne_zero w hw)
  change rotate w j ≠ 0 at hj
  let r : Step3Vector2 := Pi.single j (a / rotate w j)
  have hr : r ⬝ᵥ rotate w = a := by
    simp [r, single_dotProduct, hj]
  let D := Y - Matrix.vecMulVec u r
  have hD : D.mulVec (rotate w) = 0 := by
    change (Y - Matrix.vecMulVec u r).mulVec (rotate w) = 0
    rw [Matrix.sub_mulVec]
    ext i
    have hai := congrFun ha i
    change Y.mulVec (rotate w) i -
      (Matrix.vecMulVec u r).mulVec (rotate w) i = 0
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_two,
      Pi.smul_apply, smul_eq_mul] at hai ⊢
    have hri : r 0 * rotate w 0 + r 1 * rotate w 1 = a := by
      simpa only [dotProduct, Fin.sum_univ_two] using hr
    linear_combination hai - u i * hri
  have hrows (i : Fin 2) : ∃ a : ℂ, D i = a • w := by
    apply wedge_zero_factor w (D i) hw
    have hi := congrFun hD i
    simpa [rotate, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      sub_eq_add_neg, mul_comm, add_comm] using hi
  choose s hs using hrows
  refine ⟨r, s, ?_⟩
  ext i j
  have hij := congrFun (hs i) j
  change Y i j - u i * r j = s i * w j at hij
  change Y i j = u i * r j + s i * w j
  linear_combination hij

/-- An explicit two-column factorization proves the rank bound at a zero of
the compatibility form. -/
theorem upperBlock_rank_le_two (u v z w : Step3Vector2)
    (hu : u ≠ 0) (hw : w ≠ 0) (Y : Step3Matrix2)
    (h : rotate u ⬝ᵥ Y.mulVec (rotate w) = 0) :
    (QuadFrameTransport.upperBlock (Matrix.vecMulVec u v)
      (Matrix.vecMulVec z w) Y).rank ≤ 2 := by
  obtain ⟨r, s, rfl⟩ := corner_split u w hu hw Y h
  let C : Matrix (Fin 4) (Fin 2) ℂ :=
    !![u 0, s 0; u 1, s 1; 0, z 0; 0, z 1]
  let R : Matrix (Fin 2) (Fin 4) ℂ :=
    !![v 0, v 1, r 0, r 1; 0, 0, w 0, w 1]
  have hf : QuadFrameTransport.upperBlock (Matrix.vecMulVec u v)
      (Matrix.vecMulVec z w) (Matrix.vecMulVec u r + Matrix.vecMulVec s w) = C * R := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [QuadFrameTransport.upperBlock, C, R, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.vecMulVec_apply]
  rw [hf]
  exact (Matrix.rank_mul_le_left C R).trans (Matrix.rank_le_width C)

/-- A fixed image factor of an injective rank-one matrix line can be chosen
linearly, and its varying row is an isomorphism. -/
theorem fixed_image_factor (F : Step3Vector2 →ₗ[ℂ] Step3Matrix2)
    (hF : Function.Injective F) (u : Step3Vector2) (hu : u ≠ 0)
    (h : ∀ x, ∃ w, F x = Matrix.vecMulVec u w) :
    ∃ R : Step3Vector2 ≃ₗ[ℂ] Step3Vector2, ∀ x, F x = Matrix.vecMulVec u (R x) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  change u i ≠ 0 at hi
  let r : Step3Vector2 →ₗ[ℂ] Step3Vector2 := (u i)⁻¹ • ((LinearMap.proj i).comp F)
  have hr (x : Step3Vector2) : F x = Matrix.vecMulVec u (r x) := by
    obtain ⟨w, hw⟩ := h x
    ext j k
    change F x j k = u j * ((u i)⁻¹ * F x i k)
    rw [hw]
    simp [Matrix.vecMulVec_apply, hi]
  have hiR : Function.Injective r := by
    intro x y hxy
    apply hF
    rw [hr x, hr y, hxy]
  exact ⟨LinearEquiv.ofBijective r
    ⟨hiR, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hiR⟩, hr⟩

/-- The two possible rulings of an injective singular matrix line, with
nonvanishing primitive factors. -/
theorem line_factor (F : Step3Vector2 →ₗ[ℂ] Step3Matrix2)
    (hF : Function.Injective F) (hd : ∀ x, (F x).det = 0) :
    (∃ u : Step3Vector2, u ≠ 0 ∧ ∃ R : Step3Vector2 ≃ₗ[ℂ] Step3Vector2,
      ∀ x, F x = Matrix.vecMulVec u (R x)) ∨
    (∃ w : Step3Vector2, w ≠ 0 ∧ ∃ R : Step3Vector2 ≃ₗ[ℂ] Step3Vector2,
      ∀ x, F x = Matrix.vecMulVec (R x) w) := by
  have hf : F ![1, 0] ≠ 0 := by
    intro h
    have hz := hF (h.trans (map_zero F).symm)
    have he := congrFun hz 0
    norm_num at he
  have hrange : ∀ A ∈ LinearMap.range F, A.rank ≤ 1 := by
    rintro A ⟨x, rfl⟩
    exact rank_le_one_of_det_zero (F x) (hd x)
  rcases rank_le_one_space (LinearMap.range F) hrange with ⟨u, hu⟩ | ⟨w, hw⟩
  · have hu0 : u ≠ 0 := by
      intro h
      obtain ⟨v, hv⟩ := hu _ (LinearMap.mem_range_self F ![1, 0])
      exact hf (by simpa [h] using hv)
    obtain ⟨R, hR⟩ := fixed_image_factor F hF u hu0
      (fun x ↦ hu _ (LinearMap.mem_range_self F x))
    exact Or.inl ⟨u, hu0, R, hR⟩
  · have hw0 : w ≠ 0 := by
      intro h
      obtain ⟨v, hv⟩ := hw _ (LinearMap.mem_range_self F ![1, 0])
      exact hf (by simpa [h] using hv)
    let Ft := (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℂ ℂ).toLinearMap.comp F
    have hFt : Function.Injective Ft :=
      (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℂ ℂ).injective.comp hF
    have hwt (x : Step3Vector2) : ∃ v, Ft x = Matrix.vecMulVec w v := by
      obtain ⟨v, hv⟩ := hw _ (LinearMap.mem_range_self F x)
      refine ⟨v, ?_⟩
      change (F x).transpose = Matrix.vecMulVec w v
      rw [hv, Matrix.transpose_vecMulVec]
    obtain ⟨R, hR⟩ := fixed_image_factor Ft hFt w hw0 hwt
    refine Or.inr ⟨w, hw0, R, fun x ↦ ?_⟩
    have hx := hR x
    change (F x).transpose = Matrix.vecMulVec w (R x) at hx
    simpa only [Matrix.transpose_transpose, Matrix.transpose_vecMulVec] using
      congrArg Matrix.transpose hx

private theorem chart_decompose (t : ℂ) :
    (![t, 1] : Step3Vector2) = t • ![1, 0] + ![0, 1] := by
  ext i
  fin_cases i <;> simp

/-- The diagonal of a linear form has a projective zero. -/
theorem linear_zero (L : Step3Vector2 →ₗ[ℂ] ℂ) :
    ∃ x : Step3Vector2, x ≠ 0 ∧ L x = 0 := by
  let p : Polynomial ℂ := Polynomial.C (L ![1, 0]) * Polynomial.X +
    Polynomial.C (L ![0, 1])
  apply binary_chart_zero L p 1 (by decide +kernel)
  · intro t
    rw [chart_decompose]
    simp only [map_add, map_smul, smul_eq_mul, p, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  · simp [p]

/-- A binary quadratic, including the identically zero one, has a projective zero. -/
theorem bilinear_zero (B : Step3Vector2 →ₗ[ℂ] Step3Vector2 →ₗ[ℂ] ℂ) :
    ∃ x : Step3Vector2, x ≠ 0 ∧ B x x = 0 := by
  let a : Step3Vector2 := ![1, 0]
  let b : Step3Vector2 := ![0, 1]
  let p : Polynomial ℂ := Polynomial.C (B a a) * Polynomial.X ^ 2 +
    Polynomial.C (B a b + B b a) * Polynomial.X + Polynomial.C (B b b)
  apply binary_chart_zero (fun x ↦ B x x) p 2 (by decide +kernel)
  · intro t
    rw [chart_decompose]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]
    change _ = B a a * t ^ 2 + (B a b + B b a) * t + B b b
    ring
  · simp [p, a, Polynomial.coeff_C_mul]

/-- A binary cubic has a projective zero without an affine-degree assumption. -/
theorem trilinear_zero
    (B : Step3Vector2 →ₗ[ℂ] Step3Vector2 →ₗ[ℂ] Step3Vector2 →ₗ[ℂ] ℂ) :
    ∃ x : Step3Vector2, x ≠ 0 ∧ B x x x = 0 := by
  let a : Step3Vector2 := ![1, 0]
  let b : Step3Vector2 := ![0, 1]
  let p : Polynomial ℂ := Polynomial.C (B a a a) * Polynomial.X ^ 3 +
    Polynomial.C (B a a b + B a b a + B b a a) * Polynomial.X ^ 2 +
    Polynomial.C (B a b b + B b a b + B b b a) * Polynomial.X + Polynomial.C (B b b b)
  apply binary_chart_zero (fun x ↦ B x x x) p 3 (by decide +kernel)
  · intro t
    rw [chart_decompose]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]
    change _ = B a a a * t ^ 3 + (B a a b + B a b a + B b a a) * t ^ 2 +
      (B a b b + B b a b + B b b a) * t + B b b b
    ring
  · simp only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    norm_num [a]

/-- Coordinate monomials of the trilinear corner pairing. -/
def cornerTerm (Y : Step3Vector2 →ₗ[ℂ] Step3Matrix2)
    (R : Step3Vector2 →ₗ[ℂ] Step3Vector2) (i j k l : Fin 2) :
    Step3Vector2 →ₗ[ℂ] Step3Vector2 →ₗ[ℂ] Step3Vector2 →ₗ[ℂ] ℂ :=
  (LinearMap.proj i).smulRight
    ((((LinearMap.proj k).comp (LinearMap.proj j)).comp Y).smulRight
      ((LinearMap.proj l).comp R))

/-- The compatibility scalar, linear separately in the left factor, the
corner parameter and the right factor parameter. -/
def cornerForm (Y : Step3Vector2 →ₗ[ℂ] Step3Matrix2)
    (R : Step3Vector2 →ₗ[ℂ] Step3Vector2) :
    Step3Vector2 →ₗ[ℂ] Step3Vector2 →ₗ[ℂ] Step3Vector2 →ₗ[ℂ] ℂ :=
  cornerTerm Y R 1 0 0 1 - cornerTerm Y R 1 0 1 0 -
    cornerTerm Y R 0 1 0 1 + cornerTerm Y R 0 1 1 0

theorem cornerForm_apply (Y : Step3Vector2 →ₗ[ℂ] Step3Matrix2)
    (R : Step3Vector2 →ₗ[ℂ] Step3Vector2) (u x v : Step3Vector2) :
    cornerForm Y R u x v = rotate u ⬝ᵥ (Y x).mulVec (rotate (R v)) := by
  simp [cornerForm, cornerTerm, rotate, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    LinearMap.comp_apply, LinearMap.proj_apply]
  change u 1 * (Y x 0 0 * R v 1) - u 1 * (Y x 0 1 * R v 0) -
    u 0 * (Y x 1 0 * R v 1) + u 0 * (Y x 1 1 * R v 0) = _
  ring

/-- Every line fixing the left factor contains a compatible block matrix. -/
theorem left_line_rank (u : Step3Vector2) (hu : u ≠ 0)
    (F : Step3Vector2 →ₗ[ℂ] Step3Matrix2) (hF : Function.Injective F)
    (hd : ∀ x, (F x).det = 0) (Y : Step3Vector2 →ₗ[ℂ] Step3Matrix2) :
    ∃ x : Step3Vector2, x ≠ 0 ∧
      (QuadFrameTransport.upperBlock (Matrix.vecMulVec u x) (F x) (Y x)).rank ≤ 2 := by
  rcases line_factor F hF hd with ⟨z, _hz, R, hR⟩ | ⟨w, hw, R, hR⟩
  · obtain ⟨x, hx, h⟩ := bilinear_zero (cornerForm Y R.toLinearMap u)
    have hr : R x ≠ 0 := fun hz ↦ hx (R.injective (hz.trans (map_zero R).symm))
    refine ⟨x, hx, ?_⟩
    rw [hR x]
    exact upperBlock_rank_le_two u x z (R x) hu hr (Y x)
      ((cornerForm_apply Y R.toLinearMap u x x).symm.trans h)
  · obtain ⟨x, hx, h⟩ := linear_zero ((cornerForm Y LinearMap.id u).flip w)
    change cornerForm Y LinearMap.id u x w = 0 at h
    rw [cornerForm_apply, LinearMap.id_apply] at h
    refine ⟨x, hx, ?_⟩
    rw [hR x]
    exact upperBlock_rank_le_two u x (R x) w hu hw (Y x) h

/-- Every line fixing the right factor also contains a compatible block
matrix. In the varying-kernel case the compatibility form is a cubic. -/
theorem right_line_rank (v : Step3Vector2)
    (F : Step3Vector2 →ₗ[ℂ] Step3Matrix2) (hF : Function.Injective F)
    (hd : ∀ x, (F x).det = 0) (Y : Step3Vector2 →ₗ[ℂ] Step3Matrix2) :
    ∃ x : Step3Vector2, x ≠ 0 ∧
      (QuadFrameTransport.upperBlock (Matrix.vecMulVec x v) (F x) (Y x)).rank ≤ 2 := by
  rcases line_factor F hF hd with ⟨z, _hz, R, hR⟩ | ⟨w, hw, R, hR⟩
  · obtain ⟨x, hx, h⟩ := trilinear_zero (cornerForm Y R.toLinearMap)
    have hr : R x ≠ 0 := fun hz ↦ hx (R.injective (hz.trans (map_zero R).symm))
    refine ⟨x, hx, ?_⟩
    rw [hR x]
    exact upperBlock_rank_le_two x v z (R x) hx hr (Y x)
      ((cornerForm_apply Y R.toLinearMap x x x).symm.trans h)
  · obtain ⟨x, hx, h⟩ := bilinear_zero
      ((cornerForm Y LinearMap.id).compr₂ (LinearMap.applyₗ w))
    change cornerForm Y LinearMap.id x x w = 0 at h
    rw [cornerForm_apply, LinearMap.id_apply] at h
    refine ⟨x, hx, ?_⟩
    rw [hR x]
    exact upperBlock_rank_le_two x v (R x) w hx hw (Y x) h

/-- Parametrization of a line in the first ruling. -/
def leftLine (u : Step3Vector2) : Step3Vector2 →ₗ[ℂ] Step3Matrix2 where
  toFun := Matrix.vecMulVec u
  map_add' _ _ := by ext i j; simp [Matrix.vecMulVec_apply, mul_add]
  map_smul' _ _ := by ext i j; simp [Matrix.vecMulVec_apply, mul_left_comm]

/-- Parametrization of a line in the second ruling. -/
def rightLine (v : Step3Vector2) : Step3Vector2 →ₗ[ℂ] Step3Matrix2 where
  toFun x := Matrix.vecMulVec x v
  map_add' _ _ := by ext i j; simp [Matrix.vecMulVec_apply, add_mul]
  map_smul' _ _ := by ext i j; simp [Matrix.vecMulVec_apply, mul_assoc]

theorem leftLine_injective (u : Step3Vector2) (hu : u ≠ 0) :
    Function.Injective (leftLine u) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  change u i ≠ 0 at hi
  intro x y h
  ext j
  exact mul_left_cancel₀ hi (congrFun (congrFun h i) j)

theorem rightLine_injective (v : Step3Vector2) (hv : v ≠ 0) :
    Function.Injective (rightLine v) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  intro x y h
  ext j
  exact mul_right_cancel₀ hi (congrFun (congrFun h j) i)

theorem leftLine_det (u x : Step3Vector2) : (leftLine u x).det = 0 := by
  change (Matrix.vecMulVec u x).det = 0
  simp only [Matrix.det_fin_two, Matrix.vecMulVec_apply]
  ring

theorem rightLine_det (v x : Step3Vector2) : (rightLine v x).det = 0 := by
  change (Matrix.vecMulVec x v).det = 0
  simp only [Matrix.det_fin_two, Matrix.vecMulVec_apply]
  ring

theorem similarity_rank (S : AssemblyMatrixˣ) (A : AssemblyMatrix) :
    (S.val * A * S.inv).rank = A.rank := by
  have hSinv : IsUnit S.inv.det := by
    have hmul := congrArg Matrix.det S.val_inv
    rw [Matrix.det_mul, Matrix.det_one] at hmul
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one hmul)
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hSinv,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnits_det_units S)]

/-- Exclusion of small slices upgrades the compatible rank bound to exactly
two, in the original similarity coordinates. -/
theorem point_rank (T : Tensor3 ℂ 4 4 4) (hsmall : ¬ AssemblySmallSlice T)
    (S : AssemblyMatrixˣ) (P Z : AssemblyVector ≃ₗ[ℂ] Step3Matrix2)
    (Y : AssemblyVector →ₗ[ℂ] Step3Matrix2)
    (hframe : ∀ c, assemblyCombination T c = S.val *
      QuadFrameTransport.upperBlock (P c) (Z c) (Y c) * S.inv)
    (L : Step3Vector2 →ₗ[ℂ] Step3Matrix2) (hL : Function.Injective L)
    (x : Step3Vector2) (hx : x ≠ 0)
    (hbound : (QuadFrameTransport.upperBlock (L x) (Z (P.symm (L x)))
      (Y (P.symm (L x)))).rank ≤ 2) :
    (assemblyCombination T (P.symm (L x))).rank = 2 := by
  have hc : P.symm (L x) ≠ 0 := by
    intro hz
    have hz' : L x = 0 := by
      simpa only [P.apply_symm_apply, map_zero] using congrArg P hz
    exact hx (hL (hz'.trans (map_zero L).symm))
  have hle : (assemblyCombination T (P.symm (L x))).rank ≤ 2 := by
    rw [hframe, similarity_rank]
    simpa only [P.apply_symm_apply] using hbound
  have hnot : ¬ (assemblyCombination T (P.symm (L x))).rank ≤ 1 := by
    intro h
    exact hsmall ⟨0, P.symm (L x), hc, h⟩
  omega

end Maxrank444.QuadInvariantFourRulingPoints

namespace Maxrank444

open QuadInvariantFourRulingPoints

/-- On the smooth quadric, both rulings have rank-two points. Four such
points force a pair with invertible sum. -/
theorem gap_step3QuadraticInvariantFourRulingPoints :
    Gap_Step3QuadraticInvariantFourRulingPoints := by
  intro T Q hT hQ hfour hinv
  obtain ⟨S, P, Z, Y, R, _hRsym, _hRrank, hd, hframe, hdet⟩ :=
    normalized_frame T Q hT hQ hfour hinv
  have transport (L : Step3Vector2 →ₗ[ℂ] Step3Matrix2)
      (hdL : ∀ x, (L x).det = 0) :
      ∀ x, (Z (P.symm (L x))).det = 0 := by
    intro x
    calc
      (Z (P.symm (L x))).det = (P (P.symm (L x))).det :=
        (hd (P.symm (L x))).2.trans (hd (P.symm (L x))).1.symm
      _ = 0 := by rw [P.apply_symm_apply, hdL x]
  apply pair_of_ruling_points T P hdet
  · intro u hu
    let L := leftLine u
    let C := P.symm.toLinearMap.comp L
    let F := Z.toLinearMap.comp C
    let B := Y.comp C
    have hL : Function.Injective L := leftLine_injective u hu
    have hF : Function.Injective F := Z.injective.comp (P.symm.injective.comp hL)
    have hdF : ∀ x, (F x).det = 0 := transport L (leftLine_det u)
    obtain ⟨x, hx, hb⟩ := left_line_rank u hu F hF hdF B
    exact ⟨x, hx, point_rank T hT.2.1 S P Z Y hframe L hL x hx hb⟩
  · intro v hv
    let L := rightLine v
    let C := P.symm.toLinearMap.comp L
    let F := Z.toLinearMap.comp C
    let B := Y.comp C
    have hL : Function.Injective L := rightLine_injective v hv
    have hF : Function.Injective F := Z.injective.comp (P.symm.injective.comp hL)
    have hdF : ∀ x, (F x).det = 0 := transport L (rightLine_det v)
    obtain ⟨x, hx, hb⟩ := right_line_rank v F hF hdF B
    exact ⟨x, hx, point_rank T hT.2.1 S P Z Y hframe L hL x hx hb⟩

end Maxrank444
