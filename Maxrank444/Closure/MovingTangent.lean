module

public import Maxrank444.Closure.MovingQuadratic

/-!
# Determinant tangents in the moving quadratic case

The adjugate argument in §2.3 of `docs/research/step3_final_closure.md`,
checked in §2 of `docs/research/step3_audit.md`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.MovingTangent

open scoped BigOperators

/-- The affine pencil, with an exact polynomial parameter. -/
def pencil (B A : AssemblyMatrix) : Matrix (Fin 4) (Fin 4) (Polynomial ℂ) :=
  fun i j ↦ Polynomial.C (B i j) + Polynomial.X * Polynomial.C (A i j)

private lemma det_updateRow_eq_sum_adjugate {n : Type*} [Fintype n] [DecidableEq n]
    (B A : Matrix n n ℂ) (k : n) :
    (B.updateRow k (A k)).det = ∑ j, A k j * B.adjugate j k := by
  have hsum : ∀ s : Finset n,
      (B.updateRow k (∑ j ∈ s, A k j • Pi.single j (1 : ℂ))).det =
        ∑ j ∈ s, A k j * B.adjugate j k := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Matrix.det_eq_zero_of_row_eq_zero k (fun j ↦ by rw [Matrix.updateRow_self]; rfl)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
        ← Matrix.adjugate_apply, ih, Finset.sum_insert ha]
  have hrow : A k = ∑ j, A k j • Pi.single j (1 : ℂ) := by
    ext j; simp [Pi.single_apply]
  conv_lhs => rw [hrow]
  exact hsum Finset.univ

/-- Jacobi's determinant derivative at a possibly singular member, in
linear-coefficient form. No inverse of the member is used. -/
theorem first_coefficient (B A : AssemblyMatrix) :
    (pencil B A).det.coeff 1 = ∑ i, ∑ j, A i j * B.adjugate j i := by
  let M (k : ℕ) : Matrix (Fin 4) (Fin 4) (Polynomial ℂ) :=
    fun i j ↦ if i.val < k then Polynomial.C (B i j) + Polynomial.X * Polynomial.C (A i j)
      else Polynomial.C (B i j)
  have hstep (k : Fin 4) :
      (M (k.val + 1)).det.coeff 1 = (M k.val).det.coeff 1 + ∑ j, A k j * B.adjugate j k := by
    have hupd : M (k.val + 1) =
        (M k.val).updateRow k ((fun j ↦ Polynomial.C (B k j)) +
          (Polynomial.X : Polynomial ℂ) • (fun j ↦ Polynomial.C (A k j))) := by
      funext i
      by_cases hik : i = k
      · subst hik; rw [Matrix.updateRow_self]; funext j; simp [M]
      · rw [Matrix.updateRow_ne hik]; funext j
        have : (i.val < k.val + 1) ↔ (i.val < k.val) := by
          have : i.val ≠ k.val := fun h ↦ hik (Fin.ext h)
          omega
        simp [M, this]
    have hbase : (M k.val).updateRow k (fun j ↦ Polynomial.C (B k j)) = M k.val := by
      funext i
      by_cases hik : i = k
      · subst hik; rw [Matrix.updateRow_self]; funext j; simp [M]
      · rw [Matrix.updateRow_ne hik]
    have heval0 : (Polynomial.evalRingHom (0 : ℂ)).mapMatrix
        ((M k.val).updateRow k (fun j ↦ Polynomial.C (A k j))) = B.updateRow k (A k) := by
      funext i
      by_cases hik : i = k
      · subst hik
        funext j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
        rw [Matrix.updateRow_self, Matrix.updateRow_self]
        simp
      · funext j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
        rw [Matrix.updateRow_ne hik, Matrix.updateRow_ne hik]
        dsimp only [M]
        split_ifs <;> simp
    rw [hupd, Matrix.det_updateRow_add, hbase, Matrix.det_updateRow_smul,
      Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero]
    congr 1
    change (Polynomial.evalRingHom (0 : ℂ))
      ((M k.val).updateRow k (fun j ↦ Polynomial.C (A k j))).det = _
    rw [RingHom.map_det, heval0, det_updateRow_eq_sum_adjugate]
  have h0 : (M 0).det.coeff 1 = 0 := by
    have hM0 : M 0 = Polynomial.C.mapMatrix B := by funext i j; simp [M]
    rw [hM0, ← RingHom.map_det, Polynomial.coeff_C]; simp
  have h4 : M 4 = pencil B A := by funext i j; simp [M, pencil, i.isLt]
  have h43 : (M 4).det.coeff 1 = (M 3).det.coeff 1 + ∑ j, A 3 j * B.adjugate j 3 := hstep 3
  have h32 : (M 3).det.coeff 1 = (M 2).det.coeff 1 + ∑ j, A 2 j * B.adjugate j 2 := hstep 2
  have h21 : (M 2).det.coeff 1 = (M 1).det.coeff 1 + ∑ j, A 1 j * B.adjugate j 1 := hstep 1
  have h10 : (M 1).det.coeff 1 = (M 0).det.coeff 1 + ∑ j, A 0 j * B.adjugate j 0 := hstep 0
  rw [← h4, Fin.sum_univ_four, h43, h32, h21, h10, h0, zero_add]

/-- Evaluation recovers the original matrix pencil. -/
theorem eval_pencil (B A : AssemblyMatrix) (t : ℂ) :
    (Polynomial.evalRingHom t).mapMatrix (pencil B A) = B + t • A := by
  ext i j
  change (Polynomial.C (B i j) + Polynomial.X * Polynomial.C (A i j)).eval t =
    B i j + t * A i j
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]

theorem constant_coefficient (B A : AssemblyMatrix) :
    (pencil B A).det.coeff 0 = B.det := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  change (Polynomial.evalRingHom 0) (pencil B A).det = _
  rw [RingHom.map_det, eval_pencil]
  simp

/-- The derivative and linear-coefficient formulations agree exactly. -/
theorem derivative_at_zero (B A : AssemblyMatrix) :
    (pencil B A).det.derivative.eval 0 = ∑ i, ∑ j, A i j * B.adjugate j i := by
  simpa only [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative,
    zero_add, Nat.cast_zero, Nat.cast_one, mul_one] using first_coefficient B A

theorem combination_add_smul (T : Tensor3 ℂ 4 4 4) (c d : AssemblyVector) (s t : ℂ) :
    assemblyCombination T (s • c + t • d) =
      s • assemblyCombination T c + t • assemblyCombination T d := by
  simp [assemblyCombination, add_smul, Finset.sum_add_distrib,
    Finset.smul_sum, smul_smul]

theorem quadratic_line (Q : AssemblyMatrix) (c d : AssemblyVector) (t : ℂ) :
    (c + t • d) ⬝ᵥ Q.mulVec (c + t • d) = c ⬝ᵥ Q.mulVec c +
      t * (c ⬝ᵥ Q.mulVec d + d ⬝ᵥ Q.mulVec c) + t ^ 2 * (d ⬝ᵥ Q.mulVec d) := by
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct,
    dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- The pointwise determinant-square identity gives a polynomial square on
every affine coefficient line, with its square root written explicitly. -/
theorem determinant_pencil_square (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hQ : Step3Quadratic T Q) (c d : AssemblyVector) :
    IsSquare (pencil (assemblyCombination T c) (assemblyCombination T d)).det := by
  let q : Polynomial ℂ := Polynomial.C (c ⬝ᵥ Q.mulVec c) +
    Polynomial.X * Polynomial.C (c ⬝ᵥ Q.mulVec d + d ⬝ᵥ Q.mulVec c) +
      Polynomial.X ^ 2 * Polynomial.C (d ⬝ᵥ Q.mulVec d)
  refine ⟨q, ?_⟩
  apply Polynomial.funext
  intro t
  change (Polynomial.evalRingHom t)
    (pencil (assemblyCombination T c) (assemblyCombination T d)).det = (q * q).eval t
  rw [RingHom.map_det, eval_pencil,
    ← show assemblyCombination T (c + t • d) =
        assemblyCombination T c + t • assemblyCombination T d by
      simpa using combination_add_smul T c d 1 t,
    hQ.2.2, quadratic_line]
  simp only [q, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  ring

/-- The derivative of a square is zero at any zero of the square. -/
theorem square_first_coefficient (p : Polynomial ℂ) (hp : IsSquare p)
    (h0 : p.coeff 0 = 0) : p.coeff 1 = 0 := by
  obtain ⟨q, rfl⟩ := hp
  have hq : q.coeff 0 = 0 := mul_self_eq_zero.mp (by simpa using h0)
  simp [Polynomial.mul_coeff_one, hq]

/-- Every slice direction has zero determinant derivative at a singular
member of a quadratic-square slice space. -/
theorem adjugate_tangent (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hQ : Step3Quadratic T Q) (b : AssemblyVector)
    (hb : (assemblyCombination T b).det = 0) (c : AssemblyVector) :
    (∑ i, ∑ j, assemblyCombination T c i j *
      (assemblyCombination T b).adjugate j i) = 0 := by
  rw [← first_coefficient]
  exact square_first_coefficient _ (determinant_pencil_square T Q hQ b c)
    ((constant_coefficient _ _).trans hb)

/-- A rank-three member is singular. -/
theorem det_zero_of_rank_three (B : AssemblyMatrix) (hB : B.rank = 3) : B.det = 0 := by
  by_contra hn
  have hr := Matrix.rank_of_det_ne_zero hn
  rw [hB] at hr
  norm_num at hr

/-- The adjugate is a nonzero scalar times the outer product of any chosen
nonzero right and left null vectors. This fixes the normalization explicitly. -/
theorem adjugate_factorization (B : AssemblyMatrix) (hB : B.rank = 3)
    (e ρ : AssemblyVector) (he : e ≠ 0) (hρ : ρ ≠ 0)
    (hBe : B.mulVec e = 0) (hρB : Matrix.vecMul ρ B = 0) :
    ∃ a : ℂ, a ≠ 0 ∧ B.adjugate = a • Matrix.vecMulVec e ρ := by
  classical
  have hd := det_zero_of_rank_three B hB
  have hne := KernelBasePoint.adjugate_ne_zero_of_rank_three B hB
  have hmul : B * B.adjugate = 0 := by rw [Matrix.mul_adjugate, hd, zero_smul]
  have hmul' : B.adjugate * B = 0 := by rw [Matrix.adjugate_mul, hd, zero_smul]
  have hle : B.adjugate.rank ≤ 1 := by
    have hr := Matrix.rank_add_rank_le_card_of_mul_eq_zero hmul
    rw [hB] at hr
    norm_num at hr
    omega
  obtain ⟨v, w, hvw⟩ := exists_outerProduct_of_matrix_rank_le_one B.adjugate hle
  change B.adjugate = Matrix.vecMulVec v w at hvw
  have hv : v ≠ 0 := by
    intro hz
    exact hne (by simp [hvw, hz])
  have hw : w ≠ 0 := by
    intro hz
    exact hne (by simp [hvw, hz])
  have hBv : B.mulVec v = 0 := by
    rw [hvw, Matrix.mul_vecMulVec, Matrix.vecMulVec_eq_zero] at hmul
    exact hmul.resolve_right hw
  have hwB : Matrix.vecMul w B = 0 := by
    rw [hvw, Matrix.vecMulVec_mul, Matrix.vecMulVec_eq_zero] at hmul'
    exact hmul'.resolve_left hv
  have hvspan : v ∈ Submodule.span ℂ {e} := by
    rw [← KernelBasePoint.rank_three_kernel_span B hB e he hBe]
    exact hBv
  have hwspan : w ∈ Submodule.span ℂ {ρ} := by
    rw [← KernelBasePoint.rank_three_kernel_span B.transpose
      (by simpa only [Matrix.rank_transpose] using hB) ρ hρ
      (by simpa only [Matrix.mulVec_transpose] using hρB)]
    simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose] using hwB
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hvspan
  obtain ⟨β, hβ⟩ := Submodule.mem_span_singleton.mp hwspan
  have hfac : B.adjugate = (α * β) • Matrix.vecMulVec e ρ := by
    rw [hvw, ← hα, ← hβ]
    ext i j
    simp only [Matrix.vecMulVec_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  refine ⟨α * β, ?_, hfac⟩
  intro hz
  exact hne (by rw [hfac, hz, zero_smul])

/-- Contracting the factored adjugate is precisely the left/right pairing. -/
theorem outer_contraction (A : AssemblyMatrix) (e ρ : AssemblyVector) (a : ℂ) :
    (∑ i, ∑ j, A i j * (a • Matrix.vecMulVec e ρ) j i) =
      a * (ρ ⬝ᵥ A.mulVec e) := by
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The rank-two-block tangent identity: at any rank-three singular member
of the quadratic-square family, every slice pairs its left and right null
vectors to zero. The vectors may have arbitrary nonzero normalizations. -/
theorem null_pairing_zero (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hQ : Step3Quadratic T Q) (b : AssemblyVector)
    (hb : (assemblyCombination T b).rank = 3)
    (e ρ : AssemblyVector) (he : e ≠ 0) (hρ : ρ ≠ 0)
    (hBe : (assemblyCombination T b).mulVec e = 0)
    (hρB : Matrix.vecMul ρ (assemblyCombination T b) = 0) :
    ∀ c, ρ ⬝ᵥ (assemblyCombination T c).mulVec e = 0 := by
  obtain ⟨a, ha, hfac⟩ := adjugate_factorization _ hb e ρ he hρ hBe hρB
  intro c
  have hz := adjugate_tangent T Q hQ b (det_zero_of_rank_three _ hb) c
  rw [hfac, outer_contraction] at hz
  exact (mul_eq_zero.mp hz).resolve_left ha

/-- On a normalized slice space the identity direction also pairs the null
vectors to zero. -/
theorem null_vectors_orthogonal (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : T 0 = 1) (hQ : Step3Quadratic T Q) (b : AssemblyVector)
    (hb : (assemblyCombination T b).rank = 3)
    (e ρ : AssemblyVector) (he : e ≠ 0) (hρ : ρ ≠ 0)
    (hBe : (assemblyCombination T b).mulVec e = 0)
    (hρB : Matrix.vecMul ρ (assemblyCombination T b) = 0) : ρ ⬝ᵥ e = 0 := by
  simpa [assemblyCombination, Pi.single_apply, hT] using
    null_pairing_zero T Q hQ b hb e ρ he hρ hBe hρB (Pi.single 0 1)

/-- The determinant-square hypothesis discharges the tangent premise in
the same-root exclusion of §2.3. The generalized block vector cannot survive. -/
theorem same_root_excluded_of_quadratic (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : AssemblyStanding T) (hQ : Step3Quadratic T Q) (b : AssemblyVector)
    (hb : (assemblyCombination T b).rank = 3)
    (e u ρ : AssemblyVector) (he : e ≠ 0) (hρ : ρ ≠ 0)
    (hBe : (assemblyCombination T b).mulVec e = 0)
    (hρB : Matrix.vecMul ρ (assemblyCombination T b) = 0)
    (hρu : ρ ⬝ᵥ u ≠ 0)
    (hinc : ∀ c, (assemblyCombination T c).mulVec e ∈ Submodule.span ℂ {e, u}) :
    False := by
  exact MovingQuadratic.same_root_excluded T hT e u ρ he
    (null_vectors_orthogonal T Q hT.1 hQ b hb e ρ he hρ hBe hρB) hρu hinc
    (null_pairing_zero T Q hQ b hb e ρ he hρ hBe hρB)

/-- The tangent premise in the two-block invariant-plane criterion follows
from the determinant square. The row and lifted-column constraints remain
the explicit linear-algebra input from equation (3). -/
theorem invariantPlane_of_quadratic_and_row_constraint
    (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix) (hT : T 0 = 1)
    (hQ : Step3Quadratic T Q) (b : AssemblyVector)
    (hb : (assemblyCombination T b).rank = 3)
    (e f ρ η : AssemblyVector) (hli : LinearIndependent ℂ ![e, f]) (hρ : ρ ≠ 0)
    (hBe : (assemblyCombination T b).mulVec e = 0)
    (hρB : Matrix.vecMul ρ (assemblyCombination T b) = 0)
    (hηe : η ⬝ᵥ e = 0)
    (hplane : ∀ x, ρ ⬝ᵥ x = 0 → η ⬝ᵥ x = 0 → x ∈ Submodule.span ℂ {e, f})
    (hrow : ∀ c, Matrix.vecMul η (assemblyCombination T c) ∈ Submodule.span ℂ {ρ, η})
    (hf : ∀ c, (assemblyCombination T c).mulVec f ∈ Submodule.span ℂ {e, f}) :
    Step3InvariantPlane T := by
  have he : e ≠ 0 := by simpa using hli.ne_zero 0
  exact MovingQuadratic.invariantPlane_of_tangent_and_row_constraint T e f ρ η hli
    (null_vectors_orthogonal T Q hT hQ b hb e ρ he hρ hBe hρB) hηe hplane hrow
    (null_pairing_zero T Q hQ b hb e ρ he hρ hBe hρB) hf

end Maxrank444.MovingTangent
