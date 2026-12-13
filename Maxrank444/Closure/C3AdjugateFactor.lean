module

public import Maxrank444.Closure.C3RankThree

/-!
# Prescribed null vectors in the rank-three adjugate

The rank-three assertion in §6 of `docs/research/step2_c2c3_proof.md`,
also checked in `step2_audit.md`: the adjugate is a nonzero multiple of
the outer product of the prescribed right and left null vectors.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3AdjugateFactor

open scoped BigOperators
open UpperBound.Step2Cyclic

/-- A nonzero null vector spans the kernel of a rank-three operator. -/
theorem kernel_span {K : Type*} [Field K]
    (G : Matrix (Fin 4) (Fin 4) K) (hG : G.rank = 3)
    (x : Fin 4 → K) (hx : x ≠ 0) (hGx : G.mulVec x = 0) :
    LinearMap.ker G.mulVecLin = Submodule.span K {x} := by
  exact eq_span_singleton_of_mem_of_finrank_eq_one
    (Nat.add_left_cancel (show 3 + Module.finrank K G.mulVecLin.ker = 3 + 1 from
      by simpa only [hG, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
        (show G.rank + Module.finrank K G.mulVecLin.ker =
          Module.finrank K (Fin 4 → K) from
          G.mulVecLin.finrank_range_add_finrank_ker))) hGx hx

/-- The rank-three normal form has a unit cofactor. This is the nonvanishing
step in `QuadNullComplement.rank_three_adjugate_factors`, using only lemmas
already available through `C3RankThree`. -/
theorem adjugate_ne_zero (G : AssemblyMatrix) (hG : G.rank = 3) :
    G.adjugate ≠ 0 := by
  exact fun hz ↦
    let ⟨L, W, _, _, hn⟩ := exists_rankThree_normal_form443 G hG
    let D : AssemblyMatrix := Matrix.diagonal (Fin.lastCases 0 (fun _ : Fin 3 ↦ 1))
    let hm : D.submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove =
        (1 : Matrix (Fin 3) (Fin 3) ℂ) :=
      Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
    let he : (L * G * W).adjugate = 0 := by
      simp only [Matrix.adjugate_mul_distrib, hz, Matrix.zero_mul, Matrix.mul_zero]
    let he' : (1 : ℂ) = 0 := by
      simpa [hn, show Matrix.diagonal (Fin.lastCases 0 (fun _ : Fin 3 ↦ (1 : ℂ))) =
          D from rfl, Matrix.adjugate_fin_succ_eq_det_submatrix, hm, Matrix.det_one,
        Matrix.zero_apply] using congrArg (fun B : AssemblyMatrix ↦ B 3 3) he
    one_ne_zero he'

/-- Align the two adjugate factors with specified nonzero null vectors.
The scalar is nonzero because a rank-three matrix has a nonzero cofactor. -/
theorem rank_three_adjugate_factors (G : AssemblyMatrix) (hG : G.rank = 3)
    (x d : AssemblyVector) (hx : x ≠ 0) (hd : d ≠ 0)
    (hGx : G.mulVec x = 0) (hdG : Matrix.vecMul d G = 0) :
    ∃ c : ℂ, c ≠ 0 ∧ G.adjugate = c • Matrix.vecMulVec x d := by
  exact
    let hdet : G.det = 0 := Classical.byContradiction fun hn ↦ by
      simpa [hG] using Matrix.rank_of_det_ne_zero hn
    let hmul : G * G.adjugate = 0 := by rw [Matrix.mul_adjugate, hdet, zero_smul]
    let hmul' : G.adjugate * G = 0 := by rw [Matrix.adjugate_mul, hdet, zero_smul]
    let hle : G.adjugate.rank ≤ 1 := Nat.le_of_add_le_add_left
      (show 3 + G.adjugate.rank ≤ 3 + 1 from by
        simpa only [hG, Fintype.card_fin] using
          Matrix.rank_add_rank_le_card_of_mul_eq_zero hmul)
    let ⟨e, l, hel⟩ := exists_outerProduct_of_matrix_rank_le_one G.adjugate hle
    let hfac : G.adjugate = Matrix.vecMulVec e l := hel
    let hne := adjugate_ne_zero G hG
    let he : e ≠ 0 := fun hz ↦ hne (by simp [hfac, hz])
    let hl : l ≠ 0 := fun hz ↦ hne (by simp [hfac, hz])
    let hGe : G.mulVec e = 0 :=
      (Matrix.vecMulVec_eq_zero.mp (show Matrix.vecMulVec (G.mulVec e) l = 0 from by
        simpa only [hfac, Matrix.mul_vecMulVec] using hmul)).resolve_right hl
    let hlG : Matrix.vecMul l G = 0 :=
      (Matrix.vecMulVec_eq_zero.mp (show Matrix.vecMulVec e (Matrix.vecMul l G) = 0 from by
        simpa only [hfac, Matrix.vecMulVec_mul] using hmul')).resolve_left he
    let hes : e ∈ Submodule.span ℂ {x} :=
      kernel_span G hG x hx hGx ▸ (show e ∈ G.mulVecLin.ker from hGe)
    let hls : l ∈ Submodule.span ℂ {d} :=
      kernel_span G.transpose (by simpa only [Matrix.rank_transpose] using hG) d hd
        (by simpa only [Matrix.mulVec_transpose] using hdG) ▸
        (show l ∈ G.transpose.mulVecLin.ker from by
          simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
            using hlG)
    let ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hes
    let ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hls
    let hfactor : G.adjugate = (a * b) • Matrix.vecMulVec x d :=
      hfac.trans ((congrArg₂ Matrix.vecMulVec ha.symm hb.symm).trans
        (Matrix.ext fun i j ↦ by
          simp [Matrix.vecMulVec_apply, Matrix.smul_apply, mul_left_comm, mul_comm]))
    ⟨a * b, fun hz ↦ hne (hfactor.trans (by simp only [hz, zero_smul])), hfactor⟩

/-- The Frobenius dual of a nonzero coordinate vector is nonzero, even for
quartics with repeated roots. This uses the triangular coordinate formula. -/
theorem dualVec_ne_zero {K : Type*} [Field K] (c x : Fin 4 → K) (hx : x ≠ 0) :
    dualVec c x ≠ 0 := by
  exact fun hz ↦
    let h3 : x 3 = 0 := by simpa [dualVec] using congrFun hz 0
    let h2 : x 2 = 0 := by simpa [dualVec, h3] using congrFun hz 1
    let h1 : x 1 = 0 := by simpa [dualVec, h3, h2] using congrFun hz 2
    let h0 : x 0 = 0 := by simpa [dualVec, h3, h2, h1] using congrFun hz 3
    hx (funext fun i ↦ by fin_cases i <;> assumption)

/-- Supply both `hG` and `hc` of the rank-three collision exclusion from rank
and the two prescribed kernel equations. -/
theorem cyclic_adjugate_factors (m : Polynomial ℂ) (x : AssemblyVector)
    (G : AssemblyMatrix) (hrank : G.rank = 3) (hx : x ≠ 0)
    (hright : G.mulVec x = 0)
    (hleft : G.transpose.mulVec (dualVec (fun i ↦ m.coeff i) x) = 0) :
    ∃ c : ℂ, c ≠ 0 ∧
      G.adjugate = c • Matrix.vecMulVec x (dualVec (fun i ↦ m.coeff i) x) :=
  rank_three_adjugate_factors G hrank x _ hx (dualVec_ne_zero _ x hx) hright
    (by simpa only [Matrix.mulVec_transpose] using hleft)

/-- The terminal rank-three exclusion with the adjugate hypotheses discharged. -/
theorem cyclic_leading_collision_exclusion_of_rank_three (m : Polynomial ℂ)
    (x : AssemblyVector) (G : AssemblyMatrix) (hrank : G.rank = 3) (hx : x ≠ 0)
    (hright : G.mulVec x = 0)
    (hleft : G.transpose.mulVec (dualVec (fun i ↦ m.coeff i) x) = 0)
    (hF : Squarefree (C3RankThree.cyclicNumerator m x))
    (ρ : MvPolynomial (Fin 4) ℂ) (hρ : MvPolynomial.constantCoeff ρ = 0) :
    ¬ (Polynomial.X - Polynomial.C ρ) ^ 2 ∣
      (C3RankThree.universalMultiplier m *
        (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 4) ℂ).mapMatrix G).charpoly.divX :=
  let ⟨c, hc, hG⟩ := cyclic_adjugate_factors m x G hrank hx hright hleft
  C3RankThree.cyclic_leading_collision_exclusion m x G c hc hG hF ρ hρ

/-- For a companion generator, the skew-kernel condition on the original
operator gives the prescribed left kernel of its canonical difference.
No simple-spectrum or separability hypothesis is needed. -/
theorem companion_difference_left_kernel (m : Polynomial ℂ) (A : AssemblyMatrix)
    (x : AssemblyVector) (hx : AssemblyCyclicVector (companion m) x)
    (hAx : A.transpose.mulVec (dualVec (fun i ↦ m.coeff i) x) =
      dualVec (fun i ↦ m.coeff i) (A.mulVec x)) :
    (Step2Closure.cyclicDifference (companion m) A x).transpose.mulVec
      (dualVec (fun i ↦ m.coeff i) x) = 0 := by
  exact
    let ω : AssemblyMatrix :=
      !![0, 0, 0, 1;
         0, 0, 1, -m.coeff 3;
         0, 1, -m.coeff 3, m.coeff 3 ^ 2 - m.coeff 2;
         1, -m.coeff 3, m.coeff 3 ^ 2 - m.coeff 2,
           -m.coeff 3 ^ 3 + 2 * m.coeff 3 * m.coeff 2 - m.coeff 1]
    let hω (y : AssemblyVector) : ω.mulVec y = dualVec (fun i ↦ m.coeff i) y :=
      funext fun i ↦ by
        fin_cases i <;>
          simp [ω, dualVec, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
    let hself : ω * companion m = (companion m).transpose * ω :=
      Matrix.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;>
          simp [ω, companion, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
    let hkernel : (assemblySkewFor ω A).mulVec x = 0 := by
      simp only [assemblySkewFor, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
        hω, hAx, sub_self]
    show (Step2Closure.cyclicDifference (companion m) A x).transpose.mulVec
      (dualVec (fun i ↦ m.coeff i) x) = 0 from by
        simpa only [hω] using C3RankReduction.difference_left_kernel
          (companion m) ω A x hx hself hkernel

/-- The adjugate factorization for the actual companion cyclic difference.
Cyclicity supplies the nonzero right null vector, and the skew-kernel
condition supplies its Frobenius dual as the left null vector. -/
theorem companion_difference_adjugate_factors (m : Polynomial ℂ) (A : AssemblyMatrix)
    (x : AssemblyVector) (hx : AssemblyCyclicVector (companion m) x)
    (hAx : A.transpose.mulVec (dualVec (fun i ↦ m.coeff i) x) =
      dualVec (fun i ↦ m.coeff i) (A.mulVec x))
    (hrank : (Step2Closure.cyclicDifference (companion m) A x).rank = 3) :
    ∃ c : ℂ, c ≠ 0 ∧
      (Step2Closure.cyclicDifference (companion m) A x).adjugate =
        c • Matrix.vecMulVec x (dualVec (fun i ↦ m.coeff i) x) :=
  cyclic_adjugate_factors m x _ hrank
    (by simpa only [Fin.val_zero, pow_zero, Matrix.one_mulVec] using hx.ne_zero (0 : Fin 4))
    (C3RankReduction.difference_kernel (companion m) A x hx)
    (companion_difference_left_kernel m A x hx hAx)

/-- Apply the rank-three exclusion directly to the companion cyclic
difference. Only squarefreeness of the numerator and the proposed repeated
root remain to be supplied by the other parts of §6. -/
theorem companion_difference_collision_exclusion (m : Polynomial ℂ) (A : AssemblyMatrix)
    (x : AssemblyVector) (hx : AssemblyCyclicVector (companion m) x)
    (hAx : A.transpose.mulVec (dualVec (fun i ↦ m.coeff i) x) =
      dualVec (fun i ↦ m.coeff i) (A.mulVec x))
    (hrank : (Step2Closure.cyclicDifference (companion m) A x).rank = 3)
    (hF : Squarefree (C3RankThree.cyclicNumerator m x))
    (ρ : MvPolynomial (Fin 4) ℂ) (hρ : MvPolynomial.constantCoeff ρ = 0) :
    ¬ (Polynomial.X - Polynomial.C ρ) ^ 2 ∣
      (C3RankThree.universalMultiplier m *
        (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 4) ℂ).mapMatrix
          (Step2Closure.cyclicDifference (companion m) A x)).charpoly.divX :=
  let ⟨c, hc, hG⟩ := companion_difference_adjugate_factors m A x hx hAx hrank
  C3RankThree.cyclic_leading_collision_exclusion m x _ c hc hG hF ρ hρ

end Maxrank444.C3AdjugateFactor
