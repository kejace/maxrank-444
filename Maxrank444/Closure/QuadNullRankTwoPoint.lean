module

public import Maxrank444.Closure.QuadNullFourRulingReduction
public import Maxrank444.Closure.QuadNullThreeVertex
public import Mathlib.LinearAlgebra.Matrix.Polynomial

/-!
# Rank-two points on lines with fixed left and right kernels

The first paragraph of Step 3, §4.2 of `docs/research/step3_final_closure.md`.
All rank drops are obtained from exact cubic determinants over `ℂ`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.QuadNullRankTwoPoint

open scoped BigOperators
open Polynomial

/-- Inserting a zero coordinate identifies a deleted-column product. -/
theorem mulVec_insert_zero (A : AssemblyMatrix) (j : Fin 4)
    (x : Fin 3 → ℂ) (r : Fin 4) :
    A.mulVec (j.insertNth 0 x) r =
      ∑ k : Fin 3, A r (j.succAbove k) * x k := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Fin.sum_univ_succAbove _ j]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mul_zero, zero_add]

/-- With prescribed nonzero left and right null coordinates, one minor
detects every rank-three matrix having those null vectors. -/
theorem minor_ne_zero_of_rank_three (A : AssemblyMatrix) (hA : A.rank = 3)
    (e l : AssemblyVector) (i j : Fin 4) (hej : e j ≠ 0) (hli : l i ≠ 0)
    (hAe : A.mulVec e = 0) (hlA : Matrix.vecMul l A = 0) :
    (A.submatrix i.succAbove j.succAbove).det ≠ 0 := by
  intro hd
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  let x : AssemblyVector := j.insertNth 0 v
  have hrows (k : Fin 3) : A.mulVec x (i.succAbove k) = 0 := by
    rw [show x = j.insertNth 0 v from rfl, mulVec_insert_zero]
    simpa only [Matrix.mulVec, dotProduct,
      Matrix.submatrix_apply, Pi.zero_apply] using congrFun hv k
  have hi : A.mulVec x i = 0 := by
    have hdot : l ⬝ᵥ A.mulVec x = 0 := by
      rw [Matrix.dotProduct_mulVec, hlA, zero_dotProduct]
    rw [dotProduct, Fin.sum_univ_succAbove _ i] at hdot
    simp only [hrows, mul_zero, Finset.sum_const_zero, add_zero] at hdot
    exact (mul_eq_zero.mp hdot).resolve_left hli
  have hx : A.mulVec x = 0 := by
    ext r
    exact Fin.succAboveCases i hi hrows r
  have hd := A.mulVecLin.finrank_range_add_finrank_ker
  change A.rank + Module.finrank ℂ (LinearMap.ker A.mulVecLin) =
    Module.finrank ℂ AssemblyVector at hd
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hA] at hd
  have he : e ≠ 0 := fun hz ↦ hej (congrFun hz j)
  have hdim : Module.finrank ℂ (LinearMap.ker A.mulVecLin) = 1 := by omega
  have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hdim
    (show e ∈ LinearMap.ker A.mulVecLin from hAe) he
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
    (hspan ▸ (show x ∈ LinearMap.ker A.mulVecLin from hx))
  have ha0 : a = 0 := by
    have hj := congrFun ha j
    simp only [Pi.smul_apply, smul_eq_mul, x, Fin.insertNth_apply_same] at hj
    exact (mul_eq_zero.mp hj).resolve_right hej
  have hx0 : x = 0 := by simpa only [ha0, zero_smul] using ha.symm
  apply hv0
  ext k
  simpa only [x, Fin.insertNth_apply_succAbove, Pi.zero_apply] using
    congrFun hx0 (j.succAbove k)

/-- A pencil with invertible leading three-by-three matrix has a singular
member: its determinant has a nonzero cubic coefficient. -/
theorem cubic_minor_root (A B : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.det ≠ 0) :
    ∃ t : ℂ, (B + t • A).det = 0 := by
  let P : Matrix (Fin 3) (Fin 3) ℂ[X] := (X : ℂ[X]) • A.map C + B.map C
  have hc : P.det.coeff 3 ≠ 0 := by
    simpa only [P, ← Polynomial.coeff_det_X_add_C_card A B, Fintype.card_fin] using hA
  have hd : P.det.natDegree ≠ 0 := by
    intro hz
    exact hc (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root P.det
    (Polynomial.degree_ne_of_natDegree_ne hd)
  have heval : (evalRingHom t).mapMatrix P = B + t • A := by
    ext i j
    simp only [P, RingHom.mapMatrix_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul, coe_evalRingHom, eval_add, eval_mul, eval_X,
      eval_C, add_comm]
  refine ⟨t, ?_⟩
  rw [← heval, ← (evalRingHom t).map_det]
  exact ht

/-- Fixed nonzero left and right null vectors reduce the rank-drop problem
to one cubic minor. The affine chart includes a rank-three leading member. -/
theorem rank_drop_of_fixed_nulls (A B : AssemblyMatrix) (hA : A.rank = 3)
    (e l : AssemblyVector) (he : e ≠ 0) (hl : l ≠ 0)
    (hAe : A.mulVec e = 0) (hlA : Matrix.vecMul l A = 0)
    (hBe : B.mulVec e = 0) (hlB : Matrix.vecMul l B = 0) :
    ∃ t : ℂ, (B + t • A).rank ≤ 2 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp he
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hl
  have hm := minor_ne_zero_of_rank_three A hA e l i j hj hi hAe hlA
  obtain ⟨t, ht⟩ := cubic_minor_root
    (A.submatrix i.succAbove j.succAbove) (B.submatrix i.succAbove j.succAbove) hm
  let P := B + t • A
  have hPe : P.mulVec e = 0 := by
    simp only [P, Matrix.add_mulVec, Matrix.smul_mulVec, hAe, hBe, smul_zero, add_zero]
  have hlP : Matrix.vecMul l P = 0 := by
    simp only [P, Matrix.vecMul_add, Matrix.vecMul_smul, hlA, hlB, smul_zero, add_zero]
  have hminor : (P.submatrix i.succAbove j.succAbove).det = 0 := by
    simpa only [P, Matrix.submatrix_add, Matrix.submatrix_smul, Pi.add_apply,
      Pi.smul_apply] using ht
  have hk : LinearMap.ker P.mulVecLin ≠ ⊥ := fun h ↦
    he ((Matrix.ker_mulVecLin_eq_bot_iff.mp h) e hPe)
  have hdim := Submodule.one_le_finrank_iff.mpr hk
  have hd : P.rank + Module.finrank ℂ (LinearMap.ker P.mulVecLin) = 4 := by
    simpa only [Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      using P.mulVecLin.finrank_range_add_finrank_ker
  refine ⟨t, ?_⟩
  change P.rank ≤ 2
  by_contra! hh
  exact minor_ne_zero_of_rank_three P (by omega) e l i j hj hi hPe hlP hminor

/-- The exact affine parameter on a fixed-null line. Independence keeps the
coefficient vector nonzero; standingness upgrades rank at most two to two. -/
theorem rank_two_parameter_of_fixed_nulls (T : Tensor3 ℂ 4 4 4)
    (hT : AssemblyStanding T) (c d e l : AssemblyVector)
    (hc : (assemblyCombination T c).rank = 3)
    (hli : LinearIndependent ℂ ![c, d]) (he : e ≠ 0) (hl : l ≠ 0)
    (hce : (assemblyCombination T c).mulVec e = 0)
    (hlc : Matrix.vecMul l (assemblyCombination T c) = 0)
    (hde : (assemblyCombination T d).mulVec e = 0)
    (hld : Matrix.vecMul l (assemblyCombination T d) = 0) :
    ∃ t : ℂ, d + t • c ≠ 0 ∧
      (assemblyCombination T (d + t • c)).rank = 2 := by
  obtain ⟨t, ht⟩ := rank_drop_of_fixed_nulls
    (assemblyCombination T c) (assemblyCombination T d) hc e l he hl hce hlc hde hld
  have hn : d + t • c ≠ 0 := by
    intro hz
    have hh := Fintype.linearIndependent_iff.mp hli (![t, 1] : Fin 2 → ℂ) (by
      simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_smul, add_comm] using hz) 1
    norm_num at hh
  have hcomb : assemblyCombination T (d + t • c) =
      assemblyCombination T d + t • assemblyCombination T c := by
    simp only [assemblyCombination, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  have hupper : (assemblyCombination T (d + t • c)).rank ≤ 2 := by
    rw [hcomb]
    exact ht
  have hlower : ¬ (assemblyCombination T (d + t • c)).rank ≤ 1 :=
    fun h ↦ hT.2.1 ⟨0, d + t • c, hn, h⟩
  exact ⟨t, hn, by omega⟩

/-- Every fixed-null line through a rank-three slice contains a nonzero
coefficient vector whose slice has rank exactly two. -/
theorem rank_two_point_of_fixed_nulls (T : Tensor3 ℂ 4 4 4)
    (hT : AssemblyStanding T) (c d e l : AssemblyVector)
    (hc : (assemblyCombination T c).rank = 3)
    (hli : LinearIndependent ℂ ![c, d]) (he : e ≠ 0) (hl : l ≠ 0)
    (hce : (assemblyCombination T c).mulVec e = 0)
    (hlc : Matrix.vecMul l (assemblyCombination T c) = 0)
    (hde : (assemblyCombination T d).mulVec e = 0)
    (hld : Matrix.vecMul l (assemblyCombination T d) = 0) :
    ∃ b : AssemblyVector, b ≠ 0 ∧
      b ∈ Submodule.span ℂ ({c, d} : Set AssemblyVector) ∧
      (assemblyCombination T b).rank = 2 := by
  obtain ⟨t, ht, hr⟩ :=
    rank_two_parameter_of_fixed_nulls T hT c d e l hc hli he hl hce hlc hde hld
  exact ⟨d + t • c, ht,
    Submodule.mem_span_pair.mpr ⟨t, 1, by rw [one_smul, add_comm]⟩, hr⟩

/-- On the same nonempty basic open as `Step3FixedNullLines`, each rank-three
point has a nonzero rank-two point polar-orthogonal to it. The partner also
lies on the quadric, by total isotropy of the shared-null coefficient line. -/
theorem general_rank_two_polar_point (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : AssemblyStanding T) (hQ : Step3Quadratic T Q)
    (hnull : Step3FixedNullLines T Q) :
    Step3GeneralOn {c | c ⬝ᵥ Q.mulVec c = 0} (fun c ↦
      (assemblyCombination T c).rank = 3 ∧ ∃ b : AssemblyVector, b ≠ 0 ∧
        (assemblyCombination T b).rank = 2 ∧
        b ⬝ᵥ Q.mulVec b = 0 ∧ b ⬝ᵥ Q.mulVec c = 0) := by
  obtain ⟨q, hq, hgeneral⟩ := hnull
  refine ⟨q, hq, ?_⟩
  intro c hc hqc
  obtain ⟨hr, d, e, l, hli, he, hl, hce, hlc, hde, hld⟩ := hgeneral c hc hqc
  obtain ⟨b, hb0, hb, hbr⟩ :=
    rank_two_point_of_fixed_nulls T hT c d e l hr hli he hl hce hlc hde hld
  have hiso := QuadNullThreeVertex.null_line_isotropic T Q hQ c d e he hce hde
  have hcspan : c ∈ Submodule.span ℂ ({c, d} : Set AssemblyVector) :=
    Submodule.subset_span (Set.mem_insert c {d})
  exact ⟨hr, b, hb0, hbr, hiso b hb b hb, hiso b hb c hcspan⟩

end Maxrank444.QuadNullRankTwoPoint
