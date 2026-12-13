module

public import Maxrank444.Closure.Step3Quadratic

/-!
# Radical and block-map calculations for the rank-three quadric

These lemmas implement the radical argument in §4.1 of
`docs/research/step3_final_closure.md` and the invariant-plane subsection
of §9 of `docs/paper/maxrank444.tex`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444

open scoped BigOperators

/-- Polarization of the determinant on two-by-two matrices. -/
theorem quadBlock_det_add (A B : Step3Matrix2) :
    (A + B).det - A.det - B.det =
      A 0 0 * B 1 1 + A 1 1 * B 0 0 - A 0 1 * B 1 0 - A 1 0 * B 0 1 := by
  simp only [Matrix.det_fin_two, Matrix.add_apply]
  ring

/-- The determinant's polar pairing on `M₂` has zero radical. -/
theorem quadBlock_det_polar_nondegenerate (A : Step3Matrix2)
    (h : ∀ B : Step3Matrix2, (A + B).det - A.det - B.det = 0) : A = 0 := by
  have h00 := h !![0, 0; 0, 1]
  have h11 := h !![1, 0; 0, 0]
  have h01 := h !![0, 0; 1, 0]
  have h10 := h !![0, 1; 0, 0]
  rw [quadBlock_det_add] at h00 h11 h01 h10
  norm_num at h00 h11 h01 h10
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h11, h01, h10]

/-- Polarization identifies the radical of a symmetric matrix with the
radical of its quadratic function. -/
theorem quadBlock_quadratic_polar (Q : AssemblyMatrix) (hQ : Q.transpose = Q)
    (c d : AssemblyVector) :
    (c + d) ⬝ᵥ Q.mulVec (c + d) - c ⬝ᵥ Q.mulVec c - d ⬝ᵥ Q.mulVec d =
      2 * (d ⬝ᵥ Q.mulVec c) := by
  have hcomm : c ⬝ᵥ Q.mulVec d = d ⬝ᵥ Q.mulVec c := by
    simpa only [hQ] using Matrix.dotProduct_transpose_mulVec Q c d
  simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add]
  rw [hcomm]
  ring

/-- A zero of a linear determinant representation is in the quadratic radical. -/
theorem quadBlock_ker_le_radical (P : AssemblyVector →ₗ[ℂ] Step3Matrix2)
    (Q : AssemblyMatrix) (hQ : Q.transpose = Q)
    (hdet : ∀ c, (P c).det = c ⬝ᵥ Q.mulVec c) :
    LinearMap.ker P ≤ LinearMap.ker Q.mulVecLin := by
  intro c hc
  change P c = 0 at hc
  change Q.mulVec c = 0
  apply dotProduct_eq_zero_iff.mp
  intro d
  have hz : c ⬝ᵥ Q.mulVec c = 0 := by
    rw [← hdet c, hc, Matrix.det_zero]
  have hs : (c + d) ⬝ᵥ Q.mulVec (c + d) = d ⬝ᵥ Q.mulVec d := by
    rw [← hdet (c + d), map_add, hc, zero_add, hdet d]
  have hp := quadBlock_quadratic_polar Q hQ c d
  rw [hs, hz] at hp
  have he : d ⬝ᵥ Q.mulVec c = 0 := by linear_combination -hp / 2
  simpa only [dotProduct_comm] using he

/-- A rank-three quadratic on four coefficient variables has a radical line. -/
theorem quadBlock_radical_finrank (Q : AssemblyMatrix) (hrank : Q.rank = 3) :
    Module.finrank ℂ (LinearMap.ker Q.mulVecLin) = 1 := by
  have h := Q.mulVecLin.finrank_range_add_finrank_ker
  change Q.rank + Module.finrank ℂ (LinearMap.ker Q.mulVecLin) =
    Module.finrank ℂ AssemblyVector at h
  have hd : Module.finrank ℂ AssemblyVector = 4 := by simp
  rw [hrank, hd] at h
  omega

/-- A linear two-by-two determinant representation of a rank-three quadratic
has exactly the radical as its kernel. In particular its image has dimension
three, rather than four. -/
theorem quadBlock_ker_eq_radical (P : AssemblyVector →ₗ[ℂ] Step3Matrix2)
    (Q : AssemblyMatrix) (hQ : Q.transpose = Q) (hrank : Q.rank = 3)
    (hdet : ∀ c, (P c).det = c ⬝ᵥ Q.mulVec c) :
    LinearMap.ker P = LinearMap.ker Q.mulVecLin := by
  have hrad := quadBlock_radical_finrank Q hrank
  have hle := quadBlock_ker_le_radical P Q hQ hdet
  have hninj : ¬ Function.Injective P := by
    intro hinj
    have hdim : Module.finrank ℂ AssemblyVector = Module.finrank ℂ Step3Matrix2 := by
      change Module.finrank ℂ (Fin 4 → ℂ) =
        Module.finrank ℂ (Matrix (Fin 2) (Fin 2) ℂ)
      rw [Module.finrank_matrix]
      norm_num
    have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
    have hbot : LinearMap.ker Q.mulVecLin = ⊥ := by
      apply le_antisymm _ bot_le
      intro c hc
      change Q.mulVec c = 0 at hc
      change c = 0
      apply hinj
      rw [map_zero]
      apply quadBlock_det_polar_nondegenerate
      intro B
      obtain ⟨d, rfl⟩ := hsurj B
      rw [← map_add, hdet, hdet, hdet, quadBlock_quadratic_polar Q hQ, hc]
      simp
    rw [hbot, finrank_bot] at hrad
    exact Nat.zero_ne_one hrad
  apply Submodule.eq_of_le_of_finrank_le hle
  rw [hrad]
  exact Submodule.one_le_finrank_iff.mpr (fun h ↦ hninj (LinearMap.ker_eq_bot.mp h))

/-- Both diagonal block maps have three-dimensional image and kill the same
nonzero radical coefficient vector. -/
theorem quadBlock_common_radical (P Z : AssemblyVector →ₗ[ℂ] Step3Matrix2)
    (Q : AssemblyMatrix) (hQ : Q.transpose = Q) (hrank : Q.rank = 3)
    (hP : ∀ c, (P c).det = c ⬝ᵥ Q.mulVec c)
    (hZ : ∀ c, (Z c).det = c ⬝ᵥ Q.mulVec c) :
    LinearMap.ker P = LinearMap.ker Z ∧
      Module.finrank ℂ (LinearMap.range P) = 3 ∧
      Module.finrank ℂ (LinearMap.range Z) = 3 ∧
      ∃ b : AssemblyVector, b ≠ 0 ∧ P b = 0 ∧ Z b = 0 ∧ Q.mulVec b = 0 := by
  have hkP := quadBlock_ker_eq_radical P Q hQ hrank hP
  have hkZ := quadBlock_ker_eq_radical Z Q hQ hrank hZ
  have hrad := quadBlock_radical_finrank Q hrank
  have hd : Module.finrank ℂ AssemblyVector = 4 := by simp
  have hp := P.finrank_range_add_finrank_ker
  have hz := Z.finrank_range_add_finrank_ker
  rw [hkP, hrad, hd] at hp
  rw [hkZ, hrad, hd] at hz
  refine ⟨hkP.trans hkZ.symm, by omega, by omega, ?_⟩
  have hbot : LinearMap.ker Q.mulVecLin ≠ ⊥ :=
    Submodule.one_le_finrank_iff.mp (by omega)
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hbP : b ∈ LinearMap.ker P := hkP.symm ▸ hb
  have hbZ : b ∈ LinearMap.ker Z := hkZ.symm ▸ hb
  exact ⟨b, hb0, hbP, hbZ, hb⟩

/-- An upper-right corner has exactly the rank of its two-by-two block. -/
theorem quadBlock_corner_rank (H : Step3Matrix2) :
    (step3EqualBlock 0 H).rank = H.rank := by
  let R : Matrix (Fin 2) (Fin 4) ℂ := !![0, 0, 1, 0; 0, 0, 0, 1]
  have hfactor : step3EqualBlock 0 H = step3CoordinatePlane * H * R := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [step3EqualBlock, step3CoordinatePlane, R, Matrix.mul_apply,
        Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hsub : (step3EqualBlock 0 H).submatrix ![0, 1] ![2, 3] = H := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  apply le_antisymm
  · rw [hfactor]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · simpa only [hsub] using Matrix.rank_submatrix_le (step3EqualBlock 0 H) ![0, 1] ![2, 3]

/-- A nonzero radical coefficient supported on the corner gives an invertible
corner, using precisely the standing exclusion of rank-at-most-one slices. -/
theorem quadBlock_corner_invertible (T : Tensor3 ℂ 4 4 4)
    (hT : ¬ AssemblySmallSlice T) (b : AssemblyVector) (hb : b ≠ 0)
    (S : AssemblyMatrixˣ) (H : Step3Matrix2)
    (hcorner : assemblyCombination T b = S.val * step3EqualBlock 0 H * S.inv) :
    H.det ≠ 0 ∧ (assemblyCombination T b).rank = 2 := by
  have hSinv : IsUnit S.inv.det := by
    have hmul := congrArg Matrix.det S.val_inv
    rw [Matrix.det_mul, Matrix.det_one] at hmul
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one hmul)
  have hrank : (assemblyCombination T b).rank = H.rank := by
    rw [hcorner,
      Matrix.rank_mul_eq_left_of_isUnit_det _ _ hSinv,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnits_det_units S),
      quadBlock_corner_rank]
  have hno : ¬ H.rank ≤ 1 := by
    intro h
    apply hT
    refine ⟨0, b, hb, ?_⟩
    change (assemblyCombination T b).rank ≤ 1
    simpa only [hrank] using h
  have hbound : H.rank ≤ 2 := Matrix.rank_le_width H
  have htwo : H.rank = 2 := by omega
  have hdim : Module.finrank ℂ (LinearMap.range H.mulVecLin) =
      Module.finrank ℂ Step3Vector2 := by
    change H.rank = Module.finrank ℂ Step3Vector2
    simpa using htwo
  have hsurj : Function.Surjective H.mulVec :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hdim)
  have hunit : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp
    (Matrix.mulVec_surjective_iff_isUnit.mp hsurj)
  exact ⟨isUnit_iff_ne_zero.mp hunit, hrank.trans htwo⟩

/-- The radical-corner conclusion of §4.1, once an adapted triangular frame
and the two determinant representations have been obtained. No generic-rank
or invertibility hypothesis on the corner is needed. -/
theorem quadBlock_invertible_radical_corner (T : Tensor3 ℂ 4 4 4)
    (hT : AssemblyStanding T) (Q : AssemblyMatrix) (hQ : Q.transpose = Q)
    (hrank : Q.rank = 3) (S : AssemblyMatrixˣ)
    (P Z : AssemblyVector →ₗ[ℂ] Step3Matrix2) (Y : AssemblyVector → Step3Matrix2)
    (hP : ∀ c, (P c).det = c ⬝ᵥ Q.mulVec c)
    (hZ : ∀ c, (Z c).det = c ⬝ᵥ Q.mulVec c)
    (hframe : ∀ c, assemblyCombination T c = S.val *
      !![(P c) 0 0, (P c) 0 1, (Y c) 0 0, (Y c) 0 1;
         (P c) 1 0, (P c) 1 1, (Y c) 1 0, (Y c) 1 1;
         0, 0, (Z c) 0 0, (Z c) 0 1;
         0, 0, (Z c) 1 0, (Z c) 1 1] * S.inv) :
    ∃ b : AssemblyVector, b ≠ 0 ∧ Q.mulVec b = 0 ∧ P b = 0 ∧ Z b = 0 ∧
      (Y b).det ≠ 0 ∧ (assemblyCombination T b).rank = 2 ∧
      assemblyCombination T b = S.val * step3EqualBlock 0 (Y b) * S.inv := by
  obtain ⟨_, _, _, b, hb, hbP, hbZ, hbQ⟩ :=
    quadBlock_common_radical P Z Q hQ hrank hP hZ
  have hcorner : assemblyCombination T b = S.val * step3EqualBlock 0 (Y b) * S.inv := by
    simpa only [hbP, hbZ, Matrix.zero_apply, step3EqualBlock] using hframe b
  obtain ⟨hinv, hr⟩ := quadBlock_corner_invertible T hT.2.1 b hb S (Y b) hcorner
  exact ⟨b, hb, hbQ, hbP, hbZ, hinv, hr, hcorner⟩

/-- Evaluating the equal determinant functions after adding the identity
recovers equal traces and hence equal characteristic polynomials. -/
theorem quadBlock_equal_charpoly (P Z : AssemblyVector →ₗ[ℂ] Step3Matrix2)
    (e : AssemblyVector) (hPe : P e = 1) (hZe : Z e = 1)
    (hdet : ∀ c, (P c).det = (Z c).det) (c : AssemblyVector) :
    (P c).charpoly = (Z c).charpoly := by
  have hshift := hdet (c + e)
  rw [map_add, map_add, hPe, hZe] at hshift
  have hp := quadBlock_det_add (P c) 1
  have hz := quadBlock_det_add (Z c) 1
  norm_num at hp hz
  have ht : (P c).trace = (Z c).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    linear_combination -hp + hz + hshift - hdet c
  rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two, ht, hdet c]

/-- A plane has a genuine invertible column frame whose leading two columns
span that plane. This records the coordinate change needed by the reduction. -/
theorem quadBlock_adapted_frame (K : Submodule ℂ AssemblyVector)
    (hK : Module.finrank ℂ K = 2) :
    ∃ S : AssemblyMatrixˣ, LinearMap.range (S.val * step3CoordinatePlane).mulVecLin = K := by
  classical
  let b := Module.finBasisOfFinrankEq ℂ K hK
  let v : Fin 2 → AssemblyVector := fun j ↦ b j
  have hv : LinearIndependent ℂ v := b.linearIndependent.map' K.subtype (by simp)
  have hvpair : LinearIndependent ℂ ![v 0, v 1] := by
    convert hv using 1
    ext j
    fin_cases j <;> rfl
  obtain ⟨F, hF0, hF1⟩ := step3_two_vector_frame (v 0) (v 1) hvpair
  obtain ⟨S, hS⟩ := (Matrix.isUnit_transpose (A := F.val)).mpr F.isUnit
  refine ⟨S, ?_⟩
  have hcols : (S.val * step3CoordinatePlane).col = v := by
    ext j i
    fin_cases j <;>
      simp [hS, step3CoordinatePlane, Matrix.col, Matrix.mul_apply,
        Fin.sum_univ_succ, hF0, hF1]
  rw [Matrix.range_mulVecLin, hcols]
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact (b j).property
  · rw [finrank_span_eq_card hv, hK]
    rfl

/-- An invariant plane can be put in the leading coordinate plane by an
invertible similarity; every slice combination then has zero lower-left block. -/
theorem quadBlock_invariant_frame (T : Tensor3 ℂ 4 4 4)
    (hT : Step3InvariantPlane T) :
    ∃ S : AssemblyMatrixˣ, ∀ (c : AssemblyVector) (i j : Fin 2),
      step3InFrame T S c ⟨i.val + 2, by omega⟩ ⟨j.val, by omega⟩ = 0 := by
  obtain ⟨K, hK, hinv⟩ := hT
  obtain ⟨S, hS⟩ := quadBlock_adapted_frame K hK
  refine ⟨S, ?_⟩
  intro c i j
  let u : Step3Vector2 := Pi.single j 1
  have hx : (S.val * step3CoordinatePlane).mulVec u ∈ K := by
    rw [← hS]
    exact ⟨u, rfl⟩
  have hy := hinv c _ hx
  rw [← hS] at hy
  obtain ⟨v, hv⟩ := hy
  have he : step3CoordinatePlane.mulVec v =
      (step3InFrame T S c).mulVec (step3CoordinatePlane.mulVec u) := by
    calc
      step3CoordinatePlane.mulVec v =
          S.inv.mulVec ((S.val * step3CoordinatePlane).mulVec v) := by
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, S.inv_val, Matrix.one_mul]
      _ = S.inv.mulVec ((assemblyCombination T c).mulVec
          ((S.val * step3CoordinatePlane).mulVec u)) := congrArg S.inv.mulVec hv
      _ = (step3InFrame T S c).mulVec (step3CoordinatePlane.mulVec u) := by
        simp only [step3InFrame, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hentry := congrFun he.symm (⟨i.val + 2, by omega⟩ : Fin 4)
  fin_cases i <;> fin_cases j <;>
    simpa [u, step3CoordinatePlane, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using hentry

end Maxrank444
