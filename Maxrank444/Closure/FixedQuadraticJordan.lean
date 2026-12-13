module

public import Maxrank444.Closure.FixedQuadratic

/-!
# Pointwise Jordan coordinates for a quadratic fixed member

The coordinate change in §2.2 of `docs/research/step3_final_closure.md`.
Only a cyclic matrix and its characteristic polynomial are used here;
generic descent remains separate.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.FixedQuadraticJordan

open scoped BigOperators

@[elab_as_elim]
private lemma fin4_rec {motive : Fin 4 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2)
    (h3 : motive 3) : ∀ i, motive i := by
  rintro ⟨_ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, by omega]

/-- The columns are the successive orbit vectors. -/
def frame (M : AssemblyMatrix) (v : AssemblyVector) : AssemblyMatrix :=
  fun i j ↦ ((M ^ j.val).mulVec v) i

theorem frame_isUnit {M : AssemblyMatrix} {v : AssemblyVector}
    (hv : AssemblyCyclicVector M v) : IsUnit (frame M v) := by
  exact Matrix.linearIndependent_col_iff_isUnit.mp hv

/-- Cayley--Hamilton supplies the last column of the companion recurrence. -/
theorem frame_companion (M : AssemblyMatrix) (v : AssemblyVector) :
    M * frame M v = frame M v * UpperBound.Step2Cyclic.companion M.charpoly := by
  open UpperBound.Step2Cyclic in
    have hd : M.charpoly.natDegree = 4 := by simp
    have hCH : M ^ 4 = -∑ j : Fin 4, M.charpoly.coeff j.val • M ^ j.val := by
      have he := M.aeval_self_charpoly
      rw [modulus_expansion M.charpoly M.charpoly_monic hd] at he
      simp only [map_add, map_pow, Polynomial.aeval_X, Polynomial.ofFn_eq_sum_monomial,
        map_sum, Polynomial.aeval_monomial, ← Algebra.smul_def] at he
      exact eq_neg_of_add_eq_zero_left he
    have hpow (n : ℕ) : M.mulVec ((M ^ n).mulVec v) = (M ^ (n + 1)).mulVec v := by
      rw [Matrix.mulVec_mulVec, pow_succ']
    ext i j
    have hleft : (M * frame M v) i j = ((M ^ (j.val + 1)).mulVec v) i := by
      change (M.mulVec ((M ^ j.val).mulVec v)) i = _
      exact congrFun (hpow j.val) i
    rw [hleft]
    cases j using fin4_rec
    · simp [frame, companion, Matrix.mul_apply, Fin.sum_univ_succ]
    · simp [frame, companion, Matrix.mul_apply, Fin.sum_univ_succ]
    · simp [frame, companion, Matrix.mul_apply, Fin.sum_univ_succ]
    · have he := congrFun (congrArg (fun A : AssemblyMatrix ↦ A.mulVec v) hCH) i
      simp only [Matrix.sum_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
        Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at he
      have hrhs : (frame M v * companion M.charpoly) i 3 =
          -∑ j : Fin 4, M.charpoly.coeff j.val * ((M ^ j.val).mulVec v) i := by
        simp [frame, companion, Matrix.mul_apply, Fin.sum_univ_succ]; ring
      change (M ^ 4).mulVec v i = (frame M v * companion M.charpoly) i 3
      rw [hrhs]
      exact he

/-- The uncentered two-block model. -/
def model (θ ν : ℂ) : AssemblyMatrix :=
  !![θ, 1, 0, 0; 0, θ, 0, 0; 0, 0, ν, 1; 0, 0, 0, ν]

theorem model_center (θ ν : ℂ) :
    model θ ν - θ • (1 : AssemblyMatrix) = FixedQuadratic.jordan (ν - θ) := by
  ext i j
  cases i using fin4_rec <;> cases j using fin4_rec <;>
    simp [model, FixedQuadratic.jordan]

theorem model_charpoly (θ ν : ℂ) :
    (model θ ν).charpoly =
      (Polynomial.X - Polynomial.C θ) ^ 2 * (Polynomial.X - Polynomial.C ν) ^ 2 := by
  change (Matrix.charmatrix (model θ ν)).det = _
  have ht : (Matrix.charmatrix (model θ ν)).BlockTriangular id := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply_ne _ hne, RingHom.mapMatrix_apply, Matrix.map_apply, zero_sub]
    have hm : model θ ν i j = 0 := by
      cases i using fin4_rec <;> cases j using fin4_rec <;> simp_all [model]
    rw [hm, map_zero, neg_zero]
  rw [Matrix.det_of_isUpperTriangular ht, Fin.prod_univ_four]
  simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
    RingHom.mapMatrix_apply, Matrix.map_apply]
  change (Polynomial.X - Polynomial.C θ) * (Polynomial.X - Polynomial.C θ) *
    (Polynomial.X - Polynomial.C ν) * (Polynomial.X - Polynomial.C ν) = _
  ring

/-- Both terminal generalized eigenvectors occur in the cyclic generator. -/
def generator : AssemblyVector := ![0, 1, 0, 1]

theorem model_frame (θ ν : ℂ) :
    frame (model θ ν) generator =
      !![0, 1, 2 * θ, 3 * θ ^ 2;
         1, θ, θ ^ 2, θ ^ 3;
         0, 1, 2 * ν, 3 * ν ^ 2;
         1, ν, ν ^ 2, ν ^ 3] := by
  set M := model θ ν
  set F : AssemblyMatrix := !![0, 1, 2 * θ, 3 * θ ^ 2;
         1, θ, θ ^ 2, θ ^ 3;
         0, 1, 2 * ν, 3 * ν ^ 2;
         1, ν, ν ^ 2, ν ^ 3]
  have h0 : generator = F.col 0 := by ext i; cases i using fin4_rec <;> rfl
  have hc1 : (M ^ 1).mulVec generator = F.col 1 := by
    rw [pow_one, h0]; ext i; cases i using fin4_rec <;>
      simp [M, F, model, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hc2 : (M ^ 2).mulVec generator = F.col 2 := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, hc1]; ext i; cases i using fin4_rec <;>
      simp [M, F, model, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring
  have hc3 : (M ^ 3).mulVec generator = F.col 3 := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, hc2]; ext i; cases i using fin4_rec <;>
      simp [M, F, model, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring
  ext i j
  cases j using fin4_rec
  · simpa [frame] using congrFun h0 i
  · exact congrFun hc1 i
  · exact congrFun hc2 i
  · exact congrFun hc3 i

theorem model_frame_det (θ ν : ℂ) :
    (frame (model θ ν) generator).det = (ν - θ) ^ 4 := by
  rw [model_frame, Matrix.det_succ_row_zero]
  simp [Matrix.det_fin_three, Fin.sum_univ_succ, Matrix.submatrix_apply, Fin.succAbove]
  ring

/-- Equal characteristic polynomials identify the two cyclic Krylov frames.
The similarity is the original frame times the inverse model frame. -/
theorem exists_normalization (M : AssemblyMatrix) (hcyc : AssemblyCyclic M)
    (θ ν : ℂ) (hne : θ ≠ ν)
    (hchar : M.charpoly =
      (Polynomial.X - Polynomial.C θ) ^ 2 * (Polynomial.X - Polynomial.C ν) ^ 2) :
    ∃ S : AssemblyMatrixˣ,
      S.inv * (M - θ • (1 : AssemblyMatrix)) * S.val = FixedQuadratic.jordan (ν - θ) := by
  obtain ⟨v, hv⟩ := hcyc
  obtain ⟨K, hK⟩ := frame_isUnit hv
  have hL : IsUnit (frame (model θ ν) generator) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [model_frame_det]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero 4 (sub_ne_zero.mpr hne.symm))
  obtain ⟨L, hL⟩ := hL
  have hM : M * K.val = K.val * UpperBound.Step2Cyclic.companion M.charpoly := by
    rw [hK]
    exact frame_companion M v
  have hJ : model θ ν * L.val = L.val * UpperBound.Step2Cyclic.companion M.charpoly := by
    rw [hL, frame_companion, model_charpoly, ← hchar]
  let S : AssemblyMatrixˣ := K * L⁻¹
  have hc : S.inv * M * S.val = model θ ν := by
    change (L.val * K.inv) * M * (K.val * L.inv) = _
    calc
      _ = L.val * (K.inv * (M * K.val)) * L.inv := by simp only [Matrix.mul_assoc]
      _ = L.val * UpperBound.Step2Cyclic.companion M.charpoly * L.inv := by
        rw [hM, ← Matrix.mul_assoc K.inv, K.inv_val, Matrix.one_mul]
      _ = model θ ν := by
        rw [← hJ, Matrix.mul_assoc, L.val_inv, Matrix.mul_one]
  refine ⟨S, ?_⟩
  calc
    _ = S.inv * M * S.val - θ • (1 : AssemblyMatrix) := by
      simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = FixedQuadratic.jordan (ν - θ) := by rw [hc, model_center]

/-- The coordinate hyperplane is exactly the range of the recorded frame. -/
theorem hyperplane_range (x : AssemblyVector) :
    (∃ y, FixedQuadratic.hyperplane.mulVec y = x) ↔ x 1 = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    simp [FixedQuadratic.hyperplane, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · intro hx
    refine ⟨![x 0, x 2, x 3], ?_⟩
    ext i
    cases i using fin4_rec <;>
      simp [FixedQuadratic.hyperplane, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hx]

/-- A nonzero null row of the two-block model is supported at coordinate one. -/
theorem jordan_row_kernel (δ : ℂ) (hδ : δ ≠ 0) (l : AssemblyVector)
    (hl : l ≠ 0) (he : Matrix.vecMul l (FixedQuadratic.jordan δ) = 0)
    (x : AssemblyVector) : l ⬝ᵥ x = 0 ↔ x 1 = 0 := by
  have h0 := congrFun he 1
  have h2 := congrFun he 2
  have h3 := congrFun he 3
  simp [FixedQuadratic.jordan, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h0 h2 h3
  have hl2 : l 2 = 0 := h2.resolve_right hδ
  have hl3 : l 3 = 0 := (mul_eq_zero.mp (by simpa [hl2] using h3)).resolve_right hδ
  have hl1 : l 1 ≠ 0 := by
    intro hz
    apply hl
    ext i
    cases i using fin4_rec <;> simp [h0, hz, hl2, hl3]
  simp [dotProduct, Fin.sum_univ_succ, h0, hl2, hl3, hl1]

/-- Any normalization transports the canonical hyperplane onto the original
left-eigenrow kernel. No scaling of that row needs to be chosen. -/
theorem normalized_row_kernel (M : AssemblyMatrix) (θ δ : ℂ) (hδ : δ ≠ 0)
    (ρ : AssemblyVector) (hρ : ρ ≠ 0) (he : Matrix.vecMul ρ M = θ • ρ)
    (S : AssemblyMatrixˣ)
    (hS : S.inv * (M - θ • (1 : AssemblyMatrix)) * S.val = FixedQuadratic.jordan δ)
    (x : AssemblyVector) :
    (∃ y, (S.val * FixedQuadratic.hyperplane).mulVec y = x) ↔ ρ ⬝ᵥ x = 0 := by
  let l := Matrix.vecMul ρ S.val
  have hln : l ≠ 0 := by
    intro hz
    have hh := congrArg (fun r : AssemblyVector ↦ Matrix.vecMul r S.inv) hz
    simp only [l, Matrix.vecMul_vecMul, S.val_inv, Matrix.vecMul_one,
      Matrix.zero_vecMul] at hh
    exact hρ hh
  have hb : Matrix.vecMul ρ (M - θ • (1 : AssemblyMatrix)) = 0 := by
    rw [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one, he, sub_self]
  have hi : S.val * FixedQuadratic.jordan δ =
      (M - θ • (1 : AssemblyMatrix)) * S.val := by
    calc
      _ = S.val * (S.inv * (M - θ • (1 : AssemblyMatrix)) * S.val) := by rw [hS]
      _ = _ := by simp only [← Matrix.mul_assoc, S.val_inv, Matrix.one_mul]
  have hlj : Matrix.vecMul l (FixedQuadratic.jordan δ) = 0 := by
    change Matrix.vecMul (Matrix.vecMul ρ S.val) (FixedQuadratic.jordan δ) = 0
    rw [Matrix.vecMul_vecMul, hi, ← Matrix.vecMul_vecMul, hb, Matrix.zero_vecMul]
  obtain ⟨z, rfl⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr S.isUnit) x
  have hr : (∃ y, (S.val * FixedQuadratic.hyperplane).mulVec y = S.val.mulVec z) ↔
      ∃ y, FixedQuadratic.hyperplane.mulVec y = z := by
    apply exists_congr
    intro y
    rw [← Matrix.mulVec_mulVec]
    exact (Matrix.mulVec_injective_iff_isUnit.mpr S.isUnit).eq_iff
  rw [hr, hyperplane_range, Matrix.dotProduct_mulVec]
  exact (jordan_row_kernel δ hδ l hln hlj z).symm

/-- The pointwise two-block normalization for the data occurring in
`Step3FixedInput`. The recorded hyperplane and the transported canonical
hyperplane have exactly the same range. Fixedness and the determinant quadric
are needed for the subsequent fixed-member calculation, not for this change
of coordinates. -/
theorem restricted_data_normalization {T c ω} (D : Step3RestrictedData T c ω)
    (hcyc : AssemblyCyclic (assemblyCombination T c)) (ν : ℂ) (hne : D.θ ≠ ν)
    (hchar : (assemblyCombination T c).charpoly =
      (Polynomial.X - Polynomial.C D.θ) ^ 2 * (Polynomial.X - Polynomial.C ν) ^ 2) :
    ∃ S : AssemblyMatrixˣ,
      S.inv * (assemblyCombination T c - D.θ • (1 : AssemblyMatrix)) * S.val =
        FixedQuadratic.jordan (ν - D.θ) ∧
      (∀ x, (∃ y, (S.val * FixedQuadratic.hyperplane).mulVec y = x) ↔ D.ρ ⬝ᵥ x = 0) ∧
      LinearMap.range D.E.mulVecLin =
        LinearMap.range (S.val * FixedQuadratic.hyperplane).mulVecLin := by
  obtain ⟨S, hS⟩ := exists_normalization _ hcyc D.θ ν hne hchar
  have hk := normalized_row_kernel _ D.θ (ν - D.θ) (sub_ne_zero.mpr hne.symm)
    D.ρ D.rho_ne D.eigenrow S hS
  refine ⟨S, hS, hk, ?_⟩
  ext x
  change (∃ y, D.E.mulVec y = x) ↔
    ∃ y, (S.val * FixedQuadratic.hyperplane).mulVec y = x
  rw [D.hyperplane, hk]

end Maxrank444.FixedQuadraticJordan
