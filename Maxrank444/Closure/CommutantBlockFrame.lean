module

public import Maxrank444.Closure.CommutantPairCorrections
public import Maxrank444.Closure.FixedQuadraticJordan
public import Maxrank444.Closure.DeterminantRepeated

/-!
# Common block frames for cyclic members

The nonlocal multiplication algebras in §2.3 of
`docs/research/step1_omega_pfaffian.md`. Similarity is obtained by matching
characteristic polynomials in two invertible Krylov frames.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step1Closure.CommutantBlockFrame

open scoped BigOperators Matrix
open Polynomial CommutantPairCorrections FixedQuadraticJordan

@[elab_as_elim]
private lemma fin3_rec {motive : Fin 3 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2) :
    ∀ i, motive i := by
  rintro ⟨_ | _ | _ | n, hn⟩; exacts [h0, h1, h2, by omega]

@[elab_as_elim]
private lemma fin4_rec {motive : Fin 4 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2)
    (h3 : motive 3) : ∀ i, motive i := by
  rintro ⟨_ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, by omega]

/-- Matching characteristic polynomials identify two cyclic matrices. -/
theorem similarity_of_charpoly (M N : AssemblyMatrix)
    (hM : AssemblyCyclic M) (v : AssemblyVector)
    (hv : IsUnit (frame N v)) (hp : M.charpoly = N.charpoly) :
    ∃ P : AssemblyMatrixˣ, M = P.val * N * P.inv := by
  obtain ⟨u, hu⟩ := hM
  obtain ⟨K, hK⟩ := frame_isUnit hu
  obtain ⟨L, hL⟩ := hv
  have hMK : M * K.val = K.val * UpperBound.Step2Cyclic.companion M.charpoly := by
    rw [hK, frame_companion]
  have hNL : N * L.val = L.val * UpperBound.Step2Cyclic.companion M.charpoly := by
    rw [hL, frame_companion, hp]
  refine ⟨K * L⁻¹, ?_⟩
  change M = (K.val * L.inv) * N * (L.val * K.inv)
  calc
    M = (M * K.val) * K.inv := by rw [Matrix.mul_assoc, K.val_inv, Matrix.mul_one]
    _ = K.val * UpperBound.Step2Cyclic.companion M.charpoly * K.inv := by rw [hMK]
    _ = (K.val * L.inv) * N * (L.val * K.inv) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc N, hNL]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc L.inv L.val, L.inv_val,
        Matrix.one_mul]

/-- Coordinates of a Jordan generator in each surviving multiplication algebra. -/
def coordinates (kind : Fin 3) (a b d : ℂ) : AssemblyVector :=
  ![![a, 1, 0, b], ![a, 1, b, 1], ![a, 1, b, d]] kind

def jordan (kind : Fin 3) (a b d : ℂ) : AssemblyMatrix :=
  coreMap kind (coordinates kind a b d)

def generator (kind : Fin 3) : AssemblyVector :=
  ![![0, 0, 1, 1], ![0, 1, 0, 1], ![0, 1, 1, 1]] kind

private lemma charpoly_of_upperTriangular (M : AssemblyMatrix) (hM : M.BlockTriangular id) :
    M.charpoly = (X - C (M 0 0)) * (X - C (M 1 1)) * (X - C (M 2 2)) * (X - C (M 3 3)) := by
  change (Matrix.charmatrix M).det = _
  have ht : (Matrix.charmatrix M).BlockTriangular id := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply_ne _ hne, RingHom.mapMatrix_apply, Matrix.map_apply,
      zero_sub, hM hij, map_zero, neg_zero]
  rw [Matrix.det_of_isUpperTriangular ht, Fin.prod_univ_four]
  simp [Matrix.charmatrix, mul_assoc]

private lemma frame_eq_of_cols (M F : AssemblyMatrix) (v : AssemblyVector)
    (h0 : v = F.col 0) (h1 : M.mulVec (F.col 0) = F.col 1)
    (h2 : M.mulVec (F.col 1) = F.col 2) (h3 : M.mulVec (F.col 2) = F.col 3) :
    frame M v = F := by
  have hc1 : (M ^ 1).mulVec v = F.col 1 := by rw [pow_one, h0, h1]
  have hc2 : (M ^ 2).mulVec v = F.col 2 := by rw [pow_succ', ← Matrix.mulVec_mulVec, hc1, h2]
  have hc3 : (M ^ 3).mulVec v = F.col 3 := by rw [pow_succ', ← Matrix.mulVec_mulVec, hc2, h3]
  ext i j
  cases j using fin4_rec
  · simpa [frame] using congrFun h0 i
  · exact congrFun hc1 i
  · exact congrFun hc2 i
  · exact congrFun hc3 i

theorem jordan_charpoly (kind : Fin 3) (a b d : ℂ) :
    (jordan kind a b d).charpoly =
      ![(X - C a) ^ 3 * (X - C b),
        (X - C a) ^ 2 * (X - C b) ^ 2,
        (X - C a) ^ 2 * (X - C b) * (X - C d)] kind := by
  cases kind using fin3_rec
  · rw [charpoly_of_upperTriangular _ (fun i j hij ↦ by
      cases i using fin4_rec <;> cases j using fin4_rec <;>
        simp_all [jordan, coordinates, coreMap, blockCore])]
    change (X - C a) * (X - C a) * (X - C a) * (X - C b) = (X - C a) ^ 3 * (X - C b)
    ring
  · rw [charpoly_of_upperTriangular _ (fun i j hij ↦ by
      cases i using fin4_rec <;> cases j using fin4_rec <;>
        simp_all [jordan, coordinates, coreMap, blockCore])]
    change (X - C a) * (X - C a) * (X - C b) * (X - C b) = (X - C a) ^ 2 * (X - C b) ^ 2
    ring
  · rw [charpoly_of_upperTriangular _ (fun i j hij ↦ by
      cases i using fin4_rec <;> cases j using fin4_rec <;>
        simp_all [jordan, coordinates, coreMap, blockCore])]
    change (X - C a) * (X - C a) * (X - C b) * (X - C d) = (X - C a) ^ 2 * (X - C b) * (X - C d)
    ring

theorem jordan_frame (kind : Fin 3) (a b d : ℂ) :
    frame (jordan kind a b d) (generator kind) =
      ![!![0, 0, 1, 3 * a; 0, 1, 2 * a, 3 * a ^ 2;
           1, a, a ^ 2, a ^ 3; 1, b, b ^ 2, b ^ 3],
        !![0, 1, 2 * a, 3 * a ^ 2; 1, a, a ^ 2, a ^ 3;
           0, 1, 2 * b, 3 * b ^ 2; 1, b, b ^ 2, b ^ 3],
        !![0, 1, 2 * a, 3 * a ^ 2; 1, a, a ^ 2, a ^ 3;
           1, b, b ^ 2, b ^ 3; 1, d, d ^ 2, d ^ 3]] kind := by
  cases kind using fin3_rec <;>
    refine frame_eq_of_cols _ _ _ (by ext i; cases i using fin4_rec <;> rfl)
      (by ext i; cases i using fin4_rec <;> simp [jordan, coordinates, coreMap, blockCore,
            Matrix.mulVec, dotProduct, Fin.sum_univ_four])
      (by ext i; cases i using fin4_rec <;> simp [jordan, coordinates, coreMap, blockCore,
            Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring)
      (by ext i; cases i using fin4_rec <;> simp [jordan, coordinates, coreMap, blockCore,
            Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring)

theorem jordan_frame_det (kind : Fin 3) (a b d : ℂ) :
    (frame (jordan kind a b d) (generator kind)).det =
      ![-(b - a) ^ 3, (b - a) ^ 4,
        -(b - a) ^ 2 * (d - a) ^ 2 * (d - b)] kind := by
  rw [jordan_frame]
  cases kind using fin3_rec <;> rw [Matrix.det_succ_row_zero] <;>
    simp [Matrix.det_fin_three, Fin.sum_univ_succ, Matrix.submatrix_apply, Fin.succAbove] <;>
    ring

/-- A nonsimple monic quartic which is not a fourth power has exactly
one of the root multiplicity patterns `3+1`, `2+2`, or `2+1+1`. -/
theorem root_strata (p : ℂ[X]) (hm : p.Monic) (hd : p.natDegree = 4)
    (hsep : ¬ p.Separable) (hfourth : ∀ a : ℂ, p ≠ (X - C a) ^ 4) :
    (∃ a b : ℂ, a ≠ b ∧ p = (X - C a) ^ 3 * (X - C b)) ∨
    (∃ a b : ℂ, a ≠ b ∧ p = (X - C a) ^ 2 * (X - C b) ^ 2) ∨
    (∃ a b d : ℂ, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
      p = (X - C a) ^ 2 * (X - C b) * (X - C d)) := by
  classical
  have hn : ¬ p.roots.Nodup := fun h ↦ hsep
    ((nodup_roots_iff_of_splits hm.ne_zero (IsAlgClosed.splits p)).mp h)
  rw [Multiset.nodup_iff_ne_cons_cons] at hn
  push Not at hn
  obtain ⟨a, t, ht⟩ := hn
  have hc : t.card = 2 := by
    have hc : p.roots.card = 4 :=
      (IsAlgClosed.splits p).natDegree_eq_card_roots.symm.trans hd
    rw [ht, Multiset.card_cons, Multiset.card_cons] at hc
    omega
  obtain ⟨b, d, hbd⟩ := Multiset.card_eq_two.mp hc
  have hp : p = (X - C a) ^ 2 * (X - C b) * (X - C d) := by
    rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic hm, ht, hbd]
    simp only [Multiset.map_cons, Multiset.insert_eq_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton]
    ring
  by_cases hb : b = a
  · subst b
    by_cases he : d = a
    · subst d
      exact (hfourth a (hp.trans (by ring))).elim
    · exact Or.inl ⟨a, d, Ne.symm he, hp.trans (by ring)⟩
  · by_cases he : d = a
    · subst d
      exact Or.inl ⟨a, b, Ne.symm hb, hp.trans (by ring)⟩
    · by_cases hbd : b = d
      · subst d
        exact Or.inr (Or.inl ⟨a, b, Ne.symm hb, hp.trans (by ring)⟩)
      · exact Or.inr (Or.inr ⟨a, b, d, Ne.symm hb, Ne.symm he, hbd, hp⟩)

/-- The root strata give a model with an invertible cyclic frame. -/
theorem exists_model (p : ℂ[X]) (hm : p.Monic) (hd : p.natDegree = 4)
    (hsep : ¬ p.Separable) (hfourth : ∀ a : ℂ, p ≠ (X - C a) ^ 4) :
    ∃ (kind : Fin 3) (a b d : ℂ),
      p = (jordan kind a b d).charpoly ∧
      IsUnit (frame (jordan kind a b d) (generator kind)) := by
  rcases root_strata p hm hd hsep hfourth with
    ⟨a, b, hab, hp⟩ | ⟨a, b, hab, hp⟩ | ⟨a, b, d, hab, had, hbd, hp⟩
  · refine ⟨0, a, b, 0, ?_, ?_⟩
    · simpa [jordan_charpoly] using hp
    · apply (Matrix.isUnit_iff_isUnit_det _).mpr
      rw [jordan_frame_det]
      change IsUnit (-(b - a) ^ 3)
      exact isUnit_iff_ne_zero.mpr
        (neg_ne_zero.mpr (pow_ne_zero 3 (sub_ne_zero.mpr hab.symm)))
  · refine ⟨1, a, b, 0, ?_, ?_⟩
    · simpa [jordan_charpoly] using hp
    · apply (Matrix.isUnit_iff_isUnit_det _).mpr
      rw [jordan_frame_det]
      change IsUnit ((b - a) ^ 4)
      exact isUnit_iff_ne_zero.mpr (pow_ne_zero 4 (sub_ne_zero.mpr hab.symm))
  · refine ⟨2, a, b, d, ?_, ?_⟩
    · simpa [jordan_charpoly] using hp
    · apply (Matrix.isUnit_iff_isUnit_det _).mpr
      rw [jordan_frame_det]
      change IsUnit (-(b - a) ^ 2 * (d - a) ^ 2 * (d - b))
      apply isUnit_iff_ne_zero.mpr
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr
        (pow_ne_zero 2 (sub_ne_zero.mpr hab.symm)))
        (pow_ne_zero 2 (sub_ne_zero.mpr had.symm))) (sub_ne_zero.mpr hbd.symm)

/-- A cyclic matrix in any of the three strata has precisely the common
frame required by `CommutantPairCorrections.blockCoreCorrections_of_frame`. -/
theorem exists_core_frame (M : AssemblyMatrix) (hc : AssemblyCyclic M)
    (hsep : ¬ M.charpoly.Separable)
    (hfourth : ∀ a : ℂ, M.charpoly ≠ (X - C a) ^ 4) :
    ∃ (kind : Fin 3) (P : AssemblyMatrixˣ) (z : AssemblyVector),
      M = P.val * coreMap kind z * P.inv := by
  obtain ⟨kind, a, b, d, hp, hv⟩ := exists_model M.charpoly M.charpoly_monic
    (by simp) hsep hfourth
  obtain ⟨P, hP⟩ := similarity_of_charpoly M (jordan kind a b d) hc
    (generator kind) hv hp
  exact ⟨kind, P, coordinates kind a b d, hP⟩

/-- The standing pencil exclusion rules out simple spectrum at every
coefficient vector. A nonzero resultant can be specialized with coefficient
one nonzero, so the existing pencil construction applies without a coordinate
restriction on the original member. -/
theorem charpoly_not_separable (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (c : AssemblyVector) : ¬ (assemblyCombination T c).charpoly.Separable := by
  open DeterminantFactors DeterminantRepeated in
    intro hs
    let R := (genericMatrix T).charpoly.resultant (genericMatrix T).charpoly.derivative
    have he (d : AssemblyVector) : MvPolynomial.eval d R =
        (assemblyCombination T d).charpoly.resultant
          (assemblyCombination T d).charpoly.derivative := by
      have h := generic_resultant_map T (MvPolynomial.eval d)
      rw [generic_matrix_eval] at h
      exact h
    have hR : R ≠ 0 := by
      intro hz
      apply Polynomial.resultant_ne_zero _ _ hs
      rw [← he c, hz, map_zero]
    obtain ⟨d, hd⟩ : ∃ d : AssemblyVector,
        MvPolynomial.eval d (R * MvPolynomial.X 1) ≠ 0 := by
      by_contra! h
      apply mul_ne_zero hR (MvPolynomial.X_ne_zero (1 : Fin 4))
      exact MvPolynomial.funext fun d ↦ by simpa using h d
    simp only [map_mul, MvPolynomial.eval_X] at hd
    have hsep : (assemblyCombination T d).charpoly.Separable := by
      apply (Polynomial.isUnit_resultant_iff_isCoprime
        (Matrix.charpoly_monic (assemblyCombination T d))).mp
      apply isUnit_iff_ne_zero.mpr
      rw [← he d]
      exact left_ne_zero_of_mul hd
    exact hT.2.2 (pencil_of_separable_member T hT.1 d (right_ne_zero_of_mul hd) hsep)

/-- The required surviving block frame for a cyclic slice combination whose
characteristic polynomial is not a fourth power. -/
theorem exists_assembly_core_frame (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (c : AssemblyVector) (hc : AssemblyCyclic (assemblyCombination T c))
    (hfourth : ∀ a : ℂ, (assemblyCombination T c).charpoly ≠ (X - C a) ^ 4) :
    ∃ (kind : Fin 3) (P : AssemblyMatrixˣ) (z : AssemblyVector),
      assemblyCombination T c = P.val * coreMap kind z * P.inv := by
  exact exists_core_frame _ hc (charpoly_not_separable T hT c) hfourth

/-- The remaining local length-four model, before its separate elimination
in §2.3. Normalization alone does not eliminate this case. -/
def jordan4 (a : ℂ) : AssemblyMatrix :=
  !![a, 1, 0, 0; 0, a, 1, 0; 0, 0, a, 1; 0, 0, 0, a]

theorem jordan4_charpoly (a : ℂ) :
    (jordan4 a).charpoly = (X - C a) ^ 4 := by
  rw [charpoly_of_upperTriangular _ (fun i j hij ↦ by
    cases i using fin4_rec <;> cases j using fin4_rec <;> simp_all [jordan4])]
  change (X - C a) * (X - C a) * (X - C a) * (X - C a) = (X - C a) ^ 4
  ring

theorem jordan4_frame (a : ℂ) :
    frame (jordan4 a) ![0, 0, 0, 1] =
      !![0, 0, 0, 1; 0, 0, 1, 3 * a;
         0, 1, 2 * a, 3 * a ^ 2; 1, a, a ^ 2, a ^ 3] := by
  refine frame_eq_of_cols _ _ _ (by ext i; cases i using fin4_rec <;> rfl)
    (by ext i; cases i using fin4_rec <;> simp [jordan4, Matrix.mulVec, dotProduct, Fin.sum_univ_four])
    (by ext i; cases i using fin4_rec <;> simp [jordan4, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring)
    (by ext i; cases i using fin4_rec <;> simp [jordan4, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring)

theorem jordan4_frame_det (a : ℂ) :
    (frame (jordan4 a) ![0, 0, 0, 1]).det = 1 := by
  rw [jordan4_frame, Matrix.det_succ_row_zero]
  simp [Matrix.det_fin_three, Fin.sum_univ_succ, Matrix.submatrix_apply, Fin.succAbove]
  norm_num

/-- A cyclic matrix with fourth-power characteristic polynomial is similar
to the single length-four Jordan block. -/
theorem exists_fourth_power_frame (M : AssemblyMatrix) (hc : AssemblyCyclic M)
    (a : ℂ) (hp : M.charpoly = (X - C a) ^ 4) :
    ∃ P : AssemblyMatrixˣ, M = P.val * jordan4 a * P.inv := by
  apply similarity_of_charpoly M (jordan4 a) hc ![0, 0, 0, 1]
  · apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [jordan4_frame_det]
    exact isUnit_one
  · rw [jordan4_charpoly]
    exact hp

end Maxrank444.Step1Closure.CommutantBlockFrame
