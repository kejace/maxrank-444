module

public import Maxrank444.Closure.FixedRootSystem

/-!
# A fixed-root chart with a pivot chosen at one witness

Only the row and column indices of the skew matrix are permuted. The
coefficient frame remains fixed, and the kernel columns are transported
back to the original vector coordinates.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.FixedRootPivot

open Step1Closure Step1Closure.FixedRootSystem
open scoped BigOperators Matrix

/-- The standard skew-kernel columns, returned to the original coordinates. -/
def pivotKernel {R : Type*} [CommRing R]
    (S : Matrix (Fin 4) (Fin 4) R) (e : Equiv.Perm (Fin 4)) :
    Matrix (Fin 4) (Fin 2) R :=
  (skewKernel (S.submatrix e e)).submatrix e.symm id

theorem map_pivotKernel {R F : Type*} [CommRing R] [CommRing F]
    (f : R →+* F) (S : Matrix (Fin 4) (Fin 4) R) (e : Equiv.Perm (Fin 4)) :
    (pivotKernel S e).map f = pivotKernel (S.map f) e := by
  change ((skewKernel (S.submatrix e e)).map f).submatrix e.symm id = _
  rw [map_skewKernel]
  rfl

/-- Simultaneous permutations preserve skew symmetry. -/
theorem skew_submatrix (S : AssemblyMatrix) (hs : S.transpose = -S)
    (e : Equiv.Perm (Fin 4)) :
    (S.submatrix e e).transpose = -(S.submatrix e e) :=
  funext fun i ↦ funext fun j ↦ congrFun (congrFun hs (e i)) (e j)

/-- Zero Pfaffian transports through its determinant square, without a sign choice.
Adapted from `ZeroComponentCover.pfaffian_zero_submatrix`. -/
theorem pfaffian_zero_submatrix (S : AssemblyMatrix) (hs : S.transpose = -S)
    (hp : assemblyPfaffian S = 0) (e : Equiv.Perm (Fin 4)) :
    assemblyPfaffian (S.submatrix e e) = 0 := by
  have hd : (S.submatrix e e).det = 0 := by
    rw [Matrix.det_submatrix_equiv_self,
      UpperBound.Step1Pfaffian.det_eq_pf4_sq S hs]
    change assemblyPfaffian S ^ 2 = 0
    rw [hp, zero_pow two_ne_zero]
  have he := UpperBound.Step1Pfaffian.det_eq_pf4_sq
    (S.submatrix e e) (skew_submatrix S hs e)
  change (S.submatrix e e).det = assemblyPfaffian (S.submatrix e e) ^ 2 at he
  exact eq_zero_of_pow_eq_zero (he.symm.trans hd)

/-- Choose a pivot permutation from any nonzero skew matrix.
Adapted from the permutation step of `ZeroComponentCover.exists_wedge`. -/
theorem exists_pivot (S : AssemblyMatrix) (hs : S.transpose = -S) (hne : S ≠ 0) :
    ∃ e : Equiv.Perm (Fin 4), S (e 0) (e 1) ≠ 0 := by
  classical
  obtain ⟨p, q, hpq⟩ : ∃ p q, S p q ≠ 0 := by
    by_contra! h
    exact hne (by ext i j; exact h i j)
  have hne : p ≠ q := by
    intro he
    subst q
    exact hpq (CharZero.eq_neg_self_iff.mp (congrFun (congrFun hs p) p))
  let e₀ := Equiv.swap (0 : Fin 4) p
  let r := e₀.symm q
  have hr : r ≠ 0 := by
    intro he
    have hq : q = p := by
      calc
        q = e₀ r := (e₀.apply_symm_apply q).symm
        _ = e₀ 0 := congrArg e₀ he
        _ = p := Equiv.swap_apply_left 0 p
    exact hne hq.symm
  let e := (Equiv.swap (1 : Fin 4) r).trans e₀
  have he₀ : e 0 = p := by
    change e₀ (Equiv.swap 1 r 0) = p
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hr)]
    exact Equiv.swap_apply_left 0 p
  have he₁ : e 1 = q := by
    change e₀ (Equiv.swap 1 r 1) = q
    rw [Equiv.swap_apply_left]
    exact e₀.apply_symm_apply q
  exact ⟨e, by simpa only [he₀, he₁] using hpq⟩

/-- The transported columns are independent wherever the selected entry is nonzero. -/
theorem pivotKernel_independent (S : AssemblyMatrix) (e : Equiv.Perm (Fin 4))
    (hp : S (e 0) (e 1) ≠ 0) : LinearIndependent ℂ (pivotKernel S e).col := by
  exact (skewKernel_independent (S.submatrix e e) hp).map'
    (LinearEquiv.funCongrLeft ℂ ℂ e.symm).toLinearMap (LinearEquiv.ker _)

/-- Transporting the columns back makes them kernel vectors of the original skew. -/
theorem skew_mul_pivotKernel (S : AssemblyMatrix) (hs : S.transpose = -S)
    (hp : assemblyPfaffian S = 0) (e : Equiv.Perm (Fin 4)) :
    S * pivotKernel S e = 0 := by
  let U := S.submatrix e e
  have hU : U.submatrix e.symm e.symm = S := by
    ext i j
    simp [U]
  have h := Matrix.submatrix_mul_equiv U (skewKernel U) e.symm e.symm id
  rw [hU, skew_mul_kernel U (skew_submatrix S hs e)
    (pfaffian_zero_submatrix S hs hp e)] at h
  exact h

/-- A selected pivot certifies rank two in the original coordinates. -/
theorem skew_rank_two_of_pivot (S : AssemblyMatrix) (hs : S.transpose = -S)
    (hp : assemblyPfaffian S = 0) (e : Equiv.Perm (Fin 4))
    (hne : S (e 0) (e 1) ≠ 0) : S.rank = 2 :=
  (Matrix.rank_submatrix S e e).symm.trans
    (skew_rank_two _ (skew_submatrix S hs e) (pfaffian_zero_submatrix S hs hp e) hne)

/-- Normalize a pointwise lift using a pivot in arbitrary skew coordinates.
This adapts `FixedRootSystem.normalized_invariantLift_at`; neither the
coefficient frame nor the tensor slices are permuted. -/
theorem normalized_invariantLift_at (T : Tensor3 ℂ 4 4 4) (E : AssemblyMatrix)
    (c : AssemblyVector) (ω : AssemblyMatrix) (hω : AssemblyCyclicData T c ω)
    (hE : IsUnit E) (hI : assemblyCombination T (E.col 0) = 1)
    (hM : assemblyCombination T (E.col 1) = assemblyCombination T c)
    (hroot : assemblyPfaffian (assemblySkewFor ω (assemblyCombination T (E.col 2))) = 0)
    (hlinear : assemblyPfaffianLinear
      (assemblySkewFor ω (assemblyCombination T (E.col 2)))
      (assemblySkewFor ω (assemblyCombination T (E.col 3))) = 0)
    (htrans : assemblyPfaffian (assemblySkewFor ω (assemblyCombination T (E.col 3))) ≠ 0)
    (e : Equiv.Perm (Fin 4))
    (hpivot : assemblySkewFor ω (assemblyCombination T (E.col 2)) (e 0) (e 1) ≠ 0)
    (hlift : ∃ b, InvariantLiftAt T c b) :
    ∃ α β : ℂ,
      assemblyCombination T (E.mulVec ![α, β, 1, 0]) *
        pivotKernel (assemblySkewFor ω (assemblyCombination T (E.col 2))) e = 0 ∧
      InvariantLiftAt T c (E.mulVec ![α, β, 1, 0]) := by
  obtain ⟨b, hb⟩ := hlift
  obtain ⟨p, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hE b
  have hpolar : UpperBound.Step1Pfaffian.pf4Polar
      (assemblySkewFor ω (assemblyCombination T (E.col 2)))
      (assemblySkewFor ω (assemblyCombination T (E.col 3))) = 0 := by
    rw [polar_eq_neg_pfaffianLinear, hlinear, neg_zero]
  have hp₃ := invariantLift_transverse_zero T E c p ω hω hI hM hroot hpolar htrans hb
  have hp₂ := invariantLift_root_coordinate_ne_zero T E c p hω.1 hI hM hb hp₃
  have hn : (p 2)⁻¹ • p = ![p 0 / p 2, p 1 / p 2, 1, 0] := by
    ext i
    fin_cases i <;> simp [hp₃, hp₂, div_eq_mul_inv, mul_comm]
  let b' := E.mulVec ![p 0 / p 2, p 1 / p 2, 1, 0]
  have hb' : InvariantLiftAt T c b' := by
    have hh := invariantLift_smul T c (E.mulVec p) hb (p 2)⁻¹ (inv_ne_zero hp₂)
    rw [← Matrix.mulVec_smul, hn] at hh
    exact hh
  let S := assemblySkewFor ω (assemblyCombination T (E.col 2))
  have hS : assemblySkewFor ω (assemblyCombination T b') = S := by
    simpa [b', S] using
      frame_skew T E c ![p 0 / p 2, p 1 / p 2, 1, 0] ω hω hI hM
  have hs : S.transpose = -S := UpperBound.Step1Pfaffian.Ω_transpose _ _ hω.2.1
  have hle : LinearMap.ker (assemblyCombination T b').mulVecLin ≤
      LinearMap.ker S.mulVecLin := by
    rw [← hS]
    exact invariantLift_kernel_le T c b' hb' ω hω
  have hker : LinearMap.ker (assemblyCombination T b').mulVecLin =
      LinearMap.ker S.mulVecLin := Submodule.eq_of_le_of_finrank_eq hle
        ((FixedCommutingChart.rankTwo_kernel_finrank _ hb'.1).trans
          (FixedCommutingChart.rankTwo_kernel_finrank S
            (skew_rank_two_of_pivot S hs hroot e hpivot)).symm)
  refine ⟨p 0 / p 2, p 1 / p 2, ?_, hb'⟩
  ext i j
  have hx : (pivotKernel S e).col j ∈ LinearMap.ker S.mulVecLin :=
    funext fun k ↦ congrFun (congrFun (skew_mul_pivotKernel S hs hroot e) k) j
  rw [← hker] at hx
  exact congrFun hx i

/-- Complete fixed-root selection with nonzero skew required at just one witness.

All the other fixed-root chart conditions are those of
`FixedRootSystem.rankTwoLiftFamily_of_fixed_root_chart`. We choose an entry
`S (e 0) (e 1)` at the witness and shrink the basic open to
`r * S (e 0) (e 1) ≠ 0`. The polynomial kernel matrix supplied to
`rankTwoLiftFamily_of_normalized_root_chart` is `pivotKernel S e`.
-/
theorem rankTwoLiftFamily_of_fixed_root_chart
    (T : Tensor3 ℂ 4 4 4) (x : AssemblyVector) (r : Polynomial)
    (E S : Matrix (Fin 4) (Fin 4) Polynomial)
    (hnonempty : ∃ c s : AssemblyVector,
      MvPolynomial.eval (Sum.elim c s) r ≠ 0 ∧
        S.map (MvPolynomial.eval (Sum.elim c s)) ≠ 0)
    (hchart : ∀ c s : AssemblyVector, MvPolynomial.eval (Sum.elim c s) r ≠ 0 →
      let ev := MvPolynomial.eval (Sum.elim c s)
      let F := E.map ev
      let ω := FixedSymmetrizerChart.chart T x c s
      let A := assemblyCombination T (F.col 2)
      let D := assemblyCombination T (F.col 3)
      AssemblyCyclicData T c ω ∧ IsUnit F ∧
        assemblyCombination T (F.col 0) = 1 ∧
        assemblyCombination T (F.col 1) = assemblyCombination T c ∧
        assemblyPfaffian (assemblySkewFor ω A) = 0 ∧
        assemblyPfaffianLinear (assemblySkewFor ω A) (assemblySkewFor ω D) = 0 ∧
        assemblyPfaffian (assemblySkewFor ω D) ≠ 0 ∧
        S.map ev = assemblySkewFor ω A ∧
        ∃ b, InvariantLiftAt T c b) : RankTwoLiftFamily T := by
  obtain ⟨c₀, s₀, hr₀, hne₀⟩ := hnonempty
  obtain ⟨hc₀, hE₀, hI₀, hM₀, _, _, _, hS₀, _⟩ := hchart c₀ s₀ hr₀
  have hs₀ : (S.map (MvPolynomial.eval (Sum.elim c₀ s₀))).transpose =
      -(S.map (MvPolynomial.eval (Sum.elim c₀ s₀))) := by
    rw [hS₀]
    exact UpperBound.Step1Pfaffian.Ω_transpose _ _ hc₀.2.1
  obtain ⟨e, he⟩ := exists_pivot _ hs₀ hne₀
  let r' := r * S (e 0) (e 1)
  have hr'₀ : MvPolynomial.eval (Sum.elim c₀ s₀) r' ≠ 0 := by
    change MvPolynomial.eval (Sum.elim c₀ s₀) (r * S (e 0) (e 1)) ≠ 0
    rw [map_mul]
    exact mul_ne_zero hr₀ he
  apply rankTwoLiftFamily_of_normalized_root_chart T r' E (pivotKernel S e)
  · refine ⟨c₀, s₀, hc₀.1, hr'₀, hE₀, hI₀, hM₀, ?_⟩
    rw [map_pivotKernel]
    exact pivotKernel_independent _ e he
  · intro c s _ hr'
    have hm : MvPolynomial.eval (Sum.elim c s) r *
        MvPolynomial.eval (Sum.elim c s) (S (e 0) (e 1)) ≠ 0 := by
      simpa only [r', map_mul] using hr'
    obtain ⟨hc, hE, hI, hM, hroot, hlinear, htrans, hS, hlift⟩ :=
      hchart c s (left_ne_zero_of_mul hm)
    dsimp only
    rw [map_pivotKernel, hS]
    apply normalized_invariantLift_at T _ c _ hc hE hI hM hroot hlinear htrans e
      _ hlift
    rw [← hS]
    exact right_ne_zero_of_mul hm

end Maxrank444.FixedRootPivot
