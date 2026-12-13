module

public import Maxrank444.Closure.FixedRootSystem
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The zero-skew exit for a selected fixed root

The frame and its nonempty joint chart are inputs. No frame construction or
pivot selection is performed here. A fixed representative is transported
modulo `I,M` across each symmetrizer fiber before polynomial continuation.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.FixedRootCommutingExit

open scoped BigOperators Matrix
open Step1Closure

abbrev Polynomial := FixedSymmetrizerChart.Polynomial

/-- An identity on a nonempty polynomial basic open holds everywhere. -/
theorem polynomial_continuation {σ : Type*} (r p : MvPolynomial σ ℂ)
    (hne : ∃ z, MvPolynomial.eval z r ≠ 0)
    (hp : ∀ z, MvPolynomial.eval z r ≠ 0 → MvPolynomial.eval z p = 0) : p = 0 := by
  have hr : r ≠ 0 := by
    rintro rfl
    simp at hne
  have hz : r * p = 0 := MvPolynomial.funext fun z ↦ by
    by_cases h : MvPolynomial.eval z r = 0
    · simp [h]
    · simp [hp z h]
  exact (mul_eq_zero.mp hz).resolve_left hr

/-- With zero root skew and nonzero transverse Pfaffian, every Pfaffian-zero
member has zero transverse coordinate in the coefficient frame. -/
theorem transverse_zero (T : Tensor3 ℂ 4 4 4) (F : AssemblyMatrix)
    (c p : AssemblyVector) (ω : AssemblyMatrix) (hc : AssemblyCyclicData T c ω)
    (hI : assemblyCombination T (F.col 0) = 1)
    (hM : assemblyCombination T (F.col 1) = assemblyCombination T c)
    (hz : assemblySkewFor ω (assemblyCombination T (F.col 2)) = 0)
    (hd : assemblyPfaffian (assemblySkewFor ω (assemblyCombination T (F.col 3))) ≠ 0)
    (hp : assemblyPfaffian (assemblySkewFor ω (assemblyCombination T (F.mulVec p))) = 0) :
    p 3 = 0 := by
  rw [FixedRootSystem.frame_skew T F c p ω hc hI hM, hz, smul_zero, zero_add] at hp
  have he (S : AssemblyMatrix) (t : ℂ) :
      assemblyPfaffian (t • S) = t ^ 2 * assemblyPfaffian S := by
    simp only [assemblyPfaffian, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [he] at hp
  exact (pow_eq_zero_iff (by decide)).mp ((mul_eq_zero.mp hp).resolve_right hd)

/-- Fixed-root uniqueness modulo `I,M`, in the zero-skew chart. -/
theorem root_mod_affine (T : Tensor3 ℂ 4 4 4) (F : AssemblyMatrix)
    (c b : AssemblyVector) (ω : AssemblyMatrix) (hc : AssemblyCyclicData T c ω)
    (hF : IsUnit F) (hI : assemblyCombination T (F.col 0) = 1)
    (hM : assemblyCombination T (F.col 1) = assemblyCombination T c)
    (hz : assemblySkewFor ω (assemblyCombination T (F.col 2)) = 0)
    (hd : assemblyPfaffian (assemblySkewFor ω (assemblyCombination T (F.col 3))) ≠ 0)
    (hb : assemblyPfaffian (assemblySkewFor ω (assemblyCombination T b)) = 0) :
    ∃ α β γ : ℂ, assemblyCombination T b =
      α • 1 + β • assemblyCombination T c + γ • assemblyCombination T (F.col 2) := by
  obtain ⟨p, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hF b
  have hp := transverse_zero T F c p ω hc hI hM hz hd hb
  refine ⟨p 0, p 1, p 2, ?_⟩
  rw [FixedRootSystem.combination_frame]
  simp [Fin.sum_univ_succ, hp, hI, hM, add_assoc]

/-- Consequently the same fixed representative has zero skew at this form. -/
theorem skew_zero_of_pfaffian_zero (T : Tensor3 ℂ 4 4 4) (F : AssemblyMatrix)
    (c b : AssemblyVector) (ω : AssemblyMatrix) (hc : AssemblyCyclicData T c ω)
    (hF : IsUnit F) (hI : assemblyCombination T (F.col 0) = 1)
    (hM : assemblyCombination T (F.col 1) = assemblyCombination T c)
    (hz : assemblySkewFor ω (assemblyCombination T (F.col 2)) = 0)
    (hd : assemblyPfaffian (assemblySkewFor ω (assemblyCombination T (F.col 3))) ≠ 0)
    (hb : assemblyPfaffian (assemblySkewFor ω (assemblyCombination T b)) = 0) :
    assemblySkewFor ω (assemblyCombination T b) = 0 := by
  obtain ⟨p, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hF b
  have hp := transverse_zero T F c p ω hc hI hM hz hd hb
  rw [FixedRootSystem.frame_skew T F c p ω hc hI hM, hp, hz]
  simp

/-- Specialize only the slice coordinates; keep all four form coordinates. -/
def specializeSlice (c : AssemblyVector) : Polynomial →+* MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (Sum.elim (fun i ↦ MvPolynomial.C (c i)) MvPolynomial.X)

theorem eval_specializeSlice (c s : AssemblyVector) (p : Polynomial) :
    MvPolynomial.eval s (specializeSlice c p) = MvPolynomial.eval (Sum.elim c s) p :=
  (MvPolynomial.eval_assoc
    (Sum.elim (fun i ↦ MvPolynomial.C (c i)) MvPolynomial.X) s p).symm.trans
      (congrArg (fun f ↦ MvPolynomial.eval f p)
        (funext (Sum.rec (fun i ↦ MvPolynomial.eval_C (c i))
          (fun i ↦ MvPolynomial.eval_X i))))

/-- Continuation along a fixed slice, including singular form coordinates. -/
theorem fiber_continuation (r p : Polynomial) (c s₀ : AssemblyVector)
    (hr : MvPolynomial.eval (Sum.elim c s₀) r ≠ 0)
    (hp : ∀ s : AssemblyVector, MvPolynomial.eval (Sum.elim c s) r ≠ 0 →
      MvPolynomial.eval (Sum.elim c s) p = 0) (s : AssemblyVector) :
    MvPolynomial.eval (Sum.elim c s) p = 0 := by
  have hz := polynomial_continuation (specializeSlice c r) (specializeSlice c p)
    ⟨s₀, (eval_specializeSlice c s₀ r).trans_ne hr⟩
    (fun t ht ↦ (eval_specializeSlice c t p).trans
      (hp t ((eval_specializeSlice c t r) ▸ ht)))
  rw [← eval_specializeSlice c s p, hz, map_zero]

/-- The numerator of the skew of a fixed matrix is polynomial in the chart. -/
def skewNumerator (T : Tensor3 ℂ 4 4 4) (x : AssemblyVector) (B : AssemblyMatrix) :
    Matrix (Fin 4) (Fin 4) Polynomial :=
  FixedSymmetrizerChart.numerator T x * B.map MvPolynomial.C -
    B.transpose.map MvPolynomial.C * FixedSymmetrizerChart.numerator T x

theorem eval_skewNumerator (T : Tensor3 ℂ 4 4 4) (x c s : AssemblyVector)
    (B : AssemblyMatrix)
    (hd : MvPolynomial.eval (Sum.elim c s) (FixedSymmetrizerChart.denominator T x) ≠ 0) :
    (skewNumerator T x B).map (MvPolynomial.eval (Sum.elim c s)) =
      MvPolynomial.eval (Sum.elim c s) (FixedSymmetrizerChart.denominator T x) •
        assemblySkewFor (FixedSymmetrizerChart.chart T x c s) B := by
  have he : (skewNumerator T x B).map (MvPolynomial.eval (Sum.elim c s)) =
      assemblySkewFor
        ((FixedSymmetrizerChart.numerator T x).map (MvPolynomial.eval (Sum.elim c s)))
        B := by
    ext i j
    simp [skewNumerator, assemblySkewFor, Matrix.mul_apply]
  rw [he, FixedSymmetrizerChart.eval_numerator_eq_smul T x c s hd]
  simp only [assemblySkewFor, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

/-- A nonsingular chart form forces the cyclic denominator to be nonzero. -/
theorem denominator_ne_zero (T : Tensor3 ℂ 4 4 4) (x c s : AssemblyVector)
    (hdet : (FixedSymmetrizerChart.chart T x c s).det ≠ 0) :
    MvPolynomial.eval (Sum.elim c s) (FixedSymmetrizerChart.denominator T x) ≠ 0 := by
  intro hd
  have hz : FixedSymmetrizerChart.chart T x c s = 0 := by
    ext i j
    simp [FixedSymmetrizerChart.chart, hd]
  apply hdet
  rw [hz, Matrix.det_zero]

/-- A fixed matrix with zero skew on a nonempty chart fiber has zero skew
at every form coordinate in that fiber. -/
theorem skew_zero_on_fiber (T : Tensor3 ℂ 4 4 4) (x c s₀ : AssemblyVector)
    (r : Polynomial) (B : AssemblyMatrix)
    (hc : AssemblyCyclicData T c (FixedSymmetrizerChart.chart T x c s₀))
    (hr : MvPolynomial.eval (Sum.elim c s₀) r ≠ 0)
    (hz : ∀ s : AssemblyVector, MvPolynomial.eval (Sum.elim c s) r ≠ 0 →
      assemblySkewFor (FixedSymmetrizerChart.chart T x c s) B = 0)
    (s : AssemblyVector) : assemblySkewFor (FixedSymmetrizerChart.chart T x c s) B = 0 := by
  have hd₀ := denominator_ne_zero T x c s₀ hc.2.2.1
  have hd (t : AssemblyVector) :
      MvPolynomial.eval (Sum.elim c t) (FixedSymmetrizerChart.denominator T x) ≠ 0 := by
    simpa only [FixedSymmetrizerChart.eval_denominator] using hd₀
  have hp (i j : Fin 4) :
      MvPolynomial.eval (Sum.elim c s) (skewNumerator T x B i j) = 0 := by
    apply fiber_continuation r _ c s₀ hr
    intro t ht
    have he := congrFun (congrFun (eval_skewNumerator T x c t B (hd t)) i) j
    simpa only [Matrix.map_apply, hz t ht, smul_zero, Matrix.zero_apply] using he
  have he := eval_skewNumerator T x c s B (hd s)
  ext i j
  have hij := congrFun (congrFun he i) j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, hp] at hij
  exact (mul_eq_zero.mp hij.symm).resolve_left (hd s)

/-- Testing the continued skew at `ω` and `ωM` proves commutation. -/
theorem commute_of_skew_zero_on_fiber (T : Tensor3 ℂ 4 4 4)
    (x c s₀ : AssemblyVector) (r : Polynomial) (B : AssemblyMatrix)
    (hc : AssemblyCyclicData T c (FixedSymmetrizerChart.chart T x c s₀))
    (hr : MvPolynomial.eval (Sum.elim c s₀) r ≠ 0)
    (hz : ∀ s : AssemblyVector, MvPolynomial.eval (Sum.elim c s) r ≠ 0 →
      assemblySkewFor (FixedSymmetrizerChart.chart T x c s) B = 0) :
    Commute B (assemblyCombination T c) := by
  let M := assemblyCombination T c
  let ω := FixedSymmetrizerChart.chart T x c s₀
  have hd := denominator_ne_zero T x c s₀ hc.2.2.1
  have hx : AssemblyCyclicVector M x :=
    Matrix.linearIndependent_col_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr
        (isUnit_iff_ne_zero.mpr ((FixedSymmetrizerChart.eval_denominator T x c s₀) ▸ hd)))
  have hshift : (ω * M) * M = M.transpose * (ω * M) :=
    (congrArg (fun N : AssemblyMatrix ↦ N * M) hc.2.2.2).trans
      (Matrix.mul_assoc _ _ _)
  have ht := skew_zero_on_fiber T x c s₀ r B hc hr hz ((ω * M).mulVec x)
  rw [FixedSymmetrizerChart.chart_at T c (ω * M) x hx hshift] at ht
  exact FixedRootSystem.commute_of_two_selfadjoint M B ω
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hc.2.2.1))
    (sub_eq_zero.mp (hz s₀ hr)) (sub_eq_zero.mp ht)

/-- Independence of the represented matrices implies invertibility of the
coefficient frame; no determinant or pivot is selected. -/
theorem frame_isUnit (T : Tensor3 ℂ 4 4 4) (F : AssemblyMatrix)
    (c : AssemblyVector) (hI : assemblyCombination T (F.col 0) = 1)
    (hM : assemblyCombination T (F.col 1) = assemblyCombination T c)
    (hli : LinearIndependent ℂ ![1, assemblyCombination T c,
      assemblyCombination T (F.col 2), assemblyCombination T (F.col 3)]) : IsUnit F := by
  let L : AssemblyVector →ₗ[ℂ] AssemblyMatrix :=
    { toFun := assemblyCombination T
      map_add' := fun a b ↦ by
        simp [assemblyCombination, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a b ↦ by
        simp [assemblyCombination, smul_smul, Finset.smul_sum] }
  have he : L ∘ F.col = ![1, assemblyCombination T c,
      assemblyCombination T (F.col 2), assemblyCombination T (F.col 3)] := by
    funext i
    fin_cases i
    · exact hI
    · exact hM
    · rfl
    · rfl
  exact Matrix.linearIndependent_col_iff_isUnit.mp
    (LinearIndependent.of_comp L (he ▸ hli))

/-- If the second representative is independent modulo `I,M`, its scale in
`root_mod_affine` is nonzero. Thus the quotient root line is unchanged. -/
theorem root_mod_affine_nonzero (T : Tensor3 ℂ 4 4 4) (F : AssemblyMatrix)
    (c b : AssemblyVector) (ω : AssemblyMatrix) (hc : AssemblyCyclicData T c ω)
    (hF : IsUnit F) (hI : assemblyCombination T (F.col 0) = 1)
    (hM : assemblyCombination T (F.col 1) = assemblyCombination T c)
    (hz : assemblySkewFor ω (assemblyCombination T (F.col 2)) = 0)
    (hd : assemblyPfaffian (assemblySkewFor ω (assemblyCombination T (F.col 3))) ≠ 0)
    (hb : assemblyPfaffian (assemblySkewFor ω (assemblyCombination T b)) = 0)
    (hli : LinearIndependent ℂ ![1, assemblyCombination T c, assemblyCombination T b]) :
    ∃ α β γ : ℂ, γ ≠ 0 ∧ assemblyCombination T b =
      α • 1 + β • assemblyCombination T c + γ • assemblyCombination T (F.col 2) := by
  obtain ⟨α, β, γ, he⟩ := root_mod_affine T F c b ω hc hF hI hM hz hd hb
  refine ⟨α, β, γ, ?_, he⟩
  intro hγ
  rw [hγ, zero_smul, add_zero] at he
  have hrel : ∑ i : Fin 3, (![α, β, -1] : Fin 3 → ℂ) i •
      (![1, assemblyCombination T c, assemblyCombination T b] : Fin 3 → AssemblyMatrix) i = 0 := by
    simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.sum_univ_zero, add_zero, neg_smul, one_smul]
    rw [he]
    module
  have h := Fintype.linearIndependent_iff.mp hli _ hrel (2 : Fin 3)
  norm_num at h

/-- The commuting exit for the selected polynomial fixed root. The universal
root equations are exactly those in `FixedDoubleRoot`, with the witnesses
specified as columns 2 and 3 of the supplied frame. No further hypothesis is
needed: nonsingularity of the symmetrizer chart and of the coefficient frame
are consequences of the stated cyclic data and matrix independence.

Freeze the auxiliary coordinates at the chart witness. Quotient uniqueness
then transfers zero skew to that fixed representative on each fiber, and
continuation proves its commutation with the cyclic slice. The resulting
basic open uses only the slice coordinates, so it is an `AssemblyGeneral`
witness in the original coordinates.
-/
theorem general_commuting_of_fixed_root_chart
    (T : Tensor3 ℂ 4 4 4) (x : AssemblyVector) (r : Polynomial)
    (E : Matrix (Fin 4) (Fin 4) Polynomial)
    (hnonempty : ∃ c s : AssemblyVector, MvPolynomial.eval (Sum.elim c s) r ≠ 0)
    (hchart : ∀ c s : AssemblyVector, MvPolynomial.eval (Sum.elim c s) r ≠ 0 →
      let F := E.map (MvPolynomial.eval (Sum.elim c s))
      let ω := FixedSymmetrizerChart.chart T x c s
      let A := assemblyCombination T (F.col 2)
      let D := assemblyCombination T (F.col 3)
      AssemblyCyclicData T c ω ∧
        assemblyCombination T (F.col 0) = 1 ∧
        assemblyCombination T (F.col 1) = assemblyCombination T c ∧
        LinearIndependent ℂ ![1, assemblyCombination T c, A, D] ∧
        assemblyPfaffian (assemblySkewFor ω D) ≠ 0 ∧
        (∀ ρ : AssemblyMatrix, AssemblyCyclicData T c ρ →
          assemblyPfaffian (assemblySkewFor ρ A) = 0 ∧
          assemblyPfaffianLinear (assemblySkewFor ρ A) (assemblySkewFor ρ D) = 0) ∧
        assemblySkewFor ω A = 0) :
    AssemblyGeneral T (CommutingMember T) := by
  obtain ⟨c₀, s₀, hr₀⟩ := hnonempty
  let q : MvPolynomial (Fin 4 ⊕ (Fin 4 × Fin 4)) ℂ :=
    MvPolynomial.rename Sum.inl (FixedLiftRationalSelection.freezeAux s₀ r)
  have hq (c : AssemblyVector) (ω : AssemblyMatrix) :
      MvPolynomial.eval (Sum.elim c (fun ij ↦ ω ij.1 ij.2)) q =
        MvPolynomial.eval (Sum.elim c s₀) r := by
    rw [MvPolynomial.eval_rename]
    exact FixedLiftRationalSelection.eval_freezeAux s₀ r c
  refine ⟨q, ⟨c₀, FixedSymmetrizerChart.chart T x c₀ s₀,
    (hchart c₀ s₀ hr₀).1, (hq c₀ _).trans_ne hr₀⟩, ?_⟩
  intro c ω _ hqne
  have hr : MvPolynomial.eval (Sum.elim c s₀) r ≠ 0 := (hq c ω) ▸ hqne
  obtain ⟨hc, hI, hM, hli, _, hfixed, _⟩ := hchart c s₀ hr
  have hcomm := commute_of_skew_zero_on_fiber T x c s₀ r
    (assemblyCombination T ((E.map (MvPolynomial.eval (Sum.elim c s₀))).col 2))
    hc hr (by
      intro s hs
      obtain ⟨hc', hI', hM', hli', hd', _, hz'⟩ := hchart c s hs
      exact skew_zero_of_pfaffian_zero T _ c _ _ hc'
        (frame_isUnit T _ c hI' hM' hli') hI' hM' hz' hd'
        (hfixed _ hc').1)
  exact FixedCommutingChart.commutingMember_of_root_basis T c _ _ ω hli hcomm

end Maxrank444.FixedRootCommutingExit
