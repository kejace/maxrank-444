module

public import Maxrank444.Closure.FixedRootFiber

/-!
# Generic alternatives for a fixed double root

The only additional input is propagation of a good fixed-root point to a
general good point. The commuting/invariant split uses maximal minors of
two commutator columns, without any openness assertion for the good test.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.FixedRootGeneric

open Step1Closure
open scoped BigOperators Matrix

/-- The commutators of two complementary members, flattened into columns. -/
def commutatorColumns {R : Type*} [CommRing R]
    (M A D : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 4 × Fin 4) (Fin 2) R :=
  fun ij k ↦ ![(M * A - A * M) ij.1 ij.2, (M * D - D * M) ij.1 ij.2] k

/-- A noncommuting fiber has two independent complementary commutators. -/
theorem commutatorColumns_independent (T : Tensor3 ℂ 4 4 4)
    (c a d : AssemblyVector) (ω : AssemblyMatrix)
    (hli : LinearIndependent ℂ ![1, assemblyCombination T c,
      assemblyCombination T a, assemblyCombination T d])
    (hno : ¬ CommutingMember T c ω) :
    LinearIndependent ℂ (commutatorColumns (assemblyCombination T c)
      (assemblyCombination T a) (assemblyCombination T d)).col := by
  apply Fintype.linearIndependent_iff.mpr
  intro f hf
  let B := assemblyCombination T (f 0 • a + f 1 • d)
  have he : B = f 0 • assemblyCombination T a + f 1 • assemblyCombination T d :=
    MovingRootSkewRank.combination_add_smul T a d (f 0) (f 1)
  have hcomm : assemblyCombination T c * B = B * assemblyCombination T c := by
    ext i j
    have hh := congrFun hf (i, j)
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
      Matrix.col, Matrix.transpose_apply, commutatorColumns, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul,
      Pi.add_apply, Pi.zero_apply, Matrix.sub_apply, Fin.succ_zero_eq_one] at hh
    simp only [he, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination hh
  have hpair : LinearIndependent ℂ ![(1 : AssemblyMatrix), assemblyCombination T c] := by
    have hh := hli.comp (fun i : Fin 2 ↦ i.castSucc.castSucc)
      (Fin.castSucc_injective 3 |>.comp (Fin.castSucc_injective 2))
    have heq : (![1, assemblyCombination T c, assemblyCombination T a,
        assemblyCombination T d] : Fin 4 → AssemblyMatrix) ∘
        (fun i : Fin 2 ↦ i.castSucc.castSucc) = ![1, assemblyCombination T c] := by
      ext i
      fin_cases i <;> rfl
    exact heq ▸ hh
  have hmem : B ∈ Submodule.span ℂ (Set.range ![(1 : AssemblyMatrix),
      assemblyCombination T c]) := by
    by_contra hn
    apply hno
    refine ⟨f 0 • a + f 1 • d, ?_, hcomm⟩
    have hs : Fin.snoc ![(1 : AssemblyMatrix), assemblyCombination T c] B =
        ![1, assemblyCombination T c, B] := by
      ext i
      fin_cases i <;> rfl
    exact hs ▸ hpair.finSnoc hn
  obtain ⟨α, β, hab⟩ := (Submodule.mem_span_pair.mp
    (show B ∈ Submodule.span ℂ {(1 : AssemblyMatrix), assemblyCombination T c} by
      simpa only [Matrix.range_cons_cons_empty] using hmem))
  have hrel : ∑ i : Fin 4, (![α, β, -f 0, -f 1] : Fin 4 → ℂ) i •
      (![1, assemblyCombination T c, assemblyCombination T a,
        assemblyCombination T d] : Fin 4 → AssemblyMatrix) i = 0 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ, neg_smul]
    calc
      _ = (α • 1 + β • assemblyCombination T c) -
          (f 0 • assemblyCombination T a + f 1 • assemblyCombination T d) := by module
      _ = 0 := sub_eq_zero.mpr (hab.trans he)
  have hz := Fintype.linearIndependent_iff.mp hli _ hrel
  intro i
  fin_cases i
  · simpa using hz 2
  · simpa using hz 3

/-- Independence of both complementary commutators excludes every member
of the commutant outside the affine span of `I,M`. -/
theorem no_commutingMember_of_columns (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (c a d : AssemblyVector) (ω : AssemblyMatrix)
    (hframe : LinearIndependent ℂ ![Pi.single 0 1, c, a, d])
    (hinj : Function.Injective (commutatorColumns (assemblyCombination T c)
      (assemblyCombination T a) (assemblyCombination T d)).mulVec) :
    ¬ CommutingMember T c ω := by
  classical
  rintro ⟨b, hb, hcomm⟩
  let F := basisOfPiSpaceOfLinearIndependent hframe
  let p := F.repr b
  have hI : assemblyCombination T (Pi.single 0 1) = 1 := by
    simp [assemblyCombination, hT]
  have happ (u : AssemblyVector) :
      MovingRootSkewRank.combinationLinear T u = assemblyCombination T u := rfl
  have he : assemblyCombination T b = p 0 • 1 + p 1 • assemblyCombination T c +
      p 2 • assemblyCombination T a + p 3 • assemblyCombination T d := by
    have hh := congrArg (MovingRootSkewRank.combinationLinear T) (F.sum_repr b)
    simp only [map_sum, map_smul] at hh
    simpa [p, F, coe_basisOfPiSpaceOfLinearIndependent, Fin.sum_univ_succ,
      happ, hI, add_assoc] using hh.symm
  have hz : (commutatorColumns (assemblyCombination T c)
      (assemblyCombination T a) (assemblyCombination T d)).mulVec ![p 2, p 3] = 0 := by
    ext ij
    obtain ⟨i, j⟩ := ij
    have hh := congrFun (congrFun hcomm i) j
    simp only [he, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hh
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, commutatorColumns]
    linear_combination hh
  have hp := hinj (hz.trans (Matrix.mulVec_zero _).symm)
  have h₂ : p 2 = 0 := congrFun hp 0
  have h₃ : p 3 = 0 := congrFun hp 1
  have hrel : ∑ i : Fin 3, (![p 0, p 1, -1] : Fin 3 → ℂ) i •
      (![1, assemblyCombination T c, assemblyCombination T b] : Fin 3 → AssemblyMatrix) i = 0 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ, neg_smul, one_smul]
    simp only [he, h₂, h₃, zero_smul, add_zero]
    module
  have hh := Fintype.linearIndependent_iff.mp hb _ hrel 2
  norm_num at hh

open MovingRootSkewRank (Coefficient evaluate coefficientFrame framePolynomial)

/-- Specialization preserves the two commutator columns. -/
theorem map_commutatorColumns {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (M A D : Matrix (Fin 4) (Fin 4) R) :
    (commutatorColumns M A D).map f =
      commutatorColumns (M.map f) (A.map f) (D.map f) := by
  ext ij k
  fin_cases k <;> simp [commutatorColumns, Matrix.mul_apply, map_sum]

/-- The varying slice in the original twenty parameter coordinates. -/
def slicePolynomial (T : Tensor3 ℂ 4 4 4) : Matrix (Fin 4) (Fin 4) Coefficient :=
  ∑ k, (MvPolynomial.X (Sum.inl k) : Coefficient) •
    (T k).map (MvPolynomial.C : ℂ →+* Coefficient)

theorem eval_slicePolynomial (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector)
    (ω : AssemblyMatrix) :
    (slicePolynomial T).map
      (MvPolynomial.eval (Sum.elim c (fun ij ↦ ω ij.1 ij.2))) =
        assemblyCombination T c := by
  ext i j
  simp [slicePolynomial, assemblyCombination, Matrix.sum_apply, Matrix.smul_apply]

/-- A nonzero maximal minor preserves injectivity on a principal open. -/
theorem exists_injective_open {σ m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n (MvPolynomial σ ℂ)) (z₀ : σ → ℂ)
    (hinj : Function.Injective (A.map (MvPolynomial.eval z₀)).mulVec) :
    ∃ q : MvPolynomial σ ℂ, MvPolynomial.eval z₀ q ≠ 0 ∧
      ∀ z, MvPolynomial.eval z q ≠ 0 →
        Function.Injective (A.map (MvPolynomial.eval z)).mulVec := by
  obtain ⟨rows, hrows⟩ := FixedLiftRationalSelection.exists_pivot_of_injective
    (A.map (MvPolynomial.eval z₀)) hinj
  refine ⟨(A.submatrix rows id).det, ?_, ?_⟩
  · exact ((MvPolynomial.eval z₀).map_det_submatrix A rows id).trans_ne hrows
  · intro z hz v w hvw
    have hdet : ((A.map (MvPolynomial.eval z)).submatrix rows id).det ≠ 0 :=
      ((MvPolynomial.eval z).map_det_submatrix A rows id) ▸ hz
    apply Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
    exact funext fun i ↦ congrFun hvw (rows i)

/-- Noncommutation at one fixed-root point persists on an explicit
principal open in the original coordinates. -/
theorem noncommuting_open (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (c₀ : AssemblyVector) (ω₀ : AssemblyMatrix) (hf : FixedDoubleRoot T c₀ ω₀)
    (hno : ¬ CommutingMember T c₀ ω₀) :
    ∃ r : Coefficient, evaluate r c₀ ω₀ ≠ 0 ∧
      ∀ c ω, evaluate r c ω ≠ 0 → ¬ CommutingMember T c ω := by
  obtain ⟨a, d, hli, _, _⟩ := hf
  let A := commutatorColumns (slicePolynomial T)
    ((assemblyCombination T a).map (MvPolynomial.C : ℂ →+* Coefficient))
    ((assemblyCombination T d).map (MvPolynomial.C : ℂ →+* Coefficient))
  have he (c : AssemblyVector) (ω : AssemblyMatrix) :
      A.map (MvPolynomial.eval (Sum.elim c (fun ij ↦ ω ij.1 ij.2))) =
        commutatorColumns (assemblyCombination T c)
          (assemblyCombination T a) (assemblyCombination T d) := by
    rw [map_commutatorColumns, eval_slicePolynomial]
    congr 1 <;> ext i j <;> simp
  obtain ⟨q, hq₀, hq⟩ := exists_injective_open A
    (Sum.elim c₀ (fun ij ↦ ω₀ ij.1 ij.2))
    (by
      rw [he]
      exact Matrix.mulVec_injective_iff.mpr
        (commutatorColumns_independent T c₀ a d ω₀ hli hno))
  have hframe₀ : (coefficientFrame c₀ a d).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_col_iff_isUnit.mp
        (MovingRootSkewRank.coefficient_frame_independent T hT c₀ a d hli)))
  refine ⟨framePolynomial a d * q, ?_, ?_⟩
  · rw [evaluate, map_mul]
    exact mul_ne_zero ((MovingRootSkewRank.framePolynomial_eval c₀ a d ω₀).trans_ne
      hframe₀) hq₀
  · intro c ω hr
    have hh : evaluate (framePolynomial a d) c ω ≠ 0 ∧ evaluate q c ω ≠ 0 := by
      simpa only [evaluate, map_mul, mul_ne_zero_iff] using hr
    have hframe : LinearIndependent ℂ ![Pi.single 0 1, c, a, d] :=
      Matrix.linearIndependent_col_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
          ((MovingRootSkewRank.framePolynomial_eval c a d ω) ▸ hh.1)))
    exact no_commutingMember_of_columns T hT c a d ω hframe
      ((he c ω) ▸ hq (Sum.elim c (fun ij ↦ ω ij.1 ij.2)) hh.2)

private theorem pfaffian_fixed_pair (S H : AssemblyMatrix)
    (hp : assemblyPfaffian S = 0) (hl : assemblyPfaffianLinear S H = 0) (s t : ℂ) :
    assemblyPfaffian (s • S + t • H) = t ^ 2 * assemblyPfaffian H := by
  calc
    _ = s ^ 2 * assemblyPfaffian S - s * t * assemblyPfaffianLinear S H +
        t ^ 2 * assemblyPfaffian H := by
      simp only [assemblyPfaffian, assemblyPfaffianLinear, Matrix.add_apply,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    _ = _ := by rw [hp, hl]; ring

/-- A good form in a fixed-root fiber is itself a fixed-root point.
This is a quadratic identity in a complementary frame, not an openness
argument for the coefficient test. -/
theorem fixedDoubleRoot_at_good (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (c : AssemblyVector) (ω : AssemblyMatrix) (hf : FixedDoubleRoot T c ω)
    (ρ : AssemblyMatrix) (hρ : AssemblyCyclicData T c ρ)
    (hg : AssemblyGoodPfaffian T c ρ) : FixedDoubleRoot T c ρ := by
  classical
  obtain ⟨a, d, hli, _, hroot⟩ := hf
  obtain ⟨_, e, _, _, _, he, _⟩ := hg
  let F := basisOfPiSpaceOfLinearIndependent
    (MovingRootSkewRank.coefficient_frame_independent T hT c a d hli)
  let L := (MovingRootSkewRank.skewLinear ρ).comp
    (MovingRootSkewRank.combinationLinear T)
  have hL (i : Fin 4) : L (F i) =
      ![0, 0, assemblySkewFor ρ (assemblyCombination T a),
        assemblySkewFor ρ (assemblyCombination T d)] i := by
    have hF : F i = ![Pi.single 0 1, c, a, d] i := by
      simp only [F, coe_basisOfPiSpaceOfLinearIndependent]
    rw [hF]
    change assemblySkewFor ρ (assemblyCombination T (![Pi.single 0 1, c, a, d] i)) = _
    fin_cases i
    · simp [assemblyCombination, hT, assemblySkewFor]
    · exact sub_eq_zero.mpr hρ.2.2.2
    · rfl
    · rfl
  have hs : assemblySkewFor ρ (assemblyCombination T e) =
      (F.repr e) 2 • assemblySkewFor ρ (assemblyCombination T a) +
        (F.repr e) 3 • assemblySkewFor ρ (assemblyCombination T d) := by
    change L e = _
    have hh := congrArg L (F.sum_repr e)
    simp only [map_sum, map_smul, hL] at hh
    simpa [Fin.sum_univ_succ] using hh.symm
  refine ⟨a, d, hli, ?_, hroot⟩
  intro hz
  apply he
  rw [hs, pfaffian_fixed_pair _ _ (hroot ρ hρ).1 (hroot ρ hρ).2, hz, mul_zero]

/-- Close the local tests from propagation of a single good fixed-root
point. The coefficient-elimination hypothesis remains exactly the input
already present in `Gap_FixedRootLocalTests`. -/
theorem gap_fixedRootLocalTests
    (hprop : ∀ T : Tensor3 ℂ 4 4 4, AssemblyStanding T →
      AssemblyGeneral T (FixedDoubleRoot T) →
      (∃ c ω, AssemblyCyclicData T c ω ∧ FixedDoubleRoot T c ω ∧
        AssemblyGoodPfaffian T c ω) → AssemblyGeneral T (AssemblyGoodPfaffian T)) :
    Gap_FixedRootLocalTests := by
  classical
  intro helim T hT _hcyclic hfixed
  by_cases hg : AssemblyGeneral T (AssemblyGoodPfaffian T)
  · exact Or.inl hg
  have hno (c : AssemblyVector) (ω : AssemblyMatrix) (hc : AssemblyCyclicData T c ω)
      (hf : FixedDoubleRoot T c ω) : ¬ AssemblyGoodPfaffian T c ω :=
    fun hgood ↦ hg (hprop T hT hfixed ⟨c, ω, hc, hf, hgood⟩)
  obtain ⟨q, hne, hq⟩ := hfixed
  by_cases hex : ∃ c ω, AssemblyCyclicData T c ω ∧
      evaluate q c ω ≠ 0 ∧ ¬ CommutingMember T c ω
  · obtain ⟨c₀, ω₀, hc₀, hq₀, hn₀⟩ := hex
    obtain ⟨r, hr₀, hr⟩ := noncommuting_open T hT.1 c₀ ω₀
      (hq c₀ ω₀ hc₀ hq₀) hn₀
    refine Or.inr (Or.inr ⟨q * r, ⟨c₀, ω₀, hc₀, ?_⟩, ?_⟩)
    · rw [map_mul]
      exact mul_ne_zero hq₀ hr₀
    · intro c ω hc hqr
      have hh : evaluate q c ω ≠ 0 ∧ evaluate r c ω ≠ 0 := by
        simpa only [evaluate, map_mul, mul_ne_zero_iff] using hqr
      have hf := hq c ω hc hh.1
      have hnofiber : ¬ ∃ ρ, AssemblyCyclicData T c ρ ∧
          AssemblyGoodPfaffian T c ρ := by
        rintro ⟨ρ, hρ, hgood⟩
        exact hno c ρ hρ (fixedDoubleRoot_at_good T hT.1 c ω hf ρ hρ hgood) hgood
      have hpoint := FixedRootFiber.commuting_or_invariantLift helim T hT c ω hc hf hnofiber
      exact hpoint.resolve_left (hr c ω hh.2)
  · refine Or.inr (Or.inl ⟨q, hne, ?_⟩)
    intro c ω hc hqne
    exact Classical.byContradiction fun hn ↦ hex ⟨c, ω, hc, hqne, hn⟩

end Maxrank444.FixedRootGeneric
