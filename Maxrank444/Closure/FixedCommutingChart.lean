module

public import Maxrank444.Closure.FixedLiftRationalSelection

/-!
# The commuting alternative in fixed-root selection

Section 6 of `docs/research/step1_omega_pfaffian.md` separates a commuting
root before selecting a rank-two lift. The audits, especially Part B §6,
retain this distinction. All helpers in this file have their own namespace.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step1Closure.FixedCommutingChart

open scoped BigOperators Matrix

/-- A commuting endomorphism is determined by its value on a cyclic vector. -/
theorem eq_of_commute_of_cyclic_value (M A B : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) (hA : Commute A M) (hB : Commute B M)
    (hvalue : A.mulVec x = B.mulVec x) : A = B := by
  suffices he : A.mulVecLin = B.mulVecLin from
    Matrix.mulVec_injective (congrArg DFunLike.coe he)
  apply LinearMap.ext_on_range (hx.span_eq_top_of_card_eq_finrank' (by simp))
  intro i
  change A.mulVec ((M ^ i.val).mulVec x) = B.mulVec ((M ^ i.val).mulVec x)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    (hA.pow_right i.val).eq, (hB.pow_right i.val).eq,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hvalue]

/-- No algebraic extension is needed to express a commuting matrix: its four
coefficients come from the cyclic basis. -/
theorem commuting_eq_sum_powers (M A : AssemblyMatrix) (hM : AssemblyCyclic M)
    (hA : Commute A M) : ∃ a : Fin 4 → ℂ, A = ∑ i, a i • M ^ i.val := by
  obtain ⟨x, hx⟩ := hM
  have hspan := hx.span_eq_top_of_card_eq_finrank' (by simp)
  have hmem : A.mulVec x ∈ Submodule.span ℂ
      (Set.range (fun i : Fin 4 ↦ (M ^ i.val).mulVec x)) := by
    rw [hspan]
    trivial
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  refine ⟨a, eq_of_commute_of_cyclic_value M A _ x hx hA ?_ ?_⟩
  · exact Commute.sum_left _ _ _ (fun i _ ↦
      ((Commute.refl M).pow_left i.val).smul_left (a i))
  · simpa only [Matrix.sum_mulVec, Matrix.smul_mulVec] using ha.symm

/-- Every symmetrizer of a cyclic matrix also symmetrizes its commutant.
Neither invertibility nor symmetry of the form is needed for this implication. -/
theorem commuting_selfadjoint (M A ω : AssemblyMatrix) (hM : AssemblyCyclic M)
    (hA : Commute A M) (hω : ω * M = M.transpose * ω) :
    ω * A = A.transpose * ω := by
  have hp (n : ℕ) : ω * M ^ n = M.transpose ^ n * ω := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hω,
        ← Matrix.mul_assoc, ← pow_succ]
  obtain ⟨a, ha⟩ := commuting_eq_sum_powers M A hM hA
  rw [ha]
  simp only [Matrix.mul_sum, Matrix.transpose_sum, Matrix.transpose_smul,
    Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_pow, hp]

/-- The commuting fixed root has skew rank zero, so the nonzero-skew chart
used by rational lift selection does not apply to it. -/
theorem skew_eq_zero_of_commute (M A ω : AssemblyMatrix) (hM : AssemblyCyclic M)
    (hA : Commute A M) (hω : ω * M = M.transpose * ω) :
    assemblySkewFor ω A = 0 :=
  sub_eq_zero.mpr (commuting_selfadjoint M A ω hM hA hω)

/-- In the commuting chart the invariant-plane and annihilator conditions
follow from rank two and commutation; no affine correction is selected. -/
theorem invariantLiftAt_of_commute (T : Tensor3 ℂ 4 4 4) (c b : AssemblyVector)
    (hc : AssemblyCyclic (assemblyCombination T c))
    (hb : (assemblyCombination T b).rank = 2)
    (hcomm : Commute (assemblyCombination T b) (assemblyCombination T c)) :
    InvariantLiftAt T c b := by
  let M := assemblyCombination T c
  let B := assemblyCombination T b
  refine ⟨hb, ?_, ?_, ?_⟩
  · intro x hx
    change B.mulVec (M.mulVec x) = 0
    rw [Matrix.mulVec_mulVec, hcomm.eq, ← Matrix.mulVec_mulVec, hx,
      Matrix.mulVec_zero]
  · intro x
    refine ⟨M.mulVec x, ?_⟩
    change M.mulVec (B.mulVec x) = B.mulVec (M.mulVec x)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcomm.eq]
  · intro ω hω x hx y
    have hs : ω * B = B.transpose * ω :=
      commuting_selfadjoint M B ω hc hcomm hω.2.2.2
    change x ⬝ᵥ (ω * B).mulVec y = 0
    rw [hs, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec, hx]
    simp

/-- A rational commuting rank-two chart needs only its rank and commutator
certificates: all the other lift equations are automatic. -/
theorem rankTwoLiftFamily_of_commuting_ratios (T : Tensor3 ℂ 4 4 4)
    (r : MvPolynomial (Fin 4) ℂ) (a : Fin 4 → MvPolynomial (Fin 4) ℂ)
    (hnonempty : ∃ c : AssemblyVector, AssemblyCyclic (assemblyCombination T c) ∧
      MvPolynomial.eval c r ≠ 0)
    (hchart : ∀ c : AssemblyVector, AssemblyCyclic (assemblyCombination T c) →
      MvPolynomial.eval c r ≠ 0 →
      let b := fun i ↦ MvPolynomial.eval c (a i) / MvPolynomial.eval c r
      (assemblyCombination T b).rank = 2 ∧
        Commute (assemblyCombination T b) (assemblyCombination T c)) :
    RankTwoLiftFamily T :=
  ⟨r, a, hnonempty, fun c hc hr ↦
    invariantLiftAt_of_commute T c _ hc (hchart c hc hr).1 (hchart c hc hr).2⟩

/-- A central slice commutes with every actual slice combination. -/
theorem commute_combination (T : Tensor3 ℂ 4 4 4) (B : AssemblyMatrix)
    (hB : ∀ k, Commute B (T k)) (c : AssemblyVector) :
    Commute B (assemblyCombination T c) :=
  Commute.sum_right _ _ _ (fun k _ ↦ (hB k).smul_right (c k))

/-- A central rank-two slice supplies an exact constant family. Its denominator
is one, so its domain contains every cyclic member. -/
theorem rankTwoLiftFamily_of_central_rankTwo (T : Tensor3 ℂ 4 4 4)
    (b : AssemblyVector) (hcyclic : ∃ c, AssemblyCyclic (assemblyCombination T c))
    (hb : (assemblyCombination T b).rank = 2)
    (hcentral : ∀ k, Commute (assemblyCombination T b) (T k)) :
    RankTwoLiftFamily T := by
  apply rankTwoLiftFamily_of_commuting_ratios T 1 (fun i ↦ MvPolynomial.C (b i))
  · exact hcyclic.elim fun c hc ↦ ⟨c, hc, by simp⟩
  · intro c _ _
    simpa only [map_one, MvPolynomial.eval_C, div_one] using
      And.intro hb (commute_combination T (assemblyCombination T b) hcentral c)

/-- Rank-nullity gives the plane on which the affine-correction uniqueness
lemma from `FixedLiftRationalSelection` applies. -/
theorem rankTwo_kernel_finrank (B : AssemblyMatrix) (hB : B.rank = 2) :
    Module.finrank ℂ (LinearMap.ker B.mulVecLin) = 2 := by
  have hn : B.rank + Module.finrank ℂ (LinearMap.ker B.mulVecLin) = 4 := by
    simpa only [Matrix.rank, Module.finrank_pi, Fintype.card_fin] using
      B.mulVecLin.finrank_range_add_finrank_ker
  omega

/-- A rank-two slice cannot lie in the span generated by a cyclic
matrix and the identity. This also covers a commuting rank-two slice. -/
theorem rankTwo_ne_affine (M B : AssemblyMatrix) (hM : AssemblyCyclic M)
    (hB : B.rank = 2) (α β : ℂ) : B ≠ α • 1 + β • M := by
  intro he
  have hz := FixedLiftRationalSelection.affineRestriction_zero M hM
    (LinearMap.ker B.mulVecLin) (rankTwo_kernel_finrank B hB) α β
    (fun x hx ↦ by
      change B.mulVec x = 0 at hx
      simpa only [he, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hx)
  have hzero : B = 0 := by simp only [he, hz.1, hz.2, zero_smul, add_zero]
  rw [hzero, Matrix.rank_zero] at hB
  norm_num at hB

/-- In particular a rank-two commuting lift satisfies the independence
condition in `CommutingMember`; mere nonscalarity would not suffice. -/
theorem rankTwo_linearIndependent (M B : AssemblyMatrix) (hM : AssemblyCyclic M)
    (hB : B.rank = 2) : LinearIndependent ℂ ![1, M, B] := by
  have hpair : LinearIndependent ℂ ![(1 : AssemblyMatrix), M] := by
    apply (LinearIndependent.pair_iff' one_ne_zero).mpr
    intro μ hμ
    have hbound := FixedLiftRationalSelection.cyclic_shift_rank_ge_three M hM μ
    rw [← hμ, sub_self, Matrix.rank_zero] at hbound
    omega
  have hnot : B ∉ Submodule.span ℂ (Set.range ![(1 : AssemblyMatrix), M]) := by
    rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair]
    rintro ⟨α, β, he⟩
    exact rankTwo_ne_affine M B hM hB α β he.symm
  have he : Fin.snoc ![(1 : AssemblyMatrix), M] B = ![1, M, B] := by
    funext i
    fin_cases i <;> rfl
  simpa only [he] using hpair.finSnoc hnot

/-- A commuting rank-two lift enters the commuting alternative directly. -/
theorem commutingMember_of_rankTwo (T : Tensor3 ℂ 4 4 4) (c b : AssemblyVector)
    (hc : AssemblyCyclic (assemblyCombination T c))
    (hb : (assemblyCombination T b).rank = 2)
    (hcomm : Commute (assemblyCombination T b) (assemblyCombination T c))
    (ω : AssemblyMatrix) : CommutingMember T c ω :=
  ⟨b, rankTwo_linearIndependent _ _ hc hb, hcomm.symm.eq⟩

/-- Changing a pointwise conclusion retains the exact same basic open and
its witness; no generic-case or irreducibility argument is hidden here. -/
theorem general_mono (T : Tensor3 ℂ 4 4 4)
    {P Q : AssemblyVector → AssemblyMatrix → Prop} (h : AssemblyGeneral T P)
    (hpq : ∀ c ω, AssemblyCyclicData T c ω → P c ω → Q c ω) :
    AssemblyGeneral T Q := by
  obtain ⟨q, hnonempty, hq⟩ := h
  exact ⟨q, hnonempty, fun c ω hc hnonzero ↦ hpq c ω hc (hq c ω hc hnonzero)⟩

/-- Pointwise commuting rank-two lifts already give the persistent commuting
alternative on the original basic open. Rational selection is unnecessary. -/
theorem general_commuting_of_rankTwo (T : Tensor3 ℂ 4 4 4)
    (h : AssemblyGeneral T (fun c _ ↦ ∃ b : AssemblyVector,
      (assemblyCombination T b).rank = 2 ∧
        Commute (assemblyCombination T b) (assemblyCombination T c))) :
    AssemblyGeneral T (CommutingMember T) := by
  apply general_mono T h
  rintro c ω hc ⟨b, hb, hcomm⟩
  exact commutingMember_of_rankTwo T c b hc.1 hb hcomm ω

/-- A commuting fixed-root representative need not have rank two: its basis
certificate alone gives the required independence modulo `I,M`. -/
theorem commutingMember_of_root_basis (T : Tensor3 ℂ 4 4 4)
    (c a d : AssemblyVector) (ω : AssemblyMatrix)
    (hli : LinearIndependent ℂ ![1, assemblyCombination T c,
      assemblyCombination T a, assemblyCombination T d])
    (hcomm : Commute (assemblyCombination T a) (assemblyCombination T c)) :
    CommutingMember T c ω := by
  have he : (![1, assemblyCombination T c, assemblyCombination T a,
      assemblyCombination T d] : Fin 4 → AssemblyMatrix) ∘ Fin.castSucc =
      ![1, assemblyCombination T c, assemblyCombination T a] := by
    funext i
    fin_cases i <;> rfl
  refine ⟨a, ?_, hcomm.symm.eq⟩
  simpa only [he] using hli.comp Fin.castSucc (Fin.castSucc_injective 3)

/-- This is the commuting-root bypass in `Gap_FixedRootDichotomy`. It uses
only the root basis and commutation fields, so it also applies before testing
the Pfaffian coefficients of a fixed root. -/
theorem fixedRootDichotomy_of_commuting_roots (T : Tensor3 ℂ 4 4 4)
    (h : AssemblyGeneral T (fun c _ ↦ ∃ a d : AssemblyVector,
      LinearIndependent ℂ ![1, assemblyCombination T c,
        assemblyCombination T a, assemblyCombination T d] ∧
      Commute (assemblyCombination T a) (assemblyCombination T c))) :
    AssemblyGeneral T (AssemblyGoodPfaffian T) ∨
      AssemblyGeneral T (CommutingMember T) ∨ RankTwoLiftFamily T := by
  refine Or.inr (Or.inl (general_mono T h ?_))
  rintro c ω _ ⟨a, d, hli, hcomm⟩
  exact commutingMember_of_root_basis T c a d ω hli hcomm

end Maxrank444.Step1Closure.FixedCommutingChart
