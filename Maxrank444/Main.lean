module

public import Maxrank444.Foundations.TensorRank
public import Maxrank444.LowerBound.ExteriorAlgebra
public import Maxrank444.UpperBound.TStarCert
public import Maxrank444.UpperBound.DiagonalizablePencil
public import Maxrank444.UpperBound.SingularSlice
public import Maxrank444.UpperBound.Step0Derogatory
public import Maxrank444.UpperBound.Step2Cyclic
public import Maxrank444.UpperBound.MaxRank443
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Conditional assembly of the complex maximal rank in format four by four by four

This file follows the introduction and final assembly of `docs/paper/maxrank444.tex`
and §8 of `docs/research/step3_final_closure.md`. All unfinished ingredients are
named propositions, supplied as hypotheses. In particular, importing the exact
certificates for canonical families does not prove the reductions to those families.
-/

@[expose] public section

noncomputable section

namespace Maxrank444

open scoped BigOperators

abbrev AssemblyMatrix := Matrix (Fin 4) (Fin 4) ℂ
abbrev AssemblyVector := Fin 4 → ℂ

/-- A contraction in the frontal mode, including arbitrary changes of slice basis. -/
def assemblyCombination (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector) : AssemblyMatrix :=
  ∑ k, c k • T k

/-- The three slice views needed for contractions in all modes. -/
def assemblyView (m : Fin 3) (T : Tensor3 ℂ 4 4 4) : Tensor3 ℂ 4 4 4 :=
  ![T, modeA T, modeB T] m

private theorem hasRankLe_of_assemblyView {T : Tensor3 ℂ 4 4 4} {r : ℕ}
    (m : Fin 3) (h : HasRankLe (assemblyView m T) r) : HasRankLe T r := by
  fin_cases m
  · exact h
  · exact hasRankLe_modeA (hasRankLe_modeA h)
  · exact hasRankLe_modeB h

/-- Failure of concision is included: a nonzero contraction can have matrix rank zero. -/
def AssemblySmallSlice (T : Tensor3 ℂ 4 4 4) : Prop :=
  ∃ (m : Fin 3) (c : AssemblyVector), c ≠ 0 ∧
    (assemblyCombination (assemblyView m T) c).rank ≤ 1

private theorem assemblySliceMap_comp (R S : AssemblyMatrix) (T : Tensor3 ℂ 4 4 4) :
    (fun k ↦ ∑ l, R k l • (∑ j, S l j • T j)) =
      (fun k ↦ ∑ j, (R * S) k j • T j) := by
  funext k
  simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

/-- Extend a nonzero contraction to a slice basis; the displayed inverse transports rank. -/
private theorem exists_assemblySliceFrame (T : Tensor3 ℂ 4 4 4)
    (c : AssemblyVector) (hc : c ≠ 0) :
    ∃ U : Tensor3 ℂ 4 4 4, U 0 = assemblyCombination T c ∧
      ∀ r, HasRankLe U r → HasRankLe T r := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := Function.ne_iff.mp hc
  let R : AssemblyMatrix := Matrix.updateRow 1 j c
  have hsum : (∑ k, c k • (1 : AssemblyMatrix) k) = c := by
    ext i
    simp [Matrix.one_apply]
  have hdet : R.det = c j := by
    simpa only [hsum, Matrix.det_one, smul_eq_mul, mul_one] using
      Matrix.det_updateRow_sum (1 : AssemblyMatrix) j c
  have hR : IsUnit R.det := isUnit_iff_ne_zero.mpr (hdet ▸ hj)
  let U : Tensor3 ℂ 4 4 4 := fun k ↦ ∑ l, R k l • T l
  let e := Equiv.swap j (0 : Fin 4)
  refine ⟨fun k ↦ U (e k), ?_, fun r h ↦ ?_⟩
  · simp [U, e, R, assemblyCombination]
  · have hU : HasRankLe U r := by
      simpa [e] using hasRankLe_slice_reindex h e
    have hback := hasRankLe_slice_map R⁻¹ hU
    simpa only [U, assemblySliceMap_comp, Matrix.nonsing_inv_mul _ hR,
      Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true] using hback

private theorem hasRankLe_eight_of_assemblySmallSlice (h443 : MaxRank443Gap)
    {T : Tensor3 ℂ 4 4 4} (h : AssemblySmallSlice T) : HasRankLe T 8 := by
  obtain ⟨m, c, hc, hr⟩ := h
  obtain ⟨U, hU, hback⟩ := exists_assemblySliceFrame (assemblyView m T) c hc
  exact hasRankLe_of_assemblyView m
    (hback 8 (hasRankLe_eight_of_slice_rank_le_one (maxRankLe_complex_443_seven_of_gap h443)
      U 0 (hU ▸ hr)))

/-- Normalize an invertible contraction; this elementary step needs no gap hypothesis. -/
private theorem exists_assemblyNormalization (T : Tensor3 ℂ 4 4 4)
    (c : AssemblyVector) (hc : (assemblyCombination T c).det ≠ 0) :
    ∃ U : Tensor3 ℂ 4 4 4, U 0 = 1 ∧
      ∀ r, HasRankLe U r → HasRankLe T r := by
  have hc' : c ≠ 0 := by
    intro h
    exact hc (by simp [h, assemblyCombination])
  obtain ⟨U, hU, hback⟩ := exists_assemblySliceFrame T c hc'
  have hdet : IsUnit (U 0).det := isUnit_iff_ne_zero.mpr (hU ▸ hc)
  refine ⟨fun k ↦ (U 0)⁻¹ * U k, Matrix.nonsing_inv_mul _ hdet, fun r h ↦ ?_⟩
  apply hback r
  simpa only [Matrix.mul_nonsing_inv_cancel_left _ _ hdet] using
    hasRankLe_mul_left (U 0) h

private theorem hasRankLe_of_slice_ranks_le_two {p : ℕ} (T : Tensor3 ℂ 4 4 p)
    (h : ∀ k, (T k).rank ≤ 2) : HasRankLe T (p * 2) := by
  induction p with
  | zero => exact ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun k ↦ Fin.elim0 k⟩
  | succ p ih =>
    exact hasRankLe_mono
      (hasRankLe_of_last_slice T (ih (fun k ↦ T k.castSucc) (fun k ↦ h k.castSucc)))
      (by simpa only [Nat.succ_mul] using Nat.add_le_add_left (h (Fin.last p)) (p * 2))

/-- All six permutations of the tensor factors, in fixed order. -/
def assemblyPermute (m : Fin 6) (T : Tensor3 ℂ 4 4 4) : Tensor3 ℂ 4 4 4 :=
  ![T, modeA T, modeA (modeA T), modeB T, modeA (modeB T),
    modeA (modeA (modeB T))] m

private theorem hasRankLe_assemblyPermute {T : Tensor3 ℂ 4 4 4} {r : ℕ}
    (m : Fin 6) (h : HasRankLe T r) : HasRankLe (assemblyPermute m T) r := by
  fin_cases m
  · exact h
  · exact hasRankLe_modeA h
  · exact hasRankLe_modeA (hasRankLe_modeA h)
  · exact hasRankLe_modeB h
  · exact hasRankLe_modeA (hasRankLe_modeB h)
  · exact hasRankLe_modeA (hasRankLe_modeA (hasRankLe_modeB h))

/-- A concrete change of bases and permutation, directed from the canonical tensor to `T`. -/
def AssemblyReducesTo (T U : Tensor3 ℂ 4 4 4) : Prop :=
  ∃ (P Q R : AssemblyMatrixˣ) (m : Fin 6),
    T = assemblyPermute m (fun k ↦ P.val * (∑ l, R.val k l • U l) * Q.val)

private theorem hasRankLe_of_assemblyReducesTo {T U : Tensor3 ℂ 4 4 4} {r : ℕ}
    (h : AssemblyReducesTo T U) (hU : HasRankLe U r) : HasRankLe T r := by
  obtain ⟨P, Q, R, m, rfl⟩ := h
  exact hasRankLe_assemblyPermute m
    (hasRankLe_mul_right Q.val (hasRankLe_mul_left P.val (hasRankLe_slice_map R.val hU)))

/-- A regular diagonalizable pencil in any mode, recorded with its coordinate changes. -/
def AssemblyDiagonalizablePencil (T : Tensor3 ℂ 4 4 4) : Prop :=
  ∃ U : Tensor3 ℂ 4 4 4, AssemblyReducesTo T U ∧ U 0 = 1 ∧
    ∃ (S : AssemblyMatrix) (d : AssemblyVector),
      IsUnit S.det ∧ U 1 = S * Matrix.diagonal d * S⁻¹

private theorem hasRankLe_eight_of_assemblyDiagonalizablePencil
    {T : Tensor3 ℂ 4 4 4} (h : AssemblyDiagonalizablePencil T) : HasRankLe T 8 := by
  obtain ⟨U, hTU, hU, hd⟩ := h
  exact hasRankLe_of_assemblyReducesTo hTU
    (hasRankLe_eight_of_diagonalizable_regular_pencil U hU hd)

/-- The standing exclusions of the paper. A deficient mode violates `AssemblySmallSlice`. -/
def AssemblyStanding (T : Tensor3 ℂ 4 4 4) : Prop :=
  T 0 = 1 ∧ ¬ AssemblySmallSlice T ∧ ¬ AssemblyDiagonalizablePencil T

/-- A vector generates the four-dimensional space by successive powers of `M`. -/
def AssemblyCyclicVector (M : AssemblyMatrix) (x : AssemblyVector) : Prop :=
  LinearIndependent ℂ (fun i : Fin 4 ↦ (M ^ i.val).mulVec x)

def AssemblyCyclic (M : AssemblyMatrix) : Prop := ∃ x, AssemblyCyclicVector M x

def assemblyOnes : AssemblyMatrix := fun _ _ ↦ 1

def assemblySkew (A : AssemblyMatrix) : AssemblyMatrix := A - A.transpose

def assemblySkewFor (ω A : AssemblyMatrix) : AssemblyMatrix := ω * A - A.transpose * ω

/-- The four-dimensional Pfaffian with the paper's sign convention. -/
def assemblyPfaffian (S : AssemblyMatrix) : ℂ :=
  S 0 1 * S 2 3 - S 0 2 * S 1 3 + S 0 3 * S 1 2

/-- The coefficient of `η` in `Pf(S - η D)`. -/
def assemblyPfaffianLinear (S D : AssemblyMatrix) : ℂ :=
  assemblyPfaffian (S - D) - assemblyPfaffian S - assemblyPfaffian D

/-- The diagonal subtraction forcing `p` into the left kernel. -/
def assemblyResidual (A : AssemblyMatrix) (p : AssemblyVector) : AssemblyMatrix :=
  A - Matrix.diagonal (fun i ↦ (Matrix.vecMul p A) i / p i)

def assemblyH (p : AssemblyVector) : AssemblyMatrix :=
  Matrix.diagonal (fun i ↦ (p i)⁻¹) - assemblyOnes

def assemblyE : Matrix (Fin 4) (Fin 3) ℂ :=
  fun i j ↦ (if i = j.castSucc then 1 else 0) - (if i = 3 then 1 else 0)

def assemblyP : Matrix (Fin 3) (Fin 4) ℂ := fun i j ↦ if i.castSucc = j then 1 else 0

def AssemblyNormalizedPoint (p : AssemblyVector) : Prop :=
  (∀ i, p i ≠ 0) ∧ ∑ i, p i = 1

def AssemblyKernelPair (A : AssemblyMatrix) (p k : AssemblyVector) : Prop :=
  (assemblySkew A).rank = 2 ∧ assemblyPfaffian (assemblySkew A) = 0 ∧
    (assemblySkew A).mulVec p = 0 ∧ (assemblySkew A).mulVec k = 0 ∧
    LinearIndependent ℂ ![p, k]

/-- The nonzero coefficient `b` in (C1′), with no formal-series specialization hidden. -/
def assemblyDoubleCoefficient (A D : AssemblyMatrix) (p k : AssemblyVector) : ℂ :=
  k ⬝ᵥ (assemblyResidual A p * Matrix.diagonal p * assemblySkew D).mulVec p

/-- Condition (C3), on the three-dimensional quotient, allowing a simple zero eigenvalue. -/
def AssemblyQuotientSimple (A : AssemblyMatrix) (p : AssemblyVector) : Prop :=
  let C₁ := assemblyP * assemblyResidual A p * assemblyE
  let C₂ := assemblyP * assemblyH p * assemblyE
  C₂.det ≠ 0 ∧
    ∃ (S : (Matrix (Fin 3) (Fin 3) ℂ)ˣ) (d : Fin 3 → ℂ),
      Function.Injective d ∧ C₂⁻¹ * C₁ = S.val * Matrix.diagonal d * S.inv

/-- The precise transformed input to rank-one absorption: (C1)/(C1′), (C2), and (C3).
The first five available matrices are four diagonal units and `assemblyOnes`.
The quotient condition removes exactly the forced zero, not a second possible zero. -/
def AssemblyAbsorptionReady (T : Tensor3 ℂ 4 4 4) : Prop :=
  ∃ d e p k : AssemblyVector,
    T 0 = Matrix.diagonal d ∧ T 1 = Matrix.diagonal e + assemblyOnes ∧
    AssemblyNormalizedPoint p ∧ AssemblyKernelPair (T 2) p k ∧
    assemblyPfaffian (assemblySkew (T 3)) ≠ 0 ∧
    (assemblyPfaffianLinear (assemblySkew (T 2)) (assemblySkew (T 3)) ≠ 0 ∨
      (assemblyPfaffianLinear (assemblySkew (T 2)) (assemblySkew (T 3)) = 0 ∧
        assemblyDoubleCoefficient (T 2) (T 3) p k ≠ 0)) ∧
    AssemblyQuotientSimple (T 2) p

/-- Resolvent coordinates from (C2): simple new spectrum, disjoint from that of `M`. -/
def AssemblyC2Coordinates (M ω : AssemblyMatrix) (R : AssemblyMatrixˣ)
    (d e : AssemblyVector) : Prop :=
  R.val.transpose * ω * R.val = Matrix.diagonal d ∧
    R.val.transpose * ω * M * R.val = Matrix.diagonal e + assemblyOnes ∧
    (∀ i, d i ≠ 0) ∧ Function.Injective (fun i ↦ e i / d i) ∧
    ∀ i, (M - (e i / d i) • (1 : AssemblyMatrix)).det ≠ 0

/-- Nonemptiness of the coefficient test on the admissible parameter space, before (C3).
Its equations and nonvanishing conditions are explicit; simultaneity with (C3) is a gap. -/
def AssemblyCoefficientTest (M ω A D : AssemblyMatrix) : Prop :=
  ∃ (R : AssemblyMatrixˣ) (d e p k : AssemblyVector),
    AssemblyC2Coordinates M ω R d e ∧ AssemblyNormalizedPoint p ∧
    AssemblyKernelPair (R.val.transpose * ω * A * R.val) p k ∧
    assemblyDoubleCoefficient (R.val.transpose * ω * A * R.val)
      (R.val.transpose * ω * D * R.val) p k ≠ 0

/-- A cyclic slice and a nonsingular symmetric form for which that slice is self-adjoint. -/
def AssemblyCyclicData (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector)
    (ω : AssemblyMatrix) : Prop :=
  AssemblyCyclic (assemblyCombination T c) ∧ ω.transpose = ω ∧ ω.det ≠ 0 ∧
    ω * assemblyCombination T c = (assemblyCombination T c).transpose * ω

/-- A property holds on a nonempty Zariski open subset of the cyclic/symmetrizer data.
The polynomial uses the four slice coefficients and sixteen form entries. Thus "general"
is a quantified algebraic condition, rather than an unspecified choice or an assumption
that unrelated witnesses coincide. The needed irreducibility and constructibility
arguments remain in `Gap_Step2Simultaneous`. -/
def AssemblyGeneral (T : Tensor3 ℂ 4 4 4)
    (P : AssemblyVector → AssemblyMatrix → Prop) : Prop :=
  ∃ q : MvPolynomial (Fin 4 ⊕ (Fin 4 × Fin 4)) ℂ,
    (∃ c ω, AssemblyCyclicData T c ω ∧
      MvPolynomial.eval (Sum.elim c (fun ij ↦ ω ij.1 ij.2)) q ≠ 0) ∧
    ∀ c ω, AssemblyCyclicData T c ω →
      MvPolynomial.eval (Sum.elim c (fun ij ↦ ω ij.1 ij.2)) q ≠ 0 → P c ω

/-- Step 1's root and transverse direction, including the successful double-root test. -/
def AssemblyGoodPfaffian (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector)
    (ω : AssemblyMatrix) : Prop :=
  ∃ a d : AssemblyVector,
    let M := assemblyCombination T c
    let A := assemblyCombination T a
    let D := assemblyCombination T d
    let S := assemblySkewFor ω A
    let H := assemblySkewFor ω D
    LinearIndependent ℂ ![1, M, A, D] ∧ S.rank = 2 ∧ assemblyPfaffian S = 0 ∧
      assemblyPfaffian H ≠ 0 ∧
      (assemblyPfaffianLinear S H ≠ 0 ∨
        (assemblyPfaffianLinear S H = 0 ∧ AssemblyCoefficientTest M ω A D))

/-- A rank-two skew root whose entire kernel contains no cyclic vector.
This is a pointwise obstruction; `AssemblyGeneral` expresses its persistence. -/
def AssemblyNoncyclicRoot (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector)
    (ω : AssemblyMatrix) : Prop :=
  ∃ a : AssemblyVector, (assemblySkewFor ω (assemblyCombination T a)).rank = 2 ∧
    ∀ x, (assemblySkewFor ω (assemblyCombination T a)).mulVec x = 0 →
      ¬ AssemblyCyclicVector (assemblyCombination T c) x

/-- Missing classification in the identically singular case (paper, singular-mode proposition).
Maximum matrix rank at most two is handled separately by four matrix decompositions;
the remaining case reduces to the already certified `singularFamily`. -/
def Gap_SingularSliceReduction : Prop :=
  ∀ T : Tensor3 ℂ 4 4 4, ¬ AssemblySmallSlice T →
    (∀ c, (assemblyCombination T c).det = 0) →
    (∀ k, (T k).rank ≤ 2) ∨
      ∃ B : Matrix (Fin 2) (Fin 2) ℂ, AssemblyReducesTo T (singularFamily B)

/-- Lemma 1 and Theorem C through the arrow normal form, before its proved certificate. -/
def Gap_Step0Reduction : Prop :=
  ∀ T : Tensor3 ℂ 4 4 4, AssemblyStanding T →
    (¬ ∃ c, AssemblyCyclic (assemblyCombination T c)) →
    ∃ (ell : Fin 3 → ℂ) (C : Matrix (Fin 3) (Fin 3) ℂ),
      C.det ≠ 0 ∧ (∀ x, (ell ⬝ᵥ x) ^ 2 + 4 * (x ⬝ᵥ C.mulVec x) = 0) ∧
      AssemblyReducesTo T (derogatoryTensor ell C)

/-- Step 1's Pfaffian degeneracies, including direct eight-term exceptional cases. -/
def Gap_Step1Pfaffian : Prop :=
  ∀ T : Tensor3 ℂ 4 4 4, AssemblyStanding T →
    (∃ c, AssemblyCyclic (assemblyCombination T c)) →
    HasRankLe T 8 ∨ AssemblyGeneral T (AssemblyGoodPfaffian T)

/-- The persistent noncyclic-plane proposition, not a claim about every individual plane. -/
def Gap_Step3NoncyclicPlanes : Prop :=
  ∀ T : Tensor3 ℂ 4 4 4, AssemblyStanding T →
    (∃ c, AssemblyCyclic (assemblyCombination T c)) →
    AssemblyGeneral T (AssemblyNoncyclicRoot T) → HasRankLe T 8

/-- The remaining geometric part of Step 2 and §6.1: constructibility, the cubic rigidity
argument, and intersection of the nonempty open conditions, including (C1′).
The quotient-algebra identities alone in `Step2Cyclic` do not establish this statement. -/
def Gap_Step2Simultaneous : Prop :=
  ∀ T : Tensor3 ℂ 4 4 4, AssemblyStanding T →
    (∃ c, AssemblyCyclic (assemblyCombination T c)) →
    AssemblyGeneral T (AssemblyGoodPfaffian T) →
    (¬ AssemblyGeneral T (AssemblyNoncyclicRoot T)) →
    ∃ U : Tensor3 ℂ 4 4 4, AssemblyReducesTo T U ∧ AssemblyAbsorptionReady U

/-- The rank-one absorption proposition (§6.2 of the closure note): lifting, finite
Nullstellensatz specialization with nonzero denominators, and three residual terms.
This asks for ordinary exact rank, not border rank or a numerical limit. -/
def Gap_RankOneAbsorption : Prop :=
  ∀ T : Tensor3 ℂ 4 4 4, AssemblyAbsorptionReady T → HasRankLe T 8

/-- The paper's upper-bound assembly, conditional on precisely the seven recorded gaps.
No gap has the unconditional four-by-four-by-four bound as its statement. -/
theorem maxRankLe_444_eight_of_gaps
    (h443 : MaxRank443Gap) (hsingular : Gap_SingularSliceReduction)
    (hstep0 : Gap_Step0Reduction) (hstep1 : Gap_Step1Pfaffian)
    (hstep3 : Gap_Step3NoncyclicPlanes) (hsimultaneous : Gap_Step2Simultaneous)
    (habsorption : Gap_RankOneAbsorption) : MaxRankLe ℂ 4 4 4 8 := by
  classical
  intro T
  by_cases hsmall : AssemblySmallSlice T
  · exact hasRankLe_eight_of_assemblySmallSlice h443 hsmall
  by_cases hsing : ∃ m : Fin 3, ∀ c, (assemblyCombination (assemblyView m T) c).det = 0
  · obtain ⟨m, hm⟩ := hsing
    apply hasRankLe_of_assemblyView m
    by_cases hsmallM : AssemblySmallSlice (assemblyView m T)
    · exact hasRankLe_eight_of_assemblySmallSlice h443 hsmallM
    · obtain htwo | ⟨B, hB⟩ := hsingular (assemblyView m T) hsmallM hm
      · exact hasRankLe_of_slice_ranks_le_two _ htwo
      · exact hasRankLe_of_assemblyReducesTo hB (hasRankLe_singularFamily_complex B)
  have hregular : ¬ ∀ c, (assemblyCombination T c).det = 0 := fun h ↦ hsing ⟨0, h⟩
  obtain ⟨c, hc⟩ : ∃ c, (assemblyCombination T c).det ≠ 0 := not_forall.mp hregular
  obtain ⟨U, hU, hback⟩ := exists_assemblyNormalization T c hc
  apply hback 8
  by_cases hsmallU : AssemblySmallSlice U
  · exact hasRankLe_eight_of_assemblySmallSlice h443 hsmallU
  by_cases hdiag : AssemblyDiagonalizablePencil U
  · exact hasRankLe_eight_of_assemblyDiagonalizablePencil hdiag
  have hstanding : AssemblyStanding U := ⟨hU, hsmallU, hdiag⟩
  by_cases hcyclic : ∃ c, AssemblyCyclic (assemblyCombination U c)
  · obtain hfinished | hpfaffian := hstep1 U hstanding hcyclic
    · exact hfinished
    · by_cases hobstruction : AssemblyGeneral U (AssemblyNoncyclicRoot U)
      · exact hstep3 U hstanding hcyclic hobstruction
      · obtain ⟨V, hUV, hready⟩ := hsimultaneous U hstanding hcyclic hpfaffian hobstruction
        exact hasRankLe_of_assemblyReducesTo hUV (habsorption V hready)
  · obtain ⟨ell, C, hC, hd, hUC⟩ := hstep0 U hstanding hcyclic
    exact hasRankLe_of_assemblyReducesTo hUC (derogatoryTensor_hasRankLe_eight ell C hC hd)

/-- The conditional upper bound and the unconditional exterior-algebra witness match. -/
theorem exactMaxRank_444_eight_of_gaps
    (h443 : MaxRank443Gap) (hsingular : Gap_SingularSliceReduction)
    (hstep0 : Gap_Step0Reduction) (hstep1 : Gap_Step1Pfaffian)
    (hstep3 : Gap_Step3NoncyclicPlanes) (hsimultaneous : Gap_Step2Simultaneous)
    (habsorption : Gap_RankOneAbsorption) : ExactMaxRank ℂ 4 4 4 8 :=
  ⟨maxRankLe_444_eight_of_gaps h443 hsingular hstep0 hstep1 hstep3 hsimultaneous habsorption,
    exists_tensor_not_rank_le_seven_complex⟩

/-- The exact-rank statement includes an actual obstruction to a seven-term universal bound. -/
theorem exactMaxRank_444_eight_not_seven (h : ExactMaxRank ℂ 4 4 4 8) :
    ¬ MaxRankLe ℂ 4 4 4 7 := by
  obtain ⟨T, hT⟩ := h.2
  exact fun hseven ↦ hT (hseven T)

end Maxrank444
