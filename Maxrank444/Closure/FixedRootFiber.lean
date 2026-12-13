module

public import Maxrank444.Closure.AffineLiftCover
public import Maxrank444.Closure.NormalizedRootBridge
public import Maxrank444.Closure.FixedCommutingChart
public import Mathlib.Topology.Instances.Matrix

/-!
# The local fixed-root alternative at a fixed cyclic slice

All form variation takes place at the same coefficient vector `c`. A
nonempty open of rank-two roots yields a single invariant lift. If that
open is empty, polynomial continuation gives the commuting alternative.
The only elimination hypothesis is `Gap_CoefficientElimination`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.FixedRootFiber

open Step1Closure
open scoped Matrix

/-- The full linear space of symmetric forms making `M` self-adjoint. -/
def symmetrizerSpace (M : AssemblyMatrix) : Submodule ℂ AssemblyMatrix where
  carrier := {ρ | ρ.transpose = ρ ∧ ρ * M = M.transpose * ρ}
  zero_mem' := by simp
  add_mem' hρ hσ := ⟨by simp only [Matrix.transpose_add, hρ.1, hσ.1],
    by simp only [Matrix.add_mul, Matrix.mul_add, hρ.2, hσ.2]⟩
  smul_mem' t ρ hρ := ⟨by simp only [Matrix.transpose_smul, hρ.1],
    by simp only [Matrix.smul_mul, Matrix.mul_smul, hρ.2]⟩

theorem mem_symmetrizerSpace (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector)
    (ρ : AssemblyMatrix) (hρ : AssemblyCyclicData T c ρ) :
    ρ ∈ symmetrizerSpace (assemblyCombination T c) := ⟨hρ.2.1, hρ.2.2.2⟩

theorem cyclicData_of_mem (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector)
    (hc : AssemblyCyclic (assemblyCombination T c))
    (ρ : symmetrizerSpace (assemblyCombination T c)) (hd : ρ.val.det ≠ 0) :
    AssemblyCyclicData T c ρ.val := ⟨hc, ρ.property.1, hd, ρ.property.2⟩

/-- The open where the fixed root is nonzero and the transverse form is invertible. -/
def testOpen (M A D : AssemblyMatrix) : Set (symmetrizerSpace M) :=
  {ρ | ρ.val.det ≠ 0 ∧ assemblyPfaffian (assemblySkewFor ρ.val D) ≠ 0 ∧
    assemblySkewFor ρ.val A ≠ 0}

theorem continuous_skew (A : AssemblyMatrix) :
    Continuous (fun ρ : AssemblyMatrix ↦ assemblySkewFor ρ A) :=
  (continuous_id.matrix_mul continuous_const).sub
    (continuous_const.matrix_mul continuous_id)

theorem continuous_pfaffian (D : AssemblyMatrix) :
    Continuous (fun ρ : AssemblyMatrix ↦ assemblyPfaffian (assemblySkewFor ρ D)) := by
  fun_prop (disch := assumption) [assemblyPfaffian, assemblySkewFor]

theorem isOpen_testOpen (M A D : AssemblyMatrix) : IsOpen (testOpen M A D) :=
  (isOpen_ne.preimage continuous_subtype_val.matrix_det).inter
    ((isOpen_ne.preimage ((continuous_pfaffian D).comp continuous_subtype_val)).inter
      (isOpen_ne.preimage ((continuous_skew A).comp continuous_subtype_val)))

/-- Failure of every good form at this `c` forces the full coefficient test
to vanish at any rank-two fixed root in the fiber. -/
theorem coefficientVanishes_of_no_good (T : Tensor3 ℂ 4 4 4)
    (c a d : AssemblyVector) (ρ : AssemblyMatrix) (hρ : AssemblyCyclicData T c ρ)
    (hli : LinearIndependent ℂ ![1, assemblyCombination T c,
      assemblyCombination T a, assemblyCombination T d])
    (hr : (assemblySkewFor ρ (assemblyCombination T a)).rank = 2)
    (hp : assemblyPfaffian (assemblySkewFor ρ (assemblyCombination T a)) = 0)
    (hl : assemblyPfaffianLinear (assemblySkewFor ρ (assemblyCombination T a))
      (assemblySkewFor ρ (assemblyCombination T d)) = 0)
    (ht : assemblyPfaffian (assemblySkewFor ρ (assemblyCombination T d)) ≠ 0)
    (hno : ¬ ∃ σ, AssemblyCyclicData T c σ ∧ AssemblyGoodPfaffian T c σ) :
    CoefficientVanishes (assemblyCombination T c) ρ (assemblyCombination T a)
      (LinearMap.ker (assemblySkewFor ρ (assemblyCombination T a)).mulVecLin) :=
  coefficientVanishes_of_failed_test _ _ _ _ _ hρ.1 hρ.2.1 hρ.2.2.1 hρ.2.2.2
    (FixedRootLocalTests.kernel_finrank_two _ hr) (fun _ hx ↦ hx) hr hp hl ht
    (fun htest ↦ hno ⟨ρ, hρ, a, d, hli, hr, hp, ht, Or.inr ⟨hl, htest⟩⟩)

/-- A nonempty open of nonzero fixed roots gives one affine correction
valid for every nonsingular symmetrizer of the same cyclic slice. -/
theorem invariant_lift_of_testOpen_nonempty (helim : Gap_CoefficientElimination)
    (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T) (c a d : AssemblyVector)
    (hc : AssemblyCyclic (assemblyCombination T c))
    (hli : LinearIndependent ℂ ![1, assemblyCombination T c,
      assemblyCombination T a, assemblyCombination T d])
    (hfixed : ∀ ρ, AssemblyCyclicData T c ρ →
      assemblyPfaffian (assemblySkewFor ρ (assemblyCombination T a)) = 0 ∧
      assemblyPfaffianLinear (assemblySkewFor ρ (assemblyCombination T a))
        (assemblySkewFor ρ (assemblyCombination T d)) = 0)
    (hne : (testOpen (assemblyCombination T c) (assemblyCombination T a)
      (assemblyCombination T d)).Nonempty)
    (hno : ¬ ∃ ρ, AssemblyCyclicData T c ρ ∧ AssemblyGoodPfaffian T c ρ) :
    ∃ α β : ℂ, InvariantLiftAt T c (a - (α • Pi.single 0 1 + β • c)) :=
  AffineLiftCover.invariant_lift helim T hT c a
    (symmetrizerSpace (assemblyCombination T c)) (mem_symmetrizerSpace T c)
    (testOpen (assemblyCombination T c) (assemblyCombination T a)
      (assemblyCombination T d)) (isOpen_testOpen _ _ _) hne
    (fun ρ hρ ↦
      let hdata := cyclicData_of_mem T c hc ρ hρ.1
      let hroot := hfixed ρ.val hdata
      let hr := MovingRootSkewRank.rank_two _
        (UpperBound.Step1Pfaffian.Ω_transpose _ _ hdata.2.1) hroot.1 hρ.2.2
      ⟨hdata, hr, coefficientVanishes_of_no_good T c a d ρ.val hdata hli hr
        hroot.1 hroot.2 hρ.2.1 hno⟩)

/-- Zero skew on the transverse open continues to every symmetric
symmetrizer, including singular ones. -/
theorem skew_zero_of_zero_on_transverse (T : Tensor3 ℂ 4 4 4)
    (c a d : AssemblyVector) (ω : AssemblyMatrix) (hω : AssemblyCyclicData T c ω)
    (ht : assemblyPfaffian (assemblySkewFor ω (assemblyCombination T d)) ≠ 0)
    (hzero : ∀ σ, AssemblyCyclicData T c σ →
      assemblyPfaffian (assemblySkewFor σ (assemblyCombination T d)) ≠ 0 →
        assemblySkewFor σ (assemblyCombination T a) = 0)
    (ρ : AssemblyMatrix) (hs : ρ.transpose = ρ)
    (hm : ρ * assemblyCombination T c = (assemblyCombination T c).transpose * ρ) :
    assemblySkewFor ρ (assemblyCombination T a) = 0 :=
  Matrix.ext fun i j ↦
    (MovingRootSkewRank.skewPolynomial_eval (assemblyCombination T a) ρ i j).symm.trans
      (MovingRootSkewRank.polynomial_continuation_on_open (assemblyCombination T c) ω
        hω.2.1 hω.2.2.1 hω.2.2.2
        (MovingRootSkewRank.skewPolynomial (assemblyCombination T a) i j)
        (MovingRootSkewRank.pfaffianPolynomial (assemblyCombination T d))
        ((MovingRootSkewRank.pfaffianPolynomial_eval _ ω).trans_ne ht)
        (fun σ hs hd hm hq ↦
          (MovingRootSkewRank.skewPolynomial_eval _ σ i j).trans
            (congrFun (congrFun
              (hzero σ ⟨hω.1, hs, hd, hm⟩
                ((MovingRootSkewRank.pfaffianPolynomial_eval _ σ) ▸ hq)) i) j))
        ρ hs hm)

/-- The continued zero-skew equations at `ω` and `ωM` force the fixed
root representative to commute with `M`. The shifted form may be singular. -/
theorem commute_of_zero_on_transverse (T : Tensor3 ℂ 4 4 4)
    (c a d : AssemblyVector) (ω : AssemblyMatrix) (hω : AssemblyCyclicData T c ω)
    (ht : assemblyPfaffian (assemblySkewFor ω (assemblyCombination T d)) ≠ 0)
    (hzero : ∀ σ, AssemblyCyclicData T c σ →
      assemblyPfaffian (assemblySkewFor σ (assemblyCombination T d)) ≠ 0 →
        assemblySkewFor σ (assemblyCombination T a) = 0) :
    Commute (assemblyCombination T a) (assemblyCombination T c) :=
  let M := assemblyCombination T c
  let A := assemblyCombination T a
  let hz := skew_zero_of_zero_on_transverse T c a d ω hω ht hzero
  let hA : ω * A = A.transpose * ω := sub_eq_zero.mp (hz ω hω.2.1 hω.2.2.2)
  let hshift := FixedRootLocalTests.shifted_symmetrizer M ω hω.2.1 hω.2.2.2
  let hMA : (ω * M) * A = A.transpose * (ω * M) :=
    sub_eq_zero.mp (hz (ω * M) hshift.1 hshift.2)
  show A * M = M * A from
    ((Matrix.isUnit_iff_isUnit_det ω).mpr (isUnit_iff_ne_zero.mpr hω.2.2.1)).mul_left_cancel
      (calc
        ω * (A * M) = (A.transpose * ω) * M := by rw [← Matrix.mul_assoc, hA]
        _ = (ω * M) * A := by simpa only [Matrix.mul_assoc] using hMA.symm
        _ = ω * (M * A) := Matrix.mul_assoc _ _ _)

/-- Step 1's fixed-root local alternative, pointwise in the cyclic slice
coefficients. Failure of every good form in this fiber gives either a
commuting member independent of `I,M`, or a single invariant rank-two lift.
No generic selection in `c` is assumed or performed. -/
theorem commuting_or_invariantLift (helim : Gap_CoefficientElimination)
    (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T) (c : AssemblyVector)
    (ω : AssemblyMatrix) (hω : AssemblyCyclicData T c ω)
    (hfixed : FixedDoubleRoot T c ω)
    (hno : ¬ ∃ ρ, AssemblyCyclicData T c ρ ∧ AssemblyGoodPfaffian T c ρ) :
    CommutingMember T c ω ∨ ∃ b, InvariantLiftAt T c b :=
  hfixed.elim fun a ha ↦ ha.elim fun d hd ↦
    Classical.byCases
      (fun hne : (testOpen (assemblyCombination T c) (assemblyCombination T a)
          (assemblyCombination T d)).Nonempty ↦
        Or.inr ((invariant_lift_of_testOpen_nonempty helim T hT c a d hω.1 hd.1
          hd.2.2 hne hno).elim fun α hα ↦ hα.elim fun β hb ↦
            ⟨a - (α • Pi.single 0 1 + β • c), hb⟩))
      (fun hne ↦ Or.inl
        (FixedCommutingChart.commutingMember_of_root_basis T c a d ω hd.1
          (commute_of_zero_on_transverse T c a d ω hω hd.2.1
            (fun σ hσ ht ↦ Classical.byContradiction fun hz ↦
              hne ⟨⟨σ, mem_symmetrizerSpace T c σ hσ⟩, hσ.2.2.1, ht, hz⟩))))

end Maxrank444.FixedRootFiber
