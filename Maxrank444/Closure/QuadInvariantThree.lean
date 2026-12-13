module

public import Maxrank444.Closure.QuadFrameTransport
public import Maxrank444.Closure.QuadDeterminants
public import Maxrank444.Closure.QuadEqualBridge
public import Maxrank444.Closure.EqualFrame

@[expose] public section

namespace Maxrank444

open scoped Matrix

/-- Normalize the quadratic at the identity coefficient, then use the equal-block
rank bound directly, without requiring a separate symmetric-tensor reduction. -/
theorem gap_step3QuadraticInvariantThree : Gap_Step3QuadraticInvariantThree := by
  intro T Q hT hQ hrank hinv
  obtain ⟨S, P, Z, Y, e, _, hPe, hZe, _, hframe, hprod⟩ :=
    QuadFrameTransport.invariant_frame T Q hT hQ hinv
  have hdet := quadDeterminants_normalized P Z Q hQ.1 hrank e hPe hZe hprod
  let s : ℂ := e ⬝ᵥ Q.mulVec e
  have hs : s ≠ 0 := by
    have h : s ^ 2 = 1 := by
      simpa only [s, hPe, hZe, Matrix.det_one, one_mul] using (hprod e).symm
    intro hz
    simp [hz] at h
  have hsym : (s⁻¹ • Q).transpose = s⁻¹ • Q := by rw [Matrix.transpose_smul, hQ.1]
  have hr : (s⁻¹ • Q).rank = 3 := by
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors Q (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero hs))]
    exact hrank
  have hscale (c : AssemblyVector) : (c ⬝ᵥ Q.mulVec c) / s = c ⬝ᵥ (s⁻¹ • Q).mulVec c := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, div_eq_mul_inv, mul_comm]
  apply Step1Closure.gap_equalCharpolyBlockRank T hT
  exact QuadEqualBridge.equalCharpolyBlocks_of_radical_corner T hT (s⁻¹ • Q) hsym hr S P Z Y
    (fun c ↦ (hdet c).1.trans (hscale c)) (fun c ↦ (hdet c).2.trans (hscale c))
    hframe e hPe hZe

end Maxrank444
