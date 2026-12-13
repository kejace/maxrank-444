module

public import Maxrank444.Closure.QuadBlock
public import Maxrank444.Closure.EqualBlock

/-!
# From the rank-three radical corner to equal characteristic-polynomial blocks

This is the interface bridge for §4.1 of `docs/research/step3_final_closure.md`,
as checked in §4 of `docs/research/step3_audit.md`. It supplies the input to
the Step 1 block construction without assuming its rank conclusion.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.QuadEqualBridge

open scoped BigOperators

/-- A coefficient coordinate vector selects the corresponding tensor slice. -/
theorem combination_single (T : Tensor3 ℂ 4 4 4) (k : Fin 4) :
    assemblyCombination T (Pi.single k 1) = T k := by
  simp only [assemblyCombination, Pi.single_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A linear block map is recovered from its four coordinate values. -/
theorem map_coefficients (P : AssemblyVector →ₗ[ℂ] Step3Matrix2)
    (a : AssemblyVector) : P a = ∑ k, a k • P (Pi.single k 1) := by
  simpa only [map_sum, map_smul] using congrArg P (pi_eq_sum_univ' a)

/-- The rank-three radical corner and the common identity coefficient give
exactly the equal-block input to Step 1, §1.2. -/
theorem equalCharpolyBlocks_of_radical_corner (T : Tensor3 ℂ 4 4 4)
    (hT : AssemblyStanding T) (Q : AssemblyMatrix) (hQ : Q.transpose = Q)
    (hrank : Q.rank = 3) (S : AssemblyMatrixˣ)
    (P Z : AssemblyVector →ₗ[ℂ] Step3Matrix2) (Y : AssemblyVector → Step3Matrix2)
    (hP : ∀ c, (P c).det = c ⬝ᵥ Q.mulVec c)
    (hZ : ∀ c, (Z c).det = c ⬝ᵥ Q.mulVec c)
    (hframe : ∀ c, assemblyCombination T c = S.val *
      !![(P c) 0 0, (P c) 0 1, (Y c) 0 0, (Y c) 0 1;
         (P c) 1 0, (P c) 1 1, (Y c) 1 0, (Y c) 1 1;
         0, 0, (Z c) 0 0, (Z c) 0 1;
         0, 0, (Z c) 1 0, (Z c) 1 1] * S.inv)
    (e : AssemblyVector) (hPe : P e = 1) (hZe : Z e = 1) :
    Step1Closure.EqualCharpolyBlocks T := by
  obtain ⟨b, _hb, _hbQ, _hbP, _hbZ, hinv, _hr, hcorner⟩ :=
    quadBlock_invertible_radical_corner T hT Q hQ hrank S P Z Y hP hZ hframe
  exact ⟨S, (fun k ↦ P (Pi.single k 1)), (fun k ↦ Y (Pi.single k 1)),
    (fun k ↦ Z (Pi.single k 1)), b, Y b, isUnit_iff_ne_zero.mpr hinv,
    (fun k ↦ (combination_single T k).symm.trans (hframe (Pi.single k 1))),
    hcorner, fun a ↦
      (congrArg Matrix.charpoly (map_coefficients P a)).symm.trans
        ((quadBlock_equal_charpoly P Z e hPe hZe
          (fun c ↦ (hP c).trans (hZ c).symm) a).trans
            (congrArg Matrix.charpoly (map_coefficients Z a)))⟩

end Maxrank444.QuadEqualBridge
