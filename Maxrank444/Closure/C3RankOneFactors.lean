module

public import Maxrank444.Closure.C3RankOneCollision
public import Maxrank444.Closure.C3TriangularCoordinates

/-!
# Factors of the canonical rank-one difference

The companion skew-kernel equation supplies both orthogonality equations.
Skew rank two then excludes proportional algebra factors. All covectors use
the bilinear Frobenius pairing, including for nonreduced quartic algebras.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3RankOneFactors

open Step2Closure UpperBound.Step2Cyclic
open C3Persistence.CyclicAlgebra C3ZeroProductPairings

/-- A rank-one matrix is an outer product, obtained from a basis of its image. -/
theorem exists_outer (G : AssemblyMatrix) (hrank : G.rank = 1) :
    ∃ p r : AssemblyVector, G = Matrix.vecMulVec p r := by
  exact
    let b := Module.finBasisOfFinrankEq ℂ G.mulVecLin.range hrank
    let u := G.mulVecLin.range.subtype.comp b.equivFun.symm.toLinearMap
    let v := b.equivFun.toLinearMap.comp G.mulVecLin.rangeRestrict
    let U := LinearMap.toMatrix' u
    let V := LinearMap.toMatrix' v
    let hG : G = U * V :=
      (LinearMap.toMatrix'_toLin' G).symm.trans
        ((congrArg LinearMap.toMatrix' (show Matrix.toLin' G = u.comp v from
          LinearMap.ext fun w ↦
            (congrArg Subtype.val
              (b.equivFun.symm_apply_apply (G.mulVecLin.rangeRestrict w))).symm)).trans
            (LinearMap.toMatrix'_comp u v))
    ⟨(fun i ↦ U i 0), V 0, hG.trans (by
      ext i j
      simp [Matrix.mul_apply, Matrix.vecMulVec_apply])⟩

variable (m : Polynomial ℂ) (hm : m.Monic) (hd : m.natDegree = 4)

include hd

/-- Both kernels of a rank-one matrix give orthogonal, nonzero algebra factors. -/
theorem exists_orthogonal_factors (G : AssemblyMatrix) (x : D m)
    (hrank : G.rank = 1)
    (hright : G.mulVec (coordinates m hm x) = 0)
    (hleft : G.transpose.mulVec (frobeniusRow m hm x) = 0) :
    ∃ a d : D m, a ≠ 0 ∧ d ≠ 0 ∧
      G = Matrix.vecMulVec (coordinates m hm a) (frobeniusRow m hm d) ∧
      φ m hm (x * a) = 0 ∧ φ m hm (x * d) = 0 := by
  exact
    let ⟨p, r, hG⟩ := exists_outer G hrank
    let hne : G ≠ 0 := fun hz ↦ by simp [hz] at hrank
    let hp : p ≠ 0 := fun hz ↦ hne (hG.trans (by simp [hz]))
    let hr : r ≠ 0 := fun hz ↦ hne (hG.trans (by simp [hz]))
    let a := encode m p
    let d := C3TriangularCoordinates.rowElement m r
    let hrow : frobeniusRow m hm d = r :=
      C3TriangularCoordinates.dual_rowElement m hm hd r
    let ha : a ≠ 0 := fun hz ↦ hp
      ((coordinates_encode m hm hd p).symm.trans
        ((congrArg (coordinates m hm) hz).trans (coordinatesEquiv m hm hd).map_zero))
    let hzcoord : coordinates m hm (0 : D m) = 0 := (coordinatesEquiv m hm hd).map_zero
    let hd₀ : d ≠ 0 := fun hz ↦ hr (hrow.symm.trans (by
      simp only [hz, frobeniusRow, hzcoord,
        ← C2SpectralOpen.CyclicWitness.frobeniusMatrix_mulVec, Matrix.mulVec_zero]))
    let hrr : r ⬝ᵥ coordinates m hm x = 0 :=
      (smul_eq_zero.mp (show (r ⬝ᵥ coordinates m hm x) • p = 0 by
        simpa only [hG, Matrix.vecMulVec_mulVec, op_smul_eq_smul] using hright)).resolve_right hp
    let hlp : p ⬝ᵥ frobeniusRow m hm x = 0 :=
      (smul_eq_zero.mp (show (p ⬝ᵥ frobeniusRow m hm x) • r = 0 by
        simpa only [hG, Matrix.transpose_vecMulVec, Matrix.vecMulVec_mulVec,
          op_smul_eq_smul] using hleft)).resolve_right hr
    ⟨a, d, ha, hd₀, by simpa only [a, coordinates_encode m hm hd, hrow] using hG,
      (row_encode_pairing m hm hd x p).symm.trans ((dotProduct_comm _ _).trans hlp),
      by simpa only [← hrow, row_coordinates_pairing m hm hd, pairing, mul_comm] using hrr⟩

omit hm hd in
/-- The companion Frobenius matrix is symmetric, with no root condition. -/
theorem frobeniusMatrix_transpose :
    (C2SpectralOpen.CyclicWitness.frobeniusMatrix m).transpose =
      C2SpectralOpen.CyclicWitness.frobeniusMatrix m := by
  exact Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl

omit hd in
/-- The skew part of an algebra outer product is the wedge of its two rows. -/
theorem skew_outer (a d : D m) :
    assemblySkewFor (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
      (Matrix.vecMulVec (coordinates m hm a) (frobeniusRow m hm d)) =
    Matrix.vecMulVec (frobeniusRow m hm a) (frobeniusRow m hm d) -
      Matrix.vecMulVec (frobeniusRow m hm d) (frobeniusRow m hm a) := by
  simp only [assemblySkewFor, Matrix.mul_vecMulVec, Matrix.transpose_vecMulVec,
    Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, frobeniusMatrix_transpose,
    C2SpectralOpen.CyclicWitness.frobeniusMatrix_mulVec, frobeniusRow]

/-- Scalar multiplication is preserved by the Frobenius row map. -/
theorem frobeniusRow_smul (c : ℂ) (a : D m) :
    frobeniusRow m hm (c • a) = c • frobeniusRow m hm a := by
  exact
    let hc : coordinates m hm (c • a) = c • coordinates m hm a :=
      (coordinatesEquiv m hm hd).map_smul c a
    show _ from by simp only [frobeniusRow, hc,
      ← C2SpectralOpen.CyclicWitness.frobeniusMatrix_mulVec, Matrix.mulVec_smul]

/-- Skew rank two excludes proportional factors of the canonical difference. -/
theorem factors_independent (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ) (a d : D m)
    (hskew : (assemblySkewFor (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
      (matrix m hm hd A)).rank = 2)
    (hG : cyclicDifference (companion m) (matrix m hm hd A)
      (coordinates m hm x.val) =
        Matrix.vecMulVec (coordinates m hm a) (frobeniusRow m hm d))
    (hd₀ : d ≠ 0) : LinearIndependent ℂ ![a, d] := by
  exact linearIndependent_fin2.mpr ⟨hd₀, fun c hc ↦
    let hprop : c • d = a := hc
    let hz : assemblySkewFor (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
        (Matrix.vecMulVec (coordinates m hm a) (frobeniusRow m hm d)) = 0 := by
      simp only [skew_outer, ← hprop, frobeniusRow_smul m hm hd,
        Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, sub_self]
    let he := C3RankReduction.difference_skew (companion m)
      (C2SpectralOpen.CyclicWitness.frobeniusMatrix m) (matrix m hm hd A)
      (coordinates m hm x.val) (C3RescaledKrylov.companion_unit_cyclic m hm hd x)
      (C2SpectralOpen.CyclicWitness.frobeniusMatrix_selfAdjoint m)
    let hzero : assemblySkewFor (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
        (matrix m hm hd A) = 0 :=
      he.symm.trans ((congrArg
        (assemblySkewFor (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)) hG).trans hz)
    show False from by simp [hzero] at hskew⟩

/-- Construct the independent rank-one factors from the actual companion
hypotheses. The two orthogonality equations are derived, not assumed. -/
theorem exists_factors (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ)
    (hskew : (assemblySkewFor (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
      (matrix m hm hd A)).rank = 2)
    (hkernel : (assemblySkewFor (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
      (matrix m hm hd A)).mulVec (coordinates m hm x.val) = 0)
    (hrank : (cyclicDifference (companion m) (matrix m hm hd A)
      (coordinates m hm x.val)).rank = 1) :
    ∃ a d : D m, a ≠ 0 ∧ d ≠ 0 ∧
      cyclicDifference (companion m) (matrix m hm hd A) (coordinates m hm x.val) =
        Matrix.vecMulVec (coordinates m hm a) (frobeniusRow m hm d) ∧
      φ m hm (x.val * a) = 0 ∧ φ m hm (x.val * d) = 0 ∧
      LinearIndependent ℂ ![a, d] := by
  exact
    let hx := C3RescaledKrylov.companion_unit_cyclic m hm hd x
    let hright := C3RankReduction.difference_kernel (companion m)
      (matrix m hm hd A) (coordinates m hm x.val) hx
    let hleft : (cyclicDifference (companion m) (matrix m hm hd A)
        (coordinates m hm x.val)).transpose.mulVec (frobeniusRow m hm x.val) = 0 := by
      simpa only [C2SpectralOpen.CyclicWitness.frobeniusMatrix_mulVec] using
        C3RankReduction.difference_left_kernel (companion m)
          (C2SpectralOpen.CyclicWitness.frobeniusMatrix m) (matrix m hm hd A)
          (coordinates m hm x.val) hx
          (C2SpectralOpen.CyclicWitness.frobeniusMatrix_selfAdjoint m) hkernel
    let ⟨a, d, ha, hd₀, hG, hxa, hxd⟩ :=
      exists_orthogonal_factors m hm hd _ x.val hrank hright hleft
    ⟨a, d, ha, hd₀, hG, hxa, hxd, factors_independent m hm hd A x a d hskew hG hd₀⟩

/-- The constructed factors meet `explicit_pencil_collision` verbatim.
Persistence is needed only for the collision conclusion, not for the factors. -/
theorem exists_collision_factors (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ)
    (hskew : (assemblySkewFor (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
      (matrix m hm hd A)).rank = 2)
    (hkernel : (assemblySkewFor (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
      (matrix m hm hd A)).mulVec (coordinates m hm x.val) = 0)
    (hrank : (cyclicDifference (companion m) (matrix m hm hd A)
      (coordinates m hm x.val)).rank = 1)
    (hpersist : PersistentCollision (companion m)
      (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
      (matrix m hm hd A) (coordinates m hm x.val)) :
    ∃ a d : D m, a ≠ 0 ∧ d ≠ 0 ∧
      cyclicDifference (companion m) (matrix m hm hd A) (coordinates m hm x.val) =
        Matrix.vecMulVec (coordinates m hm a) (frobeniusRow m hm d) ∧
      φ m hm (x.val * a) = 0 ∧ φ m hm (x.val * d) = 0 ∧
      LinearIndependent ℂ ![a, d] ∧
      ∀ (u : (D m)ˣ) (c : ℂ),
        ¬ (C3RigidityMoments.db (companion m) (coordinates m hm x.val)
          (frobeniusRow m hm u.val) (C3AffineRankOne.coefficients m hm hd A x.val 2)
          (C3AffineRankOne.coefficients m hm hd A x.val 3) +
            Matrix.vecMulVec (C3AffineRankOne.offset m hm u x a +
              c • coordinates m hm ((↑u⁻¹ : D m) * x.val * a))
              (frobeniusRow m hm d)).charpoly.divX.Separable := by
  exact
    let ⟨a, d, ha, hd₀, hG, hxa, hxd, hind⟩ :=
      exists_factors m hm hd A x hskew hkernel hrank
    ⟨a, d, ha, hd₀, hG, hxa, hxd, hind, fun u ↦
      C3RankOneCollision.explicit_pencil_collision m hm hd A x a d hG hxa hxd hpersist u⟩

end Maxrank444.C3RankOneFactors
