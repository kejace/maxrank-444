module

public import Maxrank444.Closure.C3DifferenceTransport
public import Maxrank444.Closure.C3RankOneRigidity
public import Maxrank444.Closure.C3AffineRankOne

/-!
# Rank-one rigidity from the companion coefficients

The only remaining hypothesis is elimination of the two higher canonical
coefficients in the actual unit companion model, with its skew kernel,
persistence, skew rank two, and canonical difference rank one. No factorization
of that difference or additional collision hypothesis is required.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3RankOneTransport

open Step2Closure UpperBound.Step2Cyclic
open C3Persistence.CyclicAlgebra

/-- Elimination of the higher canonical coefficients in the unit companion
case suffices for the original rank-one rigidity statement. The coefficients
are exactly those used by `C3AffineRankOne.canonical_rank_one_pencil`. -/
theorem rankOneRigidity_of_companion_coefficients
    (hcoefficients : ∀ (m : Polynomial ℂ) (hm : m.Monic) (hd : m.natDegree = 4)
      (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ),
      (assemblySkewFor (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
        (matrix m hm hd A)).rank = 2 →
      (assemblySkewFor (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
        (matrix m hm hd A)).mulVec (coordinates m hm x.val) = 0 →
      (matrix m hm hd (difference m A x)).rank = 1 →
      PersistentCollision (companion m)
        (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
        (matrix m hm hd A) (coordinates m hm x.val) →
      C3AffineRankOne.coefficients m hm hd A x.val 2 = 0 ∧
        C3AffineRankOne.coefficients m hm hd A x.val 3 = 0) :
    Gap_Step2C3RankOneRigidity := by
  intro M ω A _ _ hdet hself hrank x hkernel hx hG hpersist
  obtain ⟨P, B, y, hM, hω, hA, hy, hp⟩ :=
    C3CompanionTransport.exists_unit_companion_persistence M ω A hdet hself x hx hpersist
  have hG' := (C3DifferenceTransport.matrix_difference_rank_of_frame M A
    M.charpoly M.charpoly_monic (by simp) P hM B hA x y hy hx).trans hG
  obtain ⟨h₂, h₃⟩ := hcoefficients M.charpoly M.charpoly_monic (by simp) B y
    ((C3DifferenceTransport.skew_rank_transport ω A _ _ P hω hA).trans hrank)
    (by simpa only [hy] using
      (C3DifferenceTransport.skew_kernel_transport ω A _ _ P hω hA x).mpr hkernel)
    hG' hp
  obtain ⟨α, β, haffine⟩ := C3RankOneRigidity.affine_conclusion_of_higher_coefficients
    (companion M.charpoly) (matrix M.charpoly M.charpoly_monic (by simp) B)
    (coordinates M.charpoly M.charpoly_monic y.val)
    (C3RescaledKrylov.companion_unit_cyclic M.charpoly M.charpoly_monic (by simp) y)
    (by
      simpa only [matrix_difference M.charpoly M.charpoly_monic (by simp) B y
        (C3RescaledKrylov.companion_unit_cyclic M.charpoly M.charpoly_monic (by simp) y)]
        using hG') h₂ h₃
  exact ⟨α, β, (C3DifferenceTransport.rank_of_intertwine
    (A - α • (1 : AssemblyMatrix) - β • M)
    (matrix M.charpoly M.charpoly_monic (by simp) B -
      α • (1 : AssemblyMatrix) - β • companion M.charpoly) P
    (by simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, hA, hM])).symm.trans haffine⟩

end Maxrank444.C3RankOneTransport
