module

public import Maxrank444.Closure.C3CompanionTransport
public import Maxrank444.Closure.C3RescaledKrylov

/-!
# Canonical differences in companion coordinates

The commuting multiplier is determined by its value on a cyclic generator.
Similarity therefore transports the canonical difference, while congruence
transports the skew form and its kernel. The final reduction supplies the
auxiliary and leading collisions from the unit companion model.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3DifferenceTransport

open Step2Closure
open UpperBound.Step2Cyclic
open C3Persistence.CyclicAlgebra

/-- Intertwiners out of a cyclic module agree if they agree on its generator. -/
theorem cyclic_intertwiner_unique (M N H K : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) (hH : H * M = N * H)
    (hK : K * M = N * K) (hvalue : H.mulVec x = K.mulVec x) : H = K := by
  apply (show IsUnit (krylov M x) from
    Matrix.linearIndependent_col_iff_isUnit.mp hx).mul_left_inj.mp
  rw [← C2SpectralOpen.krylov_of_intertwine M N H hH x,
    ← C2SpectralOpen.krylov_of_intertwine M N K hK x, hvalue]

/-- The canonical multiplier commutes with the cyclic operator. -/
theorem multiplier_commutes (M A : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) :
    (krylov M (A.mulVec x) * (krylov M x)⁻¹) * M =
      M * (krylov M (A.mulVec x) * (krylov M x)⁻¹) := by
  simpa [interpolator, secularMatrix] using
    interpolator_commutes M 0 x (A.mulVec x)
      (by simpa [secularMatrix] using C3RankReduction.krylov_det M x hx)

/-- The canonical multiplier takes the prescribed value on the generator. -/
theorem multiplier_apply (M A : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) :
    (krylov M (A.mulVec x) * (krylov M x)⁻¹).mulVec x = A.mulVec x := by
  simpa [interpolator, secularMatrix] using
    interpolator_apply M 0 x (A.mulVec x)
      (by simpa [secularMatrix] using C3RankReduction.krylov_det M x hx)

/-- Commutation and the value at a cyclic generator characterize the multiplier. -/
theorem commuting_multiplier_unique (M A H : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) (hcomm : H * M = M * H)
    (hvalue : H.mulVec x = A.mulVec x) :
    H = krylov M (A.mulVec x) * (krylov M x)⁻¹ := by
  exact cyclic_intertwiner_unique M M H _ x hx hcomm (multiplier_commutes M A x hx)
    (hvalue.trans (multiplier_apply M A x hx).symm)

/-- The commuting multipliers intertwine: their values agree on the cyclic
generator, hence uniqueness determines the whole operator. -/
theorem multiplier_intertwine (M A N B : AssemblyMatrix) (P : AssemblyMatrixˣ)
    (hM : P.val * M = N * P.val) (hA : P.val * A = B * P.val)
    (x : AssemblyVector) (hx : AssemblyCyclicVector M x) :
    P.val * (krylov M (A.mulVec x) * (krylov M x)⁻¹) =
      (krylov N (B.mulVec (P.val.mulVec x)) * (krylov N (P.val.mulVec x))⁻¹) *
        P.val := by
  apply cyclic_intertwiner_unique M N _ _ x hx
  · rw [Matrix.mul_assoc, multiplier_commutes M A x hx,
      ← Matrix.mul_assoc, hM, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, hM, ← Matrix.mul_assoc,
      multiplier_commutes N B (P.val.mulVec x)
        (C3CompanionTransport.cyclicVector_transport M N P hM x hx), Matrix.mul_assoc]
  · simpa only [← Matrix.mulVec_mulVec, multiplier_apply M A x hx,
      multiplier_apply N B (P.val.mulVec x)
        (C3CompanionTransport.cyclicVector_transport M N P hM x hx)] using
      congrArg (fun C : AssemblyMatrix ↦ C.mulVec x) hA

/-- Similarity transports the canonical difference at a cyclic vector. -/
theorem cyclicDifference_intertwine (M A N B : AssemblyMatrix) (P : AssemblyMatrixˣ)
    (hM : P.val * M = N * P.val) (hA : P.val * A = B * P.val)
    (x : AssemblyVector) (hx : AssemblyCyclicVector M x) :
    P.val * cyclicDifference M A x =
      cyclicDifference N B (P.val.mulVec x) * P.val := by
  simp only [cyclicDifference, Matrix.mul_sub, Matrix.sub_mul, hA,
    multiplier_intertwine M A N B P hM hA x hx]

/-- The intertwining identity is an actual similarity identity. -/
theorem cyclicDifference_transport (M A N B : AssemblyMatrix) (P : AssemblyMatrixˣ)
    (hM : P.val * M = N * P.val) (hA : P.val * A = B * P.val)
    (x : AssemblyVector) (hx : AssemblyCyclicVector M x) :
    cyclicDifference N B (P.val.mulVec x) = P.val * cyclicDifference M A x * P.inv := by
  rw [cyclicDifference_intertwine M A N B P hM hA x hx,
    Matrix.mul_assoc, P.val_inv, Matrix.mul_one]

/-- An invertible intertwiner preserves rank. -/
theorem rank_of_intertwine (A B : AssemblyMatrix) (P : AssemblyMatrixˣ)
    (h : P.val * A = B * P.val) : B.rank = A.rank := by
  simpa only [Matrix.rank_mul_eq_right_of_isUnit_det P.val A (Matrix.isUnits_det_units P),
    Matrix.rank_mul_eq_left_of_isUnit_det P.val B (Matrix.isUnits_det_units P)] using
    (congrArg Matrix.rank h).symm

/-- The canonical difference has the same rank in either cyclic frame. -/
theorem cyclicDifference_rank_transport (M A N B : AssemblyMatrix) (P : AssemblyMatrixˣ)
    (hM : P.val * M = N * P.val) (hA : P.val * A = B * P.val)
    (x : AssemblyVector) (hx : AssemblyCyclicVector M x) :
    (cyclicDifference N B (P.val.mulVec x)).rank = (cyclicDifference M A x).rank := by
  exact rank_of_intertwine _ _ P (cyclicDifference_intertwine M A N B P hM hA x hx)

/-- Similarity of the operator and congruence of the form give congruence
of its skew part. Symmetry of the form is unnecessary for this identity. -/
theorem skew_congruence (ω A η B : AssemblyMatrix) (P : AssemblyMatrixˣ)
    (hω : ω = P.val.transpose * η * P.val) (hA : P.val * A = B * P.val) :
    assemblySkewFor ω A = P.val.transpose * assemblySkewFor η B * P.val := by
  have hAt : A.transpose * P.val.transpose = P.val.transpose * B.transpose := by
    simpa only [Matrix.transpose_mul] using congrArg Matrix.transpose hA
  simpa only [assemblySkewFor, hω, Matrix.mul_sub, Matrix.sub_mul,
    ← Matrix.mul_assoc, hAt] using
    congrArg (fun C : AssemblyMatrix ↦
      P.val.transpose * η * C - P.val.transpose * B.transpose * η * P.val) hA

/-- Invertible congruence preserves matrix rank. -/
theorem rank_congruence (S : AssemblyMatrix) (P : AssemblyMatrixˣ) :
    (P.val.transpose * S * P.val).rank = S.rank := by
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Matrix.isUnits_det_units P),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _
      (by simpa only [Matrix.det_transpose] using Matrix.isUnits_det_units P)]

/-- The skew rank is unchanged by the simultaneous change of coordinates. -/
theorem skew_rank_transport (ω A η B : AssemblyMatrix) (P : AssemblyMatrixˣ)
    (hω : ω = P.val.transpose * η * P.val) (hA : P.val * A = B * P.val) :
    (assemblySkewFor η B).rank = (assemblySkewFor ω A).rank := by
  exact ((congrArg Matrix.rank (skew_congruence ω A η B P hω hA)).trans
    (rank_congruence (assemblySkewFor η B) P)).symm

/-- Congruence transports kernel vectors by the underlying change of basis. -/
theorem congruence_kernel (S : AssemblyMatrix) (P : AssemblyMatrixˣ)
    (x : AssemblyVector) :
    (P.val.transpose * S * P.val).mulVec x = 0 ↔ S.mulVec (P.val.mulVec x) = 0 := by
  simpa only [← Matrix.mulVec_mulVec, Matrix.mulVec_zero] using
    (show P.val.transpose.mulVec (S.mulVec (P.val.mulVec x)) =
        P.val.transpose.mulVec 0 ↔ S.mulVec (P.val.mulVec x) = 0 from
      (Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_transpose P.val).mpr P.isUnit)).eq_iff)

/-- The skew-kernel condition is equivalent in the two coordinate systems. -/
theorem skew_kernel_transport (ω A η B : AssemblyMatrix) (P : AssemblyMatrixˣ)
    (hω : ω = P.val.transpose * η * P.val) (hA : P.val * A = B * P.val)
    (x : AssemblyVector) :
    (assemblySkewFor η B).mulVec (P.val.mulVec x) = 0 ↔
      (assemblySkewFor ω A).mulVec x = 0 := by
  simpa only [skew_congruence ω A η B P hω hA] using
    (congruence_kernel (assemblySkewFor η B) P x).symm

/-- The algebraic difference in a supplied unit companion frame has exactly
the rank of the original canonical difference. -/
theorem matrix_difference_rank_of_frame (M A : AssemblyMatrix)
    (m : Polynomial ℂ) (hm : m.Monic) (hd : m.natDegree = 4)
    (P : AssemblyMatrixˣ) (hM : P.val * M = companion m * P.val)
    (B : D m →ₗ[ℂ] D m) (hA : P.val * A = matrix m hm hd B * P.val)
    (x : AssemblyVector) (y : (D m)ˣ)
    (hy : coordinates m hm y.val = P.val.mulVec x)
    (hx : AssemblyCyclicVector M x) :
    (matrix m hm hd (difference m B y)).rank = (cyclicDifference M A x).rank := by
  simpa only [matrix_difference m hm hd B y
    (C3RescaledKrylov.companion_unit_cyclic m hm hd y), hy] using
    cyclicDifference_rank_transport M A (companion m) (matrix m hm hd B) P hM hA x hx

/-- It suffices to prove rank reduction in the quartic companion algebra with
a unit fixed vector. The skew hypotheses are transported by congruence; both
collision families are supplied by persistence and `C3RescaledKrylov`.
The remaining companion rank statement is an explicit hypothesis. -/
theorem rankReduction_of_companion
    (hcompanion : ∀ (m : Polynomial ℂ) (hm : m.Monic) (hd : m.natDegree = 4)
      (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ),
      (assemblySkewFor (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
        (matrix m hm hd A)).rank = 2 →
      (assemblySkewFor (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
        (matrix m hm hd A)).mulVec (coordinates m hm x.val) = 0 →
      (∀ (u : (D m)ˣ) (c : ℂ),
        ¬ (matrix m hm hd
          (T m hm hd u.val (auxiliaryF m hm u c) A x.val)).charpoly.divX.Separable) →
      (∀ u : (D m)ˣ,
        ¬ (matrix m hm hd
          ((LinearMap.mul ℂ (D m) (x.val * u.inv)).comp
            (difference m A x))).charpoly.divX.Separable) →
      (matrix m hm hd (difference m A x)).rank = 1) : Gap_Step2C3RankReduction := by
  intro M ω A _ _ hdet hself hrank x hkernel hx hpersist
  obtain ⟨P, B, y, hM, hω, hA, hy, hp⟩ :=
    C3CompanionTransport.exists_unit_companion_persistence M ω A hdet hself x hx hpersist
  exact (matrix_difference_rank_of_frame M A M.charpoly M.charpoly_monic (by simp)
    P hM B hA x y hy hx).symm.trans
    (hcompanion M.charpoly M.charpoly_monic (by simp) B y
      ((skew_rank_transport ω A _ _ P hω hA).trans hrank)
      (by simpa only [hy] using (skew_kernel_transport ω A _ _ P hω hA x).mpr hkernel)
      (fun u ↦ C3RescaledKrylov.auxiliary_collision M.charpoly M.charpoly_monic
        (by simp) B y u hp)
      (fun u ↦ C3RescaledKrylov.auxiliary_leading_collision M.charpoly M.charpoly_monic
        (by simp) B y u hp))

end Maxrank444.C3DifferenceTransport
