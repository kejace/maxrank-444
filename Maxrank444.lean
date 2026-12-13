module

public import Maxrank444.Basic
public import Maxrank444.Foundations.TensorRank
public import Maxrank444.LowerBound.ExteriorAlgebra
public import Maxrank444.UpperBound.TStarCert
public import Maxrank444.UpperBound.DiagonalizablePencil
public import Maxrank444.UpperBound.SingularSlice
public import Maxrank444.UpperBound.MaxRank443
public import Maxrank444.UpperBound.Step0Derogatory
public import Maxrank444.UpperBound.Step2Cyclic
public import Maxrank444.UpperBound.Step1Pfaffian
public import Maxrank444.Main
public import Maxrank444.Closure.Crossing443
public import Maxrank444.Closure.Moving443Diagonal
public import Maxrank444.Closure.Moving443Transport
public import Maxrank444.Closure.BorderNormalization
public import Maxrank444.Closure.Step3Noncyclic
public import Maxrank444.Closure.FixedKernelImage
public import Maxrank444.Closure.ZeroFamilyDichotomy
public import Maxrank444.Closure.ZeroCyclicIdeal
public import Maxrank444.Closure.LiftSpanLowDimension
public import Maxrank444.Closure.CommutantBlockFrame
public import Maxrank444.Closure.CommutantJ4Corner
public import Maxrank444.Closure.CommutantJ4Lines
public import Maxrank444.Closure.ExceptionalMultipleAssembly
public import Maxrank444.Closure.ExceptionalMultiplicity
public import Maxrank444.Closure.FixedSymmetrizerChart
public import Maxrank444.Closure.FixedRootSelection
public import Maxrank444.Closure.ShiftAdditivity
public import Maxrank444.Closure.EqualFrame
public import Maxrank444.Closure.CentralMemberBlockReduction
public import Maxrank444.Closure.CoefficientContraction
public import Maxrank444.Closure.AffineLiftCover
public import Maxrank444.Closure.LiftSpanAssembly
public import Maxrank444.Closure.NormalizedRootBridge
public import Maxrank444.Closure.MovingProductEigenline
public import Maxrank444.Closure.PfaffianDiscriminantStrata
public import Maxrank444.Closure.RepeatedPfaffianFactorization
public import Maxrank444.Closure.CoefficientCyclicModel
public import Maxrank444.Closure.CoefficientMomentBridge
public import Maxrank444.Closure.CoefficientSpectralModel
public import Maxrank444.Closure.CommutingCentralReduction
public import Maxrank444.Closure.RankOneAbsorption
public import Maxrank444.Closure.DoubleChart
public import Maxrank444.Closure.CoefficientDoubleRegularity
public import Maxrank444.Closure.C3RankTwoExclusion
public import Maxrank444.Closure.C3SupportShift
public import Maxrank444.Closure.C3EigenvectorProduct
public import Maxrank444.Closure.C3SupportOpen
public import Maxrank444.Closure.MovingRootClosure
public import Maxrank444.Closure.FixedRootGeneric
public import Maxrank444.Closure.RootTestOpenness
public import Maxrank444.Closure.FixedRootFiber
public import Maxrank444.Closure.C3MomentDenominator
public import Maxrank444.Closure.C3RankOneTransport
public import Maxrank444.Closure.C3RankOneFactors
public import Maxrank444.Closure.C3LeadingBridge
public import Maxrank444.Closure.C3NormFactorization
public import Maxrank444.Closure.C3Inversion
public import Maxrank444.Closure.C3AdjugateFactor
public import Maxrank444.Closure.C3CommonSquare
public import Maxrank444.Closure.C3DifferenceTransport
public import Maxrank444.Closure.C3RescaledKrylov
public import Maxrank444.Closure.C3ZeroProductPairings
public import Maxrank444.Closure.C3RestrictedIndependence
public import Maxrank444.Closure.C3MultiplierContribution
public import Maxrank444.Closure.C3DegreeOneOrientation
public import Maxrank444.Closure.C3ShiftCollision
public import Maxrank444.Closure.C3CubicRegularity
public import Maxrank444.Closure.C2SpectralOpen
public import Maxrank444.Closure.QuadInvariantThree
public import Maxrank444.Closure.QuadInvariantFourRulingPoints
public import Maxrank444.Closure.QuadNullNonvanishing
public import Maxrank444.Closure.QuadNullIsotropicSpan
public import Maxrank444.Closure.FixedRepeatedAssembly
public import Maxrank444.Closure.MovingQuadraticSelection
public import Maxrank444.Closure.MovingQuadraticEncoding
public import Maxrank444.Closure.MovingQuadraticPair
public import Maxrank444.Closure.FixedRepeatedChoice
public import Maxrank444.Closure.FixedQuadraticSelection
public import Maxrank444.Closure.FixedQuadraticIncidence
public import Maxrank444.Closure.FixedQuadraticDescent
public import Maxrank444.Closure.FixedQuadraticEncoding
public import Maxrank444.Closure.QuadNullRankTwoPoint
public import Maxrank444.Closure.QuadNullComplement
public import Maxrank444.Closure.RepeatedCoordinates
public import Maxrank444.Closure.RepeatedTwoNonzeroZ
public import Maxrank444.Closure.RepeatedTwoZeroZ
public import Maxrank444.Closure.LineZeroSpectral
public import Maxrank444.Closure.LineZeroNoCommon
public import Maxrank444.Closure.LineNonzeroExclusion
public import Maxrank444.Closure.LineNonzeroFiber
public import Maxrank444.Closure.RestrictedEncoding
public import Maxrank444.Closure.DeterminantRepeated
public import Maxrank444.Closure.DeterminantForms
public import Maxrank444.Closure.MovingRepeatedOrbit
public import Maxrank444.Closure.MovingLiftRows
public import Maxrank444.Closure.RepeatedInvariantExclusion
public import Maxrank444.Closure.MovingSimpleDescent
public import Maxrank444.Closure.MovingLinearDescent
public import Maxrank444.Closure.MovingLinearInvariant
public import Maxrank444.Closure.ResidualQuadraticAssembly
public import Maxrank444.Closure.ResidualQuadraticIncidence
public import Maxrank444.Closure.MovingRepeated

@[expose] public section

namespace Maxrank444

/-- Remove the forced zero before extracting a common repeated root on the row kernel. -/
theorem C3RestrictionFrame.common_square_of_full_collision
    (v : AssemblyVector) (hv : v ≠ 0) (D : AssemblyMatrix) (hD : Matrix.vecMul v D = 0)
    (i j d : AssemblyVector) (hi : dotProduct v i = 0) (hj : dotProduct v j = 0)
    (hcollision : ∀ c : ℂ, ¬ (D + Matrix.vecMulVec (j + c • i) d).charpoly.divX.Separable) :
    ∃ ρ : ℂ, ∀ c : ℂ, (Polynomial.X - Polynomial.C ρ) ^ 2 ∣
      (D + Matrix.vecMulVec (j + c • i) d).charpoly.divX := by
  obtain ⟨p, hp⟩ : ∃ p, v p ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  simp only [C3RestrictionFrame.frame_update_divX v p hp D hD i j d hi hj] at hcollision ⊢
  exact C3CommonSquare.common_square _ _ _ _ hcollision

/-- In the zero-product case the collision family forces both higher coefficients to vanish. -/
theorem C3RestrictionFrame.coefficients_zero_of_full_collision
    (M : AssemblyMatrix) (x v i j d : AssemblyVector) (β γ : ℂ)
    (hvi : dotProduct v i = 0) (hvj : dotProduct v j = 0)
    (hdx : dotProduct d x = 0) (h₁ : dotProduct d (M.mulVec i) = 0)
    (h₂ : dotProduct d ((M ^ 2).mulVec i) = 0) (hσ : dotProduct v x ≠ 0)
    (hαδ : dotProduct v (M.mulVec i) * dotProduct d (M.mulVec x) ≠ 0)
    (hτ : dotProduct d i = 0)
    (hcollision : ∀ c : ℂ, ¬ (C3RigidityMoments.db M x v β γ +
      Matrix.vecMulVec (j + c • i) d).charpoly.divX.Separable) : γ = 0 ∧ β = 0 := by
  have hv : v ≠ 0 := by
    intro hz
    exact hσ (by simp [hz])
  obtain ⟨ρ, hρ⟩ := C3RestrictionFrame.common_square_of_full_collision v hv _
    (C3RestrictionFrame.db_row M x v β γ) i j d hvi hvj hcollision
  exact C3RestrictionFrame.coefficients_zero_of_full_common_square M x v i j d β γ
    hvi hvj hdx h₁ h₂ hσ hαδ hτ ρ (by simpa only [zero_smul, add_zero] using hρ 0) (hρ 1)

namespace C3RankThree
open UpperBound.Step2Cyclic

/-- The norm factorization and inversion apply even for repeated quartic roots. -/
theorem squarefree_numerator (m : Polynomial ℂ) (hm : m.Monic) (hd : m.natDegree = 4)
    (x : AssemblyVector) (hu : IsUnit (encode m x)) : Squarefree (cyclicNumerator m x) := by
  obtain ⟨θ, hθ, hN⟩ := C3NormFactorization.exists_norm_factorization m hm hd
  exact C3Inversion.cyclicNumerator_squarefree m hm hd x hu θ hθ hN

/-- Persistent leading collision rules out rank three in the companion frame. -/
theorem rank_ne_three_of_leading_collision (m : Polynomial ℂ) (hm : m.Monic)
    (hd : m.natDegree = 4) (A : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector (companion m) x) (hu : IsUnit (encode m x))
    (hAx : A.transpose.mulVec (dualVec (fun i ↦ m.coeff i) x) =
      dualVec (fun i ↦ m.coeff i) (A.mulVec x))
    (hcollision : ∀ s : AssemblyVector, IsUnit (encode m s) →
      ¬ (((∑ i : Fin 4, s i • companion m ^ i.val) *
        Step2Closure.cyclicDifference (companion m) A x).charpoly.divX.Separable)) :
    (Step2Closure.cyclicDifference (companion m) A x).rank ≠ 3 := by
  intro hrank
  obtain ⟨c, hc, hG⟩ := C3AdjugateFactor.companion_difference_adjugate_factors m A x hx hAx hrank
  exact C3LeadingSquare.cyclic_leading_collision_exclusion m hm hd x _ c hc hG
    (squarefree_numerator m hm hd x hu) hcollision

open Step2Closure C3Persistence.CyclicAlgebra C2SpectralOpen.CyclicWitness

/-- In companion coordinates, the original collision and skew-kernel conditions
already exclude rank three; no leading-pencil hypothesis is needed. -/
theorem rank_ne_three_of_persistence (m : Polynomial ℂ) (hm : m.Monic)
    (hd : m.natDegree = 4) (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ)
    (hk : (assemblySkewFor (frobeniusMatrix m) (matrix m hm hd A)).mulVec
      (coordinates m hm x.val) = 0)
    (hp : PersistentCollision (companion m) (frobeniusMatrix m)
      (matrix m hm hd A) (coordinates m hm x.val)) :
    (cyclicDifference (companion m) (matrix m hm hd A) (coordinates m hm x.val)).rank ≠ 3 := by
  refine rank_ne_three_of_leading_collision m hm hd _ _
    (C3RescaledKrylov.companion_unit_cyclic m hm hd x) ?_ ?_
    (C3LeadingBridge.leading_collision m hm hd A x hp)
  · rw [encode_coordinates m hm hd]
    exact x.isUnit
  · rw [assemblySkewFor, Matrix.sub_mulVec, sub_eq_zero, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, frobeniusMatrix_mulVec, frobeniusMatrix_mulVec] at hk
    exact hk.symm

/-- After transporting all hypotheses, only the rank-two case remains. -/
theorem rankReduction_of_rank_two_exclusion
    (h₂ : ∀ (m : Polynomial ℂ) (hm : m.Monic) (hd : m.natDegree = 4)
      (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ),
      (assemblySkewFor (frobeniusMatrix m) (matrix m hm hd A)).rank = 2 →
      (assemblySkewFor (frobeniusMatrix m) (matrix m hm hd A)).mulVec
        (coordinates m hm x.val) = 0 →
      PersistentCollision (companion m) (frobeniusMatrix m)
        (matrix m hm hd A) (coordinates m hm x.val) →
      (cyclicDifference (companion m) (matrix m hm hd A) (coordinates m hm x.val)).rank ≠ 2) :
    Gap_Step2C3RankReduction := by
  intro M ω A _ _ hdet hself hrank x hk hx hp
  obtain ⟨P, B, y, hM, hω, hA, hy, hp'⟩ :=
    C3CompanionTransport.exists_unit_companion_persistence M ω A hdet hself x hx hp
  have hk' := (C3DifferenceTransport.skew_kernel_transport ω A _ _ P hω hA x).mpr hk
  rw [← hy] at hk'
  have hr := (C3DifferenceTransport.skew_rank_transport ω A _ _ P hω hA).trans hrank
  have he := C3DifferenceTransport.cyclicDifference_rank_transport M A _ _ P hM hA x hx
  rw [← hy] at he
  rcases C3RankReduction.difference_rank_cases M ω A x hx hself hrank with h | h | h
  · exact h
  · exact False.elim (h₂ _ _ _ B y hr hk' hp' (he.trans h))
  · exact False.elim (rank_ne_three_of_persistence _ _ _ B y hk' hp' (he.trans h))

end C3RankThree

namespace C3ZeroProductPairings
open UpperBound.Step2Cyclic

/-- Collision of the zero-product pencil suffices without a chosen quotient frame or root. -/
theorem coefficients_zero_of_collision (m : Polynomial ℂ) (hm : m.Monic) (hd : m.natDegree = 4)
    (x : (D m)ˣ) (a d : D m) (u : (D m)ˣ) (β γ : ℂ) (j : AssemblyVector)
    (ha : a ≠ 0) (hd₀ : d ≠ 0) (had : a * d = 0)
    (hxa : φ m hm (x.val * a) = 0) (hxd : φ m hm (x.val * d) = 0)
    (hσ : φ m hm (u.val * x.val) ≠ 0)
    (hj : dotProduct (frobeniusRow m hm u.val) j = 0)
    (hcollision : ∀ c : ℂ, ¬ (C3RigidityMoments.db (companion m) (coordinates m hm x.val)
      (frobeniusRow m hm u.val) β γ + Matrix.vecMulVec
        (j + c • coordinates m hm ((↑u⁻¹ : D m) * x.val * a))
        (frobeniusRow m hm d)).charpoly.divX.Separable) :
    γ = 0 ∧ β = 0 := by
  refine C3RestrictionFrame.coefficients_zero_of_full_collision (companion m)
    (coordinates m hm x.val) (frobeniusRow m hm u.val)
    (coordinates m hm ((↑u⁻¹ : D m) * x.val * a)) j (frobeniusRow m hm d) β γ
    ?_ hj
    ((row_coordinates_pairing m hm hd d x.val).trans
      (by simpa only [pairing, mul_comm] using hxd))
    (by simpa only [pow_one] using zero_product_power_pairing m hm hd x.val a d u had 1)
    (zero_product_power_pairing m hm hd x.val a d u had 2)
    (fun hz ↦ hσ ((row_coordinates_pairing m hm hd u.val x.val).symm.trans hz))
    (matrix_alpha_delta_ne_zero m hm hd x a d u ha hd₀ had hxa hxd)
    (zero_product_pairing m hm hd x.val a d u had) hcollision
  simpa only [pow_zero, Matrix.one_mulVec, one_mul, hxa] using
    scaled_power_pairing m hm hd x.val a u 0

open Step2Closure C3Persistence.CyclicAlgebra C2SpectralOpen.CyclicWitness in
/-- In the zero-product branch the two higher multiplier coefficients vanish
    directly from companion persistence, without an auxiliary collision hypothesis. -/
theorem coefficients_zero_of_persistence (m : Polynomial ℂ) (hm : m.Monic) (hd : m.natDegree = 4)
    (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ) (a d : D m)
    (hG : cyclicDifference (companion m) (matrix m hm hd A) (coordinates m hm x.val) =
      Matrix.vecMulVec (coordinates m hm a) (frobeniusRow m hm d))
    (ha : a ≠ 0) (hd₀ : d ≠ 0) (had : a * d = 0)
    (hxa : φ m hm (x.val * a) = 0) (hxd : φ m hm (x.val * d) = 0)
    (hp : PersistentCollision (companion m) (frobeniusMatrix m)
      (matrix m hm hd A) (coordinates m hm x.val)) :
    C3AffineRankOne.coefficients m hm hd A x.val 3 = 0 ∧
      C3AffineRankOne.coefficients m hm hd A x.val 2 = 0 := by
  have : Nontrivial (D m) := ⟨⟨a, 0, ha⟩⟩
  have hform := C3RankTwoTerminal.frobenius_form_nonzero m hm hd x.val x.ne_zero
  obtain ⟨s, hs, hσ, _⟩ := C3ScalarExclusion.forms_nonzero_at_unit
    (AdjoinRoot.powerBasisAux hm.ne_zero) _ _ hform hform
  let u := hs.unit
  refine coefficients_zero_of_collision m hm hd x a d u _ _ (C3AffineRankOne.offset m hm u x a)
    ha hd₀ had hxa hxd ?_ ?_
    (C3RankOneCollision.explicit_pencil_collision m hm hd A x a d hG hxa hxd hp u)
  · rw [mul_comm]
    exact hσ
  · simpa only [frobeniusMatrix_mulVec, frobeniusRow] using
      C3AffineRankOne.offset_kernel m hm hd u x a (by
        simpa only [one_smul] using C3RescaledKrylov.rescaled_krylov_det m hm hd u 1 one_ne_zero)

end C3ZeroProductPairings

open Step2Closure UpperBound.Step2Cyclic C3Persistence.CyclicAlgebra
  C3ZeroProductPairings C2SpectralOpen.CyclicWitness in
/-- It suffices to eliminate the higher coefficients for independent factors
    with nonzero product. The zero-product case follows directly from persistence. -/
theorem gap_step2C3RankOneRigidity_of_nonzero_product
    (hn : ∀ (m : Polynomial ℂ) (hm : m.Monic) (hd : m.natDegree = 4)
      (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ) (a d : D m),
      cyclicDifference (companion m) (matrix m hm hd A) (coordinates m hm x.val) =
        Matrix.vecMulVec (coordinates m hm a) (frobeniusRow m hm d) →
      LinearIndependent ℂ ![a, d] → a * d ≠ 0 →
      φ m hm (x.val * a) = 0 → φ m hm (x.val * d) = 0 →
      PersistentCollision (companion m) (frobeniusMatrix m)
        (matrix m hm hd A) (coordinates m hm x.val) →
      C3AffineRankOne.coefficients m hm hd A x.val 2 = 0 ∧
        C3AffineRankOne.coefficients m hm hd A x.val 3 = 0) :
    Gap_Step2C3RankOneRigidity := by
  apply C3RankOneTransport.rankOneRigidity_of_companion_coefficients
  intro m hm hd A x hs hk hr hp
  rw [matrix_difference m hm hd A x (C3RescaledKrylov.companion_unit_cyclic m hm hd x)] at hr
  obtain ⟨a, d, ha, hd₀, hG, hxa, hxd, hi⟩ :=
    C3RankOneFactors.exists_factors m hm hd A x hs hk hr
  by_cases had : a * d = 0
  · exact (coefficients_zero_of_persistence m hm hd A x a d hG ha hd₀ had hxa hxd hp).symm
  · exact hn m hm hd A x a d hG hi had hxa hxd hp

/-- Projective nonvanishing, including infinity, supplies the spectral witness. -/
theorem gap_step3RepeatedLineZeroZ : Gap_Step3RepeatedLineZeroZ := by
  intro T P h r tau v hT hred hcond htau hv hr hz
  exact LineZeroSpectral.spectral P h r
    (LineZeroNoCommon.no_common_projective_zero T P h r tau v hT hred hcond htau hv hr hz)

theorem gap_step3RepeatedRowsLine_of_nonzeroZ
    (hnonzero : Gap_Step3RepeatedLineNonzeroZ) : Gap_Step3RepeatedRowsLine :=
  gap_step3RepeatedRowsLine_of_residual_subgaps gap_step3RepeatedLineZeroZ hnonzero

/-- The annihilator component and the common base point give the kernel lines. -/
theorem gap_step3KernelLines : Gap_Step3KernelLines :=
  gap_step3KernelLines_of_fibre_subgaps gap_step3AnnihilatorComponent gap_step3KernelBasePoint

/-- The row relation and the two spectral constructions exhaust the two-row case. -/
theorem gap_step3RepeatedRowsTwo : Gap_Step3RepeatedRowsTwo :=
  gap_step3RepeatedRowsTwo_of_residual_subgaps gap_step3RepeatedRowRelation
    gap_step3RepeatedTwoZeroZ gap_step3RepeatedTwoNonzeroZ

theorem gap_step3RepeatedLineNonzeroZ : Gap_Step3RepeatedLineNonzeroZ := by
  intro T P h r tau v hT hred hcond htau hv hr hz
  exact LineNonzeroFiber.spectral T P h r tau v hT hred hcond htau hv hr hz
    (LineNonzeroExclusion.first_coordinate_ne_zero T P h r tau v hT hred hcond htau hv hr hz)

theorem gap_step3RepeatedRowsLine : Gap_Step3RepeatedRowsLine :=
  gap_step3RepeatedRowsLine_of_nonzeroZ gap_step3RepeatedLineNonzeroZ

/-- Once a repeated factor has a kernel plane, both row dimensions give rank at most eight. -/
theorem hasRankLe_eight_of_repeated_kernel_plane (T : Tensor3 ℂ 4 4 4)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (K : Submodule ℂ AssemblyVector)
    (hT : AssemblyStanding T) (hell : Step3RepeatedFactor T ell)
    (hK : Step3KernelPlane T ell K) : HasRankLe T 8 := by
  obtain ⟨P, h, r, hred, hcond⟩ := gap_step3RepeatedNormalForm T ell K hT hell hK
  by_cases hd : step3RowDimension r ≤ 1
  · exact gap_step3RepeatedRowsLine T P h r hT hred hcond hd
  · have := step3_rowDimension_le_two r
    exact gap_step3RepeatedRowsTwo T P h r hT hred hcond (by omega)

theorem gap_step2C2 : Gap_Step2C2 :=
  gap_step2C2_of_spectralOpen_resolventFrame gap_step2C2SpectralOpen gap_step2C2ResolventFrame

/-- Only the two persistent-collision implications remain in Step 2. -/
theorem gap_step2Simultaneous_of_rankReduction_rigidity
    (hreduction : Gap_Step2C3RankReduction) (hrigidity : Gap_Step2C3RankOneRigidity) :
    Gap_Step2Simultaneous :=
  gap_step2Simultaneous_of_subgaps gap_step2GeneralPosition gap_step2C2
    (gap_step2C3Cyclic_of_transport_regularity_rankReduction_rankOne
      gap_step2C2SpectralOpen gap_step2C2ResolventFrame gap_step2C3QuotientTransport
      gap_step2C3CubicRegularity hreduction hrigidity gap_step2C3RankOneCollision)
    gap_step2CoefficientOpen gap_step2Intersection gap_step2Coordinates

/-- Companion persistence excludes ranks two and three, leaving rank one. -/
theorem gap_step2C3RankReduction : Gap_Step2C3RankReduction :=
  C3RankThree.rankReduction_of_rank_two_exclusion fun m hm hd A x _ hk hp ↦
    C3RankTwoExclusion.rank_ne_two m hm hd A x hk hp

/-- Only rank-one rigidity remains in the simultaneous step. -/
theorem gap_step2Simultaneous_of_rigidity (hr : Gap_Step2C3RankOneRigidity) :
    Gap_Step2Simultaneous :=
  gap_step2Simultaneous_of_rankReduction_rigidity gap_step2C3RankReduction hr

open Step2Closure UpperBound.Step2Cyclic C3Persistence.CyclicAlgebra
  C3ZeroProductPairings C2SpectralOpen.CyclicWitness C3RestrictionFrame in
/-- Only products supported at a single eigenvalue need further analysis. -/
theorem gap_step2Simultaneous_of_eigenvector_product
    (hs : ∀ (m : Polynomial ℂ) (hm : m.Monic) (hd : m.natDegree = 4)
      (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ) (a d : D m),
      cyclicDifference (companion m) (matrix m hm hd A) (coordinates m hm x.val) =
        Matrix.vecMulVec (coordinates m hm a) (frobeniusRow m hm d) →
      LinearIndependent ℂ ![a, d] → a * d ≠ 0 →
      φ m hm (x.val * a) = 0 → φ m hm (x.val * d) = 0 →
      PersistentCollision (companion m) (frobeniusMatrix m)
        (matrix m hm hd A) (coordinates m hm x.val) →
      ∀ r : ℂ, m.IsRoot r → Lz m (x.val * a * d) = r • (x.val * a * d) →
      C3AffineRankOne.coefficients m hm hd A x.val 2 = 0 ∧
        C3AffineRankOne.coefficients m hm hd A x.val 3 = 0) : Gap_Step2Simultaneous := by
  apply gap_step2Simultaneous_of_rigidity
  apply gap_step2C3RankOneRigidity_of_nonzero_product
  intro m hm hd A x a d hG hi had hxa hxd hp
  by_cases hn : 2 ≤ (C3RigidityBalance.annihilatorModulus m hm (x.val * a * d)).natDegree
  · exact C3LinearMoments.coefficients_zero_of_degree_ge_two m hm hd A x a d hG had hxa hxd hp hn
  have hg : x.val * a * d ≠ 0 := by
    rw [mul_assoc]
    intro hz
    exact had (x.isUnit.mul_left_cancel (hz.trans (mul_zero _).symm))
  obtain ⟨r, hr, he⟩ := C3SupportReduction.support_of_small_degree m hm _ hg hn
  exact hs m hm hd A x a d hG hi had hxa hxd hp r hr he

/-- On the smooth quadric the two rulings yield a diagonalizable pair. -/
theorem gap_step3QuadraticInvariantFour : Gap_Step3QuadraticInvariantFour :=
  gap_step3QuadraticInvariantFour_of_subgaps gap_step3QuadraticInvariantFourRulingPoints
    gap_step3RankTwoPairDiagonalizable

theorem gap_step3QuadraticNullThree : Gap_Step3QuadraticNullThree :=
  gap_step3QuadraticNullThree_of_minors gap_step3QuadraticNullThreeMinors

/-- The standing exclusions alone force a repeated linear factor or a quadratic square. -/
theorem step3DeterminantCases_of_standing (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T) :
    Step3DeterminantCases T :=
  DeterminantForms.determinant_cases_of_repeated_factor T hT.1
    (DeterminantRepeated.exists_repeated_irreducible T hT)

theorem gap_step3DeterminantFactors : Gap_Step3DeterminantFactors :=
  fun T hT _ ↦ step3DeterminantCases_of_standing T hT

theorem gap_step3NoncyclicPlanes_of_remaining
    (hrestrict : Gap_Step3Restriction) (hfixed : Gap_Step3FixedMember)
    (hmoving : Gap_Step3MovingMember) (hruling : Gap_Step3QuadraticNullFourRulingReduction) :
    Gap_Step3NoncyclicPlanes :=
  gap_step3NoncyclicPlanes_of_subgaps hrestrict gap_step3KernelLines hfixed hmoving
    gap_step3RepeatedNormalForm gap_step3RepeatedRowsTwo gap_step3RepeatedRowsLine
    gap_step3QuadraticInvariantThree gap_step3QuadraticInvariantFour gap_step3QuadraticNullThree
    (gap_step3QuadraticNullFour_of_ruling hruling)

/-- The same determinant classification applies to both fixed and moving members. -/
theorem gap_step3NoncyclicPlanes_of_geometry
    (hpersist : Gap_Step3HyperplanePersistence) (hselection : Gap_Step3MovingSelection)
    (hfr : Gap_Step3FixedRepeated) (hfq : Gap_Step3FixedQuadratic)
    (hmr : Gap_Step3MovingRepeated) (hmq : Gap_Step3MovingQuadratic)
    (hruling : Gap_Step3QuadraticNullFourRulingReduction) : Gap_Step3NoncyclicPlanes :=
  gap_step3NoncyclicPlanes_of_remaining
    (gap_step3Restriction_of_hyperplane_subgaps gap_step3NonunitHyperplane hpersist)
    (gap_step3FixedMember_of_factor_subgaps gap_step3DeterminantFactors hfr hfq)
    (gap_step3MovingMember_of_factor_subgaps gap_step3DeterminantFactors hselection hmr hmq)
    hruling

/-- Shared null lines give rank-two partners. Their span supplies the ruling plane. -/
theorem gap_step3QuadraticNullFourRulingReduction : Gap_Step3QuadraticNullFourRulingReduction := by
  intro T Q hT hQ hfour hnull
  obtain ⟨q, hq, hgen⟩ := QuadNullRankTwoPoint.general_rank_two_polar_point T Q hT hQ hnull
  have hinc : Step3GeneralOn {c | dotProduct c (Q.mulVec c) = 0} (fun c ↦
      ∃ a : AssemblyVector, (assemblyCombination T a).rank = 2 ∧ dotProduct c (Q.mulVec a) = 0) := by
    refine ⟨q, hq, ?_⟩
    intro c hc hqc
    obtain ⟨_, a, _, ha, _, hac⟩ := hgen c hc hqc
    refine ⟨a, ha, ?_⟩
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ.1, dotProduct_comm]
    exact hac
  obtain ⟨hdim, hiso, hrank⟩ := QuadNullIsotropicSpan.rankTwoSpan_spec T Q hT hQ hfour hinc
  exact QuadNullComplement.seed_of_general_null_tests T Q hT.1 hQ hfour _ hdim hrank
    (QuadNullNonvanishing.general_null_tests T Q hT.1 hQ hfour _ hdim hiso hnull)

theorem gap_step3QuadraticNullFour : Gap_Step3QuadraticNullFour :=
  gap_step3QuadraticNullFour_of_ruling gap_step3QuadraticNullFourRulingReduction

theorem gap_step3NoncyclicPlanes_of_members (hrestrict : Gap_Step3Restriction)
    (hfixed : Gap_Step3FixedMember) (hmoving : Gap_Step3MovingMember) : Gap_Step3NoncyclicPlanes :=
  gap_step3NoncyclicPlanes_of_remaining hrestrict hfixed hmoving
    gap_step3QuadraticNullFourRulingReduction

/-- The four geometric cases are the only inputs left after selection and restriction. -/
theorem gap_step3NoncyclicPlanes_of_four_cases
    (hfr : Gap_Step3FixedRepeated) (hfq : Gap_Step3FixedQuadratic)
    (hmr : Gap_Step3MovingRepeated) (hmq : Gap_Step3MovingQuadratic) : Gap_Step3NoncyclicPlanes :=
  gap_step3NoncyclicPlanes_of_geometry gap_step3HyperplanePersistence
    Step3Closure.MovingEncoding.gap_step3MovingSelection hfr hfq hmr hmq
    gap_step3QuadraticNullFourRulingReduction

/-- A single selected root on a coefficient open suffices for quadric descent. -/
theorem gap_step3FixedQuadratic : Gap_Step3FixedQuadratic := by
  intro T Q hT hQ hf
  apply (FixedQuadraticEncoding.fixedNullLines_iff T Q).mpr
  exact FixedQuadraticIncidence.general_quadric_of_general_exists_root T Q hT.1 hQ
    (FixedQuadraticEncoding.sharedNullLines T) (FixedQuadraticEncoding.sharedNullLines_constructible T)
    (FixedQuadraticSelection.general_selected_root T Q hT.1 hQ hf)

theorem gap_step3NoncyclicPlanes_of_three_cases
    (hfr : Gap_Step3FixedRepeated) (hmr : Gap_Step3MovingRepeated)
    (hmq : Gap_Step3MovingQuadratic) : Gap_Step3NoncyclicPlanes :=
  gap_step3NoncyclicPlanes_of_four_cases hfr gap_step3FixedQuadratic hmr hmq

/-- Both fixed cases are discharged; only moving members remain. -/
theorem gap_step3NoncyclicPlanes_of_two_cases
    (hmr : Gap_Step3MovingRepeated) (hmq : Gap_Step3MovingQuadratic) :
    Gap_Step3NoncyclicPlanes :=
  gap_step3NoncyclicPlanes_of_three_cases gap_step3FixedRepeated hmr hmq

/-- Descend the selected eigenline to the quadric and reflect to exchange the roots. -/
theorem gap_step3MovingQuadratic : Gap_Step3MovingQuadratic := by
  intro T Q hT hQ hm
  have hsel := MovingQuadraticSelection.general_selected_root T Q hT hQ hm
  obtain ⟨_, ⟨c, _, hc, _⟩, _⟩ := hm
  apply MovingQuadraticPair.invariantPlane T Q hT hQ ⟨c, hc.1⟩
  exact FixedQuadraticIncidence.general_quadric_of_general_exists_root T Q hT.1 hQ
    (MovingQuadraticEncoding.movingEigenlines T)
    (MovingQuadraticEncoding.movingEigenlines_constructible T)
    hsel

/-- Only the moving repeated-factor geometry remains. -/
theorem gap_step3NoncyclicPlanes_of_movingRepeated (hmr : Gap_Step3MovingRepeated) :
    Gap_Step3NoncyclicPlanes :=
  gap_step3NoncyclicPlanes_of_two_cases hmr gap_step3MovingQuadratic

open MovingLinearSelection in
/-- A general simple linear branch would give an invariant plane. Finite
    selection therefore excludes all such branches on a single principal open. -/
theorem exclude_simple_linear_data (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell) :
    ∃ p : MvPolynomial (Fin 4) ℂ, p ≠ 0 ∧
      ∀ c, MvPolynomial.eval c p ≠ 0 →
        ∀ lam, NormalizedLinearEigenvalue T lam → ¬ simpleLinearData T lam c := by
  apply exclude_all_simple_linear_data T hT.1
    (RepeatedInvariantExclusion.repeated_invariant_excluded T hT ell hf)
  intro lam hl hg
  obtain ⟨K, hK⟩ := MovingLinearDescent.kernel_plane T hT lam hl hg
  apply MovingLinearInvariant.invariantPlane_of_general_simple T hT lam hl.1 K hK
  obtain ⟨p, hp, h⟩ := hg
  refine ⟨p, hp, ?_⟩
  intro c hc hpc
  obtain ⟨hs, θ, e, f, hd, he, _, hMe, hMf, hspan⟩ := h c hc hpc
  exact ⟨e, f, θ, he, hd, hs, hMe, hMf, hspan⟩

open ResidualQuadraticEncoding in
/-- Only descent of the constructible residual pair along the quadratic incidence
    remains after combining the split and irreducible residual alternatives. -/
theorem gap_step3NoncyclicPlanes_of_residual_incidence
    (hdesc : ∀ (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix),
      Q.transpose = Q → Q 0 0 = 1 → 2 < Q.rank →
      Step3GeneralOn Set.univ (fun c ↦ ∃ θ : ℂ,
        let b := c - θ • Pi.single 0 1
        b ⬝ᵥ Q.mulVec b = 0 ∧ residualEigenlines T b) →
      Step3GeneralOn {b | b ⬝ᵥ Q.mulVec b = 0} (residualEigenlines T)) :
    Gap_Step3NoncyclicPlanes :=
  gap_step3NoncyclicPlanes_of_movingRepeated
    (ResidualQuadraticAssembly.moving_repeated exclude_simple_linear_data hdesc)

open MovingQuotient MovingLiftColumns in
/-- The orbit bound treats both coincident and distinct lifted roots. It remains
    to exclude simple lifted roots on a general chart of the repeated-factor case. -/
theorem gap_step3NoncyclicPlanes_of_no_general_simple
    (hno : ∀ (T : Tensor3 ℂ 4 4 4) (ell : AssemblyVector →ₗ[ℂ] ℂ),
      AssemblyStanding T → Step3RepeatedFactor T ell → Step3MovingInput T →
        ∃ p : MvPolynomial (Fin 4) ℂ, p ≠ 0 ∧
          ∀ c ω, AssemblyCyclicData T c ω → MvPolynomial.eval c p ≠ 0 →
            ∀ (D : Step3RestrictedData T c ω) (C : RestrictedModel D)
              (S : MovingCharacter C),
              (Polynomial.X - Polynomial.C (eigenvalue S)) ^ 2 ∣
                (assemblyCombination T c).charpoly) : Gap_Step3NoncyclicPlanes :=
  gap_step3NoncyclicPlanes_of_movingRepeated
    (MovingRepeatedOrbit.gap_step3MovingRepeated_of_no_general_simple hno)

/-- The vertex and restriction minors produce the invariant plane needed for rank eight. -/
theorem hasRankLe_eight_of_quadratic_null_three (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : AssemblyStanding T) (hQ : Step3Quadratic T Q) (hrank : Q.rank = 3)
    (hnull : Step3FixedNullLines T Q) : HasRankLe T 8 :=
  gap_step3QuadraticInvariantThree T Q hT hQ hrank
    (gap_step3QuadraticNullThree T Q hT hQ hrank hnull)

/-- The moving double root has skew rank two on a nonempty principal open. -/
theorem Step1Closure.gap_movingDoubleRoots_of_test
    (htest : Step1Closure.Gap_MovingRootCoefficientTest) : Step1Closure.Gap_MovingDoubleRoots :=
  Step1Closure.gap_movingDoubleRoots_of_skew_rank_and_test Step1Closure.gap_movingRootSkewRank htest

/-- Annihilator contraction discharges the exterior part of coefficient elimination. -/
theorem Step1Closure.gap_coefficientElimination_of_product
    (hproduct : Step1Closure.Gap_CoefficientProductElimination) :
    Step1Closure.Gap_CoefficientElimination :=
  Step1Closure.gap_coefficientElimination_of_product_and_exterior hproduct
    Step1Closure.CoefficientContraction.gap_coefficientExteriorReduction

namespace Step1Closure

/-- A common skew kernel gives one of the cyclic ideal alternatives. -/
theorem gap_zeroComponentCover : Gap_ZeroComponentCover := by
  intro M hM
  obtain ⟨ω, hω, hdet, hself⟩ := LiftSpanLowDimension.exists_symmetrizer M hM
  obtain ⟨n, v, hn, hv, he, hcover⟩ := ZeroCyclicIdeal.common_skew_kernel_component_cover M hM
  refine ⟨n, v, hn, hv, he, ?_⟩
  intro A hpf
  rcases ZeroFamilyDichotomy.hyperplane_or_common_kernel_of_nonsingular M A ω
      hω hdet hself hpf with h | h
  · exact Or.inr h
  · exact hcover A h

theorem gap_zeroLocusComponents : Gap_ZeroLocusComponents :=
  gap_zeroLocusComponents_of_cover_and_containment gap_zeroComponentCover
    gap_zeroComponentLinearContainment

open HyperplanePairReduction in
/-- Genuine corrections outside the exceptional spaces suffice at the original cyclic member. -/
theorem blockCoreCorrections_or_exceptional (T : Tensor3 ℂ 4 4 4)
    (hT : AssemblyStanding T) (hs : HyperplaneSpace T) :
    BlockCoreCorrections T ∨ ∃ (c : AssemblyVector) (θ : ℂ) (ρ : AssemblyVector),
      AssemblyCyclic (assemblyCombination T c) ∧ ρ ≠ 0 ∧
      Matrix.vecMul ρ (assemblyCombination T c) = θ • ρ ∧
      ∀ a, assemblyCombination T a ∈ exceptionalSpace (assemblyCombination T c) ρ := by
  classical
  obtain ⟨c, hc, hspace⟩ := hs
  by_cases hb : ∀ (θ : ℂ) (ρ : AssemblyVector), ρ ≠ 0 →
      Matrix.vecMul ρ (assemblyCombination T c) = θ • ρ →
        ∃ a, assemblyCombination T a ∉ exceptionalSpace (assemblyCombination T c) ρ
  · left
    have hfourth : ∀ θ : ℂ, (assemblyCombination T c).charpoly ≠
        (Polynomial.X - Polynomial.C θ) ^ 4 := by
      intro θ hθ
      obtain ⟨P, hP⟩ := CommutantBlockFrame.exists_fourth_power_frame _ hc θ hθ
      have hj : P.inv * assemblyCombination T c * P.val = step3J4 + θ • 1 := by
        rw [hP, ← Matrix.mul_assoc P.inv, ← Matrix.mul_assoc P.inv,
          P.inv_val, Matrix.one_mul, Matrix.mul_assoc, P.inv_val, Matrix.mul_one]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [CommutantBlockFrame.jordan4, step3J4]
      exact CommutantJ4Lines.not_standing_of_general T P c θ hj
        (CommutantJ4Corner.corner_zero_of_jordan_frame T hT c P θ hj)
        (exists_genuine_outside_two T c hc hspace hb) hT
    obtain ⟨kind, P, z, hM⟩ := CommutantBlockFrame.exists_assembly_core_frame T hT c hc hfourth
    obtain ⟨a, d, hli, ⟨H, u, v, hH, hA⟩, ⟨J, x, y, hJ, hD⟩⟩ :=
      frame_of_genuine_avoidance T c hT hc (exists_genuine_outside T c hc hspace hb)
    exact CommutantPairCorrections.blockCoreCorrections_of_frame T hT.1 c a d H J u v x y
      hc hli hH hJ hA hD kind P z hM
  · push Not at hb
    obtain ⟨θ, ρ, hρ, hρM, hA⟩ := hb
    exact Or.inr ⟨c, θ, ρ, hc, hρ, hρM, hA⟩

/-- Neither simple nor multiple eigenrows can contain the standing slice space
    in the exceptional locus. The genuine pair therefore gives the block core. -/
theorem gap_zeroHyperplaneRank : Gap_ZeroHyperplaneRank := by
  intro T hT hs
  rcases blockCoreCorrections_or_exceptional T hT hs with h | ⟨c, θ, ρ, hc, hρ, he, hh⟩
  · exact h
  · exact (ExceptionalMultipleAssembly.not_contained_multiple T hT c θ ρ hc hρ he
      (exceptional_multiple T hT c hc θ ρ hρ he hh) hh).elim

theorem gap_rootClassification_of_factorization (hfactor : Gap_RepeatedPfaffianFactorization) :
    Gap_RootClassification :=
  gap_rootClassification_of_discriminant_and_factorization
    PfaffianDiscriminantStrata.gap_pfaffianDiscriminantStrata hfactor

/-- The repeated stratum splits into fixed and moving roots on a basic open. -/
theorem gap_rootClassification : Gap_RootClassification :=
  gap_rootClassification_of_factorization gap_repeatedPfaffianFactorization

/-- The dense spectral family supplies both moments in the cyclic model. -/
theorem gap_coefficientProductElimination : Gap_CoefficientProductElimination := by
  intro M ω A K hcyc hω hdet hself hdim hK hb
  let C := CoefficientCyclicModel.ofCyclic M hcyc
  refine ⟨C.m, C.e, C.monic, C.degree, C.intertwines, ?_⟩
  intro x hx k hk
  by_cases hx0 : x = 0
  · simp [hx0]
  let : FiniteDimensional ℂ (UpperBound.Step2Cyclic.D C.m) := C.monic.finite_adjoinRoot
  let : NormedAddCommGroup (UpperBound.Step2Cyclic.D C.m) :=
    NormedAddCommGroup.induced _ _ C.e.symm C.e.symm.injective
  let : NormedSpace ℂ (UpperBound.Step2Cyclic.D C.m) :=
    NormedSpace.induced ℂ _ _ C.e.symm
  obtain ⟨W, T, hopen, hdense, hunit, hT, hzero⟩ :=
    CoefficientSpectralModel.spectral_inputs C ω A K hcyc hω hdet hself hK hb x k hx hx0 hk
  exact CoefficientMomentBridge.coefficient_product_eq C.m C.monic C.degree (C.functional ω)
    (C.multiplication_nondegenerate ω hdet hself) (C.plane K) ((C.plane_finrank K).trans hdim)
    (C.e x) (C.e k) (C.e (A.mulVec x)) (C.e (A.mulVec k)) W
    hopen hdense hunit T hT hzero

theorem gap_coefficientElimination : Gap_CoefficientElimination :=
  gap_coefficientElimination_of_product gap_coefficientProductElimination

end Step1Closure

/-- General commuting members yield a central member and hence the block rank bound. -/
theorem Step1Closure.gap_commutingPersistence : Step1Closure.Gap_CommutingPersistence :=
  Step1Closure.gap_commutingPersistence_of_central_and_blocks Step1Closure.gap_commutingCentralReduction
    Step1Closure.gap_centralMemberBlockReduction Step1Closure.gap_equalCharpolyBlockRank

/-- The low-dimensional invariant planes and high-dimensional cofactor argument
    exhaust the possible spans of the rank-two family. -/
theorem Step1Closure.gap_rankTwoPersistence : Step1Closure.Gap_RankTwoPersistence :=
  Step1Closure.gap_rankTwoPersistence_of_span_cases Step1Closure.gap_liftSpanHighDimension
    Step1Closure.gap_liftSpanLowDimension Step1Closure.gap_equalCharpolyBlockRank

/-- The remaining Step 1 inputs after coefficient elimination, classification
    and both persistence arguments. -/
theorem gap_step1Pfaffian_of_remaining
    (hh : Step1Closure.Gap_ZeroHyperplaneRank)
    (hm : Step1Closure.Gap_MovingRootCoefficientTest)
    (hf : Step1Closure.Gap_FixedRootLocalTests)
    (hs : Step1Closure.Gap_FixedLiftRationalSelection) : Gap_Step1Pfaffian :=
  gap_step1Pfaffian Step1Closure.gap_zeroLocusComponents hh
    Step1Closure.gap_coefficientElimination Step1Closure.gap_rootClassification
    (Step1Closure.gap_movingDoubleRoots_of_test hm)
    (Step1Closure.gap_fixedRootDichotomy_of_tests_and_selection hf hs)
    Step1Closure.gap_commutingPersistence Step1Closure.gap_rankTwoPersistence

/-- With the zero-Pfaffian case closed, only the moving and fixed root tests
    and fixed lift selection remain. -/
theorem gap_step1Pfaffian_of_root_tests
    (hm : Step1Closure.Gap_MovingRootCoefficientTest)
    (hf : Step1Closure.Gap_FixedRootLocalTests)
    (hs : Step1Closure.Gap_FixedLiftRationalSelection) : Gap_Step1Pfaffian :=
  gap_step1Pfaffian_of_remaining Step1Closure.gap_zeroHyperplaneRank hm hf hs

/-- A vanishing skew gives the commuting exit, so no separate lift-selection
    hypothesis is needed for the fixed-root dichotomy. -/
theorem gap_step1Pfaffian_of_local_tests
    (hm : Step1Closure.Gap_MovingRootCoefficientTest)
    (hf : Step1Closure.Gap_FixedRootLocalTests) : Gap_Step1Pfaffian :=
  gap_step1Pfaffian Step1Closure.gap_zeroLocusComponents Step1Closure.gap_zeroHyperplaneRank
    Step1Closure.gap_coefficientElimination Step1Closure.gap_rootClassification
    (Step1Closure.gap_movingDoubleRoots_of_test hm)
    (Step1Closure.fixedRootDichotomy_of_localTests hf)
    Step1Closure.gap_commutingPersistence Step1Closure.gap_rankTwoPersistence

theorem Step1Closure.gap_fixedRootLocalTests : Step1Closure.Gap_FixedRootLocalTests := by
  apply FixedRootGeneric.gap_fixedRootLocalTests
  rintro T _ _ ⟨c, ω, hc, _, hg⟩
  exact RootTestOpenness.assemblyGeneral_of_goodPfaffian T c ω hc hg

theorem Step1Closure.gap_fixedRootDichotomy : Step1Closure.Gap_FixedRootDichotomy :=
  Step1Closure.fixedRootDichotomy_of_localTests Step1Closure.gap_fixedRootLocalTests

/-- The fixed branch is unconditional; only moving double roots remain. -/
theorem gap_step1Pfaffian_of_moving (hm : Step1Closure.Gap_MovingDoubleRoots) : Gap_Step1Pfaffian :=
  gap_step1Pfaffian Step1Closure.gap_zeroLocusComponents Step1Closure.gap_zeroHyperplaneRank
    Step1Closure.gap_coefficientElimination Step1Closure.gap_rootClassification
    hm Step1Closure.gap_fixedRootDichotomy Step1Closure.gap_commutingPersistence
    Step1Closure.gap_rankTwoPersistence

theorem gap_absorptionDoubleFormalLift : Gap_AbsorptionDoubleFormalLift :=
  gap_absorptionDoubleFormalLift_of_polynomialChart gap_absorptionDoublePolynomialChart

/-- The two formal lifts cover both root multiplicities in rank-one absorption. -/
theorem gap_rankOneAbsorption : Gap_RankOneAbsorption :=
  gap_rankOneAbsorption_of_formal_lifts gap_absorptionSimpleFormalLift gap_absorptionDoubleFormalLift

theorem gap_step0LinearShift : Gap_Step0LinearShift :=
  gap_step0LinearShift_of_pointwise_uniqueness_additivity
    gap_step0PointwiseShift gap_step0ShiftUniqueness gap_step0ShiftAdditivity

/-- The all-derogatory branch follows from the linear shift and rank-two classification. -/
theorem gap_step0Reduction : Gap_Step0Reduction :=
  gap_step0Reduction_of_subgaps gap_step0LinearShift gap_step0RankTwoClassification
    gap_step0NonincidentArrow gap_step0ArrowPencil

/-- Move a rank-three member to the first slice, perturb there and transport back. -/
theorem gap_singular443MovingKernelPerturbation : Singular443MovingKernelPerturbationGap :=
  moving443_transport_of_rank_three moving443_diagonal_perturbation_of_rank_three

theorem gap_maxRank443 : MaxRank443Gap :=
  ⟨gap_regular443NormalForm,
    gap_singular443RankThree_of_subgaps gap_singular443CommonKernel
      gap_singular443MovingKernelPerturbation,
    gap_exceptional443Splitting, gap_schur443Coordinates⟩

/-- Every complex 4 × 4 × 3 tensor is a sum of at most seven simple tensors. -/
theorem maxRankLe_complex_443_seven : MaxRankLe ℂ 4 4 3 7 :=
  maxRankLe_complex_443_seven_of_gap gap_maxRank443

open ResidualQuadraticEncoding in
theorem gap_step3MovingRepeated : Gap_Step3MovingRepeated :=
  ResidualQuadraticAssembly.moving_repeated exclude_simple_linear_data
    (fun T Q hQ h00 hr ↦ ResidualQuadraticIncidence.general_quadric_of_general_exists_root
      Q hQ h00 hr (residualEigenlines T) (residualEigenlines_constructible T))

theorem gap_step3NoncyclicPlanes : Gap_Step3NoncyclicPlanes :=
  gap_step3NoncyclicPlanes_of_movingRepeated gap_step3MovingRepeated

theorem gap_step2Simultaneous : Gap_Step2Simultaneous :=
  gap_step2Simultaneous_of_eigenvector_product fun m hm hd A x a d hG _ had hxa hxd hp r hr hz ↦
    C3EigenvectorProduct.coefficients_zero m hm hd A x a d hG had hxa hxd hp r hr hz

/-- Only the Pfaffian step remains. -/
theorem exactMaxRank_444_eight_of_remaining
    (hstep1 : Gap_Step1Pfaffian) : ExactMaxRank ℂ 4 4 4 8 :=
  exactMaxRank_444_eight_of_gaps gap_maxRank443
    gap_singularSliceReduction gap_step0Reduction
    hstep1 gap_step3NoncyclicPlanes gap_step2Simultaneous gap_rankOneAbsorption

/-- The final Pfaffian input, including the moving double-root branch. -/
theorem step1Pfaffian : Gap_Step1Pfaffian :=
  gap_step1Pfaffian_of_moving Step1Closure.gap_movingDoubleRoots

/-- Every complex 4 × 4 × 4 tensor has rank at most eight, and some tensor
cannot be written as a sum of seven simple tensors. -/
theorem exactMaxRank_444_eight : ExactMaxRank ℂ 4 4 4 8 :=
  exactMaxRank_444_eight_of_remaining step1Pfaffian

end Maxrank444
