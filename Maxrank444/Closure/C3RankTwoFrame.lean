module

public import Maxrank444.Closure.C3LeadingBridge
public import Maxrank444.Closure.C3CompanionTransport

/-!
# Constructing the rank-two leading frame

The matrix frame in Step 2, §6 of `docs/research/step2_c2c3_proof.md`,
with the rank-two regularity input kept explicit as in `step2_audit.md`.
All kernels and covectors below are bilinear, without complex conjugation.
The product identities in (10) are separate from this construction.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3RankTwoFrame

open Step2Closure UpperBound.Step2Cyclic
open C3Persistence.CyclicAlgebra

/-- Choose a basis of the image to factor a rank-two operator through `ℂ²`.
The factors are the inclusion of this basis and the coordinates of the image.
-/
theorem exists_factorization (G : AssemblyMatrix) (hrank : G.rank = 2) :
    ∃ (U : Matrix (Fin 4) (Fin 2) ℂ) (V : Matrix (Fin 2) (Fin 4) ℂ), G = U * V := by
  exact
    let b := Module.finBasisOfFinrankEq ℂ G.mulVecLin.range hrank
    let u := G.mulVecLin.range.subtype.comp b.equivFun.symm.toLinearMap
    let v := b.equivFun.toLinearMap.comp G.mulVecLin.rangeRestrict
    ⟨LinearMap.toMatrix' u, LinearMap.toMatrix' v,
      (LinearMap.toMatrix'_toLin' G).symm.trans
        ((congrArg LinearMap.toMatrix' (show Matrix.toLin' G = u.comp v from
          LinearMap.ext fun w ↦ by simp [u, v])).trans
            (LinearMap.toMatrix'_comp u v))⟩

/-- One regular compression forces both rectangular factors to have column
rank two (with the rows of `V` viewed as columns after transposition). -/
theorem injective_factors_of_regular
    (U : Matrix (Fin 4) (Fin 2) ℂ) (V : Matrix (Fin 2) (Fin 4) ℂ)
    (S : AssemblyMatrix) (hdet : (V * S * U).det ≠ 0) :
    Function.Injective U.mulVec ∧ Function.Injective V.transpose.mulVec := by
  exact
    let hB : IsUnit (V * S * U) :=
      (V * S * U).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet)
    ⟨fun a b hab ↦ Matrix.mulVec_injective_of_isUnit hB (by
        simp only [← Matrix.mulVec_mulVec, hab]),
      fun a b hab ↦ Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_transpose _).mpr hB)
        (by simp only [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hab])⟩

/-- The contragredient factor change preserves both determinant and trace
of every compression. Thus its regularity witness is preserved verbatim. -/
theorem compression_invariants
    (U : Matrix (Fin 4) (Fin 2) ℂ) (V : Matrix (Fin 2) (Fin 4) ℂ)
    (P : C3RankTwo.TwoMatrixˣ) (S : AssemblyMatrix) :
    ((P.inv * V) * S * (U * P.val)).det = (V * S * U).det ∧
      ((P.inv * V) * S * (U * P.val)).trace = (V * S * U).trace := by
  exact
    let he := (C3RankTwo.factor_frame_transport U V P S).2
    ⟨(congrArg Matrix.det he).trans (Matrix.det_units_conj' P _),
      (congrArg Matrix.trace he).trans (Matrix.trace_units_conj' P _)⟩

/-- The canonical difference kills the fixed unit vector on the right and
its Frobenius covector on the left. Only the original skew-kernel condition
is assumed; neither kernel equation is extra input. -/
theorem companion_difference_kernels
    (m : Polynomial ℂ) (hm : m.Monic) (hd : m.natDegree = 4)
    (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ)
    (hkernel : (assemblySkewFor (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
      (matrix m hm hd A)).mulVec (coordinates m hm x.val) = 0) :
    (cyclicDifference (companion m) (matrix m hm hd A)
      (coordinates m hm x.val)).mulVec (coordinates m hm x.val) = 0 ∧
    (cyclicDifference (companion m) (matrix m hm hd A)
      (coordinates m hm x.val)).transpose.mulVec
        (dualVec (fun i ↦ m.coeff i) (coordinates m hm x.val)) = 0 := by
  exact
    let hx := C3RescaledKrylov.companion_unit_cyclic m hm hd x
    ⟨C3RankReduction.difference_kernel _ _ _ hx, by
      simpa only [C2SpectralOpen.CyclicWitness.frobeniusMatrix_mulVec] using
        C3RankReduction.difference_left_kernel _ _ _ _ hx
          (C2SpectralOpen.CyclicWitness.frobeniusMatrix_selfAdjoint m) hkernel⟩

/-- Construct the simultaneous triangular frame from rank two and original
persistence. Compression regularity is the explicit input of the pairing
worker. The resulting factors retain full rank, both kernel conditions, and
a regular compression; no product identities of (10) are asserted here. -/
theorem exists_leading_frame
    (m : Polynomial ℂ) (hm : m.Monic) (hd : m.natDegree = 4)
    (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ)
    (hkernel : (assemblySkewFor (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
      (matrix m hm hd A)).mulVec (coordinates m hm x.val) = 0)
    (hrank : (cyclicDifference (companion m) (matrix m hm hd A)
      (coordinates m hm x.val)).rank = 2)
    (hregular : ∀ (U : Matrix (Fin 4) (Fin 2) ℂ) (V : Matrix (Fin 2) (Fin 4) ℂ),
      cyclicDifference (companion m) (matrix m hm hd A) (coordinates m hm x.val) =
        U * V → ∃ s, (V * C3LeadingBridge.companionMultiplier m s * U).det ≠ 0)
    (hpersist : PersistentCollision (companion m)
      (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
      (matrix m hm hd A) (coordinates m hm x.val)) :
    ∃ (U : Matrix (Fin 4) (Fin 2) ℂ) (V : Matrix (Fin 2) (Fin 4) ℂ)
      (ν : AssemblyVector →ₗ[ℂ] ℂ),
      cyclicDifference (companion m) (matrix m hm hd A) (coordinates m hm x.val) =
        U * V ∧
      Function.Injective U.mulVec ∧ Function.Injective V.transpose.mulVec ∧
      V.mulVec (coordinates m hm x.val) = 0 ∧
      U.transpose.mulVec (dualVec (fun i ↦ m.coeff i) (coordinates m hm x.val)) = 0 ∧
      (∃ s, (V * C3LeadingBridge.companionMultiplier m s * U).det ≠ 0) ∧
      ∀ s, V * C3LeadingBridge.companionMultiplier m s * U =
        ((V * C3LeadingBridge.companionMultiplier m s * U).trace / 2) •
          (1 : C3RankTwo.TwoMatrix) + ν s • !![0, 1; 0, 0] := by
  exact
    let G := cyclicDifference (companion m) (matrix m hm hd A) (coordinates m hm x.val)
    let ⟨U, V, hG⟩ := exists_factorization G hrank
    let ⟨P, ν, hP, htri⟩ :=
      C3LeadingBridge.leading_rank_two_frame m hm hd A x U V hG
        (hregular U V hG) hpersist
    let U' := U * P.val
    let V' := P.inv * V
    let hG' : G = U' * V' := hG.trans hP.symm
    let ⟨s₀, hs₀⟩ := hregular U V hG
    let hdet : (V' * C3LeadingBridge.companionMultiplier m s₀ * U').det ≠ 0 :=
      fun hz ↦ hs₀ ((compression_invariants U V P
        (C3LeadingBridge.companionMultiplier m s₀)).1.symm.trans hz)
    let ⟨hU, hV⟩ := injective_factors_of_regular U' V'
      (C3LeadingBridge.companionMultiplier m s₀) hdet
    let hk := companion_difference_kernels m hm hd A x hkernel
    let ⟨hkV, hkU⟩ := C3RankTwo.factor_kernels U' V' (coordinates m hm x.val)
      (dualVec (fun i ↦ m.coeff i) (coordinates m hm x.val)) hU hV
      (hG' ▸ hk.1) (hG' ▸ hk.2)
    ⟨U', V', ν, hG', hU, hV, hkV, hkU, ⟨s₀, hdet⟩, fun s ↦
      (htri s).trans (congrArg (fun t : ℂ ↦
        (t / 2) • (1 : C3RankTwo.TwoMatrix) + ν s • !![0, 1; 0, 0])
        (compression_invariants U V P (C3LeadingBridge.companionMultiplier m s)).2.symm)⟩

/-- Matrix-coordinate entry point with the companion cyclic-vector and
Frobenius-adjoint hypotheses. The quotient-algebra unit and endomorphism
required by `leading_rank_two_frame` are constructed from these inputs.
The skew-rank assumption used in the surrounding rank reduction is unneeded
once the rank of the canonical difference is exactly two. -/
theorem companion_exists_leading_frame
    (m : Polynomial ℂ) (hm : m.Monic) (hd : m.natDegree = 4)
    (A : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector (companion m) x)
    (hAx : A.transpose.mulVec (dualVec (fun i ↦ m.coeff i) x) =
      dualVec (fun i ↦ m.coeff i) (A.mulVec x))
    (hrank : (cyclicDifference (companion m) A x).rank = 2)
    (hregular : ∀ (U : Matrix (Fin 4) (Fin 2) ℂ) (V : Matrix (Fin 2) (Fin 4) ℂ),
      cyclicDifference (companion m) A x = U * V →
        ∃ s, (V * C3LeadingBridge.companionMultiplier m s * U).det ≠ 0)
    (hpersist : PersistentCollision (companion m)
      (C2SpectralOpen.CyclicWitness.frobeniusMatrix m) A x) :
    ∃ (U : Matrix (Fin 4) (Fin 2) ℂ) (V : Matrix (Fin 2) (Fin 4) ℂ)
      (ν : AssemblyVector →ₗ[ℂ] ℂ),
      cyclicDifference (companion m) A x = U * V ∧
      Function.Injective U.mulVec ∧ Function.Injective V.transpose.mulVec ∧
      V.mulVec x = 0 ∧
      U.transpose.mulVec (dualVec (fun i ↦ m.coeff i) x) = 0 ∧
      (∃ s, (V * C3LeadingBridge.companionMultiplier m s * U).det ≠ 0) ∧
      ∀ s, V * C3LeadingBridge.companionMultiplier m s * U =
        ((V * C3LeadingBridge.companionMultiplier m s * U).trace / 2) •
          (1 : C3RankTwo.TwoMatrix) + ν s • !![0, 1; 0, 0] := by
  exact
    let y := (C3CompanionTransport.isUnit_encode_of_cyclic m hm hd x hx).unit
    let B := C3CompanionTransport.algebraOperator m hm hd A
    let hy : coordinates m hm y.val = x := by
      simp only [y, IsUnit.unit_spec, coordinates_encode m hm hd]
    let hB : matrix m hm hd B = A :=
      C3CompanionTransport.matrix_algebraOperator m hm hd A
    let hk : (assemblySkewFor
        (C2SpectralOpen.CyclicWitness.frobeniusMatrix m) A).mulVec x = 0 := by
      simp only [assemblySkewFor, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
        C2SpectralOpen.CyclicWitness.frobeniusMatrix_mulVec, hAx, sub_self]
    show _ from by
      simpa only [hB, hy] using exists_leading_frame m hm hd B y
        (by simpa only [hB, hy] using hk)
        (by simpa only [hB, hy] using hrank)
        (by simpa only [hB, hy] using hregular)
        (by simpa only [hB, hy] using hpersist)

end Maxrank444.C3RankTwoFrame
