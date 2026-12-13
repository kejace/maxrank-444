module

public import Maxrank444.Closure.C3CompressionRegular
public import Maxrank444.Closure.C3RankTwoFrame
public import Maxrank444.Closure.C3TriangularCoordinates

/-!
# Rank-two coordinates from the companion hypotheses

The companion inputs of `C3RankThree.rankReduction_of_rank_two_exclusion`,
together with rank two of the canonical difference, supply the algebraic
`C3TriangularCoordinates.Frame` of equation (10). Compression regularity and
both kernel equations are derived from these inputs. The skew-rank assumption
of that reduction is unnecessary for this construction.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3RankTwoCoordinates

open Step2Closure UpperBound.Step2Cyclic
open C3Persistence.CyclicAlgebra C3LeadingBridge

variable (m : Polynomial ℂ) (hm : m.Monic) (hd : m.natDegree = 4)

/-- The original skew-kernel equation and rank two give the regularity
input for every factorization of the canonical difference. -/
theorem leading_compression_regular
    (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ)
    (hkernel : (assemblySkewFor (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
      (matrix m hm hd A)).mulVec (coordinates m hm x.val) = 0)
    (hrank : (cyclicDifference (companion m) (matrix m hm hd A)
      (coordinates m hm x.val)).rank = 2)
    (U : Matrix (Fin 4) (Fin 2) ℂ) (V : Matrix (Fin 2) (Fin 4) ℂ)
    (hG : cyclicDifference (companion m) (matrix m hm hd A)
      (coordinates m hm x.val) = U * V) :
    ∃ s, (V * companionMultiplier m s * U).det ≠ 0 := by
  exact
    let hk := C3RankTwoFrame.companion_difference_kernels m hm hd A x hkernel
    C3CompressionRegular.compression_regular m hm hd _ x U V hrank hG hk.1
      (by simpa only [Matrix.mulVec_transpose] using hk.2)

/-- Construct the factors and all algebra data of (10) directly from the
companion skew-kernel and persistence hypotheses. No regularity or chosen
factorization is assumed. -/
theorem exists_frame
    (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ)
    (hkernel : (assemblySkewFor (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
      (matrix m hm hd A)).mulVec (coordinates m hm x.val) = 0)
    (hpersist : PersistentCollision (companion m)
      (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
      (matrix m hm hd A) (coordinates m hm x.val))
    (hrank : (cyclicDifference (companion m) (matrix m hm hd A)
      (coordinates m hm x.val)).rank = 2) :
    ∃ (U : Matrix (Fin 4) (Fin 2) ℂ) (V : Matrix (Fin 2) (Fin 4) ℂ),
      cyclicDifference (companion m) (matrix m hm hd A) (coordinates m hm x.val) =
        U * V ∧
      Nonempty (C3TriangularCoordinates.Frame m hm x.val
        (cyclicDifference (companion m) (matrix m hm hd A)
          (coordinates m hm x.val)) U V) := by
  exact
    let hk := C3RankTwoFrame.companion_difference_kernels m hm hd A x hkernel
    let ⟨U, V, ν, hG, _, _, _, _, hregular, hframe⟩ :=
      C3RankTwoFrame.exists_leading_frame m hm hd A x hkernel hrank
        (leading_compression_regular m hm hd A x hkernel hrank) hpersist
    ⟨U, V, hG, ⟨C3TriangularCoordinates.of_normalized_frame m hm hd x _ U V
      hG hk.1 hk.2 (fun s ↦ (V * companionMultiplier m s * U).trace / 2)
        ν hframe hregular⟩⟩

/-- Choose the two factors and their `Frame` as data, with exactly the
companion kernel, persistence and difference-rank inputs of `exists_frame`.
The surrounding reduction's skew-rank hypothesis can be left unused. -/
def frame
    (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ)
    (hkernel : (assemblySkewFor (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
      (matrix m hm hd A)).mulVec (coordinates m hm x.val) = 0)
    (hpersist : PersistentCollision (companion m)
      (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
      (matrix m hm hd A) (coordinates m hm x.val))
    (hrank : (cyclicDifference (companion m) (matrix m hm hd A)
      (coordinates m hm x.val)).rank = 2) :
    (U : Matrix (Fin 4) (Fin 2) ℂ) × (V : Matrix (Fin 2) (Fin 4) ℂ) ×
      C3TriangularCoordinates.Frame m hm x.val
        (cyclicDifference (companion m) (matrix m hm hd A)
          (coordinates m hm x.val)) U V :=
  let hf := exists_frame m hm hd A x hkernel hpersist hrank
  ⟨Classical.choose hf, Classical.choose (Classical.choose_spec hf),
    Classical.choice (Classical.choose_spec (Classical.choose_spec hf)).2⟩

end Maxrank444.C3RankTwoCoordinates
