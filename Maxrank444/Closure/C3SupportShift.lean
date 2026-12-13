module

public import Maxrank444.Closure.C3SupportRoot

@[expose] public section

namespace Maxrank444.C3SupportShift
open Polynomial UpperBound.Step2Cyclic Step2Closure C3Persistence.CyclicAlgebra
open C3MultiplierContribution C3AffineRankOne C2SpectralOpen.CyclicWitness

variable (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)

/-- The affine pencil at one is exactly the restriction of the normalized
operator after the scalar shift. The affine coefficients are unrestricted. -/
theorem shift_on_kernel (u x : (D m)ˣ) (a : D m) (d : AssemblyVector)
    (b₀ b₁ β γ : ℂ)
    (hu : (krylov (secularMatrix (companion m) (frobeniusMatrix m) (coordinates m hm u.val))
      (coordinates m hm u.val)).det ≠ 0)
    (hdx : d ⬝ᵥ coordinates m hm x.val = 0) (y : AssemblyVector)
    (hy : (frobeniusMatrix m).mulVec (coordinates m hm u.val) ⬝ᵥ y = 0) :
    (pencil m hm u x a d β γ 1).mulVec y =
      (quotientOperator (companion m) (frobeniusMatrix m)
        (cubicMultiplier (companion m) b₀ b₁ β γ + Matrix.vecMulVec (coordinates m hm a) d)
        (coordinates m hm u.val) (coordinates m hm x.val)).mulVec y +
      kappa (companion m) (coordinates m hm x.val)
        ((frobeniusMatrix m).mulVec (coordinates m hm u.val)) b₁ β γ • y := by
  rw [quotient_rank_one_add _ _ _ _ _ _ _ hdx, Matrix.add_mulVec,
    equation_nine _ _ _ _ _ _ _ _ _ hu hy, pencil, offset, one_smul,
    sub_add_cancel, Matrix.add_mulVec]
  abel

end Maxrank444.C3SupportShift
