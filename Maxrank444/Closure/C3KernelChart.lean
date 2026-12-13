module

public import Maxrank444.Closure.C3Persistence
public import Maxrank444.Closure.C3RestrictionFrame

/-! A fixed linear quotient chart for all operators killing the same vector. -/

@[expose] public section

namespace Maxrank444.C3Persistence

open C3RestrictionFrame

/-- Restrict the transpose to the annihilator of `x`. The pivot is independent
of the matrix, so the chart preserves affine families. -/
theorem kernel_chart (x : AssemblyVector) (hx : x ≠ 0) :
    ∃ E : AssemblyMatrix →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ,
      ∀ B : AssemblyMatrix, B.mulVec x = 0 → B.charpoly.divX = (E B).charpoly := by
  obtain ⟨p, hp⟩ : ∃ p, x p ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  let E : AssemblyMatrix →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
    { toFun := fun B ↦ quotient x p B.transpose
      map_add' := by
        intro A B
        simp only [quotient, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := by
        intro c B
        simp only [quotient, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul,
          RingHom.id_apply] }
  refine ⟨E, ?_⟩
  intro B hB
  have h := frame_charpoly x p hp B.transpose (by rw [Matrix.vecMul_transpose, hB])
  rw [Matrix.charpoly_transpose] at h
  change B.charpoly.divX = (quotient x p B.transpose).charpoly
  rw [h]
  ext n
  rw [Polynomial.coeff_divX, Polynomial.coeff_X_mul]

end Maxrank444.C3Persistence
