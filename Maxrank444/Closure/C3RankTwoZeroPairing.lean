module

public import Maxrank444.Closure.C3TriangularCoordinates
public import Maxrank444.Closure.C3RankTwoAffineRoot
public import Maxrank444.Closure.C3RankTwoAction

/-!
# The persistent rank-two zero pairing

In a supplied triangular frame for the canonical difference, multiplication
by a unit scales the columns and leaves the Frobenius rows fixed. The
resulting compression is the Jordan block required by the affine-root
theorem. Persistence is transferred along the actual auxiliary pencil.
All row-column pairings are bilinear.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3RankTwoZeroPairing

open scoped BigOperators
open Polynomial Step2Closure UpperBound.Step2Cyclic
open C3Persistence.CyclicAlgebra C3LeadingBridge C3ZeroProductPairings

variable (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)

variable {y : D m} {G : AssemblyMatrix}
  {U : Matrix (Fin 4) (Fin 2) ℂ} {V : Matrix (Fin 2) (Fin 4) ℂ}

/-- The supplied algebra frame retains its rectangular matrix factorization. -/
theorem frame_factorization (F : C3TriangularCoordinates.Frame m hm y G U V) :
    G = U * V := by
  rw [F.factorization, F.a_coordinates, F.h_coordinates, F.b_row, F.d_row]
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMulVec_apply]

/-- Multiplication of the first column is multiplication in the quartic algebra. -/
theorem scaled_first_column (F : C3TriangularCoordinates.Frame m hm y G U V)
    (s : D m) :
    (fun i ↦ (matrix m hm hd (LinearMap.mul ℂ (D m) s) * U) i 0) =
      coordinates m hm (s * F.a) := by
  change (matrix m hm hd (LinearMap.mul ℂ (D m) s)).mulVec (fun i ↦ U i 0) = _
  rw [← F.a_coordinates, matrix_apply, encode_coordinates m hm hd]
  rfl

/-- The scaled rectangular factors have exactly the frame's Jordan compression. -/
theorem scaled_compression (F : C3TriangularCoordinates.Frame m hm y G U V)
    (s : D m) :
    V * (matrix m hm hd (LinearMap.mul ℂ (D m) s) * U) =
      !![φ m hm (s * F.g), φ m hm (s * (F.h * F.b));
         0, φ m hm (s * F.g)] := by
  have hS : matrix m hm hd (LinearMap.mul ℂ (D m) s) =
      companionMultiplier m (coordinates m hm s) := by
    simpa only [encode_coordinates m hm hd, companionMultiplier, LinearMap.coe_mk,
      AddHom.coe_mk] using
      matrix_multiplier m hm hd (coordinates m hm s)
  rw [← Matrix.mul_assoc, hS]
  exact F.compression_algebra m hm hd s

/-- The complete characteristic polynomial, including both forced zeros. -/
theorem scaled_charpoly (F : C3TriangularCoordinates.Frame m hm y G U V)
    (s : D m) :
    (matrix m hm hd (LinearMap.mul ℂ (D m) s) * G).charpoly =
      X ^ 2 * (X - C (φ m hm (s * F.g))) ^ 2 := by
  calc
    _ = ((matrix m hm hd (LinearMap.mul ℂ (D m) s) * U) * V).charpoly := by
      congr 1
      exact (congrArg (fun B ↦ matrix m hm hd (LinearMap.mul ℂ (D m) s) * B)
        (frame_factorization m hm F)).trans (Matrix.mul_assoc _ _ _).symm
    _ = _ := C3RankTwoDerivative.factor_charpoly _ _ _ _
      (scaled_compression m hm hd F s)

/-- The first scaled column is the prescribed right eigenvector. -/
theorem scaled_eigenvector (F : C3TriangularCoordinates.Frame m hm y G U V)
    (s : D m) :
    (matrix m hm hd (LinearMap.mul ℂ (D m) s) * G).mulVec
        (coordinates m hm (s * F.a)) =
      φ m hm (s * F.g) • coordinates m hm (s * F.a) := by
  have hG := C3RankTwoPairing.factor_action m hm hd F.a F.h F.b F.d s F.g G
    F.factorization F.ad_zero F.ab_eq_g
  rw [← Matrix.mulVec_mulVec, hG, Matrix.mulVec_smul]
  rw [matrix_apply, encode_coordinates m hm hd]
  rfl

variable (A : D m →ₗ[ℂ] D m) (x s : (D m)ˣ)

/-- Equation (7) with `u = x/s`, expressed in the original companion coordinates. -/
theorem pencil_identity (c : ℂ) :
    matrix m hm hd
        (T m hm hd (x * s⁻¹).val (auxiliaryF m hm (x * s⁻¹) c) A x.val) =
      matrix m hm hd
        (T m hm hd (x * s⁻¹).val (auxiliaryF m hm (x * s⁻¹) 0) A x.val) +
      c • (matrix m hm hd (LinearMap.mul ℂ (D m) s.val) *
        cyclicDifference (companion m) (matrix m hm hd A) (coordinates m hm x.val)) := by
  rw [auxiliary_matrix_affine m hm hd (x * s⁻¹) c A x,
    matrix_comp, unit_ratio m x s,
    matrix_difference m hm hd A x (C3RescaledKrylov.companion_unit_cyclic m hm hd x),
    add_comm]

/-- Original persistence supplies collision on the whole pencil, including zero. -/
theorem pencil_collision
    (hpersist : PersistentCollision (companion m)
      (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
      (matrix m hm hd A) (coordinates m hm x.val)) (c : ℂ) :
    ¬ (matrix m hm hd
        (T m hm hd (x * s⁻¹).val (auxiliaryF m hm (x * s⁻¹) 0) A x.val) +
      c • (matrix m hm hd (LinearMap.mul ℂ (D m) s.val) *
        cyclicDifference (companion m) (matrix m hm hd A)
          (coordinates m hm x.val))).charpoly.divX.Separable := by
  rw [← pencil_identity m hm hd A x s c]
  exact C3RescaledKrylov.auxiliary_collision m hm hd A x (x * s⁻¹) hpersist c

/-- The zero pairing needed by `C3RankTwoAction.certified_equation_in_s`.
The only geometric input is the supplied frame; no frame is constructed.
The two nonvanishing entries identify a defective nonzero eigenvalue. -/
theorem zero_pairing
    (F : C3TriangularCoordinates.Frame m hm x.val
      (cyclicDifference (companion m) (matrix m hm hd A) (coordinates m hm x.val)) U V)
    (hpersist : PersistentCollision (companion m)
      (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
      (matrix m hm hd A) (coordinates m hm x.val))
    (hτ : φ m hm (s.val * F.g) ≠ 0)
    (hν : φ m hm (s.val * (F.h * F.b)) ≠ 0) :
    frobeniusRow m hm F.d ⬝ᵥ
      (matrix m hm hd (T m hm hd (x * s⁻¹).val
        (auxiliaryF m hm (x * s⁻¹) 0) A x.val)).mulVec
          (coordinates m hm (s.val * F.a)) = 0 := by
  let S := matrix m hm hd (LinearMap.mul ℂ (D m) s.val)
  let G := cyclicDifference (companion m) (matrix m hm hd A) (coordinates m hm x.val)
  let T₀ := matrix m hm hd (T m hm hd (x * s⁻¹).val
    (auxiliaryF m hm (x * s⁻¹) 0) A x.val)
  have hL : S * G = (S * U) * V := by
    dsimp only [G]
    rw [frame_factorization m hm F, Matrix.mul_assoc]
  have hx : coordinates m hm x.val ≠ 0 := by
    have hcyc := (C3RescaledKrylov.companion_unit_cyclic m hm hd x).ne_zero (0 : Fin 4)
    simpa only [Fin.val_zero, pow_zero, Matrix.one_mulVec] using hcyc
  have hGx : G.mulVec (coordinates m hm x.val) = 0 :=
    C3RankReduction.difference_kernel _ _ _
      (C3RescaledKrylov.companion_unit_cyclic m hm hd x)
  have hkernel : ∃ v : Fin 4 → ℂ,
      v ≠ 0 ∧ (S * G).mulVec v = 0 ∧ T₀.mulVec v = 0 := by
    refine ⟨coordinates m hm x.val, hx, ?_, Tmatrix_kernel m hm hd _ _ A x.val⟩
    rw [← Matrix.mulVec_mulVec, hGx, Matrix.mulVec_zero]
  have hz := C3RankTwoAffineRoot.complex_pairing_zero (S * G) T₀ (S * U) V
    (φ m hm (s.val * F.g)) (φ m hm (s.val * (F.h * F.b))) hL
    (scaled_compression m hm hd F s.val) (mul_ne_zero hτ hν) hkernel
    (pencil_collision m hm hd A x s hpersist)
  rw [scaled_first_column m hm hd F s.val, ← F.d_row] at hz
  exact hz

end Maxrank444.C3RankTwoZeroPairing
