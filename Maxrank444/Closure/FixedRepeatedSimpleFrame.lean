module

public import Maxrank444.Closure.FixedRepeatedTransport

/-!
# Simple-root fixed members in arbitrary frames

The simple-root cases of §2.2 of `docs/research/step3_final_closure.md`.
The eigenrow determines the restriction hyperplane; either orbit alternative
is pulled back to the original tensor, using the dual frame on the left.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.FixedRepeatedSimpleFrame

open scoped BigOperators
open FixedQuadraticTransport FixedRepeatedTransport FixedRepeatedBlocks
open FixedRepeatedDescent

/-- The frame for transposed slices is the inverse transpose. -/
def dualFrame (P : AssemblyMatrixˣ) : AssemblyMatrixˣ where
  val := P.inv.transpose
  inv := P.val.transpose
  val_inv := by simp only [← Matrix.transpose_mul, P.val_inv, Matrix.transpose_one]
  inv_val := by simp only [← Matrix.transpose_mul, P.inv_val, Matrix.transpose_one]

theorem transpose_tensorInFrame (P : AssemblyMatrixˣ) (T : Tensor3 ℂ 4 4 4) :
    transposeTensor (tensorInFrame P T) = tensorInFrame (dualFrame P) (transposeTensor T) := by
  ext k i j
  simp only [transposeTensor, tensorInFrame, inFrame, dualFrame, Matrix.transpose_mul,
    Matrix.mul_assoc]

theorem row_ne_inFrame {T c ω} (D : Step3RestrictedData T c ω) (P : AssemblyMatrixˣ) :
    Matrix.vecMul D.ρ P.val ≠ 0 := by
  intro hz
  apply D.rho_ne
  have hc := congrArg (fun x ↦ Matrix.vecMul x P.inv) hz
  simpa only [Matrix.vecMul_vecMul, P.val_inv, Matrix.vecMul_one,
    Matrix.zero_vecMul] using hc

theorem j4Hyperplane_of_row (r : AssemblyVector) (hr : r ≠ 0)
    (h0 : r 0 = 0) (h1 : r 1 = 0) (h2 : r 2 = 0) (x : AssemblyVector) :
    (∃ y, step3J4Hyperplane.mulVec y = x) ↔ r ⬝ᵥ x = 0 := by
  have h3 : r 3 ≠ 0 := by
    intro hz
    apply hr
    ext i
    fin_cases i <;> simp_all
  have hd : r ⬝ᵥ x = 0 ↔ x 3 = 0 := by
    simp [dotProduct, Fin.sum_univ_succ, h0, h1, h2, h3]
  rw [hd]
  constructor
  · rintro ⟨y, hy⟩
    simpa [step3J4Hyperplane, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      using (congrFun hy 3).symm
  · intro hx
    refine ⟨![x 0, x 1, x 2], ?_⟩
    ext i
    fin_cases i <;>
      simp [step3J4Hyperplane, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hx]

/-- At the simple root of `3+1`, the eigen-hyperplane deletes the last coordinate. -/
theorem simple_hyperplane31 (r : AssemblyVector) (hr : r ≠ 0)
    (θ : ℂ) (hθ : θ ≠ 0) (he : Matrix.vecMul r (jordan31 θ) = θ • r)
    (x : AssemblyVector) :
    (∃ y, step3J4Hyperplane.mulVec y = x) ↔ r ⬝ᵥ x = 0 := by
  have h0 : r 0 = 0 := by
    have hz : θ * r 0 = 0 := by
      simpa [jordan31, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
        using (congrFun he 0).symm
    exact (mul_eq_zero.mp hz).resolve_left hθ
  have h1 : r 1 = 0 := by
    have hz : θ * r 1 = 0 := by
      simpa [jordan31, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, h0]
        using (congrFun he 1).symm
    exact (mul_eq_zero.mp hz).resolve_left hθ
  have h2 : r 2 = 0 := by
    have hz : θ * r 2 = 0 := by
      simpa [jordan31, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, h1]
        using (congrFun he 2).symm
    exact (mul_eq_zero.mp hz).resolve_left hθ
  exact j4Hyperplane_of_row r hr h0 h1 h2 x

/-- The same hyperplane is forced at the last simple root of `2+1+1`. -/
theorem simple_hyperplane211 (r : AssemblyVector) (hr : r ≠ 0)
    (ν θ : ℂ) (hθ : θ ≠ 0) (hθν : θ ≠ ν)
    (he : Matrix.vecMul r (jordan211 ν θ) = θ • r) (x : AssemblyVector) :
    (∃ y, step3J4Hyperplane.mulVec y = x) ↔ r ⬝ᵥ x = 0 := by
  have h0 : r 0 = 0 := by
    have hz : θ * r 0 = 0 := by
      simpa [jordan211, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
        using (congrFun he 0).symm
    exact (mul_eq_zero.mp hz).resolve_left hθ
  have h1 : r 1 = 0 := by
    have hz : θ * r 1 = 0 := by
      simpa [jordan211, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, h0]
        using (congrFun he 1).symm
    exact (mul_eq_zero.mp hz).resolve_left hθ
  have h2 : r 2 = 0 := by
    have hc : r 2 * ν = θ * r 2 := by
      simpa [jordan211, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
        using congrFun he 2
    have hz : (θ - ν) * r 2 = 0 := by linear_combination -hc
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hθν)
  exact j4Hyperplane_of_row r hr h0 h1 h2 x

/-- Both canonical orbit alternatives descend, with the eigenvalue restored
from zero to `ell c`. The left vector uses the inverse-transpose frame. -/
theorem alternative_from_orbits (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hell : ell (Pi.single 0 1) = 1)
    (c : AssemblyVector) (P : AssemblyMatrixˣ) (M : AssemblyMatrix)
    (hM : inFrame P (assemblyCombination T c - ell c • 1) = M)
    (eR eL : AssemblyVector) (hneR : eR ≠ 0) (hneL : eL ≠ 0)
    (heR : M.mulVec eR = 0) (heL : Matrix.vecMul eL M = 0)
    (ho : Module.finrank ℂ (step3Orbit (tensorInFrame P T) eR) ≤ 2 ∨
      Module.finrank ℂ (step3Orbit (transposeTensor (tensorInFrame P T)) eL) ≤ 2) :
    rightAlternative T ell c ∨ rightAlternative (transposeTensor T) ell c := by
  rcases ho with ho | ho
  · left
    apply centered_rightAlternative_fromFrame P T hT ell hell c
    refine ⟨eR, hneR, ?_, ho⟩
    rw [FixedRepeated.centered_mem ell hell c, zero_smul,
      combination_inFrame, shifted_combination T hT, hM]
    exact heR
  · right
    have hTT : transposeTensor T 0 = 1 := by
      change (T 0).transpose = 1
      rw [hT, Matrix.transpose_one]
    apply centered_rightAlternative_fromFrame (dualFrame P) (transposeTensor T)
      hTT ell hell c
    refine ⟨eL, hneL, ?_, ?_⟩
    · rw [← transpose_tensorInFrame, FixedRepeatedDescent.transpose_combination,
        combination_inFrame, shifted_combination T hT, hM, Matrix.mulVec_transpose,
        FixedRepeated.centered_mem ell hell c, zero_smul]
      exact heL
    · rwa [← transpose_tensorInFrame]

private theorem coordinate_ne_zero (i : Fin 4) :
    (Pi.single i 1 : AssemblyVector) ≠ 0 := by
  intro hz
  simpa using congrFun hz i

/-- A fixed member at the simple root of a centered `3+1` frame supplies
the repeated-factor right alternative on the tensor or its transpose. -/
theorem simple_fixed_alternative31_fromFrame {T c ω}
    (D : Step3RestrictedData T c ω) (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (P : AssemblyMatrixˣ) (θ : ℂ) (hθ : θ ≠ 0)
    (hroot : D.θ - ell c = θ)
    (hM : inFrame P (assemblyCombination T c - ell c • 1) = jordan31 θ)
    (hfixed : Step3FixedMember D) :
    rightAlternative T ell c ∨ rightAlternative (transposeTensor T) ell c := by
  have he : Matrix.vecMul (Matrix.vecMul D.ρ P.val) (jordan31 θ) =
      θ • Matrix.vecMul D.ρ P.val := by
    simpa only [hM, hroot] using
      eigenrow_toFrame P (assemblyCombination T c) D.ρ D.θ (ell c) D.eigenrow
  have hE := simple_hyperplane31 _ (row_ne_inFrame D P) θ hθ he
  have hM' : assemblyCombination (tensorInFrame P T) (c - ell c • Pi.single 0 1) =
      jordan31 θ := by
    rw [combination_inFrame, shifted_combination T hT, hM]
  have ho := simple_fixed_orbit31 (identity_toFrame P T hT) ell
    (repeatedFactor_toFrame P T ell hf) (FixedRepeated.centered_mem ell hf.1 c)
    (transportedData D hT ell P step3J4Hyperplane hE) θ hM' rfl
    (fixedMember_toFrame D hT ell P step3J4Hyperplane hE hfixed)
  apply alternative_from_orbits T hT ell hf.1 c P (jordan31 θ) hM
    (Pi.single 0 1) (Pi.single 2 1) (coordinate_ne_zero 0) (coordinate_ne_zero 2)
    ?_ ?_ ho
  · ext i
    fin_cases i <;> simp [jordan31, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · ext i
    fin_cases i <;> simp [jordan31, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]

/-- A fixed member at either simple root of `2+1+1` supplies the same
alternative after placing the selected simple root last in the frame. -/
theorem simple_fixed_alternative211_fromFrame {T c ω}
    (D : Step3RestrictedData T c ω) (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (P : AssemblyMatrixˣ) (ν θ : ℂ) (hν : ν ≠ 0) (hθ : θ ≠ 0) (hθν : θ ≠ ν)
    (hroot : D.θ - ell c = θ)
    (hM : inFrame P (assemblyCombination T c - ell c • 1) = jordan211 ν θ)
    (hfixed : Step3FixedMember D) :
    rightAlternative T ell c ∨ rightAlternative (transposeTensor T) ell c := by
  have he : Matrix.vecMul (Matrix.vecMul D.ρ P.val) (jordan211 ν θ) =
      θ • Matrix.vecMul D.ρ P.val := by
    simpa only [hM, hroot] using
      eigenrow_toFrame P (assemblyCombination T c) D.ρ D.θ (ell c) D.eigenrow
  have hE := simple_hyperplane211 _ (row_ne_inFrame D P) ν θ hθ hθν he
  have hM' : assemblyCombination (tensorInFrame P T) (c - ell c • Pi.single 0 1) =
      jordan211 ν θ := by
    rw [combination_inFrame, shifted_combination T hT, hM]
  have ho := simple_fixed_orbit211 (identity_toFrame P T hT) ell
    (repeatedFactor_toFrame P T ell hf) (FixedRepeated.centered_mem ell hf.1 c)
    (transportedData D hT ell P step3J4Hyperplane hE) ν θ hν hθ hM' rfl
    (fixedMember_toFrame D hT ell P step3J4Hyperplane hE hfixed)
  apply alternative_from_orbits T hT ell hf.1 c P (jordan211 ν θ) hM
    (Pi.single 0 1) (Pi.single 1 1) (coordinate_ne_zero 0) (coordinate_ne_zero 1)
    ?_ ?_ ho
  · ext i
    fin_cases i <;> simp [jordan211, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · ext i
    fin_cases i <;> simp [jordan211, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]

end Maxrank444.FixedRepeatedSimpleFrame
