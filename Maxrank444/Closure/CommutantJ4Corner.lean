module

public import Maxrank444.Closure.DeterminantRepeated

/-!
# The lower-left corner at a length-four Jordan member

The length-four argument of §2.3 of `docs/research/step1_omega_pfaffian.md`,
using a repeated determinant factor instead of an expanded discriminant.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step1Closure.CommutantJ4Corner

open scoped BigOperators Polynomial
open DeterminantFactors

/-- The linear coefficient of the determinant at the upper Jordan block. -/
theorem jordan_direction_coeff (A : AssemblyMatrix) :
    ((step3J4.map (Polynomial.C : ℂ →+* Polynomial ℂ) +
      (Polynomial.X : Polynomial ℂ) • A.map (Polynomial.C : ℂ →+* Polynomial ℂ)).det).coeff 1 =
      -A 3 0 := by
  norm_num [Matrix.det_succ_row _ (3 : Fin 4), Fin.sum_univ_succ,
    Matrix.det_fin_three, Matrix.submatrix_apply, step3J4, Polynomial.mul_coeff_one, Fin.succAbove]

/-- The centered length-four block has just the root zero. -/
theorem jordan_charpoly : step3J4.charpoly = (Polynomial.X : Polynomial ℂ) ^ 4 := by
  norm_num [Matrix.charpoly, Matrix.charmatrix, Matrix.det_succ_row_zero,
    Matrix.det_fin_three, Fin.sum_univ_succ, step3J4, Fin.succAbove,
    Matrix.submatrix_apply, Matrix.diagonal_apply]; ring

/-- A nonunit divisor of a pure power of the spectral parameter vanishes at zero. -/
theorem eval_zero_of_dvd_X_pow (p : Polynomial ℂ) (n : ℕ)
    (hp : ¬ IsUnit p) (hd : p ∣ Polynomial.X ^ n) : p.eval 0 = 0 := by
  obtain ⟨k, _hk, ha⟩ := (dvd_prime_pow (Polynomial.prime_X (R := ℂ)) n).mp hd
  have hk : k ≠ 0 := fun hz ↦ hp (associated_one_iff_isUnit.mp (by simpa [hz] using ha))
  exact (Polynomial.coeff_zero_eq_eval_zero p).symm.trans
    (Polynomial.X_dvd_iff.mp ((dvd_pow_self Polynomial.X hk).trans ha.symm.dvd))

/-- Monicity of the universal determinant prevents an irreducible factor from
specializing to a unit along any identity pencil. -/
theorem specialized_factor_nonunit (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (G : Coefficients) (hGi : Irreducible G)
    (hG : G ∣ step3DeterminantPolynomial T) (c : AssemblyVector) :
    ¬ IsUnit ((genericPencil G).map (MvPolynomial.eval c)) := by
  exact fun h ↦ (generic_pencil_irreducible hGi).not_isUnit
    (Polynomial.isUnit_of_isUnit_leadingCoeff_of_isUnit_map (MvPolynomial.eval c)
      ((generic_determinant_monic T hT).isUnit_leadingCoeff_of_dvd
        (map_dvd genericPencil hG)) h)

/-- Every irreducible determinant factor vanishes at a member with characteristic
polynomial `X^4`. The leading coefficient argument keeps degree from dropping. -/
theorem factor_vanishes_at_center (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (c : AssemblyVector) (hc : (assemblyCombination T c).charpoly = Polynomial.X ^ 4)
    (G : Coefficients) (hGi : Irreducible G)
    (hG : G ∣ step3DeterminantPolynomial T) : MvPolynomial.eval c G = 0 := by
  have hd := map_dvd (Polynomial.mapRingHom (MvPolynomial.eval c))
    (map_dvd genericPencil hG)
  change (genericPencil G).map (MvPolynomial.eval c) ∣
    (genericPencil (step3DeterminantPolynomial T)).map (MvPolynomial.eval c) at hd
  rw [generic_determinant_charpoly T hT, ← Matrix.charpoly_map,
    generic_matrix_eval, hc] at hd
  have he := eval_zero_of_dvd_X_pow _ 4 (specialized_factor_nonunit T hT G hGi hG c) hd
  simpa only [Polynomial.eval_map, generic_pencil_eval, zero_smul, sub_zero] using he

/-- Restrict coefficient polynomials to an arbitrary affine direction. -/
def directionPencil (b a : AssemblyVector) : Coefficients →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun i ↦ Polynomial.C (b i) + Polynomial.X * Polynomial.C (a i))

theorem direction_eval (b a : AssemblyVector) (P : Coefficients) (t : ℂ) :
    (directionPencil b a P).eval t = MvPolynomial.eval (b + t • a) P := by
  have hh : (Polynomial.evalRingHom t).comp (directionPencil b a) =
      MvPolynomial.eval (b + t • a) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [directionPencil]
    · intro i
      simp [directionPencil]
      exact mul_comm _ _
  exact RingHom.congr_fun hh P

theorem direction_constant (b a : AssemblyVector) (P : Coefficients) :
    (directionPencil b a P).coeff 0 = MvPolynomial.eval b P := by
  rw [Polynomial.coeff_zero_eq_eval_zero, direction_eval, zero_smul, add_zero]

/-- Restricting the determinant polynomial is the determinant of the affine
matrix pencil; all coefficients are exact. -/
theorem direction_determinant (T : Tensor3 ℂ 4 4 4) (b a : AssemblyVector) :
    directionPencil b a (step3DeterminantPolynomial T) =
      ((assemblyCombination T b).map (Polynomial.C : ℂ →+* Polynomial ℂ) +
        (Polynomial.X : Polynomial ℂ) •
          (assemblyCombination T a).map (Polynomial.C : ℂ →+* Polynomial ℂ)).det := by
  change directionPencil b a (genericMatrix T).det = _
  rw [(directionPencil b a).map_det]
  congr 1
  ext i j
  simp [genericMatrix, directionPencil, assemblyCombination, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, mul_comm, mul_left_comm, -Polynomial.X_mul_C]

/-- A squared factor vanishing at zero kills the linear coefficient. -/
theorem coeff_one_of_squared_divisor (p g : Polynomial ℂ)
    (hg : g.coeff 0 = 0) (hd : g ^ 2 ∣ p) : p.coeff 1 = 0 := by
  obtain ⟨q, rfl⟩ := hd
  simp [pow_two, Polynomial.mul_coeff_one, hg]

/-- At a centered length-four member, the determinant vanishes to second order
in every slice direction. -/
theorem direction_coeff_zero (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (b : AssemblyVector) (hb : (assemblyCombination T b).charpoly = Polynomial.X ^ 4)
    (a : AssemblyVector) :
    (directionPencil b a (step3DeterminantPolynomial T)).coeff 1 = 0 := by
  obtain ⟨G, hGi, hG⟩ := DeterminantRepeated.exists_repeated_irreducible T hT
  have hv := factor_vanishes_at_center T hT.1 b hb G hGi
    ((dvd_pow_self G (by decide : 2 ≠ 0)).trans hG)
  exact coeff_one_of_squared_divisor _ (directionPencil b a G)
    ((direction_constant b a G).trans hv)
    (by simpa only [map_pow] using map_dvd (directionPencil b a) hG)

/-- A simultaneous change of matrix frame preserves the entire determinant pencil. -/
theorem pencil_det_frame (P : AssemblyMatrixˣ) (B A : AssemblyMatrix) :
    (((P.inv * B * P.val).map (Polynomial.C : ℂ →+* Polynomial ℂ) +
      (Polynomial.X : Polynomial ℂ) •
        (P.inv * A * P.val).map (Polynomial.C : ℂ →+* Polynomial ℂ)).det) =
    ((B.map (Polynomial.C : ℂ →+* Polynomial ℂ) +
      (Polynomial.X : Polynomial ℂ) • A.map (Polynomial.C : ℂ →+* Polynomial ℂ)).det) := by
  simp only [Matrix.map_mul]
  have he : P.inv.map (Polynomial.C : ℂ →+* Polynomial ℂ) * B.map Polynomial.C *
        P.val.map Polynomial.C +
      (Polynomial.X : Polynomial ℂ) •
        (P.inv.map Polynomial.C * A.map Polynomial.C * P.val.map Polynomial.C) =
      P.inv.map Polynomial.C * (B.map Polynomial.C +
        (Polynomial.X : Polynomial ℂ) • A.map Polynomial.C) * P.val.map Polynomial.C := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [he, Matrix.det_mul_right_comm, ← Matrix.map_mul, P.inv_val]
  simp

/-- In any frame where a slice combination is the centered upper Jordan block,
every slice combination has zero lower-left corner in that same frame. -/
theorem corner_zero_of_centered_frame (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (c : AssemblyVector) (P : AssemblyMatrixˣ)
    (hM : P.inv * assemblyCombination T c * P.val = step3J4) (a : AssemblyVector) :
    (P.inv * assemblyCombination T a * P.val) 3 0 = 0 := by
  have hc : (assemblyCombination T c).charpoly = Polynomial.X ^ 4 := by
    calc
      _ = (P.inv * assemblyCombination T c * P.val).charpoly := by
        rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, P.val_inv, Matrix.one_mul]
      _ = _ := by rw [hM, jordan_charpoly]
  have hd := direction_coeff_zero T hT c hc a
  rw [direction_determinant] at hd
  have he := (congrArg (fun p : Polynomial ℂ ↦ p.coeff 1)
    (pencil_det_frame P (assemblyCombination T c) (assemblyCombination T a))).trans hd
  rw [hM, jordan_direction_coeff] at he
  exact neg_eq_zero.mp he

/-- The length-four corner obstruction in a general matrix frame, allowing an
arbitrary scalar eigenvalue. No condition on the direction `a` is required. -/
theorem corner_zero_of_jordan_frame (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (c : AssemblyVector) (P : AssemblyMatrixˣ) (μ : ℂ)
    (hM : P.inv * assemblyCombination T c * P.val = step3J4 + μ • 1)
    (a : AssemblyVector) :
    (P.inv * assemblyCombination T a * P.val) 3 0 = 0 := by
  let b : AssemblyVector := c - μ • Pi.single 0 1
  have hb : assemblyCombination T b = assemblyCombination T c - μ • 1 := by
    change combinationLinear T (c - μ • Pi.single 0 1) = _
    rw [map_sub, map_smul]
    change assemblyCombination T c - μ • assemblyCombination T (Pi.single 0 1) = _
    rw [combination_identity T hT.1]
  have hcenter : P.inv * assemblyCombination T b * P.val = step3J4 := by
    rw [hb, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, P.inv_val, hM, add_sub_cancel_right]
  exact corner_zero_of_centered_frame T hT b P hcenter a

/-- The same conclusion with the Jordan-frame hypothesis written as an explicit
conjugacy formula for the original slice combination. -/
theorem corner_zero_of_jordan_conjugacy (T : Tensor3 ℂ 4 4 4)
    (hT : AssemblyStanding T) (c : AssemblyVector) (P : AssemblyMatrixˣ) (μ : ℂ)
    (hM : assemblyCombination T c = P.val * (step3J4 + μ • 1) * P.inv)
    (a : AssemblyVector) :
    (P.inv * assemblyCombination T a * P.val) 3 0 = 0 := by
  apply corner_zero_of_jordan_frame T hT c P μ _ a
  rw [hM]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc P.inv P.val, P.inv_val,
    Matrix.one_mul, Matrix.mul_one]

end Maxrank444.Step1Closure.CommutantJ4Corner
