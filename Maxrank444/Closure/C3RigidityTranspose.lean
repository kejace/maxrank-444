module

public import Maxrank444.Closure.C3RankOneRigidity

/-!
# Transposition in the rank-one rigidity argument

The transposition step of §7.3 of `docs/research/step2_c2c3_proof.md`,
with the admissibility condition made explicit as requested by audit P7.
All interpolation operators below are the actual Krylov operators of §3.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3RigidityTranspose

open scoped BigOperators
open Step2Closure

/-- The adjoint for the symmetric bilinear form with Gram matrix `ω`.
There is no complex conjugation. -/
def bilinearAdjoint (ω A : AssemblyMatrix) : AssemblyMatrix :=
  ω⁻¹ * A.transpose * ω

/-- Admissibility supplies both determinants needed for invertibility of `Jₓ`.
This is the intrinsic version of the C2 cross-reference in audit P7. -/
theorem interpolator_det_ne_zero (M ω : AssemblyMatrix) (u x : AssemblyVector)
    (h : SpectralAt M ω u x) : (interpolator M ω u x).det ≠ 0 := by
  rw [interpolator, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  exact mul_ne_zero h.2.2.2.1 (inv_ne_zero h.2.2.1)

/-- In particular, the actual interpolation operator is a unit. -/
theorem interpolator_isUnit (M ω : AssemblyMatrix) (u x : AssemblyVector)
    (h : SpectralAt M ω u x) : IsUnit (interpolator M ω u x) := by
  exact (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (interpolator_det_ne_zero M ω u x h))

/-- A self-adjoint matrix is fixed by the bilinear adjoint. -/
theorem adjoint_of_selfAdjoint (ω A : AssemblyMatrix) (hω : ω.det ≠ 0)
    (hA : ω * A = A.transpose * ω) : bilinearAdjoint ω A = A := by
  unfold bilinearAdjoint
  rw [Matrix.mul_assoc, ← hA, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hω), Matrix.one_mul]

/-- The actual secular perturbation is self-adjoint for the same form. -/
theorem secular_selfAdjoint (M ω : AssemblyMatrix) (u : AssemblyVector)
    (hsym : ω.transpose = ω) (hself : ω * M = M.transpose * ω) :
    ω * secularMatrix M ω u = (secularMatrix M ω u).transpose * ω := by
  simp only [secularMatrix, Matrix.mul_sub, Matrix.transpose_sub,
    Matrix.sub_mul, Matrix.transpose_vecMulVec, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, hsym, hself]

/-- Polynomial interpolation makes every actual `Jᵧ` self-adjoint. -/
theorem interpolator_selfAdjoint (M ω : AssemblyMatrix) (u y : AssemblyVector)
    (hsym : ω.transpose = ω) (hself : ω * M = M.transpose * ω)
    (hu : (krylov (secularMatrix M ω u) u).det ≠ 0) :
    ω * interpolator M ω u y = (interpolator M ω u y).transpose * ω := by
  simpa only [interpolator_polynomial M ω u y hu] using
    C3RankOneRigidity.polynomial_selfAdjoint (secularMatrix M ω u) ω
      ((krylov (secularMatrix M ω u) u)⁻¹.mulVec y)
      (secular_selfAdjoint M ω u hsym hself)

/-- In a secular eigenframe all the interpolation operators are diagonal.
This reuses the polynomial transport in `C3QuotientTransport`. -/
theorem interpolators_commute (M ω : AssemblyMatrix) (u x y z : AssemblyVector)
    (h : SpectralAt M ω u x) :
    interpolator M ω u y * interpolator M ω u z =
      interpolator M ω u z * interpolator M ω u y := by
  obtain ⟨S, μ, _, hF⟩ := C3QuotientTransport.eigenframe (secularMatrix M ω u) h.1
  have hWF : S.inv * secularMatrix M ω u = Matrix.diagonal μ * S.inv := by
    simp only [hF, ← Matrix.mul_assoc, S.inv_val, Matrix.one_mul]
  let c (v : AssemblyVector) := (krylov (secularMatrix M ω u) u)⁻¹.mulVec v
  let q (v : AssemblyVector) : AssemblyVector :=
    fun j ↦ ∑ i : Fin 4, c v i * μ j ^ i.val
  have hJ (v : AssemblyVector) :
      S.inv * interpolator M ω u v = Matrix.diagonal (q v) * S.inv := by
    rw [interpolator_polynomial M ω u v h.2.2.1]
    exact C3QuotientTransport.polynomial_eigenframe _ S.inv μ (c v) hWF
  apply Matrix.mul_right_injective_of_inv S.val S.inv S.val_inv
  calc
    S.inv * (interpolator M ω u y * interpolator M ω u z) =
        (Matrix.diagonal (q y) * Matrix.diagonal (q z)) * S.inv := by
      rw [← Matrix.mul_assoc, hJ y, Matrix.mul_assoc, hJ z, ← Matrix.mul_assoc]
    _ = (Matrix.diagonal (q z) * Matrix.diagonal (q y)) * S.inv := by
      rw [(Matrix.commute_diagonal (q y) (q z)).eq]
    _ = S.inv * (interpolator M ω u z * interpolator M ω u y) := by
      symm
      rw [← Matrix.mul_assoc, hJ z, Matrix.mul_assoc, hJ y, ← Matrix.mul_assoc]

/-- The particular commutation needed in §7.3. -/
theorem interpolator_commutes_Ax (M ω A : AssemblyMatrix) (u x : AssemblyVector)
    (h : SpectralAt M ω u x) :
    interpolator M ω u x * interpolator M ω u (A.mulVec x) =
      interpolator M ω u (A.mulVec x) * interpolator M ω u x := by
  exact interpolators_commute M ω u x x (A.mulVec x) h

/-- The bilinear adjoint preserves subtraction. -/
theorem adjoint_sub (ω A B : AssemblyMatrix) :
    bilinearAdjoint ω (A - B) = bilinearAdjoint ω A - bilinearAdjoint ω B := by
  simp only [bilinearAdjoint, Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul]

/-- The bilinear adjoint reverses products. -/
theorem adjoint_mul (ω A B : AssemblyMatrix) (hω : ω.det ≠ 0) :
    bilinearAdjoint ω (A * B) = bilinearAdjoint ω B * bilinearAdjoint ω A := by
  simp only [bilinearAdjoint, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ω ω⁻¹,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hω), Matrix.one_mul]

/-- The skew-kernel condition gives `A* x = A x`, including for the actual
interpolation argument `J_{A*x}`. -/
theorem adjoint_apply_eq (ω A : AssemblyMatrix) (x : AssemblyVector)
    (hω : ω.det ≠ 0) (hkernel : (assemblySkewFor ω A).mulVec x = 0) :
    (bilinearAdjoint ω A).mulVec x = A.mulVec x := by
  have hAx : ω.mulVec (A.mulVec x) = A.transpose.mulVec (ω.mulVec x) := by
    simpa only [assemblySkewFor, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
      sub_eq_zero] using hkernel
  unfold bilinearAdjoint
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hAx,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hω),
    Matrix.one_mulVec]

/-- The adjoint has the same characteristic polynomial, for a bilinear form
over `ℂ` as well as over `ℝ`. -/
theorem adjoint_charpoly (ω A : AssemblyMatrix) (hω : ω.det ≠ 0) :
    (bilinearAdjoint ω A).charpoly = A.charpoly := by
  unfold bilinearAdjoint
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hω), Matrix.one_mul,
    Matrix.charpoly_transpose]

/-- The intertwining identity before multiplying by `Jₓ⁻¹`.
Self-adjointness and commutation of the actual interpolators, and the equality
`A* x = A x`, are proved above rather than assumed. -/
theorem adjoint_intertwines (M ω A : AssemblyMatrix) (u x : AssemblyVector)
    (hsym : ω.transpose = ω) (hω : ω.det ≠ 0)
    (hself : ω * M = M.transpose * ω) (h : SpectralAt M ω u x)
    (hkernel : (assemblySkewFor ω A).mulVec x = 0) :
    interpolator M ω u x * bilinearAdjoint ω (quotientOperator M ω A u x) =
      quotientOperator M ω (bilinearAdjoint ω A) u x * interpolator M ω u x := by
  have hJ (y : AssemblyVector) :
      bilinearAdjoint ω (interpolator M ω u y) = interpolator M ω u y :=
    adjoint_of_selfAdjoint ω _ hω
      (interpolator_selfAdjoint M ω u y hsym hself h.2.2.1)
  unfold quotientOperator
  rw [adjoint_sub, adjoint_mul ω _ _ hω, hJ x, hJ (A.mulVec x),
    adjoint_apply_eq ω A x hω hkernel]
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc,
    interpolator_commutes_Ax M ω A u x h]

/-- The similarity in §7.3, valid on the actual admissible chart:
`Jₓ Tₓ* Jₓ⁻¹ = Jₓ A* - J_{Ax}`. -/
theorem adjoint_similarity (M ω A : AssemblyMatrix) (u x : AssemblyVector)
    (hsym : ω.transpose = ω) (hω : ω.det ≠ 0)
    (hself : ω * M = M.transpose * ω) (h : SpectralAt M ω u x)
    (hkernel : (assemblySkewFor ω A).mulVec x = 0) :
    interpolator M ω u x * bilinearAdjoint ω (quotientOperator M ω A u x) *
        (interpolator M ω u x)⁻¹ =
      quotientOperator M ω (bilinearAdjoint ω A) u x := by
  rw [adjoint_intertwines M ω A u x hsym hω hself h hkernel, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (interpolator_det_ne_zero M ω u x h)), Matrix.mul_one]

/-- Transposition preserves the full operator characteristic polynomial. -/
theorem operator_charpoly_adjoint (M ω A : AssemblyMatrix) (u x : AssemblyVector)
    (hsym : ω.transpose = ω) (hω : ω.det ≠ 0)
    (hself : ω * M = M.transpose * ω) (h : SpectralAt M ω u x)
    (hkernel : (assemblySkewFor ω A).mulVec x = 0) :
    (quotientOperator M ω (bilinearAdjoint ω A) u x).charpoly =
      (quotientOperator M ω A u x).charpoly := by
  exact (Matrix.charpoly_eq_of_mul_eq_mul (interpolator_det_ne_zero M ω u x h)
    (adjoint_intertwines M ω A u x hsym hω hself h hkernel).symm).trans
      (adjoint_charpoly ω _ hω)

/-- Removing exactly the one forced zero preserves the quotient polynomial,
including when the quotient itself has a zero root. -/
theorem quotient_charpoly_adjoint (M ω A : AssemblyMatrix) (u x : AssemblyVector)
    (hsym : ω.transpose = ω) (hω : ω.det ≠ 0)
    (hself : ω * M = M.transpose * ω) (h : SpectralAt M ω u x)
    (hkernel : (assemblySkewFor ω A).mulVec x = 0) :
    (quotientOperator M ω (bilinearAdjoint ω A) u x).charpoly.divX =
      (quotientOperator M ω A u x).charpoly.divX := by
  exact congrArg Polynomial.divX
    (operator_charpoly_adjoint M ω A u x hsym hω hself h hkernel)

/-- The bilinear adjoint preserves addition. -/
theorem adjoint_add (ω A B : AssemblyMatrix) :
    bilinearAdjoint ω (A + B) = bilinearAdjoint ω A + bilinearAdjoint ω B := by
  simp only [bilinearAdjoint, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]

/-- Transposition interchanges the two vectors in `a d*`. -/
theorem adjoint_rank_one (ω : AssemblyMatrix) (a d : AssemblyVector)
    (hsym : ω.transpose = ω) (hω : ω.det ≠ 0) :
    bilinearAdjoint ω (Matrix.vecMulVec a (ω.mulVec d)) =
      Matrix.vecMulVec d (ω.mulVec a) := by
  simp only [bilinearAdjoint, Matrix.transpose_vecMulVec, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hω), Matrix.one_mulVec,
    ← Matrix.mulVec_transpose, hsym]

/-- A self-adjoint base is unchanged while the rank-one factors are swapped. -/
theorem adjoint_rank_one_sum (ω L : AssemblyMatrix) (a d : AssemblyVector)
    (hsym : ω.transpose = ω) (hω : ω.det ≠ 0)
    (hL : ω * L = L.transpose * ω) :
    bilinearAdjoint ω (L + Matrix.vecMulVec a (ω.mulVec d)) =
      L + Matrix.vecMulVec d (ω.mulVec a) := by
  rw [adjoint_add, adjoint_of_selfAdjoint ω L hω hL, adjoint_rank_one ω a d hsym hω]

/-- The §7.3 interchange `a ↔ d` preserves the actual quotient cubic.
The only kernel premise is the original condition `x ∈ ker(A-A*)`. -/
theorem rank_one_swap_quotient_charpoly (M ω L : AssemblyMatrix)
    (u x a d : AssemblyVector) (hsym : ω.transpose = ω) (hω : ω.det ≠ 0)
    (hself : ω * M = M.transpose * ω) (hL : ω * L = L.transpose * ω)
    (h : SpectralAt M ω u x)
    (hkernel : (assemblySkewFor ω (L + Matrix.vecMulVec a (ω.mulVec d))).mulVec x = 0) :
    (quotientOperator M ω (L + Matrix.vecMulVec d (ω.mulVec a)) u x).charpoly.divX =
      (quotientOperator M ω (L + Matrix.vecMulVec a (ω.mulVec d)) u x).charpoly.divX := by
  simpa only [adjoint_rank_one_sum ω L a d hsym hω hL] using
    quotient_charpoly_adjoint M ω (L + Matrix.vecMulVec a (ω.mulVec d)) u x
      hsym hω hself h hkernel

/-- In particular the base may be the actual polynomial multiplier in §7;
its self-adjointness is a consequence of that of `M`. -/
theorem polynomial_rank_one_swap_quotient_charpoly (M ω : AssemblyMatrix)
    (c u x a d : AssemblyVector) (hsym : ω.transpose = ω) (hω : ω.det ≠ 0)
    (hself : ω * M = M.transpose * ω) (h : SpectralAt M ω u x)
    (hkernel : (assemblySkewFor ω
      ((∑ i : Fin 4, c i • M ^ i.val) + Matrix.vecMulVec a (ω.mulVec d))).mulVec x = 0) :
    (quotientOperator M ω
      ((∑ i : Fin 4, c i • M ^ i.val) + Matrix.vecMulVec d (ω.mulVec a)) u x).charpoly.divX =
    (quotientOperator M ω
      ((∑ i : Fin 4, c i • M ^ i.val) + Matrix.vecMulVec a (ω.mulVec d)) u x).charpoly.divX := by
  exact rank_one_swap_quotient_charpoly M ω _ u x a d hsym hω hself
    (C3RankOneRigidity.polynomial_selfAdjoint M ω c hself) h hkernel

/-- The orthogonality of both rank-one factors to `x`, as in §7, supplies
the skew-kernel premise of the transport theorem. -/
theorem rank_one_skew_kernel (ω L : AssemblyMatrix) (x a d : AssemblyVector)
    (hsym : ω.transpose = ω) (hL : ω * L = L.transpose * ω)
    (ha : (ω.mulVec a) ⬝ᵥ x = 0) (hd : (ω.mulVec d) ⬝ᵥ x = 0) :
    (assemblySkewFor ω (L + Matrix.vecMulVec a (ω.mulVec d))).mulVec x = 0 := by
  have hskew : assemblySkewFor ω (L + Matrix.vecMulVec a (ω.mulVec d)) =
      Matrix.vecMulVec (ω.mulVec a) (ω.mulVec d) -
        Matrix.vecMulVec (ω.mulVec d) (ω.mulVec a) := by
    simp only [assemblySkewFor, Matrix.mul_add, Matrix.transpose_add,
      Matrix.add_mul, Matrix.transpose_vecMulVec, Matrix.mul_vecMulVec,
      Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, hsym, ← hL]
    abel
  simp only [hskew, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec,
    ha, hd, MulOpposite.op_zero, zero_smul, sub_self]

/-- Persistent collision is invariant under the same interchange. No
genericity or extension to the auxiliary `(u,f)` locus is assumed here:
the equivalence holds at every actual admissible `u` separately. -/
theorem rank_one_swap_persistentCollision_iff (M ω L : AssemblyMatrix)
    (x a d : AssemblyVector) (hsym : ω.transpose = ω) (hω : ω.det ≠ 0)
    (hself : ω * M = M.transpose * ω) (hL : ω * L = L.transpose * ω)
    (hkernel : (assemblySkewFor ω (L + Matrix.vecMulVec a (ω.mulVec d))).mulVec x = 0) :
    PersistentCollision M ω (L + Matrix.vecMulVec d (ω.mulVec a)) x ↔
      PersistentCollision M ω (L + Matrix.vecMulVec a (ω.mulVec d)) x := by
  have he (u : AssemblyVector) (hu : SpectralAt M ω u x) :
      CubicSimple M ω (L + Matrix.vecMulVec d (ω.mulVec a)) u x ↔
        CubicSimple M ω (L + Matrix.vecMulVec a (ω.mulVec d)) u x := by
    unfold CubicSimple
    rw [rank_one_swap_quotient_charpoly M ω L u x a d hsym hω hself hL hu hkernel]
  constructor
  · intro H u hu hsimple
    exact H u hu ((he u hu).mpr hsimple)
  · intro H u hu hsimple
    exact H u hu ((he u hu).mp hsimple)

end Maxrank444.C3RigidityTranspose
