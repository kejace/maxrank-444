module

public import Maxrank444.Closure.C3DegreeOneAssembly
public import Maxrank444.Closure.C3LeadingBridge

/-!
# The final trace identity on degree-one zero support

The normalization in §7.3 of `docs/research/step2_c2c3_proof.md` writes
`m = X * e` and the multiplier as `γe`. Its scalar shift is
`γ * (m.coeff 2 * σ - trace(companion m) * σ₁ + σ₂)`.
The trace calculation below holds for every row, including away from `σ = 0`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3SupportTrace

open Polynomial Step2Closure UpperBound.Step2Cyclic
open C3Persistence.CyclicAlgebra C3ZeroProductPairings

section MatrixTrace

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem trace_outer_mul (x v : ι → K) (M : Matrix ι ι K) :
    (Matrix.vecMulVec x v * M).trace = v ⬝ᵥ M.mulVec x := by
  rw [Matrix.trace_mul_comm, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec,
    dotProduct_comm]

/-- The full trace of (9), without any support or orthogonality hypothesis. -/
theorem db_trace (M : Matrix ι ι K) (x v : ι → K) (β γ : K) :
    (C3RigidityMoments.db M x v β γ).trace =
      -(v ⬝ᵥ x) * (β * M.trace + γ * (M ^ 2).trace) -
        γ * (v ⬝ᵥ M.mulVec x) * M.trace +
        β * (v ⬝ᵥ M.mulVec x) + 2 * γ * (v ⬝ᵥ (M ^ 2).mulVec x) := by
  simp only [C3RigidityMoments.db, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_smul, smul_eq_mul, trace_outer_mul, Matrix.trace_vecMulVec,
    Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_comm (M.mulVec x) (Matrix.vecMul v M),
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← pow_two]
  ring

end MatrixTrace

section CompanionTrace

variable {K : Type*} [Field K]

/-- The trace reads the negative cubic coefficient of the monic companion. -/
theorem companion_trace (m : K[X]) : (companion m).trace = -m.coeff 3 := by
  simp [companion, Matrix.trace, Matrix.diag, Fin.sum_univ_succ]

/-- The second Newton identity, proved directly for the actual companion. -/
theorem companion_trace_square (m : K[X]) :
    (companion m ^ 2).trace = (companion m).trace ^ 2 - 2 * m.coeff 2 := by
  simp [companion, pow_two, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Fin.sum_univ_succ]
  ring

end CompanionTrace

section SupportTrace

/-- The final trace identity of §7.3 in exactly the scalar-shift convention
of `C3MultiplierContribution.equation_nine`. No condition on `v ⬝ᵥ x` is needed. -/
theorem db_trace_eq_two_kappa (m : ℂ[X]) (x v : AssemblyVector) (γ : ℂ) :
    (C3RigidityMoments.db (companion m) x v (-(companion m).trace * γ) γ).trace =
      2 * C3MultiplierContribution.kappa (companion m) x v
        (γ * m.coeff 2) (-(companion m).trace * γ) γ := by
  rw [db_trace, companion_trace_square, C3MultiplierContribution.kappa]
  ring

/-- The scalar in the preceding theorem is exactly the displayed κ of §7.3. -/
theorem kappa_eq_support_formula (m : ℂ[X]) (x v : AssemblyVector) (γ : ℂ) :
    C3MultiplierContribution.kappa (companion m) x v
        (γ * m.coeff 2) (-(companion m).trace * γ) γ =
      γ * (m.coeff 2 * (v ⬝ᵥ x) -
        (companion m).trace * (v ⬝ᵥ (companion m).mulVec x) +
        (v ⬝ᵥ (companion m ^ 2).mulVec x)) := by
  dsimp only [C3MultiplierContribution.kappa]
  ring

/-- The trace formula in the notation of the research proof, with
`h = m.coeff 2` and `t = trace(companion m)`. -/
theorem db_trace_eq_support_formula (m : ℂ[X]) (x v : AssemblyVector) (γ : ℂ) :
    (C3RigidityMoments.db (companion m) x v (-(companion m).trace * γ) γ).trace =
      2 * (γ * (m.coeff 2 * (v ⬝ᵥ x) -
        (companion m).trace * (v ⬝ᵥ (companion m).mulVec x) +
        (v ⬝ᵥ (companion m ^ 2).mulVec x))) :=
  (db_trace_eq_two_kappa m x v γ).trans
    (congrArg (2 * ·) (kappa_eq_support_formula m x v γ))

/-- Accept the coefficient relation in the order returned by
`C3DegreeOneAssembly.zero_support_constraints`. -/
theorem db_trace_of_support_relation (m : ℂ[X]) (x v : AssemblyVector) (β γ : ℂ)
    (hβ : β = -(γ * (companion m).trace)) :
    (C3RigidityMoments.db (companion m) x v β γ).trace =
      2 * C3MultiplierContribution.kappa (companion m) x v (γ * m.coeff 2) β γ := by
  simpa only [hβ, neg_mul, mul_comm γ (companion m).trace] using
    db_trace_eq_two_kappa m x v γ

/-- Coefficients of the actual support polynomial, without a squarefree
assumption on the quartic. -/
theorem support_coefficients (m e : ℂ[X]) (he : m = X * e) :
    e.coeff 1 = m.coeff 2 ∧ e.coeff 2 = -(companion m).trace := by
  simp [he, companion_trace, coeff_X_mul]

variable (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)

include hd in
/-- The support polynomial is already its reduced representative. -/
theorem support_representative (e : ℂ[X]) (he : m = X * e) :
    representative m hm (AdjoinRoot.mk m e) = e := by
  change e %ₘ m = e
  exact (modByMonic_eq_self_iff hm).mpr
    (degree_lt_degree (by
      simpa only [hd, (C3RigidityInvertibility.support_polynomial_data m hm hd e he).2]
        using (show (3 : ℕ) < 4 by decide)))

include hm hd in
/-- The cubic coefficient of `e=m/X` is one. -/
theorem support_leading_coefficient (e : ℂ[X]) (he : m = X * e) :
    e.coeff 3 = 1 := by
  simpa only [(C3RigidityInvertibility.support_polynomial_data m hm hd e he).2] using
    (C3RigidityInvertibility.support_polynomial_data m hm hd e he).1.coeff_natDegree

include hd in
/-- Exact power-basis coordinates of the normalized multiplier `γe`. The
linear coordinate is `γh`, and the quadratic coordinate is `-tγ`. -/
theorem support_coordinates (e : ℂ[X]) (he : m = X * e) (γ : ℂ) :
    coordinates m hm (γ • AdjoinRoot.mk m e) =
      ![γ * e.coeff 0, γ * m.coeff 2, -(companion m).trace * γ, γ] := by
  unfold coordinates
  simp only [map_smul, support_representative m hm hd e he,
    AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  simp [funext_iff, Fin.forall_fin_succ, support_leading_coefficient m hm hd e he,
    (support_coefficients m e he).1, (support_coefficients m e he).2, mul_comm]

/-- The coordinate multiplier really is multiplication by `γe` in the
quartic algebra, rather than a new abstract matrix with those coefficients. -/
theorem support_multiplier (e : ℂ[X]) (he : m = X * e) (γ : ℂ) :
    matrix m hm hd (LinearMap.mul ℂ (D m) (γ • AdjoinRoot.mk m e)) =
      C3MultiplierContribution.cubicMultiplier (companion m)
        (γ * e.coeff 0) (γ * m.coeff 2) (-(companion m).trace * γ) γ := by
  have h := C3LeadingBridge.matrix_multiplier m hm hd
    (coordinates m hm (γ • AdjoinRoot.mk m e))
  rw [encode_coordinates m hm hd, support_coordinates m hm hd e he γ] at h
  simpa [Fin.sum_univ_succ, C3MultiplierContribution.cubicMultiplier, add_assoc] using h

/-- The displayed κ is precisely the scalar subtracted from the actual
quotient operator for multiplication by `γe`, on every admissible kernel
vector. This specializes the existing telescope, without a new transport. -/
theorem support_quotient_on_kernel (e : ℂ[X]) (he : m = X * e) (γ : ℂ)
    (ω : AssemblyMatrix) (u x y : AssemblyVector)
    (hu : (krylov (secularMatrix (companion m) ω u) u).det ≠ 0)
    (hy : (ω.mulVec u) ⬝ᵥ y = 0) :
    (quotientOperator (companion m) ω
      (matrix m hm hd (LinearMap.mul ℂ (D m) (γ • AdjoinRoot.mk m e))) u x).mulVec y =
      (C3RigidityMoments.db (companion m) x (ω.mulVec u)
        (-(companion m).trace * γ) γ).mulVec y -
      (γ * (m.coeff 2 * ((ω.mulVec u) ⬝ᵥ x) -
        (companion m).trace * ((ω.mulVec u) ⬝ᵥ (companion m).mulVec x) +
        ((ω.mulVec u) ⬝ᵥ (companion m ^ 2).mulVec x))) • y := by
  simpa only [support_multiplier m hm hd e he γ, kappa_eq_support_formula] using
    C3MultiplierContribution.equation_nine (companion m) ω u x y
      (γ * e.coeff 0) (γ * m.coeff 2) (-(companion m).trace * γ) γ hu hy

end SupportTrace

section RestrictionTrace

open C3RestrictionFrame

/-- The canonical kernel restriction has the full trace when the image lies
in the kernel. This is the trace convention of the terminal assembly. -/
theorem quotient_trace (v : AssemblyVector) (p : Fin 4) (hp : v p ≠ 0)
    (B : AssemblyMatrix) (hB : Matrix.vecMul v B = 0) :
    (quotient v p B).trace = B.trace := by
  rw [quotient, Matrix.trace_mul_comm,
    frame_projection v p hp B hB]

/-- Any restriction removing exactly the ambient forced zero has the same
trace. In particular this accepts the output of `exists_restriction_frame`. -/
theorem trace_of_charpoly_factor (B : AssemblyMatrix)
    (Q : Matrix (Fin 3) (Fin 3) ℂ) (h : B.charpoly = X * Q.charpoly) :
    B.trace = Q.trace := by
  simp only [Matrix.trace_eq_neg_charpoly_coeff, h, Fintype.card_fin,
    Nat.reduceSub, coeff_X_mul]

/-- The exact `htrace` input to the terminal assembly, in arbitrary
restriction coordinates and with the support relation from that assembly. -/
theorem restriction_trace_eq_two_kappa (m : ℂ[X]) (x v : AssemblyVector) (β γ : ℂ)
    (hβ : β = -(γ * (companion m).trace)) (B : Matrix (Fin 3) (Fin 3) ℂ)
    (hB : (C3RigidityMoments.db (companion m) x v β γ).charpoly = X * B.charpoly) :
    B.trace = 2 * C3MultiplierContribution.kappa (companion m) x v
      (γ * m.coeff 2) β γ :=
  (trace_of_charpoly_factor _ B hB).symm.trans
    (db_trace_of_support_relation m x v β γ hβ)

/-- The normalized support trace closes the terminal trace interface with
`s = 0`. Collision, the zero first moment and the existing scalar-shift
identity remain explicit inputs; no orientation or translation is repeated. -/
theorem zero_root_of_support_trace (m : ℂ[X]) (x v : AssemblyVector) (β γ : ℂ)
    (hβ : β = -(γ * (companion m).trace))
    (B T : Matrix (Fin 3) (Fin 3) ℂ) (i j d : Fin 3 → ℂ)
    (hB : (C3RigidityMoments.db (companion m) x v β γ).charpoly = X * B.charpoly)
    (hτ : d ⬝ᵥ i ≠ 0) (hmu : d ⬝ᵥ B.mulVec i = 0)
    (hshift : T + C3MultiplierContribution.kappa (companion m) x v
      (γ * m.coeff 2) β γ • (1 : Matrix (Fin 3) (Fin 3) ℂ) = B + Matrix.vecMulVec j d)
    (hcollision : ∀ c : ℂ, ¬ (B + Matrix.vecMulVec (j + c • i) d).charpoly.Separable) :
    T.charpoly.IsRoot 0 := by
  exact C3DegreeOneAssembly.zero_root_of_trace_and_shift B T i j d
    (C3MultiplierContribution.kappa (companion m) x v (γ * m.coeff 2) β γ) 0 hτ
    (by simpa only [mul_zero] using hmu)
    (by simpa only [add_zero] using restriction_trace_eq_two_kappa m x v β γ hβ B hB)
    hshift hcollision

end RestrictionTrace

end Maxrank444.C3SupportTrace
