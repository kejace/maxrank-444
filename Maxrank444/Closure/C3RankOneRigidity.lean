module

public import Maxrank444.Closure.C3QuotientTransport

/-!
# Helpers for the rank-one rigidity calculation

These lemmas concern §7 of `docs/research/step2_c2c3_proof.md` and audit P5
in `docs/research/step2_audit.md`. They use the actual Krylov interpolator.

Remaining work includes deriving the regular repeated root and (15) from
`PersistentCollision`, constructing the annihilator specializations, evaluating
the §7.1 moments for `D_b`, and completing the compression and invertibility
argument in §7.3. The gap theorem is not discharged in this module.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3RankOneRigidity

open scoped BigOperators
open Step2Closure

/-- A cyclic generator makes the original Krylov matrix invertible. -/
theorem krylov_det (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) : (krylov M x).det ≠ 0 := by
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_col_iff_isUnit.mp hx)).ne_zero

/-- The secular interpolation formula at zero pairing is the canonical multiplier. -/
theorem multiplier_interpolator (M A : AssemblyMatrix) (x : AssemblyVector) :
    krylov M (A.mulVec x) * (krylov M x)⁻¹ = interpolator M 0 x (A.mulVec x) := by
  simp [interpolator, secularMatrix]

/-- The canonical multiplier is explicitly a polynomial of degree at most three. -/
theorem multiplier_polynomial (M A : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) :
    krylov M (A.mulVec x) * (krylov M x)⁻¹ =
      ∑ i : Fin 4, ((krylov M x)⁻¹.mulVec (A.mulVec x)) i • M ^ i.val := by
  simpa [interpolator, secularMatrix] using
    interpolator_polynomial M 0 x (A.mulVec x)
      (by simpa [secularMatrix] using krylov_det M x hx)

/-- The multiplier sends the cyclic generator to `Ax`. -/
theorem multiplier_apply (M A : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) :
    (krylov M (A.mulVec x) * (krylov M x)⁻¹).mulVec x = A.mulVec x := by
  simpa [interpolator, secularMatrix] using
    interpolator_apply M 0 x (A.mulVec x)
      (by simpa [secularMatrix] using krylov_det M x hx)

/-- The multiplier commutes with the original matrix. -/
theorem multiplier_commutes (M A : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) :
    (krylov M (A.mulVec x) * (krylov M x)⁻¹) * M =
      M * (krylov M (A.mulVec x) * (krylov M x)⁻¹) := by
  simpa [interpolator, secularMatrix] using
    interpolator_commutes M 0 x (A.mulVec x)
      (by simpa [secularMatrix] using krylov_det M x hx)

/-- Powers preserve self-adjointness for the bilinear form. -/
theorem power_selfAdjoint (M ω : AssemblyMatrix)
    (hself : ω * M = M.transpose * ω) (n : ℕ) :
    ω * M ^ n = (M ^ n).transpose * ω := by
  simpa only [Matrix.transpose_pow, SemiconjBy] using SemiconjBy.pow_right hself n

/-- Every polynomial multiplier is self-adjoint for the original form. -/
theorem polynomial_selfAdjoint (M ω : AssemblyMatrix) (c : AssemblyVector)
    (hself : ω * M = M.transpose * ω) :
    ω * (∑ i : Fin 4, c i • M ^ i.val) =
      (∑ i : Fin 4, c i • M ^ i.val).transpose * ω := by
  simp only [Matrix.mul_sum, Matrix.transpose_sum, Finset.sum_mul,
    Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul,
    ← power_selfAdjoint M ω hself]

/-- In particular the canonical multiplier is self-adjoint. -/
theorem multiplier_selfAdjoint (M ω A : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) (hself : ω * M = M.transpose * ω) :
    ω * (krylov M (A.mulVec x) * (krylov M x)⁻¹) =
      (krylov M (A.mulVec x) * (krylov M x)⁻¹).transpose * ω := by
  simpa only [← multiplier_polynomial M A x hx] using
    polynomial_selfAdjoint M ω ((krylov M x)⁻¹.mulVec (A.mulVec x)) hself

/-- The canonical difference kills the cyclic generator. -/
theorem difference_apply (M A : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) : (cyclicDifference M A x).mulVec x = 0 := by
  simp only [cyclicDifference, Matrix.sub_mulVec, multiplier_apply M A x hx, sub_self]

/-- Subtracting the canonical multiplier leaves the skew form unchanged. -/
theorem difference_skew (M ω A : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) (hself : ω * M = M.transpose * ω) :
    assemblySkewFor ω (cyclicDifference M A x) = assemblySkewFor ω A := by
  simp only [cyclicDifference, assemblySkewFor, Matrix.mul_sub, Matrix.transpose_sub,
    Matrix.sub_mul, ← multiplier_selfAdjoint M ω A x hx hself, sub_sub_sub_cancel_right]

/-- Once the multiplier is affine, the original rank-one difference gives the
required exceptional family without any further spectral argument. -/
theorem affine_conclusion (M A : AssemblyMatrix) (x : AssemblyVector)
    (hG : (cyclicDifference M A x).rank = 1) (α β : ℂ)
    (hL : krylov M (A.mulVec x) * (krylov M x)⁻¹ = α • (1 : AssemblyMatrix) + β • M) :
    ∃ a b : ℂ, (A - a • (1 : AssemblyMatrix) - b • M).rank = 1 := by
  exact ⟨α, β, by simpa only [cyclicDifference, hL, sub_add_eq_sub_sub] using hG⟩

/-- Compare polynomial coefficients before substituting the Krylov inverse. -/
theorem polynomial_affine (M : AssemblyMatrix) (c : AssemblyVector)
    (h₂ : c 2 = 0) (h₃ : c 3 = 0) :
    (∑ i : Fin 4, c i • M ^ i.val) = c 0 • (1 : AssemblyMatrix) + c 1 • M := by
  simp [Fin.sum_univ_succ, h₂, h₃]

/-- Killing the two higher Krylov coefficients makes the canonical multiplier affine. -/
theorem multiplier_affine_of_higher_coefficients (M A : AssemblyMatrix)
    (x : AssemblyVector) (hx : AssemblyCyclicVector M x)
    (h₂ : ((krylov M x)⁻¹.mulVec (A.mulVec x)) 2 = 0)
    (h₃ : ((krylov M x)⁻¹.mulVec (A.mulVec x)) 3 = 0) :
    krylov M (A.mulVec x) * (krylov M x)⁻¹ =
      ((krylov M x)⁻¹.mulVec (A.mulVec x)) 0 • (1 : AssemblyMatrix) +
        ((krylov M x)⁻¹.mulVec (A.mulVec x)) 1 • M := by
  exact (multiplier_polynomial M A x hx).trans
    (polynomial_affine M ((krylov M x)⁻¹.mulVec (A.mulVec x)) h₂ h₃)

/-- The coefficient eliminations have exactly the rank-one conclusion required
by the rigidity interface once they apply to the canonical multiplier. -/
theorem affine_conclusion_of_higher_coefficients (M A : AssemblyMatrix)
    (x : AssemblyVector) (hx : AssemblyCyclicVector M x)
    (hG : (cyclicDifference M A x).rank = 1)
    (h₂ : ((krylov M x)⁻¹.mulVec (A.mulVec x)) 2 = 0)
    (h₃ : ((krylov M x)⁻¹.mulVec (A.mulVec x)) 3 = 0) :
    ∃ α β : ℂ, (A - α • (1 : AssemblyMatrix) - β • M).rank = 1 := by
  exact affine_conclusion M A x hG _ _
    (multiplier_affine_of_higher_coefficients M A x hx h₂ h₃)

/-- The other kernel identity is the precise bilinear orthogonality needed
when factoring the canonical rank-one difference. -/
theorem difference_left_kernel (M ω A : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) (hself : ω * M = M.transpose * ω)
    (hkernel : (assemblySkewFor ω A).mulVec x = 0) :
    Matrix.vecMul (ω.mulVec x) (cyclicDifference M A x) = 0 := by
  simpa only [assemblySkewFor, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
    difference_apply M A x hx, Matrix.mulVec_zero, zero_sub, neg_eq_zero,
    Matrix.mulVec_transpose] using
    (show (assemblySkewFor ω (cyclicDifference M A x)).mulVec x = 0 by
      simpa only [difference_skew M ω A x hx hself] using hkernel)

section Adjugate

open Polynomial

variable {K : Type*} [CommRing K]

/-- The rank-one determinant identity on the quotient three-space, with no
invertibility hypothesis. This supplies the coefficient before applying P5. -/
theorem det_sub_outer (X : Matrix (Fin 3) (Fin 3) K) (i d : Fin 3 → K) :
    (X - Matrix.vecMulVec i d).det = X.det - d ⬝ᵥ X.adjugate.mulVec i := by
  simp [Matrix.det_fin_three, Matrix.adjugate_fin_three, Matrix.mulVec,
    dotProduct, Fin.sum_univ_succ, Matrix.vecMulVec]
  ring

/-- Equation (12), including audit P5: the coefficient of the parameter `c`
is independent of the fixed rank-one summand `j d*`. -/
theorem det_outer_parameter (X : Matrix (Fin 3) (Fin 3) K)
    (i j d : Fin 3 → K) (c : K) :
    (X - Matrix.vecMulVec (j + c • i) d).det =
      (X - Matrix.vecMulVec j d).det - c * (d ⬝ᵥ X.adjugate.mulVec i) := by
  simpa only [Matrix.add_vecMulVec, sub_add_eq_sub_sub, Matrix.mulVec_smul,
    dotProduct_smul, smul_eq_mul, step2_adjugate_rank_one] using
    det_sub_outer (X - Matrix.vecMulVec j d) (c • i) d

/-- The polynomial in equation (12), in any coordinates on the quotient. -/
def adjugatePolynomial (D : Matrix (Fin 3) (Fin 3) K) (i d : Fin 3 → K) : K[X] :=
  (fun k ↦ Polynomial.C (d k)) ⬝ᵥ
    D.charmatrix.adjugate.mulVec (fun k ↦ Polynomial.C (i k))

/-- Characteristic matrices transport an outer product entry by entry. -/
theorem charmatrix_outer (D : Matrix (Fin 3) (Fin 3) K) (j d : Fin 3 → K) :
    (D + Matrix.vecMulVec j d).charmatrix =
      D.charmatrix - Matrix.vecMulVec (fun k ↦ Polynomial.C (j k))
        (fun k ↦ Polynomial.C (d k)) := by
  refine Matrix.ext (fun r s ↦ ?_)
  simp only [Matrix.charmatrix_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.vecMulVec_apply, map_add, map_mul, sub_add_eq_sub_sub]

/-- The actual characteristic polynomial is affine in the rank-one parameter,
and its linear coefficient is exactly equation (12). -/
theorem charpoly_outer_parameter (D : Matrix (Fin 3) (Fin 3) K)
    (i j d : Fin 3 → K) (c : K) :
    (D + Matrix.vecMulVec (j + c • i) d).charpoly =
      (D + Matrix.vecMulVec j d).charpoly - C c * adjugatePolynomial D i d := by
  simpa only [Matrix.charpoly, charmatrix_outer, adjugatePolynomial,
    Pi.add_def, Pi.smul_def, smul_eq_mul, map_add, map_mul] using
    det_outer_parameter D.charmatrix (fun k ↦ C (i k)) (fun k ↦ C (j k))
      (fun k ↦ C (d k)) (C c)

/-- The three coefficients of (12), written without denominators. -/
theorem adjugatePolynomial_eq (D : Matrix (Fin 3) (Fin 3) K) (i d : Fin 3 → K) :
    adjugatePolynomial D i d =
      C (d ⬝ᵥ i) * X ^ 2 +
        C (d ⬝ᵥ D.mulVec i - D.trace * (d ⬝ᵥ i)) * X +
        C (d ⬝ᵥ D.adjugate.mulVec i) := by
  simp [adjugatePolynomial, Matrix.adjugate_fin_three, Matrix.mulVec,
    dotProduct, Fin.sum_univ_succ, Matrix.trace, Matrix.diag,
    map_add, map_sub, map_neg, map_mul]
  ring

end Adjugate

section Moments

open Polynomial

variable {K : Type*} [CommRing K]

/-- Two members with a common squared factor force that factor into (12). -/
theorem common_factor_dvd_adjugatePolynomial
    (D : Matrix (Fin 3) (Fin 3) K) (i j d : Fin 3 → K) (p : K[X])
    (h₀ : p ∣ (D + Matrix.vecMulVec j d).charpoly)
    (h₁ : p ∣ (D + Matrix.vecMulVec (j + (1 : K) • i) d).charpoly) :
    p ∣ adjugatePolynomial D i d := by
  simpa only [charpoly_outer_parameter, map_one, one_mul, sub_sub_cancel] using dvd_sub h₀ h₁

/-- The leading coefficient vanishes exactly when the row and column pair to zero. -/
theorem adjugatePolynomial_coeff_two (D : Matrix (Fin 3) (Fin 3) K) (i d : Fin 3 → K) :
    (adjugatePolynomial D i d).coeff 2 = d ⬝ᵥ i := by
  simp [adjugatePolynomial_eq]

theorem adjugatePolynomial_coeff_one (D : Matrix (Fin 3) (Fin 3) K) (i d : Fin 3 → K) :
    (adjugatePolynomial D i d).coeff 1 = d ⬝ᵥ D.mulVec i - D.trace * (d ⬝ᵥ i) := by
  simp [adjugatePolynomial_eq]

theorem adjugatePolynomial_coeff_zero (D : Matrix (Fin 3) (Fin 3) K) (i d : Fin 3 → K) :
    (adjugatePolynomial D i d).coeff 0 = d ⬝ᵥ D.adjugate.mulVec i := by
  simp [adjugatePolynomial_eq]

/-- The scalar Cayley--Hamilton identity needed for the second moment in §7.1. -/
theorem adjugate_moment (D : Matrix (Fin 3) (Fin 3) K) (i d : Fin 3 → K) :
    d ⬝ᵥ D.adjugate.mulVec i = d ⬝ᵥ (D ^ 2).mulVec i -
      D.trace * (d ⬝ᵥ D.mulVec i) + D.adjugate.trace * (d ⬝ᵥ i) := by
  simp [Matrix.adjugate_fin_three, Matrix.mulVec, Matrix.mul_apply, pow_two,
    dotProduct, Fin.sum_univ_succ, Matrix.trace, Matrix.diag]
  ring

end Moments

section ZeroIdeal

open Polynomial

variable {K : Type*} [Field K]

/-- In the `g=0` case the coefficient polynomial has degree at most one. -/
theorem adjugatePolynomial_natDegree_le_one (D : Matrix (Fin 3) (Fin 3) K)
    (i d : Fin 3 → K) (hτ : d ⬝ᵥ i = 0) :
    (adjugatePolynomial D i d).natDegree ≤ 1 := by
  simpa [adjugatePolynomial_eq, hτ] using
    natDegree_C_mul_X_pow_le (d ⬝ᵥ D.mulVec i) 1

/-- A squared linear divisor therefore forces (12) to vanish, including when
the repeated root is zero. -/
theorem adjugatePolynomial_zero_of_square_dvd (D : Matrix (Fin 3) (Fin 3) K)
    (i d : Fin 3 → K) (hτ : d ⬝ᵥ i = 0) (ρ : K)
    (hdiv : (X - C ρ) ^ 2 ∣ adjugatePolynomial D i d) :
    adjugatePolynomial D i d = 0 := by
  exact eq_zero_of_dvd_of_natDegree_lt hdiv
    ((adjugatePolynomial_natDegree_le_one D i d hτ).trans_lt
      (by simp [natDegree_pow]))

/-- Vanishing of (12) gives precisely the first two moments used in §7.1. -/
theorem moments_of_adjugatePolynomial_zero (D : Matrix (Fin 3) (Fin 3) K)
    (i d : Fin 3 → K) (hτ : d ⬝ᵥ i = 0) (hz : adjugatePolynomial D i d = 0) :
    d ⬝ᵥ D.mulVec i = 0 ∧ d ⬝ᵥ (D ^ 2).mulVec i = 0 := by
  have h₁ : d ⬝ᵥ D.mulVec i = 0 := by
    simpa only [adjugatePolynomial_coeff_one, hτ, mul_zero, sub_zero, coeff_zero] using
      congrArg (fun p : K[X] ↦ p.coeff 1) hz
  have h₀ : d ⬝ᵥ D.adjugate.mulVec i = 0 := by
    simpa only [adjugatePolynomial_coeff_zero, coeff_zero] using
      congrArg (fun p : K[X] ↦ p.coeff 0) hz
  exact ⟨h₁, by simpa only [h₀, h₁, hτ, mul_zero, sub_zero, add_zero] using
    (adjugate_moment D i d).symm⟩

/-- In the zero-ideal case, two members with the same repeated root suffice
for the moment conclusion. This also treats a repeated root at zero. -/
theorem moments_of_common_square (D : Matrix (Fin 3) (Fin 3) K)
    (i j d : Fin 3 → K) (hτ : d ⬝ᵥ i = 0) (ρ : K)
    (h₀ : (X - C ρ) ^ 2 ∣ (D + Matrix.vecMulVec j d).charpoly)
    (h₁ : (X - C ρ) ^ 2 ∣ (D + Matrix.vecMulVec (j + (1 : K) • i) d).charpoly) :
    d ⬝ᵥ D.mulVec i = 0 ∧ d ⬝ᵥ (D ^ 2).mulVec i = 0 := by
  exact moments_of_adjugatePolynomial_zero D i d hτ
    (adjugatePolynomial_zero_of_square_dvd D i d hτ ρ
      (common_factor_dvd_adjugatePolynomial D i j d _ h₀ h₁))

end ZeroIdeal

section Residues

open Polynomial

variable {K : Type*} [Field K]

theorem linear_natDegree (a b : K) : (C a + C b * X : K[X]).natDegree ≤ 1 := by
  simpa using natDegree_C_mul_X_pow_le b 1

theorem quadratic_natDegree (a b c : K) :
    (C a + C b * X + C c * X ^ 2 : K[X]).natDegree ≤ 2 := by
  exact natDegree_add_le_of_degree_le
    ((linear_natDegree a b).trans (by omega)) (natDegree_C_mul_X_pow_le c 2)

/-- A linear representative cannot vanish modulo a polynomial of degree at
least two unless both coefficients vanish. No squarefreeness is required. -/
theorem linear_residue_coefficients (q : K[X]) (hq : 2 ≤ q.natDegree) (a b : K)
    (h : AdjoinRoot.mk q (C a + C b * X) = 0) : a = 0 ∧ b = 0 :=
  let hz : (C a + C b * X : K[X]) = 0 :=
    eq_zero_of_dvd_of_natDegree_lt (AdjoinRoot.mk_eq_zero.mp h)
      ((linear_natDegree a b).trans_lt (by omega))
  ⟨by simpa using congrArg (fun p : K[X] ↦ p.coeff 0) hz,
   by simpa using congrArg (fun p : K[X] ↦ p.coeff 1) hz⟩

/-- The analogous fact for the cubic quotient in §7.2. -/
theorem quadratic_residue_coefficients (q : K[X]) (hq : 3 ≤ q.natDegree) (a b c : K)
    (h : AdjoinRoot.mk q (C a + C b * X + C c * X ^ 2) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 :=
  let hz : (C a + C b * X + C c * X ^ 2 : K[X]) = 0 :=
    eq_zero_of_dvd_of_natDegree_lt (AdjoinRoot.mk_eq_zero.mp h)
      ((quadratic_natDegree a b c).trans_lt (by omega))
  ⟨by simpa using congrArg (fun p : K[X] ↦ p.coeff 0) hz,
   by simpa using congrArg (fun p : K[X] ↦ p.coeff 1) hz,
   by simpa using congrArg (fun p : K[X] ↦ p.coeff 2) hz⟩

/-- Audit P6: the two annihilator specializations of (15) force first `γ=0`
and then `β=0` in the quadratic quotient. These are the terminal reductions;
the existence of the two annihilator vectors is a separate step. -/
theorem quadratic_annihilator_reduction (q : K[X]) (hq : q.natDegree = 2)
    (l₁ l₂ β γ : K)
    (h₁ : AdjoinRoot.mk q (C l₁ + C γ * X) = 0)
    (h₂ : AdjoinRoot.mk q (C l₂ + C β * X + C γ * X ^ 2) = 0) :
    β = 0 ∧ γ = 0 :=
  let hγ : γ = 0 := (linear_residue_coefficients q (by omega) l₁ γ h₁).2
  ⟨(linear_residue_coefficients q (by omega) l₂ β
      (by simpa only [hγ, C_0, zero_mul, add_zero] using h₂)).2, hγ⟩

/-- At a generator of the one-dimensional annihilator, (15) in the cubic
quotient has nonzero `σ`, so comparison of its quadratic and linear terms
eliminates the two higher multiplier coefficients. -/
theorem cubic_annihilator_reduction (q : K[X]) (hq : q.natDegree = 3)
    (l β γ σ σ₁ : K) (hσ : σ ≠ 0)
    (h : AdjoinRoot.mk q (C l + C (β * σ + γ * σ₁) * X + C (γ * σ) * X ^ 2) = 0) :
    β = 0 ∧ γ = 0 :=
  let hc := quadratic_residue_coefficients q (by omega) l (β * σ + γ * σ₁) (γ * σ) h
  let hγ : γ = 0 := (mul_eq_zero.mp hc.2.2).resolve_right hσ
  ⟨(mul_eq_zero.mp (by simpa only [hγ, zero_mul, add_zero] using hc.2.1)).resolve_right hσ,
    hγ⟩

end Residues

section CyclicAlgebra

open Polynomial UpperBound.Step2Cyclic

variable {K : Type*} [Field K]

/-- The pairing is linear also in its first argument. -/
theorem pairing_sub_smul (m : K[X]) (hm : m.Monic) (a b w : D m) (c : K) :
    pairing m hm (a - c • b) w = pairing m hm a w - c * pairing m hm b w := by
  simp [pairing, sub_mul]

/-- The linear forms represented by a unit inverse and a nonunit cannot be
proportional. This is the nonconstancy argument at the end of §7.3, before
restricting to the admissible open set. -/
theorem inverse_pairing_not_proportional (m : K[X]) (hm : m.Monic)
    (hd : m.natDegree = 4) (x : (D m)ˣ) (e : D m) (he : ¬ IsUnit e) :
    ¬ ∃ c : K, ∀ u : D m, pairing m hm x.inv u = c * pairing m hm e u :=
  fun ⟨c, hc⟩ ↦
    let heq : x.inv = c • e := sub_eq_zero.mp
      (pairing_nondegenerate m hm hd (x.inv - c • e)
        (fun u ↦ by rw [pairing_sub_smul, hc u, sub_self]))
    let hu : IsUnit (algebraMap K (D m) c * e) :=
      by simpa only [← Algebra.smul_def, ← heq, Units.inv_eq_val_inv] using (x⁻¹).isUnit
    he (isUnit_of_mul_isUnit_right hu)

/-- For the full ideal `gD=D`, equation (15) has degree at most two on its
right side. Perfectness of the top-coefficient pairing therefore kills `r`. -/
theorem full_ideal_r_zero (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (r : D m) (l σ σ₁ : D m → K) (β γ : K)
    (h : ∀ u : D m, r * u = encode m ![l u, β * σ u + γ * σ₁ u, γ * σ u, 0]) :
    r = 0 := by
  exact pairing_nondegenerate m hm hd r (fun u ↦ by
    simp [pairing, h u, φ_encode m hm hd])

/-- The terminal coefficient comparison for `dim(gD)=4`, using the actual
quartic quotient algebra rather than a model with a separable modulus. -/
theorem full_ideal_reduction (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (r : D m) (l σ σ₁ : D m → K) (β γ : K)
    (h : ∀ u : D m, r * u = encode m ![l u, β * σ u + γ * σ₁ u, γ * σ u, 0])
    (v : D m) (hσ : σ v ≠ 0) : β = 0 ∧ γ = 0 :=
  let hr := full_ideal_r_zero m hm hd r l σ σ₁ β γ h
  let hc : (![l v, β * σ v + γ * σ₁ v, γ * σ v, 0] : Vec K) = 0 :=
    encode_injective m hm hd
      (by simpa only [encode_zero, hr, zero_mul] using (h v).symm)
  let hγ : γ = 0 := (mul_eq_zero.mp
    (show γ * σ v = 0 by simpa using congrFun hc (2 : Fin 4))).resolve_right hσ
  ⟨(mul_eq_zero.mp
      (by simpa [hγ] using congrFun hc (1 : Fin 4))).resolve_right hσ, hγ⟩

end CyclicAlgebra

end Maxrank444.C3RankOneRigidity
