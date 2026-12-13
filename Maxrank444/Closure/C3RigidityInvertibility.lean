module

public import Maxrank444.Closure.C3RankOneRigidity

/-!
# The terminal invertibility calculation in rank-one rigidity

The degree-one orientation in §7.3 of `docs/research/step2_c2c3_proof.md`.
All pairings are bilinear; the transpose orientation is handled separately.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3RigidityInvertibility

open scoped BigOperators
open Step2Closure

section RankOneUpdate

variable {K : Type*} [Field K]

/-- The determinant on the complementary three-space, including its sign. -/
theorem scalar_outer_det (c : K) (v d : Fin 3 → K) :
    (c • (1 : Matrix (Fin 3) (Fin 3) K) + Matrix.vecMulVec v d).det =
      c ^ 2 * (c + d ⬝ᵥ v) := by
  simp [Matrix.det_fin_three, Matrix.vecMulVec, dotProduct, Fin.sum_univ_succ]
  ring

/-- The two explicit nonvanishings are exactly the rank-one determinant test. -/
theorem scalar_outer_det_ne_zero (c : K) (v d : Fin 3 → K)
    (hc : c ≠ 0) (hv : c + d ⬝ᵥ v ≠ 0) :
    (c • (1 : Matrix (Fin 3) (Fin 3) K) + Matrix.vecMulVec v d).det ≠ 0 := by
  rw [scalar_outer_det]
  exact mul_ne_zero (pow_ne_zero _ hc) hv

variable {n : ℕ}

/-- The coordinate-free kernel calculation behind the same determinant test. -/
theorem scalar_outer_kernel (c : K) (v d y : Fin n → K)
    (hc : c ≠ 0) (hv : c + d ⬝ᵥ v ≠ 0)
    (hy : c • y + (d ⬝ᵥ y) • v = 0) : y = 0 := by
  have hd : d ⬝ᵥ y = 0 := by
    have h := congrArg (fun z ↦ d ⬝ᵥ z) hy
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_zero] at h
    exact (mul_eq_zero.mp (show (c + d ⬝ᵥ v) * (d ⬝ᵥ y) = 0 by
      linear_combination h)).resolve_left hv
  simpa only [hd, zero_smul, add_zero, smul_eq_zero, hc, false_or] using hy

/-- The parenthesis in §7.3 has kernel precisely the distinguished line.
The functional `r` is evaluation at the supporting eigenvalue. -/
theorem terminal_parenthesis_kernel (x v d r y : Fin n → K) (γ : K)
    (hγ : γ ≠ 0) (hx : r ⬝ᵥ x ≠ 0) (hdx : d ⬝ᵥ x = 0)
    (hupdate : -γ * (r ⬝ᵥ x) + d ⬝ᵥ v ≠ 0)
    (hy : (γ • (Matrix.vecMulVec x r - (r ⬝ᵥ x) • 1) +
      Matrix.vecMulVec v d).mulVec y = 0) :
    y = ((r ⬝ᵥ y) / (r ⬝ᵥ x)) • x := by
  have heq : γ • ((r ⬝ᵥ y) • x - (r ⬝ᵥ x) • y) + (d ⬝ᵥ y) • v = 0 := by
    simpa only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
      Matrix.vecMulVec_mulVec, op_smul_eq_smul, Matrix.one_mulVec] using hy
  have hdy : d ⬝ᵥ y = 0 := by
    have hh := congrArg (fun z ↦ d ⬝ᵥ z) heq
    simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      hdx, mul_zero, zero_sub, dotProduct_zero] at hh
    exact (mul_eq_zero.mp (show (-γ * (r ⬝ᵥ x) + d ⬝ᵥ v) * (d ⬝ᵥ y) = 0 by
      linear_combination hh)).resolve_left hupdate
  have hline : (r ⬝ᵥ y) • x = (r ⬝ᵥ x) • y := by
    simpa only [hdy, zero_smul, add_zero, smul_eq_zero, hγ, false_or,
      sub_eq_zero] using heq
  rw [div_eq_inv_mul, ← smul_smul]
  exact (eq_inv_smul_iff₀ hx).mpr hline.symm

end RankOneUpdate

section CyclicMoment

open Polynomial UpperBound.Step2Cyclic

variable {K : Type*} [Field K]
variable (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)

include hd

/-- The ordinary product certificate in (8) gives the quotient identity
before applying the Frobenius functional. -/
theorem product_certificate_quotient (x : (D m)ˣ) (a d : D m) (k : K)
    (hp : representative m hm (x.val * a) * representative m hm (x.val * d) =
      m * C k) :
    Q m hm (x.val * d) a - d * Q m hm x.val a = k • x.inv := by
  have hz : (x.val * a) * (x.val * d) = 0 := by
    have h := congrArg (AdjoinRoot.mk m) hp
    simpa only [map_mul, mk_representative m hm, AdjoinRoot.mk_self, zero_mul] using h
  have had : a * d = 0 := by
    calc
      a * d = x.inv * (x.inv * ((x.val * a) * (x.val * d))) := by
        simp [mul_assoc, mul_left_comm]
      _ = 0 := by rw [hz, mul_zero, mul_zero]
  have hq : Q m hm (x.val * a) (x.val * d) = k • (1 : D m) := by
    simp only [Q, hp, mul_divByMonic_cancel_left _ hm]
    rw [AdjoinRoot.mk_C]
    exact Algebra.algebraMap_eq_smul_one k
  have hc := Q_cocycle m hm hd x.val a (x.val * d)
  have hz' : a * (x.val * d) = 0 := by rw [mul_left_comm, had, mul_zero]
  simp only [hz', Q, map_zero, mul_zero, zero_divByMonic, add_zero] at hc
  change x.val * Q m hm a (x.val * d) =
    Q m hm x.val a * (x.val * d) + Q m hm (x.val * a) (x.val * d) at hc
  rw [hq, Q_symm m hm a (x.val * d)] at hc
  have hmul : x.val * (Q m hm (x.val * d) a - d * Q m hm x.val a) =
      k • (1 : D m) := by linear_combination hc
  have h := congrArg (fun z : D m ↦ x.inv * z) hmul
  simpa [mul_sub, mul_assoc, mul_smul_comm] using h

/-- Equation (8), from an exact ordinary-polynomial product certificate.
It holds for the genuine eigenvector-free interpolation formula (4). -/
theorem product_certificate_moment (x : (D m)ˣ) (a d u f : D m) (k : K)
    (hp : representative m hm (x.val * a) * representative m hm (x.val * d) =
      m * C k) :
    pairing m hm d (J m hm u f x.val a) = k * pairing m hm x.inv u := by
  have hq := product_certificate_quotient m hm hd x a d k hp
  have hz : (x.val * a) * (x.val * d) = 0 := by
    have h := congrArg (AdjoinRoot.mk m) hp
    simpa only [map_mul, mk_representative m hm, AdjoinRoot.mk_self, zero_mul] using h
  have had : a * d = 0 := by
    calc
      a * d = x.inv * (x.inv * ((x.val * a) * (x.val * d))) := by
        simp [mul_assoc, mul_left_comm]
      _ = 0 := by rw [hz, mul_zero, mul_zero]
  have hprod : d * J m hm u f x.val a =
      (x.val * d) * Q m hm u a - u * (d * Q m hm x.val a) := by
    dsimp [J]
    linear_combination (f * x.val + Q m hm u x.val) * had
  rw [pairing, hprod, map_sub, quotient_pairing m hm hd (x.val * d) u a,
    ← map_sub, ← mul_sub, hq]
  simp [pairing, mul_comm]

/-- Multiplication by `z` does not reduce a representative of degree at most two. -/
theorem representative_root_mul (a : D m)
    (ha : (representative m hm a).natDegree ≤ 2) :
    representative m hm (AdjoinRoot.root m * a) = X * representative m hm a := by
  calc
    representative m hm (AdjoinRoot.root m * a) =
        representative m hm (AdjoinRoot.mk m (X * representative m hm a)) := by
      apply congrArg (representative m hm)
      rw [map_mul, AdjoinRoot.mk_X, mk_representative m hm]
    _ = X * representative m hm a := by
      apply (modByMonic_eq_self_iff hm).mpr
      rw [degree_eq_natDegree hm.ne_zero, hd]
      have hn : (X * representative m hm a).natDegree < 4 := by
        have h := natDegree_mul_le (p := (X : K[X])) (q := representative m hm a)
        simp only [natDegree_X] at h
        omega
      exact degree_le_natDegree.trans_lt (by exact_mod_cast hn)

/-- The degree-one orientation supplies exactly the moment used in §7.3.
The input is an equality in the ordinary polynomial ring, not merely modulo `m`. -/
theorem degree_one_orientation_moment (x : (D m)ˣ) (a d u f : D m)
    (e : K[X]) (k : K) (he : m = X * e)
    (ha : (representative m hm (x.val * a)).natDegree ≤ 1)
    (hp : representative m hm (x.val * a) * representative m hm (x.val * d) =
      e * C k)
    (hxa : pairing m hm x.val a = 0) (hdx : pairing m hm d x.val = 0) :
    pairing m hm d (Lz m (J m hm u f x.val a)) =
      k * pairing m hm x.inv u := by
  have hpa : representative m hm (x.val * Lz m a) =
      X * representative m hm (x.val * a) := by
    rw [show x.val * Lz m a = AdjoinRoot.root m * (x.val * a) by
      dsimp [Lz]; ring]
    exact representative_root_mul m hm hd _ (by omega)
  have hmom := product_certificate_moment m hm hd x (Lz m a) d u f k
    (by rw [hpa, mul_assoc, hp, he, mul_assoc])
  have hc := congrArg (pairing m hm d) (J_commutator m hm hd u f x.val a)
  rw [hxa, zero_smul, zero_sub] at hc
  simp only [pairing, mul_sub, map_sub, mul_neg, map_neg, mul_smul_comm,
    map_smul, smul_eq_mul] at hc
  change pairing m hm d (Lz m (J m hm u f x.val a)) -
    pairing m hm d (J m hm u f x.val (Lz m a)) =
      -(pairing m hm u a * pairing m hm d x.val) at hc
  rw [hdx, mul_zero, neg_zero, sub_eq_zero] at hc
  exact hc.trans hmom

end CyclicMoment

section ActualInterpolators

/-- All actual interpolation operators are polynomials in the same secular matrix. -/
theorem actual_interpolators_commute (M ω : AssemblyMatrix) (u y z : AssemblyVector)
    (hu : (krylov (secularMatrix M ω u) u).det ≠ 0) :
    interpolator M ω u y * interpolator M ω u z =
      interpolator M ω u z * interpolator M ω u y := by
  rw [interpolator_polynomial M ω u y hu]
  simp only [Finset.sum_mul, Matrix.mul_sum, smul_mul_assoc, mul_smul_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun B : AssemblyMatrix ↦
    ((krylov (secularMatrix M ω u) u)⁻¹.mulVec y) i • B)
      (SemiconjBy.pow_right (interpolator_commutes M ω u z hu) i.val).symm

/-- Symmetry in the two interpolated vectors, without choosing eigenvectors. -/
theorem actual_interpolators_swap (M ω : AssemblyMatrix) (u y z : AssemblyVector)
    (hu : (krylov (secularMatrix M ω u) u).det ≠ 0) :
    (interpolator M ω u y).mulVec z = (interpolator M ω u z).mulVec y := by
  calc
    (interpolator M ω u y).mulVec z =
        (interpolator M ω u y * interpolator M ω u z).mulVec u := by
      rw [← Matrix.mulVec_mulVec, interpolator_apply M ω u z hu]
    _ = (interpolator M ω u z * interpolator M ω u y).mulVec u := by
      rw [actual_interpolators_commute M ω u y z hu]
    _ = (interpolator M ω u z).mulVec y := by
      rw [← Matrix.mulVec_mulVec, interpolator_apply M ω u y hu]

/-- At the translated supporting root, `F J_e = -u(0) I`. -/
theorem support_interpolator_product (M ω : AssemblyMatrix) (u e : AssemblyVector)
    (hu : (krylov (secularMatrix M ω u) u).det ≠ 0) (he : M.mulVec e = 0) :
    secularMatrix M ω u * interpolator M ω u e =
      (-((ω.mulVec u) ⬝ᵥ e)) • (1 : AssemblyMatrix) := by
  have hFe : (secularMatrix M ω u).mulVec e = -((ω.mulVec u) ⬝ᵥ e) • u := by
    simp only [secularMatrix, Matrix.sub_mulVec, he, Matrix.vecMulVec_mulVec,
      op_smul_eq_smul, zero_sub, neg_smul]
  rw [← interpolator_secular, hFe, interpolator_smul, interpolator_base M ω u hu]

/-- The inverse in the terminal factorization is explicit and uses the actual Krylov operator. -/
theorem support_interpolator_inverse (M ω : AssemblyMatrix) (u e : AssemblyVector)
    (hu : (krylov (secularMatrix M ω u) u).det ≠ 0) (he : M.mulVec e = 0)
    (heU : (ω.mulVec u) ⬝ᵥ e ≠ 0) :
    (interpolator M ω u e)⁻¹ =
      (-((ω.mulVec u) ⬝ᵥ e)⁻¹) • secularMatrix M ω u := by
  apply Matrix.inv_eq_left_inv
  rw [smul_mul_assoc, support_interpolator_product M ω u e hu he, smul_smul]
  simp [heU]

theorem support_interpolator_det (M ω : AssemblyMatrix) (u e : AssemblyVector)
    (hu : (krylov (secularMatrix M ω u) u).det ≠ 0) (he : M.mulVec e = 0)
    (heU : (ω.mulVec u) ⬝ᵥ e ≠ 0) : (interpolator M ω u e).det ≠ 0 := by
  apply Matrix.det_ne_zero_of_left_inverse
    (show (-((ω.mulVec u) ⬝ᵥ e)⁻¹ • secularMatrix M ω u) *
      interpolator M ω u e = 1 by
      rw [smul_mul_assoc, support_interpolator_product M ω u e hu he, smul_smul]
      simp [heU])

theorem secular_selfAdjoint (M ω : AssemblyMatrix) (u : AssemblyVector)
    (hω : ω.transpose = ω) (hM : ω * M = M.transpose * ω) :
    ω * secularMatrix M ω u = (secularMatrix M ω u).transpose * ω := by
  have hv : Matrix.vecMul u ω = ω.mulVec u := by
    rw [← Matrix.mulVec_transpose, hω]
  simp only [secularMatrix, Matrix.mul_sub, Matrix.transpose_sub,
    Matrix.sub_mul, Matrix.mul_vecMulVec, Matrix.transpose_vecMulVec,
    Matrix.vecMulVec_mul, hv, hM]

theorem actual_interpolator_selfAdjoint (M ω : AssemblyMatrix) (u x : AssemblyVector)
    (hω : ω.transpose = ω) (hM : ω * M = M.transpose * ω)
    (hu : (krylov (secularMatrix M ω u) u).det ≠ 0) :
    ω * interpolator M ω u x = (interpolator M ω u x).transpose * ω := by
  rw [interpolator_polynomial M ω u x hu]
  exact C3RankOneRigidity.polynomial_selfAdjoint _ _ _ (secular_selfAdjoint M ω u hω hM)

/-- `u* J_x = x*`, using the symmetric bilinear form and actual normalization. -/
theorem actual_interpolator_pairing (M ω : AssemblyMatrix) (u x a : AssemblyVector)
    (hω : ω.transpose = ω) (hM : ω * M = M.transpose * ω)
    (hu : (krylov (secularMatrix M ω u) u).det ≠ 0) :
    (ω.mulVec u) ⬝ᵥ (interpolator M ω u x).mulVec a = (ω.mulVec x) ⬝ᵥ a := by
  have hrow : Matrix.vecMul (ω.mulVec u) (interpolator M ω u x) = ω.mulVec x := by
    rw [← Matrix.mulVec_transpose]
    have h := congrArg (fun B : AssemblyMatrix ↦ B.mulVec u)
      (actual_interpolator_selfAdjoint M ω u x hω hM hu)
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      interpolator_apply M ω u x hu] at h
    exact h.symm
  rw [Matrix.dotProduct_mulVec, hrow]

/-- The inverse pairing in the last paragraph of §7.3. The correction from
`F = M - u u*` vanishes by `x* a = 0`. -/
theorem inverse_interpolator_moment (M ω : AssemblyMatrix) (u x a e d : AssemblyVector)
    (hω : ω.transpose = ω) (hM : ω * M = M.transpose * ω)
    (hu : (krylov (secularMatrix M ω u) u).det ≠ 0) (he : M.mulVec e = 0)
    (heU : (ω.mulVec u) ⬝ᵥ e ≠ 0) (hxa : (ω.mulVec x) ⬝ᵥ a = 0) :
    d ⬝ᵥ (interpolator M ω u e)⁻¹.mulVec ((interpolator M ω u x).mulVec a) =
      -(d ⬝ᵥ M.mulVec ((interpolator M ω u x).mulVec a)) / ((ω.mulVec u) ⬝ᵥ e) := by
  rw [support_interpolator_inverse M ω u e hu he heU]
  simp only [Matrix.smul_mulVec, secularMatrix, Matrix.sub_mulVec,
    Matrix.vecMulVec_mulVec, op_smul_eq_smul,
    actual_interpolator_pairing M ω u x a hω hM hu, hxa, zero_smul, sub_zero,
    dotProduct_smul, smul_eq_mul]
  ring

/-- The other identity used for the complementary plane: `e* J_e⁻¹ = u*`. -/
theorem support_inverse_row (M ω : AssemblyMatrix) (u e : AssemblyVector)
    (hω : ω.transpose = ω) (hM : ω * M = M.transpose * ω)
    (hu : (krylov (secularMatrix M ω u) u).det ≠ 0) (he : M.mulVec e = 0)
    (heU : (ω.mulVec u) ⬝ᵥ e ≠ 0) :
    Matrix.vecMul (ω.mulVec e) (interpolator M ω u e)⁻¹ = ω.mulVec u := by
  have hrow : Matrix.vecMul (ω.mulVec e) M = 0 := by
    rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, ← hM,
      ← Matrix.mulVec_mulVec, he, Matrix.mulVec_zero]
  have hpair : (ω.mulVec e) ⬝ᵥ u = (ω.mulVec u) ⬝ᵥ e := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hω]
  rw [support_interpolator_inverse M ω u e hu he heU]
  simp only [Matrix.vecMul_smul, secularMatrix, Matrix.vecMul_sub, hrow,
    Matrix.vecMul_vecMulVec, hpair, zero_sub, smul_neg, smul_smul]
  simp [heU]

/-- The rank-one vector lies in the complementary plane `ker e*`. -/
theorem terminal_vector_in_plane (M ω : AssemblyMatrix) (u x a e : AssemblyVector)
    (hω : ω.transpose = ω) (hM : ω * M = M.transpose * ω)
    (hu : (krylov (secularMatrix M ω u) u).det ≠ 0) (he : M.mulVec e = 0)
    (heU : (ω.mulVec u) ⬝ᵥ e ≠ 0) (hxa : (ω.mulVec x) ⬝ᵥ a = 0) :
    (ω.mulVec e) ⬝ᵥ (interpolator M ω u e)⁻¹.mulVec
      ((interpolator M ω u x).mulVec a) = 0 := by
  rw [Matrix.dotProduct_mulVec, support_inverse_row M ω u e hω hM hu he heU,
    actual_interpolator_pairing M ω u x a hω hM hu, hxa]

/-- The displayed factorization of the actual operator in §7.3. -/
theorem actual_terminal_factorization (M ω : AssemblyMatrix)
    (u x a e d : AssemblyVector) (γ : ℂ)
    (hu : (krylov (secularMatrix M ω u) u).det ≠ 0) (he : M.mulVec e = 0)
    (heU : (ω.mulVec u) ⬝ᵥ e ≠ 0) (hdx : d ⬝ᵥ x = 0) :
    quotientOperator M ω (γ • Matrix.vecMulVec e (ω.mulVec e) + Matrix.vecMulVec a d) u x =
      interpolator M ω u e *
        (γ • (Matrix.vecMulVec x (ω.mulVec e) -
          ((ω.mulVec e) ⬝ᵥ x) • (1 : AssemblyMatrix)) +
        Matrix.vecMulVec ((interpolator M ω u e)⁻¹.mulVec
          ((interpolator M ω u x).mulVec a)) d) := by
  have hAx : (γ • Matrix.vecMulVec e (ω.mulVec e) + Matrix.vecMulVec a d).mulVec x =
      (γ * ((ω.mulVec e) ⬝ᵥ x)) • e := by
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      op_smul_eq_smul, hdx, zero_smul, add_zero, smul_smul]
  have hcancel : (interpolator M ω u e).mulVec
      ((interpolator M ω u e)⁻¹.mulVec ((interpolator M ω u x).mulVec a)) =
      (interpolator M ω u x).mulVec a := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (support_interpolator_det M ω u e hu he heU)),
      Matrix.one_mulVec]
  simp only [quotientOperator, hAx, interpolator_smul, Matrix.mul_add,
    Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_vecMulVec, Matrix.mul_one,
    actual_interpolators_swap M ω u x e hu, hcancel, smul_sub, smul_smul]
  abel

/-- The terminal operator is injective on `u* y = 0`. The excluded scalar
is precisely the rank-one determinant factor calculated above. -/
theorem actual_terminal_kernel (M ω : AssemblyMatrix)
    (u x a e d y : AssemblyVector) (γ : ℂ)
    (hu : (krylov (secularMatrix M ω u) u).det ≠ 0) (he : M.mulVec e = 0)
    (heU : (ω.mulVec u) ⬝ᵥ e ≠ 0) (hdx : d ⬝ᵥ x = 0)
    (hγ : γ ≠ 0) (hex : (ω.mulVec e) ⬝ᵥ x ≠ 0)
    (hux : (ω.mulVec u) ⬝ᵥ x ≠ 0)
    (hupdate : -γ * ((ω.mulVec e) ⬝ᵥ x) +
      d ⬝ᵥ (interpolator M ω u e)⁻¹.mulVec ((interpolator M ω u x).mulVec a) ≠ 0)
    (hyu : (ω.mulVec u) ⬝ᵥ y = 0)
    (hy : (quotientOperator M ω
      (γ • Matrix.vecMulVec e (ω.mulVec e) + Matrix.vecMulVec a d) u x).mulVec y = 0) :
    y = 0 := by
  rw [actual_terminal_factorization M ω u x a e d γ hu he heU hdx,
    ← Matrix.mulVec_mulVec] at hy
  have hunit : IsUnit (interpolator M ω u e) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (support_interpolator_det M ω u e hu he heU))
  have hb : (γ • (Matrix.vecMulVec x (ω.mulVec e) -
      ((ω.mulVec e) ⬝ᵥ x) • (1 : AssemblyMatrix)) +
      Matrix.vecMulVec ((interpolator M ω u e)⁻¹.mulVec
        ((interpolator M ω u x).mulVec a)) d).mulVec y = 0 := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr hunit
    simpa only [Matrix.mulVec_zero] using hy
  have hline := terminal_parenthesis_kernel x
    ((interpolator M ω u e)⁻¹.mulVec ((interpolator M ω u x).mulVec a))
    d (ω.mulVec e) y γ hγ hex hdx hupdate hb
  have hc : ((ω.mulVec e) ⬝ᵥ y) / ((ω.mulVec e) ⬝ᵥ x) = 0 := by
    rw [hline, dotProduct_smul, smul_eq_mul] at hyu
    exact (mul_eq_zero.mp hyu).resolve_right hux
  rw [hline, hc, zero_smul]

/-- Injectivity on the hyperplane makes every matrix of its restriction
invertible. This allows any of the regular bases used in quotient transport. -/
theorem three_space_det_ne_zero (T : AssemblyMatrix) (s : AssemblyVector)
    (E : Matrix (Fin 4) (Fin 3) ℂ) (Q : Matrix (Fin 3) (Fin 3) ℂ)
    (hE : Function.Injective E.mulVec) (hsE : Matrix.vecMul s E = 0)
    (hT : T * E = E * Q)
    (hkernel : ∀ y, s ⬝ᵥ y = 0 → T.mulVec y = 0 → y = 0) : Q.det ≠ 0 := by
  have hQ : Function.Injective Q.mulVec := by
    intro y z hyz
    have hQyz : Q.mulVec (y - z) = 0 := by
      rw [Matrix.mulVec_sub, hyz, sub_self]
    have hEy : E.mulVec (y - z) = 0 := by
      apply hkernel
      · rw [Matrix.dotProduct_mulVec, hsE, zero_dotProduct]
      · rw [Matrix.mulVec_mulVec, hT, ← Matrix.mulVec_mulVec, hQyz, Matrix.mulVec_zero]
    have hyz' : y - z = 0 := hE (by simpa only [Matrix.mulVec_zero] using hEy)
    exact sub_eq_zero.mp hyz'
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_injective_iff_isUnit.mp hQ)).ne_zero

/-- This is the contradiction to the zero root forced by (13), on any chart
of the three-space. No implication from rank three alone is used. -/
theorem three_space_not_zero_root (T : AssemblyMatrix) (s : AssemblyVector)
    (E : Matrix (Fin 4) (Fin 3) ℂ) (Q : Matrix (Fin 3) (Fin 3) ℂ)
    (hE : Function.Injective E.mulVec) (hsE : Matrix.vecMul s E = 0)
    (hT : T * E = E * Q)
    (hkernel : ∀ y, s ⬝ᵥ y = 0 → T.mulVec y = 0 → y = 0) :
    ¬ Q.charpoly.IsRoot 0 := by
  intro hz
  have hdet := three_space_det_ne_zero T s E Q hE hsE hT hkernel
  apply hdet
  have h := Q.det_eq_sign_charpoly_coeff
  rw [Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero] at hz
  rw [hz, mul_zero] at h
  exact h

end ActualInterpolators

section CyclicTransport

open Polynomial UpperBound.Step2Cyclic

/-- Commutation and the value on a cyclic generator characterize the actual interpolator. -/
theorem actual_interpolator_unique (M ω C : AssemblyMatrix) (u y : AssemblyVector)
    (hu : (krylov (secularMatrix M ω u) u).det ≠ 0)
    (hC : C * secularMatrix M ω u = secularMatrix M ω u * C)
    (hCu : C.mulVec u = y) : C = interpolator M ω u y := by
  have hK : C * krylov (secularMatrix M ω u) u = krylov (secularMatrix M ω u) y := by
    ext r j
    change (C.mulVec (((secularMatrix M ω u) ^ j.val).mulVec u)) r =
      (((secularMatrix M ω u) ^ j.val).mulVec y) r
    rw [Matrix.mulVec_mulVec, SemiconjBy.pow_right hC j.val,
      ← Matrix.mulVec_mulVec, hCu]
  calc
    C = C * (krylov (secularMatrix M ω u) u * (krylov (secularMatrix M ω u) u)⁻¹) := by
      rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hu), Matrix.mul_one]
    _ = interpolator M ω u y := by rw [← Matrix.mul_assoc, hK]; rfl

/-- Formula (4) transports to the actual Krylov operator in every cyclic
coordinate equivalence preserving multiplication by `z` and the pairing. -/
theorem actual_interpolator_cyclic (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (E : D m ≃ₗ[ℂ] AssemblyVector) (M ω : AssemblyMatrix)
    (hM : ∀ w, M.mulVec (E w) = E (Lz m w))
    (hpair : ∀ v w, (ω.mulVec (E v)) ⬝ᵥ E w = pairing m hm v w)
    (u f x w : D m) (hn : u * f + Q m hm u u = 1)
    (hu : (krylov (secularMatrix M ω (E u)) (E u)).det ≠ 0) :
    (interpolator M ω (E u) (E x)).mulVec (E w) = E (J m hm u f x w) := by
  let B := E.toLinearMap.comp ((Jmap m hm hd u f x).comp E.symm.toLinearMap)
  let C := LinearMap.toMatrix' B
  have hCw (v : D m) : C.mulVec (E v) = E (J m hm u f x v) := by
    simp [C, B, Jmap]
  have hF (v : D m) : (secularMatrix M ω (E u)).mulVec (E v) = E (F m hm u v) := by
    simp only [secularMatrix, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec,
      op_smul_eq_smul, hM, hpair, F, map_sub, map_smul]
  have hcomm : C * secularMatrix M ω (E u) = secularMatrix M ω (E u) * C := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    obtain ⟨v, rfl⟩ := E.surjective v
    rw [← Matrix.mulVec_mulVec, hF, hCw, ← Matrix.mulVec_mulVec, hCw, hF,
      F_J_commute m hm hd u f x v hn]
  have hCu : C.mulVec (E u) = E x := by
    rw [hCw, J_normalized_apply_u m hm u f x hn]
  rw [← actual_interpolator_unique M ω C (E u) (E x) hu hcomm hCu]
  exact hCw w

/-- The degree-one polynomial certificate gives the moment of the actual
interpolator, with no eigenbasis or numerical specialization. -/
theorem actual_degree_one_moment (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (E : D m ≃ₗ[ℂ] AssemblyVector) (M ω : AssemblyMatrix)
    (hM : ∀ w, M.mulVec (E w) = E (Lz m w))
    (hpair : ∀ v w, (ω.mulVec (E v)) ⬝ᵥ E w = pairing m hm v w)
    (x : (D m)ˣ) (a d u f : D m) (e : ℂ[X]) (k : ℂ)
    (hn : u * f + Q m hm u u = 1)
    (hu : (krylov (secularMatrix M ω (E u)) (E u)).det ≠ 0)
    (he : m = X * e) (ha : (representative m hm (x.val * a)).natDegree ≤ 1)
    (hp : representative m hm (x.val * a) * representative m hm (x.val * d) = e * C k)
    (hxa : pairing m hm x.val a = 0) (hdx : pairing m hm d x.val = 0) :
    (ω.mulVec (E d)) ⬝ᵥ M.mulVec ((interpolator M ω (E u) (E x.val)).mulVec (E a)) =
      k * pairing m hm x.inv u := by
  rw [actual_interpolator_cyclic m hm hd E M ω hM hpair u f x.val a hn hu, hM, hpair]
  exact degree_one_orientation_moment m hm hd x a d u f e k he ha hp hxa hdx

end CyclicTransport

section SupportingRoot

open Polynomial UpperBound.Step2Cyclic

variable {K : Type*} [Field K]
variable (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)

include hm hd in
/-- The translated support polynomial is a monic cubic, even for a multiple root. -/
theorem support_polynomial_data (e : K[X]) (he : m = X * e) :
    e.Monic ∧ e.natDegree = 3 := by
  have heM : e.Monic := monic_X.of_mul_monic_left (he ▸ hm)
  have h := congrArg natDegree he
  rw [hd, natDegree_X_mul heM.ne_zero] at h
  exact ⟨heM, by omega⟩

theorem support_root_killed (e : K[X]) (he : m = X * e) :
    Lz m (AdjoinRoot.mk m e) = 0 := by
  rw [Lz, ← AdjoinRoot.mk_X, ← map_mul, ← he, AdjoinRoot.mk_self]

include hd in
theorem support_top_coefficient (e : K[X]) (he : m = X * e) :
    φ m hm (AdjoinRoot.mk m e) = 1 := by
  obtain ⟨heM, hed⟩ := support_polynomial_data m hm hd e he
  have hrep : representative m hm (AdjoinRoot.mk m e) = e := by
    change e %ₘ m = e
    apply (modByMonic_eq_self_iff hm).mpr
    change e.degree < m.degree
    rw [degree_eq_natDegree heM.ne_zero, degree_eq_natDegree hm.ne_zero, hed, hd]
    decide
  change (representative m hm (AdjoinRoot.mk m e)).coeff 3 = 1
  rw [hrep, ← hed, heM.coeff_natDegree]

/-- Multiplication by `e=m/z` is evaluation at the supporting root. -/
theorem support_mul_evaluation (e v : D m) (he : Lz m e = 0) :
    e * v = (representative m hm v).coeff 0 • e := by
  have hv : v = AdjoinRoot.root m * AdjoinRoot.mk m (representative m hm v).divX +
      (algebraMap K (D m)) ((representative m hm v).coeff 0) := by
    have h := congrArg (AdjoinRoot.mk m) (X_mul_divX_add (representative m hm v))
    simpa only [map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
      mk_representative m hm, AdjoinRoot.algebraMap_eq] using h.symm
  have hez : e * AdjoinRoot.root m = 0 := by simpa only [Lz, mul_comm] using he
  calc
    e * v = e * (AdjoinRoot.root m * AdjoinRoot.mk m (representative m hm v).divX +
        (algebraMap K (D m)) ((representative m hm v).coeff 0)) := congrArg (e * ·) hv
    _ = (representative m hm v).coeff 0 • e := by
      rw [mul_add, ← mul_assoc, hez, zero_mul, zero_add, Algebra.smul_def, mul_comm]

theorem support_pairing_evaluation (e v : D m) (he : Lz m e = 0)
    (htop : φ m hm e = 1) :
    pairing m hm e v = (representative m hm v).coeff 0 := by
  simp only [pairing, support_mul_evaluation m hm e v he, map_smul, htop,
    smul_eq_mul, mul_one]

/-- In particular multiplication by the support element is exactly `e e*`. -/
theorem support_multiplication_rank_one (e v : D m) (he : Lz m e = 0)
    (htop : φ m hm e = 1) : e * v = pairing m hm e v • e := by
  rw [support_mul_evaluation m hm e v he, support_pairing_evaluation m hm e v he htop]

include hd in
theorem support_not_unit (e : D m) (he : Lz m e = 0) : ¬ IsUnit e := by
  rintro ⟨v, rfl⟩
  have hz : AdjoinRoot.root m = 0 := by
    have h := congrArg (fun w : D m ↦ w * v.inv) he
    simpa [Lz, mul_assoc] using h
  have hcoeff := C3RankOneRigidity.linear_residue_coefficients m (by omega) 0 1
    (by simpa only [C_0, C_1, one_mul, zero_add, AdjoinRoot.mk_X] using hz)
  exact one_ne_zero hcoeff.2

/-- A unit has nonzero evaluation at the supporting root. -/
theorem support_pairing_unit (e : D m) (he : Lz m e = 0)
    (htop : φ m hm e = 1) (x : (D m)ˣ) : pairing m hm e x.val ≠ 0 := by
  intro hz
  have he0 : e ≠ 0 := by intro h; simp [h] at htop
  rw [support_pairing_evaluation m hm e x.val he htop] at hz
  have hmul : e * x.val = 0 := by rw [support_mul_evaluation m hm e x.val he, hz, zero_smul]
  apply he0
  have h := congrArg (fun v : D m ↦ v * x.inv) hmul
  simpa [mul_assoc] using h

end SupportingRoot

section GenericNonvanishing

open Polynomial UpperBound.Step2Cyclic

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Two nonzero linear forms have a common nonvanishing point. -/
theorem two_forms_nonzero (p q : V →ₗ[K] K) (hp : ∃ v, p v ≠ 0)
    (hq : ∃ v, q v ≠ 0) : ∃ v, p v ≠ 0 ∧ q v ≠ 0 := by
  obtain ⟨v, hv⟩ := hp
  obtain ⟨w, hw⟩ := hq
  by_cases hqv : q v = 0
  · by_cases hpw : p w = 0
    · exact ⟨v + w, by simpa [hpw] using hv, by simpa [hqv] using hw⟩
    · exact ⟨w, hpw, hw⟩
  · exact ⟨v, hv, hqv⟩

/-- A fixed nonzero coefficient of the inverse pairing cannot cancel the
evaluation form identically. This is the generic determinant assertion of §7.3. -/
theorem terminal_numerator_nonzero (m : K[X]) (hm : m.Monic)
    (hd : m.natDegree = 4) (x : (D m)ˣ) (e : D m) (he : ¬ IsUnit e)
    (c k : K) (hk : k ≠ 0) :
    ∃ u, c * pairing m hm e u + k * pairing m hm x.inv u ≠ 0 := by
  by_contra h
  push Not at h
  apply C3RankOneRigidity.inverse_pairing_not_proportional m hm hd x e he
  refine ⟨-c / k, fun u ↦ ?_⟩
  apply mul_left_cancel₀ hk
  have hh := h u
  field_simp
  linear_combination hh

/-- Nonvanishing of the rank-one determinant is compatible with `u(0) ≠ 0`.
The nonconstant term is proved using the actual quartic Frobenius pairing. -/
theorem terminal_ratio_nonzero (m : K[X]) (hm : m.Monic)
    (hd : m.natDegree = 4) (x : (D m)ˣ) (e : D m)
    (he : ¬ IsUnit e) (he0 : e ≠ 0) (c k : K) (hk : k ≠ 0) :
    ∃ u, pairing m hm e u ≠ 0 ∧
      -c - k * pairing m hm x.inv u / pairing m hm e u ≠ 0 := by
  let q : D m →ₗ[K] K :=
    { toFun := pairing m hm e
      map_add' := pairing_add_right m hm e
      map_smul' := fun t u ↦ pairing_smul_right m hm e u t }
  let p : D m →ₗ[K] K :=
    { toFun := fun u ↦ c * pairing m hm e u + k * pairing m hm x.inv u
      map_add' := fun u v ↦ by simp [pairing_add_right]; ring
      map_smul' := fun t u ↦ by simp [pairing_smul_right]; ring }
  have hq : ∃ u, q u ≠ 0 := by
    by_contra h
    push Not at h
    exact he0 (pairing_nondegenerate m hm hd e h)
  obtain ⟨u, hp, hqu⟩ := two_forms_nonzero p q
    (terminal_numerator_nonzero m hm hd x e he c k hk) hq
  refine ⟨u, hqu, ?_⟩
  intro hz
  apply hp
  change c * pairing m hm e u + k * pairing m hm x.inv u = 0
  have hqu' : pairing m hm e u ≠ 0 := hqu
  field_simp at hz
  linear_combination -hz

end GenericNonvanishing

section PolynomialOpens

/-- A linear functional as a polynomial on the original four affine coordinates. -/
def functionalPolynomial (l : AssemblyVector →ₗ[ℂ] ℂ) : MvPolynomial (Fin 4) ℂ :=
  ∑ i, MvPolynomial.C (l (Pi.single i 1)) * MvPolynomial.X i

theorem functionalPolynomial_eval (l : AssemblyVector →ₗ[ℂ] ℂ) (u : AssemblyVector) :
    MvPolynomial.eval u (functionalPolynomial l) = l u := by
  classical
  calc
    MvPolynomial.eval u (functionalPolynomial l) = ∑ i, u i * l (Pi.single i 1) := by
      simp [functionalPolynomial, mul_comm]
    _ = l (∑ i, u i • Pi.single i 1) := by simp
    _ = l u := by congr 1; ext j; simp [Pi.single_apply]

/-- The generic determinant condition can be intersected with any admissible
principal open, so its nonvanishing is not merely an isolated specialization. -/
theorem two_forms_polynomialOpen (p q : AssemblyVector →ₗ[ℂ] ℂ)
    (h : ∃ u, p u ≠ 0 ∧ q u ≠ 0) :
    PolynomialOpen (fun u ↦ p u ≠ 0 ∧ q u ≠ 0) := by
  refine ⟨functionalPolynomial p * functionalPolynomial q, ?_, ?_⟩
  · obtain ⟨u, hp, hq⟩ := h
    intro hz
    have h := congrArg (MvPolynomial.eval u) hz
    rw [map_mul, functionalPolynomial_eval, functionalPolynomial_eval, map_zero] at h
    exact (mul_ne_zero hp hq) h
  · intro u hu
    rw [map_mul, functionalPolynomial_eval, functionalPolynomial_eval] at hu
    exact mul_ne_zero_iff.mp hu

end PolynomialOpens

section Terminal

open Polynomial UpperBound.Step2Cyclic

/-- The terminal `n=1` argument, starting with the degree-one orientation.

Every nonempty admissible principal open contains a point where the actual
operator is injective on `u* y = 0`. The hypotheses on this open are just the
normalization of (4), cyclicity for the actual Krylov operator, and `u* x ≠ 0`.
The ordinary product certificate supplies the moment; the determinant exclusion
is constructed in the proof rather than assumed. -/
theorem degree_one_terminal_on_open (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (E : D m ≃ₗ[ℂ] AssemblyVector) (M ω : AssemblyMatrix)
    (hω : ω.transpose = ω) (hself : ω * M = M.transpose * ω)
    (hM : ∀ w, M.mulVec (E w) = E (Lz m w))
    (hpair : ∀ v w, (ω.mulVec (E v)) ⬝ᵥ E w = pairing m hm v w)
    (x : (D m)ˣ) (a d : D m) (e : ℂ[X]) (k γ : ℂ)
    (he : m = X * e) (hk : k ≠ 0) (hγ : γ ≠ 0)
    (ha : (representative m hm (x.val * a)).natDegree ≤ 1)
    (hp : representative m hm (x.val * a) * representative m hm (x.val * d) = e * C k)
    (hxa : pairing m hm x.val a = 0) (hdx : pairing m hm d x.val = 0)
    (P : AssemblyVector → Prop) (hP : PolynomialOpen P)
    (hadmissible : ∀ u, P (E u) → ∃ f, u * f + Q m hm u u = 1 ∧
      (krylov (secularMatrix M ω (E u)) (E u)).det ≠ 0 ∧ pairing m hm u x.val ≠ 0) :
    ∃ u : D m, P (E u) ∧ ∀ y : AssemblyVector,
      (ω.mulVec (E u)) ⬝ᵥ y = 0 →
      (quotientOperator M ω
        (γ • Matrix.vecMulVec (E (AdjoinRoot.mk m e)) (ω.mulVec (E (AdjoinRoot.mk m e))) +
          Matrix.vecMulVec (E a) (ω.mulVec (E d))) (E u) (E x.val)).mulVec y = 0 → y = 0 := by
  let ε : D m := AdjoinRoot.mk m e
  have hεz : Lz m ε = 0 := support_root_killed m e he
  have hεtop : φ m hm ε = 1 := support_top_coefficient m hm hd e he
  have hε0 : ε ≠ 0 := by intro h; simp [h] at hεtop
  have hεunit : ¬ IsUnit ε := support_not_unit m hd ε hεz
  let q : AssemblyVector →ₗ[ℂ] ℂ :=
    { toFun := fun U ↦ pairing m hm ε (E.symm U)
      map_add' := fun U V ↦ by simp [pairing_add_right]
      map_smul' := fun t U ↦ by simp [pairing_smul_right] }
  let p : AssemblyVector →ₗ[ℂ] ℂ :=
    { toFun := fun U ↦ (γ * pairing m hm ε x.val) * pairing m hm ε (E.symm U) +
        k * pairing m hm x.inv (E.symm U)
      map_add' := fun U V ↦ by simp [pairing_add_right]; ring
      map_smul' := fun t U ↦ by simp [pairing_smul_right]; ring }
  have hpq : ∃ U, p U ≠ 0 ∧ q U ≠ 0 := by
    obtain ⟨u, hqu, hru⟩ := terminal_ratio_nonzero m hm hd x ε hεunit hε0
      (γ * pairing m hm ε x.val) k hk
    refine ⟨E u, ?_, by simpa [q] using hqu⟩
    change (γ * pairing m hm ε x.val) * pairing m hm ε (E.symm (E u)) +
      k * pairing m hm x.inv (E.symm (E u)) ≠ 0
    simp only [E.symm_apply_apply]
    intro hz
    apply hru
    field_simp
    linear_combination -hz
  obtain ⟨U, hPU, hpU, hqU⟩ :=
    step2_polynomialOpen_common hP (two_forms_polynomialOpen p q hpq)
  let u := E.symm U
  have hPu : P (E u) := by simpa [u] using hPU
  obtain ⟨f, hn, hu, hux⟩ := hadmissible u hPu
  have hqu : pairing m hm ε u ≠ 0 := hqU
  have heU : (ω.mulVec (E u)) ⬝ᵥ E ε ≠ 0 := by
    rw [hpair, pairing_symm m hm u ε]
    exact hqu
  have heM : M.mulVec (E ε) = 0 := by rw [hM, hεz, map_zero]
  have hupdate : -γ * ((ω.mulVec (E ε)) ⬝ᵥ E x.val) +
      (ω.mulVec (E d)) ⬝ᵥ (interpolator M ω (E u) (E ε))⁻¹.mulVec
        ((interpolator M ω (E u) (E x.val)).mulVec (E a)) ≠ 0 := by
    rw [inverse_interpolator_moment M ω (E u) (E x.val) (E a) (E ε)
      (ω.mulVec (E d)) hω hself hu heM heU (by rw [hpair, hxa]),
      actual_degree_one_moment m hm hd E M ω hM hpair x a d u f e k hn hu he ha hp hxa hdx,
      hpair, hpair, pairing_symm m hm u ε]
    intro hz
    apply hpU
    change (γ * pairing m hm ε x.val) * pairing m hm ε u +
      k * pairing m hm x.inv u = 0
    field_simp at hz
    linear_combination -hz
  refine ⟨u, hPu, fun y hyu hy ↦ ?_⟩
  exact actual_terminal_kernel M ω (E u) (E x.val) (E a) (E ε) (ω.mulVec (E d)) y γ
    hu heM heU (by rw [hpair, hdx]) hγ
    (by rw [hpair]; exact support_pairing_unit m hm ε hεz hεtop x)
    (by rwa [hpair]) hupdate hyu hy

/-- Apply this to `degree_one_terminal_on_open`: a zero root on every
admissible three-space chart contradicts the constructed invertible restriction.
The frame hypotheses are the coordinate data in `C3QuotientTransport`. -/
theorem no_persistent_three_space_zero {U : Type*} (P : U → Prop)
    (s : U → AssemblyVector) (T : U → AssemblyMatrix)
    (hpoint : ∃ u, P u ∧ ∀ y, s u ⬝ᵥ y = 0 → (T u).mulVec y = 0 → y = 0)
    (hzero : ∀ u, P u →
      ∃ (E : Matrix (Fin 4) (Fin 3) ℂ) (Q : Matrix (Fin 3) (Fin 3) ℂ),
        Function.Injective E.mulVec ∧ Matrix.vecMul (s u) E = 0 ∧
          T u * E = E * Q ∧ Q.charpoly.IsRoot 0) : False := by
  obtain ⟨u, hPu, hkernel⟩ := hpoint
  obtain ⟨E, Q, hE, hsE, hT, hz⟩ := hzero u hPu
  exact three_space_not_zero_root (T u) (s u) E Q hE hsE hT hkernel hz

end Terminal

end Maxrank444.C3RigidityInvertibility
