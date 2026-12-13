module

public import Maxrank444.Closure.RankOneAbsorption
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Tactic.FinCases

/-!
# Formal coefficient lifting for rank-one absorption

The constructions below use coefficient recursion in formal power series. No evaluation of
an infinite series at a complex number is involved.
-/

@[expose] public section

noncomputable section

namespace Maxrank444

open scoped BigOperators

namespace FormalLift

variable {K ι : Type*} [Field K]

/-- The part of a coefficient sequence strictly below degree `n`. -/
def coeffPrefix (a : ℕ → ι → K) (n : ℕ) : ι → PowerSeries K :=
  fun i ↦ PowerSeries.mk (fun m ↦ if m < n then a m i else 0)

/-- The coefficient equation at each positive degree is solved by the same linear inverse. -/
def solutionCoeff (F : (ι → PowerSeries K) → ι → PowerSeries K)
    (a : ι → K) (J : (ι → K) ≃ₗ[K] (ι → K)) : ℕ → ι → K
  | 0 => a
  | n + 1 => -J.symm (fun i ↦ PowerSeries.coeff (n + 1)
      (F (fun i ↦ PowerSeries.mk (fun m ↦
        if _h : m < n + 1 then solutionCoeff F a J m i else 0)) i))
termination_by n => n

/-- The recursively defined formal solution. -/
def solution (F : (ι → PowerSeries K) → ι → PowerSeries K)
    (a : ι → K) (J : (ι → K) ≃ₗ[K] (ι → K)) : ι → PowerSeries K :=
  fun i ↦ PowerSeries.mk (fun n ↦ solutionCoeff F a J n i)

theorem coeff_prefix (a : ℕ → ι → K) (n m : ℕ) (i : ι) :
    PowerSeries.coeff m (coeffPrefix a n i) = if m < n then a m i else 0 := by
  exact PowerSeries.coeff_mk _ _

/-- A coefficientwise implicit function theorem. The positive-degree equation is affine in
the new coefficient, with fixed invertible linear part `J`. The recursion needs no limit
argument and no topology on the coefficient field. -/
theorem exists_solution_of_coeff_linear
    (F : (ι → PowerSeries K) → ι → PowerSeries K) (a : ι → K)
    (J : (ι → K) ≃ₗ[K] (ι → K))
    (hzero : ∀ x : ι → PowerSeries K, (∀ i, PowerSeries.coeff 0 (x i) = a i) →
      ∀ i, PowerSeries.coeff 0 (F x i) = 0)
    (hstep : ∀ (x : ι → PowerSeries K) (n : ℕ), 0 < n →
      (∀ i, PowerSeries.coeff 0 (x i) = a i) → ∀ i,
      PowerSeries.coeff n (F x i) =
        PowerSeries.coeff n
          (F (coeffPrefix (fun m j ↦ PowerSeries.coeff m (x j)) n) i) +
        J (fun j ↦ PowerSeries.coeff n (x j)) i) :
    ∃ x : ι → PowerSeries K,
      (∀ i, PowerSeries.constantCoeff (x i) = a i) ∧ F x = 0 := by
  let x := solution F a J
  have hx (i : ι) : PowerSeries.coeff 0 (x i) = a i := by
    simp [x, solution, solutionCoeff]
  refine ⟨x, fun i ↦ (PowerSeries.coeff_zero_eq_constantCoeff_apply _).symm.trans
    (hx i), ?_⟩
  funext i
  apply PowerSeries.ext
  intro n
  rw [Pi.zero_apply, map_zero]
  cases n with
  | zero => exact hzero x hx i
  | succ n =>
      rw [hstep x (n + 1) (Nat.succ_pos _) hx i]
      have hprefix : coeffPrefix (fun m j ↦ PowerSeries.coeff m (x j)) (n + 1) =
          coeffPrefix (solutionCoeff F a J) (n + 1) := by
        simp only [x, solution, PowerSeries.coeff_mk]
      rw [hprefix]
      have hcoeff : (fun j ↦ PowerSeries.coeff (n + 1) (x j)) =
          -J.symm (fun j ↦ PowerSeries.coeff (n + 1)
            (F (coeffPrefix (solutionCoeff F a J) (n + 1)) j)) := by
        funext j
        simp only [x, solution, PowerSeries.coeff_mk, solutionCoeff,
          Pi.neg_apply, dite_eq_ite]
        rfl
      rw [hcoeff, map_neg, J.apply_symm_apply]
      exact add_neg_cancel _

/-- A polynomial's coefficient in degree `n` only uses input coefficients through `n`. -/
theorem eval_coeff_congr (P : MvPolynomial ι (PowerSeries K))
    (x y : ι → PowerSeries K) (n : ℕ)
    (h : ∀ i m, m ≤ n → PowerSeries.coeff m (x i) = PowerSeries.coeff m (y i)) :
    PowerSeries.coeff n (MvPolynomial.eval x P) =
      PowerSeries.coeff n (MvPolynomial.eval y P) := by
  suffices ∀ m, m ≤ n → PowerSeries.coeff m (MvPolynomial.eval x P) =
      PowerSeries.coeff m (MvPolynomial.eval y P) from this n le_rfl
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ =>
      intro m hm
      simp only [map_add, hP m hm, hQ m hm]
  | mul_X P j hP =>
      intro m hm
      simp only [map_mul, MvPolynomial.eval_X, PowerSeries.coeff_mul]
      apply Finset.sum_congr rfl
      intro uv huv
      have he := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
      rw [hP uv.1 (by omega), h j uv.2 (by omega)]

/-- Multiplying a series vanishing below degree `n` only sees the other constant term. -/
theorem coeff_mul_of_vanish_below (u v : PowerSeries K) (n : ℕ)
    (hu : ∀ m, m < n → PowerSeries.coeff m u = 0) :
    PowerSeries.coeff n (u * v) =
      PowerSeries.coeff n u * PowerSeries.constantCoeff v := by
  rw [PowerSeries.coeff_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply v]
  apply Finset.sum_eq_single (n, 0)
  · intro uv huv hne
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
    have hlt : uv.1 < n := by
      by_contra hlt
      have h₁ : uv.1 = n := by omega
      have h₂ : uv.2 = 0 := by omega
      exact hne (Prod.ext h₁ h₂)
    rw [hu uv.1 hlt, zero_mul]
  · intro hn
    exact False.elim (hn (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)))

/-- At a positive degree, inputs with the same lower coefficients differ in a polynomial
only by its constant-term Jacobian applied to their new coefficients. -/
theorem eval_coeff_sub [Fintype ι] (P : MvPolynomial ι (PowerSeries K))
    (x y : ι → PowerSeries K) (n : ℕ) (hn : 0 < n)
    (hxy : ∀ i m, m < n → PowerSeries.coeff m (x i) = PowerSeries.coeff m (y i)) :
    PowerSeries.coeff n (MvPolynomial.eval x P) -
        PowerSeries.coeff n (MvPolynomial.eval y P) =
      ∑ j, PowerSeries.constantCoeff (MvPolynomial.eval y (MvPolynomial.pderiv j P)) *
        (PowerSeries.coeff n (x j) - PowerSeries.coeff n (y j)) := by
  classical
  have hlow (Q : MvPolynomial ι (PowerSeries K)) (m : ℕ) (hm : m < n) :
      PowerSeries.coeff m (MvPolynomial.eval x Q) =
        PowerSeries.coeff m (MvPolynomial.eval y Q) :=
    eval_coeff_congr Q x y m (fun i l hl ↦ hxy i l (lt_of_le_of_lt hl hm))
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ =>
      simp only [map_add, add_mul, Finset.sum_add_distrib]
      linear_combination hP + hQ
  | mul_X P j hP =>
      have hu : ∀ m, m < n →
          PowerSeries.coeff m (MvPolynomial.eval x P - MvPolynomial.eval y P) = 0 := by
        intro m hm
        rw [map_sub, hlow P m hm, sub_self]
      have hv : ∀ m, m < n → PowerSeries.coeff m (x j - y j) = 0 := by
        intro m hm
        rw [map_sub, hxy j m hm, sub_self]
      have hc : PowerSeries.constantCoeff (x j) = PowerSeries.constantCoeff (y j) := by
        simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hxy j 0 hn
      have hmul :
          PowerSeries.coeff n (MvPolynomial.eval x P * x j) -
              PowerSeries.coeff n (MvPolynomial.eval y P * y j) =
            PowerSeries.constantCoeff (y j) *
              (PowerSeries.coeff n (MvPolynomial.eval x P) -
                PowerSeries.coeff n (MvPolynomial.eval y P)) +
            PowerSeries.constantCoeff (MvPolynomial.eval y P) *
              (PowerSeries.coeff n (x j) - PowerSeries.coeff n (y j)) := by
        rw [← map_sub, show MvPolynomial.eval x P * x j - MvPolynomial.eval y P * y j =
          (MvPolynomial.eval x P - MvPolynomial.eval y P) * x j +
            (x j - y j) * MvPolynomial.eval y P by ring, map_add,
          coeff_mul_of_vanish_below _ _ n hu, coeff_mul_of_vanish_below _ _ n hv,
          map_sub, map_sub, hc]
        ring
      simp only [map_mul, MvPolynomial.eval_X] at ⊢
      rw [hmul, hP]
      have hd (l : ι) : PowerSeries.constantCoeff
          (MvPolynomial.eval y (MvPolynomial.pderiv l (MvPolynomial.X j))) =
            if l = j then 1 else 0 := by
        by_cases h : l = j
        · subst l; simp
        · simp [MvPolynomial.pderiv_X_of_ne (Ne.symm h), h]
      simp only [MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.eval_X, hd]
      simp [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_comm, mul_left_comm]

/-- The Jacobian of a polynomial system, reduced to the constant coefficients at `a`. -/
def jacobianAt (P : ι → MvPolynomial ι (PowerSeries K)) (a : ι → K) : Matrix ι ι K :=
  fun i j ↦ PowerSeries.constantCoeff
    (MvPolynomial.eval (fun l ↦ PowerSeries.C (a l)) (MvPolynomial.pderiv j (P i)))

/-- Formal polynomial implicit function theorem, proved by linear coefficient recursion.
The coefficients of the system may themselves be arbitrary formal power series. -/
theorem exists_solution [Fintype ι] [DecidableEq ι]
    (P : ι → MvPolynomial ι (PowerSeries K)) (a : ι → K)
    (hzero : ∀ i, PowerSeries.constantCoeff
      (MvPolynomial.eval (fun j ↦ PowerSeries.C (a j)) (P i)) = 0)
    (hdet : (jacobianAt P a).det ≠ 0) :
    ∃ x : ι → PowerSeries K, (∀ i, PowerSeries.constantCoeff (x i) = a i) ∧
      ∀ i, MvPolynomial.eval x (P i) = 0 := by
  classical
  let M := jacobianAt P a
  have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr
    (isUnit_iff_ne_zero.mpr hdet)
  let J : (ι → K) ≃ₗ[K] (ι → K) := LinearEquiv.ofBijective (Matrix.toLin' M)
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr hunit,
      Matrix.mulVec_surjective_iff_isUnit.mpr hunit⟩
  obtain ⟨x, hx, hFx⟩ := exists_solution_of_coeff_linear
    (fun x i ↦ MvPolynomial.eval x (P i)) a J (by
      intro x hx i
      rw [eval_coeff_congr (P i) x (fun j ↦ PowerSeries.C (a j)) 0 (by
        intro j m hm
        obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
        simpa only [PowerSeries.coeff_zero_C] using hx j)]
      exact (PowerSeries.coeff_zero_eq_constantCoeff_apply _).trans (hzero i)) (by
      intro x n hn hx i
      let y := coeffPrefix (fun m j ↦ PowerSeries.coeff m (x j)) n
      have hxy : ∀ j m, m < n → PowerSeries.coeff m (x j) =
          PowerSeries.coeff m (y j) := by
        intro j m hm
        simp only [y, coeff_prefix, ite_eq_left hm]
      have hc (Q : MvPolynomial ι (PowerSeries K)) :
          PowerSeries.constantCoeff (MvPolynomial.eval y Q) =
            PowerSeries.constantCoeff
              (MvPolynomial.eval (fun j ↦ PowerSeries.C (a j)) Q) := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
        apply eval_coeff_congr Q y (fun j ↦ PowerSeries.C (a j)) 0
        intro j m hm
        obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
        rw [← hxy j 0 hn, hx j, PowerSeries.coeff_zero_C]
      have he := eval_coeff_sub (P i) x y n hn hxy
      simp_rw [hc] at he
      simp only [y, coeff_prefix, lt_self_iff_false, ite_false, sub_zero] at he
      change PowerSeries.coeff n (MvPolynomial.eval x (P i)) -
          PowerSeries.coeff n (MvPolynomial.eval y (P i)) =
        J (fun j ↦ PowerSeries.coeff n (x j)) i at he
      linear_combination he)
  exact ⟨x, hx, fun i ↦ congrFun hFx i⟩

end FormalLift

namespace AbsorptionLift

open AbsorptionPolynomial

/-- The open product with its vanishing parameter factor removed. -/
def regularOpen (A D : AssemblyMatrix) : AbsorptionPolynomial.Ring :=
  (∏ i, p i) * (c₂ D).det *
    (v * c₁ A D).charpoly.resultant (v * c₁ A D).charpoly.derivative

/-- A square system: use the first three closing equations and one linear gauge. The last
coordinate records `ρ = ε * inverseOpen`, which is regular at the base point. -/
def simpleSystem (A D : AssemblyMatrix) (p₀ gauge : AssemblyVector) :
    Variable → AbsorptionPolynomial.Ring
  | .p i => if i = 3 then generator A D .normalized else generator A D (.closing i)
  | .z i => generator A D (.middle i)
  | .q i => generator A D (.reciprocal i)
  | .v ij => generator A D (.matrixInverse ij)
  | .eta => ∑ i, MvPolynomial.C (gauge i) * (p i - MvPolynomial.C (p₀ i))
  | .epsilon => epsilon
  | .inverseOpen => MvPolynomial.X .inverseOpen * regularOpen A D - 1

/-- Put `ε = X^order` into a finite complex polynomial system. -/
def parametrizedSystem (P : Variable → AbsorptionPolynomial.Ring) (order : ℕ) :
    Variable → MvPolynomial Variable (PowerSeries ℂ) :=
  fun i ↦ MvPolynomial.map PowerSeries.C (P i) -
    MvPolynomial.C (if i = .epsilon then PowerSeries.X ^ order else 0)

/-- The finite complex Jacobian, before introducing formal series. -/
def simpleJacobian (P : Variable → AbsorptionPolynomial.Ring) (a : Variable → ℂ) :
    Matrix Variable Variable ℂ := fun i j ↦ MvPolynomial.eval a (MvPolynomial.pderiv j (P i))

private def tangent (a w : Variable → ℂ) : AbsorptionPolynomial.Ring →ₗ[ℂ] ℂ :=
  (MvPolynomial.aeval a).toLinearMap.comp
    (MvPolynomial.mkDerivation ℂ (fun i ↦ MvPolynomial.C (w i))).toLinearMap

private theorem tangent_C (a w : Variable → ℂ) (c : ℂ) :
    tangent a w (MvPolynomial.C c) = 0 := by
  simp [tangent, MvPolynomial.derivation_C]

private theorem tangent_one (a w : Variable → ℂ) : tangent a w 1 = 0 :=
  tangent_C a w 1

private theorem tangent_X (a w : Variable → ℂ) (i : Variable) :
    tangent a w (MvPolynomial.X i) = w i := by
  simp [tangent]

private theorem tangent_mul (a w : Variable → ℂ) (P Q : AbsorptionPolynomial.Ring) :
    tangent a w (P * Q) =
      tangent a w P * MvPolynomial.eval a Q + MvPolynomial.eval a P * tangent a w Q := by
  simp [tangent, Derivation.leibniz, smul_eq_mul, mul_comm, add_comm]

private theorem tangent_eq_sum (a w : Variable → ℂ) (P : AbsorptionPolynomial.Ring) :
    tangent a w P = ∑ j, MvPolynomial.eval a (MvPolynomial.pderiv j P) * w j := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp [tangent_C]
  | add P Q hP hQ =>
      simp only [map_add, add_mul, Finset.sum_add_distrib, hP, hQ]
  | mul_X P i hP =>
      simp only [tangent_mul, tangent_X, MvPolynomial.eval_X, hP,
        MvPolynomial.pderiv_mul, map_add, map_mul]
      simp [MvPolynomial.pderiv_X, Pi.single_apply, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum, mul_comm, mul_left_comm]

private theorem tangent_aeval_zero (a w : Variable → ℂ)
    (decode : Variable → AbsorptionPolynomial.Ring)
    (hdecode : ∀ i, tangent a w (decode i) = 0) (P : AbsorptionPolynomial.Ring) :
    tangent a w (MvPolynomial.aeval decode P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using tangent_C a w c
  | add P Q hP hQ => simp only [map_add, hP, hQ, add_zero]
  | mul_X P i hP =>
      rw [map_mul, MvPolynomial.aeval_X, tangent_mul, hP, hdecode]
      simp

attribute [local simp] tangent_C tangent_one tangent_X tangent_mul

/-- A regular formal chart keeps the inverse of the open product without its parameter
factor. Only this inverse needs a Laurent-series correction. -/
structure RegularSeriesPoint (A D : AssemblyMatrix) (p₀ : AssemblyVector) (order : ℕ) where
  values : Variable → PowerSeries ℂ
  p_constant : ∀ i, PowerSeries.constantCoeff (values (.p i)) = p₀ i
  z_constant : ∀ i, PowerSeries.constantCoeff (values (.z i)) = 0
  eta_constant : PowerSeries.constantCoeff (values .eta) = 0
  epsilon_eq : values .epsilon = PowerSeries.X ^ order
  equations : ∀ e, e ≠ .openCondition →
    MvPolynomial.eval values (MvPolynomial.map PowerSeries.C (generator A D e)) = 0
  inverse_open : values .inverseOpen *
    MvPolynomial.eval values (MvPolynomial.map PowerSeries.C (regularOpen A D)) = 1

/-- A finite polynomial chart and exact polynomial certificates for its readback. The
distinguished `epsilon` coordinate is the chart parameter, not the decoded parameter. -/
structure PolynomialChart (A D : AssemblyMatrix) (p₀ : AssemblyVector) (order : ℕ) where
  system : Variable → AbsorptionPolynomial.Ring
  decode : Variable → AbsorptionPolynomial.Ring
  base : Variable → ℂ
  epsilon_system : system .epsilon = epsilon
  zero : ∀ i, MvPolynomial.eval base (system i) = 0
  p_base : ∀ i, MvPolynomial.eval base (decode (.p i)) = p₀ i
  z_base : ∀ i, MvPolynomial.eval base (decode (.z i)) = 0
  eta_base : MvPolynomial.eval base (decode .eta) = 0
  epsilon_decode : decode .epsilon = epsilon ^ order
  generator_certificate : ∀ e, e ≠ .openCondition →
    ∃ H : Variable → AbsorptionPolynomial.Ring, H .epsilon = 0 ∧
      MvPolynomial.eval₂ MvPolynomial.C decode (generator A D e) =
        ∑ i, H i * system i
  open_certificate : ∃ H : Variable → AbsorptionPolynomial.Ring, H .epsilon = 0 ∧
    decode .inverseOpen * MvPolynomial.eval₂ MvPolynomial.C decode (regularOpen A D) - 1 =
      ∑ i, H i * system i

/-- All equations except the open inverse are independent of that inverse coordinate. -/
theorem generator_eval_congr {R : Type*} [CommRing R] [Algebra ℂ R]
    (A D : AssemblyMatrix) (x y : Variable → R)
    (hxy : ∀ i, i ≠ .inverseOpen → x i = y i) (e : Equation) (he : e ≠ .openCondition) :
    MvPolynomial.aeval x (generator A D e) =
      MvPolynomial.aeval y (generator A D e) := by
  have hp (i) := hxy (.p i) (by simp)
  have hz (i) := hxy (.z i) (by simp)
  have hq (i) := hxy (.q i) (by simp)
  have hv (ij) := hxy (.v ij) (by simp)
  have hη := hxy .eta (by simp)
  have hε := hxy .epsilon (by simp)
  have hr (M : AssemblyMatrix) (i j : Fin 4) :
      MvPolynomial.aeval x (AbsorptionPolynomial.residual M i j) =
        MvPolynomial.aeval y (AbsorptionPolynomial.residual M i j) := by
    simp only [AbsorptionPolynomial.residual, Matrix.sub_apply, map_sub,
      Matrix.diagonal_apply, apply_ite, map_zero, map_mul, Matrix.vecMul, dotProduct,
      map_sum, RingHom.mapMatrix_apply, Matrix.map_apply, p, q,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X, hp, hq]
    split_ifs <;> rfl
  cases e <;> try exact (he rfl).elim
  all_goals simp only [generator]
  all_goals simp only [middle, closing, l₁, c₂, l₂, h,
    apply_ite, hp, hz, hq, hv, hη, hε, hr, map_sub, map_add, map_mul, map_sum,
    map_zero, map_one, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Pi.sub_apply, Pi.smul_apply,
    p, z, q, v, eta, epsilon, Matrix.mul_apply, Matrix.mulVec,
    dotProduct, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> rfl

/-- Constant coefficients of a lifted complex polynomial recover its complex evaluation. -/
theorem constantCoeff_eval_map (Q : AbsorptionPolynomial.Ring) (a : Variable → ℂ) :
    PowerSeries.constantCoeff (MvPolynomial.eval (fun i ↦ PowerSeries.C (a i))
      (MvPolynomial.map PowerSeries.C Q)) = MvPolynomial.eval a Q := by
  rw [MvPolynomial.eval_map]
  simpa only [PowerSeries.constantCoeff_C, Function.comp_def] using
    (congrArg PowerSeries.constantCoeff (MvPolynomial.eval₂_comp PowerSeries.C a Q)).symm

/-- A nonsingular finite chart lifts with the parameter exactly equal to `s^order`. -/
theorem exists_parametrized_solution (P : Variable → AbsorptionPolynomial.Ring)
    (a : Variable → ℂ) (order : ℕ) (horder : 0 < order)
    (hzero : ∀ i, MvPolynomial.eval a (P i) = 0)
    (hdet : (simpleJacobian P a).det ≠ 0) :
    ∃ x : Variable → PowerSeries ℂ, (∀ i, PowerSeries.constantCoeff (x i) = a i) ∧
      ∀ i, MvPolynomial.eval x (MvPolynomial.map PowerSeries.C (P i)) =
        if i = .epsilon then PowerSeries.X ^ order else 0 := by
  have hJ : FormalLift.jacobianAt (parametrizedSystem P order) a =
      simpleJacobian P a := by
    ext i j
    simp only [FormalLift.jacobianAt, parametrizedSystem, map_sub,
      MvPolynomial.pderiv_C, MvPolynomial.pderiv_map, sub_zero,
      constantCoeff_eval_map, simpleJacobian]
  obtain ⟨x, hx, hP⟩ := FormalLift.exists_solution (parametrizedSystem P order) a (by
    intro i
    simp only [parametrizedSystem, map_sub, MvPolynomial.eval_C,
      constantCoeff_eval_map, hzero]
    split_ifs <;> simp [ne_of_gt horder]) (by rwa [hJ])
  refine ⟨x, hx, fun i ↦ ?_⟩
  simpa only [parametrizedSystem, map_sub, MvPolynomial.eval_C, sub_eq_zero] using hP i

/-- The reciprocal equations make the omitted closing equation redundant. -/
theorem closing_dot_eq_zero {R : Type*} [CommRing R] [Algebra ℂ R]
    (A D : AssemblyMatrix) (x : Variable → R)
    (hrecip : ∀ i, x (.p i) * x (.q i) = 1) :
    ∑ i, x (.p i) * MvPolynomial.aeval x (closing A D i) = 0 := by
  let f : AbsorptionPolynomial.Ring →+* R := (MvPolynomial.aeval x).toRingHom
  let px : Fin 4 → R := fun i ↦ x (.p i)
  have hr (M : AssemblyMatrix) : Matrix.vecMul px (f.mapMatrix (residual M)) = 0 := by
    have hmatrix : f.mapMatrix (residual M) =
        (MvPolynomial.C.mapMatrix M).map f - Matrix.diagonal (fun i ↦
          Matrix.vecMul px ((MvPolynomial.C.mapMatrix M).map f) i * x (.q i)) := by
      ext i j
      by_cases hij : i = j <;>
        simp [AbsorptionPolynomial.residual, Matrix.vecMul,
          dotProduct, f, px, p, q, RingHom.mapMatrix_apply, hij]
    rw [hmatrix, Matrix.vecMul_sub]
    ext i
    simp only [Pi.sub_apply, Pi.zero_apply, Matrix.vecMul_diagonal]
    change Matrix.vecMul px ((MvPolynomial.C.mapMatrix M).map f) i -
      x (.p i) * (Matrix.vecMul px ((MvPolynomial.C.mapMatrix M).map f) i *
        x (.q i)) = 0
    calc
      _ = Matrix.vecMul px ((MvPolynomial.C.mapMatrix M).map f) i *
          (1 - x (.p i) * x (.q i)) := by dsimp [px]; ring
      _ = 0 := by rw [hrecip, sub_self, mul_zero]
  have hs (M : AssemblyMatrix) :
      px ⬝ᵥ (f.mapMatrix (MvPolynomial.C.mapMatrix (assemblySkew M))).mulVec px = 0 := by
    let B := f.mapMatrix (MvPolynomial.C.mapMatrix M)
    have hM : f.mapMatrix (MvPolynomial.C.mapMatrix (assemblySkew M)) =
        B - B.transpose := by
      ext i j
      simp [assemblySkew, B, RingHom.mapMatrix_apply]
    rw [hM, Matrix.sub_mulVec, dotProduct_sub, Matrix.mulVec_transpose,
      Matrix.dotProduct_mulVec, dotProduct_comm, sub_self]
  have hclose : (fun i ↦ MvPolynomial.aeval x (closing A D i)) =
      (f.mapMatrix (MvPolynomial.C.mapMatrix (assemblySkew A)) -
        x .eta • f.mapMatrix (MvPolynomial.C.mapMatrix (assemblySkew D))).mulVec px -
      (f.mapMatrix (residual A) - x .eta • f.mapMatrix (residual D)).mulVec
        (fun i ↦ x (.z i)) := by
    ext i
    simp [closing, l₁, Matrix.mulVec, dotProduct, f, px, p, z, eta,
      RingHom.mapMatrix_apply, map_sum]
  change px ⬝ᵥ (fun i ↦ MvPolynomial.aeval x (closing A D i)) = 0
  rw [hclose, dotProduct_sub, Matrix.sub_mulVec, dotProduct_sub,
    Matrix.smul_mulVec, dotProduct_smul, hs A, hs D, smul_zero, sub_zero,
    Matrix.dotProduct_mulVec, Matrix.vecMul_sub, Matrix.vecMul_smul,
    hr A, hr D, smul_zero, sub_zero, zero_dotProduct, sub_self]

/-- Both roots used in the double-root rescaling are simple over the complex numbers. -/
theorem exists_simple_quadratic_root (b c : ℂ) (hb : b ≠ 0) (hc : c ≠ 0) :
    ∃ ζ : ℂ, c * ζ ^ 2 = b ∧ 2 * c * ζ ≠ 0 := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (b / c) (by decide : 0 < 2)
  have hroot : c * ζ ^ 2 = b := by rw [hζ]; field_simp
  have hne : ζ ≠ 0 := by
    intro hz
    exact hb (by simpa only [hz, zero_pow (by decide : 2 ≠ 0), mul_zero] using hroot.symm)
  exact ⟨ζ, hroot, mul_ne_zero (mul_ne_zero (by norm_num) hc) hne⟩

/-- The first three closing equations imply the fourth on the normalized chart. -/
theorem closing_last_eq_zero {R : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R]
    (A D : AssemblyMatrix) (x : Variable → R)
    (hrecip : ∀ i, x (.p i) * x (.q i) = 1) (hp : x (.p 3) ≠ 0)
    (hclosing : ∀ i : Fin 4, i ≠ 3 → MvPolynomial.aeval x (closing A D i) = 0) :
    MvPolynomial.aeval x (closing A D 3) = 0 := by
  have h := closing_dot_eq_zero A D x hrecip
  rw [Fin.sum_univ_castSucc] at h
  have hsum : (∑ i : Fin 3, x (.p i.castSucc) *
      MvPolynomial.aeval x (closing A D i.castSucc)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [hclosing i.castSucc (by exact Fin.castSucc_ne_last i), mul_zero]
  rw [hsum, zero_add] at h
  exact (mul_eq_zero.mp h).resolve_left hp

/-- Polynomial evaluation commutes with the power-series embedding into Laurent series. -/
theorem eval_series_to_laurent (Q : AbsorptionPolynomial.Ring)
    (x : Variable → PowerSeries ℂ) :
    MvPolynomial.aeval (fun i ↦ (x i : LaurentSeries ℂ)) Q =
      (MvPolynomial.eval x (MvPolynomial.map PowerSeries.C Q) : LaurentSeries ℂ) := by
  rw [MvPolynomial.eval_map]
  change MvPolynomial.eval₂ ((HahnSeries.ofPowerSeries ℤ ℂ).comp PowerSeries.C)
    (fun i ↦ (x i : LaurentSeries ℂ)) Q = _
  exact (MvPolynomial.hom_eval₂ Q PowerSeries.C (HahnSeries.ofPowerSeries ℤ ℂ) x).symm

/-- Constant coefficients commute with evaluation at an arbitrary formal point. -/
theorem constantCoeff_eval_of_constants (Q : AbsorptionPolynomial.Ring)
    (x : Variable → PowerSeries ℂ) (a : Variable → ℂ)
    (hx : ∀ i, PowerSeries.constantCoeff (x i) = a i) :
    PowerSeries.constantCoeff (MvPolynomial.eval x (MvPolynomial.map PowerSeries.C Q)) =
      MvPolynomial.eval a Q := by
  rw [MvPolynomial.eval_map, MvPolynomial.eval₂_comp_left]
  have hc : PowerSeries.constantCoeff.comp PowerSeries.C = RingHom.id ℂ := by
    ext c
    simp
  have hxa : PowerSeries.constantCoeff ∘ x = a := funext hx
  rw [hc, hxa, MvPolynomial.eval₂_id]

/-- The cubic derivative resultant commutes with maps into a characteristic-zero domain. -/
theorem map_charpoly_resultant {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (f : AbsorptionPolynomial.Ring →+* R) (M : Matrix (Fin 3) (Fin 3)
      AbsorptionPolynomial.Ring) :
    f (M.charpoly.resultant M.charpoly.derivative) =
      (f.mapMatrix M).charpoly.resultant (f.mapMatrix M).charpoly.derivative := by
  have hdeg : M.charpoly.natDegree = 3 := by
    simpa only [Fintype.card_fin] using Matrix.charpoly_natDegree_eq_dim M
  have hdeg' : (f.mapMatrix M).charpoly.natDegree = 3 := by
    simpa only [Fintype.card_fin] using Matrix.charpoly_natDegree_eq_dim (f.mapMatrix M)
  have hderiv : M.charpoly.derivative.natDegree = 2 := by
    rw [Polynomial.natDegree_derivative, hdeg]
  have hderiv' : (f.mapMatrix M).charpoly.derivative.natDegree = 2 := by
    rw [Polynomial.natDegree_derivative, hdeg']
  have hr := Polynomial.resultant_map_map M.charpoly M.charpoly.derivative
    M.charpoly.natDegree M.charpoly.derivative.natDegree f
  rw [← Polynomial.derivative_map, ← Matrix.charpoly_map] at hr
  rw [hdeg, hderiv] at hr
  rw [hdeg, hderiv, hdeg', hderiv']
  exact hr.symm

/-- The regular open product is independent of the inverse-open coordinate. -/
theorem regularOpen_eval_congr {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [Algebra ℂ R] (A D : AssemblyMatrix) (x y : Variable → R)
    (hxy : ∀ i, i ≠ .inverseOpen → x i = y i) :
    MvPolynomial.aeval x (regularOpen A D) = MvPolynomial.aeval y (regularOpen A D) := by
  let f : AbsorptionPolynomial.Ring →+* R := (MvPolynomial.aeval x).toRingHom
  let g : AbsorptionPolynomial.Ring →+* R := (MvPolynomial.aeval y).toRingHom
  have hp (i) := hxy (.p i) (by simp)
  have hq (i) := hxy (.q i) (by simp)
  have hv (ij) := hxy (.v ij) (by simp)
  have hη := hxy .eta (by simp)
  have hε := hxy .epsilon (by simp)
  have hr (M : AssemblyMatrix) : f.mapMatrix (residual M) = g.mapMatrix (residual M) := by
    ext i j
    by_cases hij : i = j <;>
      simp [f, g, AbsorptionPolynomial.residual, Matrix.vecMul, dotProduct,
        RingHom.mapMatrix_apply, p, q, hp, hq, hij]
  have hconst {m n : Type} (M : Matrix m n ℂ) :
      (M.map MvPolynomial.C).map f = (M.map MvPolynomial.C).map g := by
    ext i j
    simp [f, g]
  have hsmul (φ : AbsorptionPolynomial.Ring →+* R)
      (r : AbsorptionPolynomial.Ring) (M : Matrix (Fin 4) (Fin 4)
        AbsorptionPolynomial.Ring) : φ.mapMatrix (r • M) = φ r • φ.mapMatrix M := by
    ext i j
    simp [RingHom.mapMatrix_apply, smul_eq_mul]
  have hl₁ : f.mapMatrix (l₁ A D) = g.mapMatrix (l₁ A D) := by
    have hη' : f eta = g eta := by simpa [f, g, eta] using hη
    rw [l₁, map_sub, map_sub, hsmul, hsmul, hη', hr A, hr D]
  have hl₂ : f.mapMatrix (l₂ D) = g.mapMatrix (l₂ D) := by
    have hh : f.mapMatrix h = g.mapMatrix h := by
      ext i j
      by_cases hij : i = j <;>
        simp [h, f, g, RingHom.mapMatrix_apply, q, hq, hij]
    have hε' : f epsilon = g epsilon := by simpa [f, g, epsilon] using hε
    rw [l₂, map_add, map_add, hsmul, hsmul, hh, hε', hr D]
  have hc₁ : f.mapMatrix (c₁ A D) = g.mapMatrix (c₁ A D) := by
    change (c₁ A D).map f = (c₁ A D).map g
    simp only [c₁, Matrix.map_mul]
    rw [hconst assemblyP, hconst assemblyE]
    exact congrArg (fun M ↦ (assemblyP.map MvPolynomial.C).map g * M *
      (assemblyE.map MvPolynomial.C).map g) hl₁
  have hc₂ : f.mapMatrix (c₂ D) = g.mapMatrix (c₂ D) := by
    change (c₂ D).map f = (c₂ D).map g
    simp only [c₂, Matrix.map_mul]
    rw [hconst assemblyP, hconst assemblyE]
    exact congrArg (fun M ↦ (assemblyP.map MvPolynomial.C).map g * M *
      (assemblyE.map MvPolynomial.C).map g) hl₂
  have hv' : f.mapMatrix v = g.mapMatrix v := by
    ext i j
    simpa [f, g, v, RingHom.mapMatrix_apply] using hv (i, j)
  have hprod : f (∏ i, p i) = g (∏ i, p i) := by
    rw [map_prod, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    simpa [f, g, p] using hp i
  have hM : f.mapMatrix (v * c₁ A D) = g.mapMatrix (v * c₁ A D) := by
    rw [map_mul, map_mul, hv', hc₁]
  change f (regularOpen A D) = g (regularOpen A D)
  simp only [regularOpen, map_mul]
  rw [hprod, RingHom.map_det, RingHom.map_det, hc₂,
    map_charpoly_resultant, map_charpoly_resultant, hM]

/-- The regular open product has zero tangent in its unused inverse coordinate. -/
private theorem tangent_regularOpen_zero (A D : AssemblyMatrix) (a w : Variable → ℂ)
    (hw : ∀ i, i ≠ .inverseOpen → w i = 0) : tangent a w (regularOpen A D) = 0 := by
  let y : Variable → AbsorptionPolynomial.Ring :=
    fun i ↦ if i = .inverseOpen then 0 else MvPolynomial.X i
  have hy (i) : tangent a w (y i) = 0 := by
    by_cases hi : i = .inverseOpen
    · simp [y, hi]
    · simp [y, hi, tangent_X, hw i hi]
  have he := regularOpen_eval_congr A D MvPolynomial.X y (by
    intro i hi
    simp [y, hi])
  rw [MvPolynomial.aeval_X_left_apply] at he
  rw [he]
  exact tangent_aeval_zero a w y hy _

/-- Restore the parameter factor in the inverse-open coordinate over the Laurent field. -/
def RegularSeriesPoint.toFormal {A D : AssemblyMatrix} {p₀ : AssemblyVector} {order : ℕ}
    (F : RegularSeriesPoint A D p₀ order) : AbsorptionFormalPoint A D p₀ order := by
  have : CharZero (LaurentSeries ℂ) :=
    charZero_of_injective_algebraMap (algebraMap ℂ (LaurentSeries ℂ)).injective
  let y : Variable → LaurentSeries ℂ := fun i ↦ (F.values i : LaurentSeries ℂ)
  have hε : y .epsilon ≠ 0 := by
    change (HahnSeries.ofPowerSeries ℤ ℂ) (F.values .epsilon) ≠ 0
    rw [F.epsilon_eq]
    intro hz
    apply pow_ne_zero order (PowerSeries.X_ne_zero (R := ℂ))
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    exact hz.trans (map_zero (HahnSeries.ofPowerSeries ℤ ℂ)).symm
  let point : Variable → LaurentSeries ℂ := fun i ↦
    if i = .inverseOpen then (y .epsilon)⁻¹ * y .inverseOpen else y i
  have hpoint (i) (hi : i ≠ .inverseOpen) : point i = y i := by simp [point, hi]
  have hopen : y .inverseOpen * MvPolynomial.aeval y (regularOpen A D) = 1 := by
    rw [eval_series_to_laurent]
    change (F.values .inverseOpen : LaurentSeries ℂ) *
      (MvPolynomial.eval F.values (MvPolynomial.map PowerSeries.C (regularOpen A D)) :
        LaurentSeries ℂ) = 1
    rw [← PowerSeries.coe_mul, F.inverse_open, PowerSeries.coe_one]
  refine { point := point
           pSeries := fun i ↦ F.values (.p i)
           zSeries := fun i ↦ F.values (.z i)
           etaSeries := F.values .eta
           p_constant := F.p_constant
           z_constant := F.z_constant
           eta_constant := F.eta_constant
           point_p := fun i ↦ by simp [point, y]
           point_z := fun i ↦ by simp [point, y]
           point_eta := by simp [point, y]
           point_epsilon := by simp [point, y, F.epsilon_eq]
           equations := ?_ }
  intro e
  by_cases he : e = .openCondition
  · subst e
    have hprod : openProduct A D = epsilon * regularOpen A D := by
      dsimp [openProduct, regularOpen]
      ring
    simp only [generator, map_sub, map_mul, MvPolynomial.aeval_X, map_one]
    rw [hprod, map_mul, regularOpen_eval_congr A D point y hpoint]
    have hevalε : MvPolynomial.aeval point epsilon = y .epsilon := by
      simp [epsilon, point]
    rw [hevalε]
    change (y .epsilon)⁻¹ * y .inverseOpen *
      (y .epsilon * MvPolynomial.aeval y (regularOpen A D)) - 1 = 0
    calc
      _ = (y .epsilon)⁻¹ * y .epsilon *
          (y .inverseOpen * MvPolynomial.aeval y (regularOpen A D)) - 1 := by ring
      _ = 0 := by rw [inv_mul_cancel₀ hε, one_mul, hopen, sub_self]
  · rw [generator_eval_congr A D point y hpoint e he, eval_series_to_laurent,
      F.equations e he, PowerSeries.coe_zero]

/-- A solution of the square simple system satisfies every regular absorption equation. -/
def regularPointOfSimpleSystem (A D : AssemblyMatrix) (p₀ gauge : AssemblyVector)
    (order : ℕ) (x : Variable → PowerSeries ℂ)
    (hp : ∀ i, PowerSeries.constantCoeff (x (.p i)) = p₀ i)
    (hz : ∀ i, PowerSeries.constantCoeff (x (.z i)) = 0)
    (hη : PowerSeries.constantCoeff (x .eta) = 0) (hp₃ : p₀ 3 ≠ 0)
    (hsolve : ∀ i, MvPolynomial.eval x
      (MvPolynomial.map PowerSeries.C (simpleSystem A D p₀ gauge i)) =
        if i = .epsilon then PowerSeries.X ^ order else 0) :
    RegularSeriesPoint A D p₀ order := by
  have hs (i) : MvPolynomial.aeval x (simpleSystem A D p₀ gauge i) =
      if i = .epsilon then PowerSeries.X ^ order else 0 := by
    rw [MvPolynomial.aeval_def, ← MvPolynomial.eval_map]
    exact hsolve i
  have hrecip (i) : x (.p i) * x (.q i) = 1 := by
    simpa [simpleSystem, generator, p, q, sub_eq_zero] using hs (.q i)
  have hpne : x (.p 3) ≠ 0 := by
    intro heq
    apply hp₃
    rw [← hp 3, heq, map_zero]
  have hclosing (i : Fin 4) (hi : i ≠ 3) :
      MvPolynomial.aeval x (closing A D i) = 0 := by
    simpa [simpleSystem, hi, generator] using hs (.p i)
  have hgen (e : Equation) (he : e ≠ .openCondition) :
      MvPolynomial.aeval x (generator A D e) = 0 := by
    cases e with
    | normalized => simpa [simpleSystem] using hs (.p 3)
    | reciprocal i => simpa [simpleSystem] using hs (.q i)
    | middle i => simpa [simpleSystem] using hs (.z i)
    | closing i =>
        by_cases hi : i = 3
        · subst i
          exact closing_last_eq_zero A D x hrecip hpne hclosing
        · exact hclosing i hi
    | matrixInverse ij => simpa [simpleSystem] using hs (.v ij)
    | openCondition => exact (he rfl).elim
  refine { values := x
           p_constant := hp
           z_constant := hz
           eta_constant := hη
           epsilon_eq := ?_
           equations := ?_
           inverse_open := ?_ }
  · simpa [simpleSystem, epsilon] using hs .epsilon
  · intro e he
    rw [MvPolynomial.eval_map]
    exact hgen e he
  · rw [MvPolynomial.eval_map]
    change x .inverseOpen * MvPolynomial.aeval x (regularOpen A D) = 1
    simpa [simpleSystem, sub_eq_zero] using hs .inverseOpen

/-- A nonsingular finite polynomial chart produces a regular formal absorption point.
Its polynomial certificates are checked after substitution, coefficient by coefficient. -/
theorem PolynomialChart.exists_regular {A D : AssemblyMatrix} {p₀ : AssemblyVector}
    {order : ℕ} (chart : PolynomialChart A D p₀ order)
    (hdet : (simpleJacobian chart.system chart.base).det ≠ 0) :
    ∃ (x : Variable → PowerSeries ℂ) (F : RegularSeriesPoint A D p₀ order),
      x .epsilon = PowerSeries.X ∧ ∀ i,
        F.values i = MvPolynomial.eval₂ PowerSeries.C x (chart.decode i) := by
  obtain ⟨x, hx, hsolve⟩ := exists_parametrized_solution chart.system chart.base 1
    (by decide) chart.zero hdet
  let f : AbsorptionPolynomial.Ring →+* PowerSeries ℂ :=
    MvPolynomial.eval₂Hom PowerSeries.C x
  have hs (i) : f (chart.system i) = if i = .epsilon then PowerSeries.X else 0 := by
    change MvPolynomial.eval₂ PowerSeries.C x (chart.system i) = _
    simpa only [MvPolynomial.eval_map, pow_one] using hsolve i
  have hε : x .epsilon = PowerSeries.X := by
    simpa [chart.epsilon_system, f, epsilon] using hs .epsilon
  have hfε : f epsilon = PowerSeries.X := by simpa [f, epsilon] using hε
  let values : Variable → PowerSeries ℂ := fun i ↦ f (chart.decode i)
  have hcomp : f.comp MvPolynomial.C = PowerSeries.C := by
    ext c
    simp [f]
  have hread (Q : AbsorptionPolynomial.Ring) :
      MvPolynomial.eval values (MvPolynomial.map PowerSeries.C Q) =
        f (MvPolynomial.eval₂ MvPolynomial.C chart.decode Q) := by
    rw [MvPolynomial.eval_map]
    have hh := MvPolynomial.hom_eval₂ Q MvPolynomial.C f chart.decode
    rw [hcomp] at hh
    exact hh.symm
  have hcc (Q : AbsorptionPolynomial.Ring) :
      PowerSeries.constantCoeff (f Q) = MvPolynomial.eval chart.base Q := by
    change PowerSeries.constantCoeff (MvPolynomial.eval₂ PowerSeries.C x Q) = _
    rw [← MvPolynomial.eval_map]
    exact constantCoeff_eval_of_constants Q x chart.base hx
  have hcert (H : Variable → AbsorptionPolynomial.Ring) (hH : H .epsilon = 0) :
      f (∑ i, H i * chart.system i) = 0 := by
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_mul]
    by_cases hi : i = .epsilon
    · subst i
      rw [hH, map_zero, zero_mul]
    · rw [hs i, ite_eq_right hi, mul_zero]
  let F : RegularSeriesPoint A D p₀ order :=
    { values := values
      p_constant := fun i ↦ (hcc _).trans (chart.p_base i)
      z_constant := fun i ↦ (hcc _).trans (chart.z_base i)
      eta_constant := (hcc _).trans chart.eta_base
      epsilon_eq := by
        change f (chart.decode .epsilon) = _
        rw [chart.epsilon_decode, map_pow, hfε]
      equations := by
        intro e he
        obtain ⟨H, hH, hE⟩ := chart.generator_certificate e he
        rw [hread, hE, hcert H hH]
      inverse_open := by
        obtain ⟨H, hH, hE⟩ := chart.open_certificate
        have hh := congrArg f hE
        rw [hcert H hH] at hh
        simp only [map_sub, map_mul, map_one, sub_eq_zero] at hh
        rw [hread]
        exact hh }
  exact ⟨x, F, hε, fun _ ↦ rfl⟩

end AbsorptionLift

/-- The cofactor kernel vector obtained by omitting the last coordinate. -/
def absorptionCofactor (A : AssemblyMatrix) : AssemblyVector :=
  ![(assemblySkew A) 1 2, -(assemblySkew A) 0 2, (assemblySkew A) 0 1, 0]

/-- The simple Pfaffian coefficient is the transverse pairing with this kernel vector. -/
theorem absorptionCofactor_pairing (A D : AssemblyMatrix) (p₀ : AssemblyVector)
    (hp : (assemblySkew A).mulVec p₀ = 0) :
    absorptionCofactor A ⬝ᵥ (assemblySkew D).mulVec p₀ =
      -p₀ 3 * assemblyPfaffianLinear (assemblySkew A) (assemblySkew D) := by
  have h₀ := congrFun hp 0
  have h₁ := congrFun hp 1
  have h₂ := congrFun hp 2
  simp [assemblySkew, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h₀ h₁ h₂
  simp [absorptionCofactor, assemblyPfaffianLinear, assemblyPfaffian,
    assemblySkew, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  linear_combination -(D 0 1 - D 1 0) * h₂ + (D 0 2 - D 2 0) * h₁ -
    (D 1 2 - D 2 1) * h₀

/-- At a Pfaffian zero the cofactor vector belongs to the skew kernel. -/
theorem absorptionCofactor_kernel (A : AssemblyMatrix)
    (hpf : assemblyPfaffian (assemblySkew A) = 0) :
    (assemblySkew A).mulVec (absorptionCofactor A) = 0 := by
  have hpf' := hpf
  simp only [assemblyPfaffian, assemblySkew, Matrix.sub_apply,
    Matrix.transpose_apply] at hpf'
  ext i
  fin_cases i <;> simp [assemblySkew, absorptionCofactor, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ]
  all_goals first | ring1 | linear_combination -hpf'

/-- Two independent kernel vectors span the kernel of a rank-two four-by-four matrix. -/
theorem absorption_kernel_span_pair (S : AssemblyMatrix) (p k : AssemblyVector)
    (hrank : S.rank = 2) (hp : S.mulVec p = 0) (hk : S.mulVec k = 0)
    (hli : LinearIndependent ℂ ![p, k]) :
    LinearMap.ker S.mulVecLin = Submodule.span ℂ {p, k} := by
  have hle : Submodule.span ℂ {p, k} ≤ LinearMap.ker S.mulVecLin := by
    apply Submodule.span_le.mpr
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · exact hp
    · exact hk
  have hspan : Module.finrank ℂ (Submodule.span ℂ {p, k}) = 2 := by
    rw [← Matrix.range_cons_cons_empty p k ![]]
    exact finrank_span_eq_card hli
  have hker : Module.finrank ℂ (LinearMap.ker S.mulVecLin) = 2 := by
    have h := S.mulVecLin.finrank_range_add_finrank_ker
    change S.rank + Module.finrank ℂ (LinearMap.ker S.mulVecLin) =
      Module.finrank ℂ AssemblyVector at h
    have hdim : Module.finrank ℂ AssemblyVector = 4 := by simp [AssemblyVector]
    rw [hrank, hdim] at h
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle (hspan.trans hker.symm)).symm

/-- The remaining finite simple-case chart problem. All witnesses and equations here are
over `ℂ`: choose the linear gauge and a normalized base point at which the displayed square
system has nonzero Jacobian determinant. This contains no formal-series existence claim. -/
def Gap_AbsorptionSimpleJacobian : Prop :=
  ∀ (A D : AssemblyMatrix) (p₀ k : AssemblyVector), AbsorptionBaseData A D p₀ k →
    assemblyPfaffianLinear (assemblySkew A) (assemblySkew D) ≠ 0 →
    ∃ (gauge : AssemblyVector) (a : AbsorptionPolynomial.Variable → ℂ),
      (∀ i, a (.p i) = p₀ i) ∧ (∀ i, a (.z i) = 0) ∧ a .eta = 0 ∧
      (∀ i, MvPolynomial.eval a (AbsorptionLift.simpleSystem A D p₀ gauge i) = 0) ∧
      (AbsorptionLift.simpleJacobian (AbsorptionLift.simpleSystem A D p₀ gauge) a).det ≠ 0

/-- Injectivity of the three-dimensional geometric Jacobian after fixing a gauge. -/
def AbsorptionSimpleTransverse (A D : AssemblyMatrix) (p₀ gauge : AssemblyVector) : Prop :=
  ∀ (w : AssemblyVector) (τ : ℂ), (∑ i, w i) = 0 → gauge ⬝ᵥ w = 0 →
    (assemblySkew A).mulVec w - τ • (assemblySkew D).mulVec p₀ = 0 → w = 0 ∧ τ = 0

/-- The gauge-selection part of the simple finite chart, without reciprocal, inverse-matrix,
or open-product coordinates. -/
def Gap_AbsorptionSimpleTransverseGauge : Prop :=
  ∀ (A D : AssemblyMatrix) (p₀ k : AssemblyVector), AbsorptionBaseData A D p₀ k →
    assemblyPfaffianLinear (assemblySkew A) (assemblySkew D) ≠ 0 →
    ∃ gauge, AbsorptionSimpleTransverse A D p₀ gauge

/-- Restore the auxiliary coordinates and their invertible diagonal Jacobian blocks after
the geometric Jacobian has already been proved injective. -/
def Gap_AbsorptionSimpleJacobianBlocks : Prop :=
  ∀ (A D : AssemblyMatrix) (p₀ k gauge : AssemblyVector), AbsorptionBaseData A D p₀ k →
    AbsorptionSimpleTransverse A D p₀ gauge →
    ∃ a : AbsorptionPolynomial.Variable → ℂ,
      (∀ i, a (.p i) = p₀ i) ∧ (∀ i, a (.z i) = 0) ∧ a .eta = 0 ∧
      (∀ i, MvPolynomial.eval a (AbsorptionLift.simpleSystem A D p₀ gauge i) = 0) ∧
      (AbsorptionLift.simpleJacobian (AbsorptionLift.simpleSystem A D p₀ gauge) a).det ≠ 0

namespace AbsorptionLift

open AbsorptionPolynomial

attribute [local simp] tangent_C tangent_one tangent_X tangent_mul

private theorem simpleSystem_nonsingular (A D : AssemblyMatrix) (p₀ gauge : AssemblyVector)
    (a : Variable → ℂ) (hp : ∀ i, p₀ i ≠ 0)
    (hker : (assemblySkew A).mulVec p₀ = 0)
    (hap : ∀ i, a (.p i) = p₀ i) (haz : ∀ i, a (.z i) = 0)
    (haη : a .eta = 0) (haε : a .epsilon = 0)
    (hzero : ∀ i, MvPolynomial.eval a (simpleSystem A D p₀ gauge i) = 0)
    (htrans : AbsorptionSimpleTransverse A D p₀ gauge) :
    (simpleJacobian (simpleSystem A D p₀ gauge) a).det ≠ 0 := by
  classical
  let J := simpleJacobian (simpleSystem A D p₀ gauge) a
  have hinj : Function.Injective J.mulVec := by
    change Function.Injective J.mulVecLin
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    have he (i) : tangent a w (simpleSystem A D p₀ gauge i) = 0 := by
      rw [tangent_eq_sum]
      exact congrFun hw i
    have hε : w .epsilon = 0 := by simpa [simpleSystem, epsilon] using he .epsilon
    have hnorm : (∑ i, w (.p i)) = 0 := by
      simpa [simpleSystem, generator, p] using he (.p 3)
    have hgauge : gauge ⬝ᵥ (fun i ↦ w (.p i)) = 0 := by
      simpa [simpleSystem, p, dotProduct] using he .eta
    have hz (i) : w (.z i) = 0 := by
      simpa [simpleSystem, generator, middle, Matrix.mulVec, dotProduct,
        Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, apply_ite, epsilon, z, haz, haε, hε] using he (.z i)
    let G : AssemblyVector := (assemblySkew A).mulVec (fun i ↦ w (.p i)) -
      w .eta • (assemblySkew D).mulVec p₀
    have hGfirst (i : Fin 4) (hi : i ≠ 3) : G i = 0 := by
      simpa [simpleSystem, hi, generator, closing, G, Matrix.mulVec, dotProduct,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, p, z, eta, haz, haη, hap, hz,
        RingHom.mapMatrix_apply, Matrix.map_apply, sub_mul, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.mul_sum,
        mul_assoc, sub_eq_add_neg, add_comm] using he (.p i)
    have hleft : Matrix.vecMul p₀ (assemblySkew A) = 0 := by
      have hskew : (assemblySkew A).transpose = -(assemblySkew A) := by
        simp [assemblySkew, Matrix.transpose_sub]
      rw [← Matrix.mulVec_transpose, hskew, Matrix.neg_mulVec, hker, neg_zero]
    have hDdot : p₀ ⬝ᵥ (assemblySkew D).mulVec p₀ = 0 := by
      rw [assemblySkew, Matrix.sub_mulVec, dotProduct_sub, Matrix.mulVec_transpose,
        Matrix.dotProduct_mulVec, dotProduct_comm, sub_self]
    have hdot : p₀ ⬝ᵥ G = 0 := by
      dsimp only [G]
      rw [dotProduct_sub, dotProduct_smul, hDdot, smul_zero, sub_zero,
        Matrix.dotProduct_mulVec, hleft, zero_dotProduct]
    have hG : G = 0 := by
      have hs : (∑ i, p₀ i * G i) = 0 := hdot
      rw [Fin.sum_univ_castSucc] at hs
      have hsum : (∑ i : Fin 3, p₀ i.castSucc * G i.castSucc) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [hGfirst i.castSucc (Fin.castSucc_ne_last i), mul_zero]
      rw [hsum, zero_add] at hs
      have hlast := (mul_eq_zero.mp hs).resolve_left (hp 3)
      ext i
      by_cases hi : i = 3
      · subst i; exact hlast
      · exact hGfirst i hi
    obtain ⟨hwp, hη⟩ := htrans (fun i ↦ w (.p i)) (w .eta) hnorm hgauge hG
    have hwp' (i) : w (.p i) = 0 := congrFun hwp i
    have hq (i) : w (.q i) = 0 := by
      have hh : p₀ i * w (.q i) = 0 := by
        simpa [simpleSystem, generator, p, q, hwp', hap] using he (.q i)
      exact (mul_eq_zero.mp hh).resolve_left (hp i)
    have hdc₂ (i j) : tangent a w (c₂ D i j) = 0 := by
      simp [c₂, l₂, h, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.diagonal_apply, apply_ite, smul_eq_mul,
        q, epsilon, hq, haε, hε, RingHom.mapMatrix_apply]
    let C₂ := (MvPolynomial.eval a).mapMatrix (c₂ D)
    let V : Matrix (Fin 3) (Fin 3) ℂ := fun i j ↦ a (.v (i, j))
    let W : Matrix (Fin 3) (Fin 3) ℂ := fun i j ↦ w (.v (i, j))
    have hCV : C₂ * V = 1 := by
      ext i j
      change (∑ x, MvPolynomial.eval a (c₂ D i x) * a (.v (x, j))) =
        (1 : Matrix (Fin 3) (Fin 3) ℂ) i j
      by_cases hij : i = j <;>
        simpa [simpleSystem, generator, v, Matrix.sub_apply, Matrix.mul_apply,
          Matrix.one_apply, hij, sub_eq_zero] using hzero (.v (i, j))
    have hCW : C₂ * W = 0 := by
      ext i j
      change (∑ x, MvPolynomial.eval a (c₂ D i x) * w (.v (x, j))) = 0
      simpa [simpleSystem, generator, v, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.one_apply, RingHom.mapMatrix_apply, apply_ite, hdc₂] using he (.v (i, j))
    have hunit : IsUnit C₂ := (Matrix.isUnit_iff_isUnit_det C₂).mpr
      (isUnit_iff_ne_zero.mpr (Matrix.det_ne_zero_of_right_inverse hCV))
    have hW : W = 0 := hunit.mul_left_cancel (by simpa using hCW)
    have hv (ij) : w (.v ij) = 0 := congrFun (congrFun hW ij.1) ij.2
    have hrest (i) (hi : i ≠ .inverseOpen) : w i = 0 := by
      cases i with
      | p i => exact hwp' i
      | z i => exact hz i
      | q i => exact hq i
      | v ij => exact hv ij
      | eta => exact hη
      | epsilon => exact hε
      | inverseOpen => exact (hi rfl).elim
    have hregular := tangent_regularOpen_zero A D a w hrest
    have hopen : MvPolynomial.eval a (regularOpen A D) ≠ 0 := by
      have hh : a .inverseOpen * MvPolynomial.eval a (regularOpen A D) = 1 := by
        simpa [simpleSystem, sub_eq_zero] using hzero .inverseOpen
      intro h
      rw [h, mul_zero] at hh
      exact zero_ne_one hh
    have hinv : w .inverseOpen = 0 := by
      have hh : w .inverseOpen * MvPolynomial.eval a (regularOpen A D) = 0 := by
        simpa [simpleSystem, hregular] using he .inverseOpen
      exact (mul_eq_zero.mp hh).resolve_right hopen
    funext i
    by_cases hi : i = .inverseOpen
    · subst i; exact hinv
    · exact hrest i hi
  exact isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det J).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj))

private theorem exists_simpleSystem_base (A D : AssemblyMatrix) (p₀ gauge : AssemblyVector)
    (hp : AssemblyNormalizedPoint p₀) (hker : (assemblySkew A).mulVec p₀ = 0)
    (hquot : AssemblyQuotientSimple A p₀) :
    ∃ a : Variable → ℂ, (∀ i, a (.p i) = p₀ i) ∧ (∀ i, a (.z i) = 0) ∧
      a .eta = 0 ∧ a .epsilon = 0 ∧
      ∀ i, MvPolynomial.eval a (simpleSystem A D p₀ gauge i) = 0 := by
  classical
  let C₁ := assemblyP * assemblyResidual A p₀ * assemblyE
  let C₂ := assemblyP * assemblyH p₀ * assemblyE
  obtain ⟨hdet, S, d, hd, heig⟩ := hquot
  have hsep : (C₂⁻¹ * C₁).charpoly.Separable := by
    rw [show C₂⁻¹ * C₁ = S.val * Matrix.diagonal d * S.inv from heig,
      Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, S.inv_val, Matrix.one_mul,
      Matrix.charpoly_diagonal]
    exact Polynomial.separable_prod_X_sub_C_iff.mpr hd
  have hresult : (C₂⁻¹ * C₁).charpoly.resultant
      (C₂⁻¹ * C₁).charpoly.derivative ≠ 0 :=
    isUnit_iff_ne_zero.mp
      ((Polynomial.isUnit_resultant_iff_isCoprime (Matrix.charpoly_monic _)).mpr hsep)
  let a₀ : Variable → ℂ
    | .p i => p₀ i
    | .q i => (p₀ i)⁻¹
    | .v ij => C₂⁻¹ ij.1 ij.2
    | _ => 0
  let f : AbsorptionPolynomial.Ring →+* ℂ := MvPolynomial.eval a₀
  have hconst {m n : Type} (M : Matrix m n ℂ) : (M.map MvPolynomial.C).map f = M := by
    ext i j
    simp [f]
  have hr (M : AssemblyMatrix) :
      f.mapMatrix (AbsorptionPolynomial.residual M) = assemblyResidual M p₀ := by
    ext i j
    by_cases hij : i = j <;>
      simp [AbsorptionPolynomial.residual, assemblyResidual,
        RingHom.mapMatrix_apply, Matrix.vecMul, dotProduct, p, q, f, a₀, hij,
        div_eq_mul_inv]
  have hsmul (r : AbsorptionPolynomial.Ring)
      (M : Matrix (Fin 4) (Fin 4) AbsorptionPolynomial.Ring) :
      f.mapMatrix (r • M) = f r • f.mapMatrix M := by
    ext i j
    simp [RingHom.mapMatrix_apply, smul_eq_mul]
  have hl₁ : f.mapMatrix (l₁ A D) = assemblyResidual A p₀ := by
    rw [l₁, map_sub, hsmul, show f eta = 0 by simp [f, eta, a₀], zero_smul, sub_zero,
      hr]
  have hH : f.mapMatrix h = assemblyH p₀ := by
    ext i j
    by_cases hij : i = j <;>
      simp [h, assemblyH, RingHom.mapMatrix_apply, q, f, a₀, hij]
  have hl₂ : f.mapMatrix (l₂ D) = assemblyH p₀ := by
    rw [l₂, map_add, hsmul, show f epsilon = 0 by simp [f, epsilon, a₀], zero_smul,
      add_zero, hH]
  have hc₁ : f.mapMatrix (c₁ A D) = C₁ := by
    change (c₁ A D).map f = _
    simp only [c₁, Matrix.map_mul]
    rw [hconst assemblyP, hconst assemblyE]
    change assemblyP * f.mapMatrix (l₁ A D) * assemblyE = C₁
    rw [hl₁]
  have hc₂ : f.mapMatrix (c₂ D) = C₂ := by
    change (c₂ D).map f = _
    simp only [c₂, Matrix.map_mul]
    rw [hconst assemblyP, hconst assemblyE]
    change assemblyP * f.mapMatrix (l₂ D) * assemblyE = C₂
    rw [hl₂]
  have hv : f.mapMatrix v = C₂⁻¹ := by
    ext i j
    simp [v, f, a₀, RingHom.mapMatrix_apply]
  have hopenval : f (regularOpen A D) = (∏ i, p₀ i) * C₂.det *
      (C₂⁻¹ * C₁).charpoly.resultant (C₂⁻¹ * C₁).charpoly.derivative := by
    rw [regularOpen, map_mul, map_mul, map_prod, f.map_det, hc₂,
      map_charpoly_resultant, map_mul, hv, hc₁]
    simp [f, p, a₀]
  have hopen : f (regularOpen A D) ≠ 0 := by
    rw [hopenval]
    exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hp.1 i))
      hdet) hresult
  have hgen₀ (e : Equation) (he : e ≠ .openCondition) : f (generator A D e) = 0 := by
    cases e with
    | normalized => simp [generator, p, f, a₀, hp.2]
    | reciprocal i => simp [generator, p, q, f, a₀, hp.1 i]
    | middle i =>
        simp [generator, middle, Matrix.mulVec, dotProduct,
          Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, z, epsilon, f, a₀]
    | closing i =>
        simpa [generator, closing, Matrix.mulVec, dotProduct, Matrix.sub_apply,
          Matrix.smul_apply, smul_eq_mul, p, z, eta, f, a₀, RingHom.mapMatrix_apply]
          using congrFun hker i
    | matrixInverse ij =>
        have hh : f.mapMatrix (c₂ D * v) = 1 := by
          rw [map_mul, hc₂, hv, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)]
        have hhij := congrFun (congrFun hh ij.1) ij.2
        by_cases hij : ij.1 = ij.2 <;>
          simpa [generator, RingHom.mapMatrix_apply, Matrix.sub_apply,
            Matrix.one_apply, hij, sub_eq_zero] using hhij
    | openCondition => exact (he rfl).elim
  let a : Variable → ℂ := fun i ↦
    if i = .inverseOpen then (f (regularOpen A D))⁻¹ else a₀ i
  have ha (i) (hi : i ≠ .inverseOpen) : a i = a₀ i := by simp [a, hi]
  have hgen (e : Equation) (he : e ≠ .openCondition) :
      MvPolynomial.eval a (generator A D e) = 0 :=
    (generator_eval_congr A D a a₀ ha e he).trans (hgen₀ e he)
  have hreg : MvPolynomial.eval a (regularOpen A D) = f (regularOpen A D) :=
    regularOpen_eval_congr A D a a₀ ha
  refine ⟨a, (by intro i; simp [a, a₀]), (by intro i; simp [a, a₀]),
    (by simp [a, a₀]), (by simp [a, a₀]), ?_⟩
  intro i
  cases i with
  | p i =>
      by_cases hi : i = 3
      · simpa [simpleSystem, hi] using hgen .normalized (by decide)
      · simpa [simpleSystem, hi] using hgen (.closing i) (by simp)
  | z i => simpa [simpleSystem] using hgen (.middle i) (by simp)
  | q i => simpa [simpleSystem] using hgen (.reciprocal i) (by simp)
  | v ij => simpa [simpleSystem] using hgen (.matrixInverse ij) (by simp)
  | eta => simp [simpleSystem, p, a, a₀]
  | epsilon => simp [simpleSystem, epsilon, a, a₀]
  | inverseOpen =>
      simp only [simpleSystem, map_sub, map_mul, MvPolynomial.eval_X, map_one, hreg]
      change (f (regularOpen A D))⁻¹ * f (regularOpen A D) - 1 = 0
      rw [inv_mul_cancel₀ hopen, sub_self]

end AbsorptionLift

/-- The explicit reciprocal and inverse coordinates restore all auxiliary Jacobian blocks. -/
theorem gap_absorptionSimpleJacobianBlocks : Gap_AbsorptionSimpleJacobianBlocks := by
  intro A D p₀ k gauge hbase htrans
  obtain ⟨a, hap, haz, haη, haε, hzero⟩ := AbsorptionLift.exists_simpleSystem_base
    A D p₀ gauge hbase.1 hbase.2.1.2.2.1 hbase.2.2.2
  refine ⟨a, hap, haz, haη, hzero, ?_⟩
  exact AbsorptionLift.simpleSystem_nonsingular A D p₀ gauge a hbase.1.1
    hbase.2.1.2.2.1 hap haz haη haε hzero htrans

/-- An explicit coordinate gauge cuts the normalized kernel line transversely. The
Pfaffian pairing proves that the remaining scalar Jacobian block is nonzero. -/
theorem gap_absorptionSimpleTransverseGauge : Gap_AbsorptionSimpleTransverseGauge := by
  intro A D p₀ k hbase hlinear
  have hp := hbase.1
  have hrank := hbase.2.1.1
  have hpf := hbase.2.1.2.1
  have hpS := hbase.2.1.2.2.1
  let t := absorptionCofactor A
  have ht : (assemblySkew A).mulVec t = 0 := absorptionCofactor_kernel A hpf
  have ht₃ : t 3 = 0 := rfl
  have hpair : t ⬝ᵥ (assemblySkew D).mulVec p₀ ≠ 0 := by
    rw [show t = absorptionCofactor A from rfl, absorptionCofactor_pairing A D p₀ hpS]
    exact mul_ne_zero (neg_ne_zero.mpr (hp.1 3)) hlinear
  have htne : t ≠ 0 := by
    intro htzero
    apply hpair
    rw [htzero, zero_dotProduct]
  have hli : LinearIndependent ℂ ![p₀, t] := by
    apply linearIndependent_fin2.mpr
    change t ≠ 0 ∧ ∀ a : ℂ, a • t ≠ p₀
    refine ⟨htne, fun a ha ↦ ?_⟩
    have h₃ := congrFun ha 3
    exact hp.1 3 (by simpa [ht₃] using h₃.symm)
  have hspan := absorption_kernel_span_pair (assemblySkew A) p₀ t hrank hpS ht hli
  let c : ℂ := ∑ i, t i
  let u : AssemblyVector := t - c • p₀
  have hu : u ≠ 0 := by
    intro huzero
    have h₃ := congrFun huzero 3
    have hc : c = 0 := by
      have he : -c * p₀ 3 = 0 := by simpa [u, ht₃] using h₃
      exact neg_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (hp.1 3))
    apply htne
    have he : t = c • p₀ := sub_eq_zero.mp huzero
    simpa [hc] using he
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
    by_contra h
    apply hu
    funext i
    exact not_ne_iff.mp (fun hi ↦ h ⟨i, hi⟩)
  refine ⟨Pi.single j 1, ?_⟩
  intro w τ hnorm hgauge hG
  have hskew : (assemblySkew A).transpose = -(assemblySkew A) := by
    simp [assemblySkew, Matrix.transpose_sub]
  have htleft : Matrix.vecMul t (assemblySkew A) = 0 := by
    rw [← Matrix.mulVec_transpose, hskew, Matrix.neg_mulVec, ht, neg_zero]
  have hτ : τ = 0 := by
    have he := congrArg (fun v : AssemblyVector ↦ t ⬝ᵥ v) (sub_eq_zero.mp hG)
    have hleft : t ⬝ᵥ (assemblySkew A).mulVec w = 0 := by
      rw [Matrix.dotProduct_mulVec, htleft, zero_dotProduct]
    rw [hleft, dotProduct_smul, smul_eq_mul] at he
    exact (mul_eq_zero.mp he.symm).resolve_right hpair
  have hwmem : w ∈ Submodule.span ℂ {p₀, t} := by
    rw [← hspan]
    change (assemblySkew A).mulVec w = 0
    have he := sub_eq_zero.mp hG
    simpa [hτ] using he
  obtain ⟨a, b, hw⟩ := Submodule.mem_span_pair.mp hwmem
  have hα : a + b * c = 0 := by
    rw [← hw] at hnorm
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hp.2, mul_one] using hnorm
  have ha : a = -b * c := by linear_combination hα
  have hw' : w = b • u := by
    rw [← hw, ha]
    ext i
    simp only [u, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [single_one_dotProduct, hw', Pi.smul_apply, smul_eq_mul] at hgauge
  have hb : b = 0 := (mul_eq_zero.mp hgauge).resolve_right hj
  exact ⟨by rw [hw', hb, zero_smul], hτ⟩

/-- The original finite gap follows from gauge selection and the auxiliary block calculation. -/
theorem gap_absorptionSimpleJacobian_of_transverseGauge_and_blocks
    (hgauge : Gap_AbsorptionSimpleTransverseGauge)
    (hblocks : Gap_AbsorptionSimpleJacobianBlocks) : Gap_AbsorptionSimpleJacobian := by
  intro A D p₀ k hbase hlinear
  obtain ⟨gauge, htransverse⟩ := hgauge A D p₀ k hbase hlinear
  obtain ⟨a, ha⟩ := hblocks A D p₀ k gauge hbase htransverse
  exact ⟨gauge, a, ha⟩

/-- Gauge selection is proved, so only the auxiliary block calculation remains finite. -/
theorem gap_absorptionSimpleJacobian_of_blocks (hblocks : Gap_AbsorptionSimpleJacobianBlocks) :
    Gap_AbsorptionSimpleJacobian :=
  gap_absorptionSimpleJacobian_of_transverseGauge_and_blocks
    gap_absorptionSimpleTransverseGauge hblocks

/-- The simple formal lift follows from the finite complex Jacobian statement by the
proved coefficient recursion and the regular-to-Laurent readback. -/
theorem gap_absorptionSimpleFormalLift_of_jacobian
    (hJacobian : Gap_AbsorptionSimpleJacobian) : Gap_AbsorptionSimpleFormalLift := by
  intro A D p₀ k hbase hlinear
  obtain ⟨gauge, a, hp, hz, hη, hzero, hdet⟩ := hJacobian A D p₀ k hbase hlinear
  obtain ⟨x, hx, hsolve⟩ := AbsorptionLift.exists_parametrized_solution
    (AbsorptionLift.simpleSystem A D p₀ gauge) a 1 (by decide) hzero hdet
  exact ⟨(AbsorptionLift.regularPointOfSimpleSystem A D p₀ gauge 1 x
    (fun i ↦ (hx (.p i)).trans (hp i)) (fun i ↦ (hx (.z i)).trans (hz i))
    ((hx .eta).trans hη) (hbase.1.1 3) hsolve).toFormal⟩

/-- The simple lift now requires only the finite auxiliary-coordinate block calculation. -/
theorem gap_absorptionSimpleFormalLift_of_blocks (hblocks : Gap_AbsorptionSimpleJacobianBlocks) :
    Gap_AbsorptionSimpleFormalLift :=
  gap_absorptionSimpleFormalLift_of_jacobian (gap_absorptionSimpleJacobian_of_blocks hblocks)

/-- The transverse gauge and block calculation give the simple lift unconditionally. -/
theorem gap_absorptionSimpleFormalLift : Gap_AbsorptionSimpleFormalLift :=
  gap_absorptionSimpleFormalLift_of_blocks gap_absorptionSimpleJacobianBlocks

/-- The double-root blowup is a finite complex polynomial chart. Its decoded parameter is
the square of the chart parameter, and its decoded `eta` is the parameter times `zeta`.
All readback equations are exact polynomial certificates in `PolynomialChart`. -/
def Gap_AbsorptionDoublePolynomialChart : Prop :=
  ∀ (A D : AssemblyMatrix) (p₀ k : AssemblyVector), AbsorptionBaseData A D p₀ k →
    assemblyPfaffianLinear (assemblySkew A) (assemblySkew D) = 0 →
    assemblyDoubleCoefficient A D p₀ k ≠ 0 →
    ∃ chart : AbsorptionLift.PolynomialChart A D p₀ 2,
      (AbsorptionLift.simpleJacobian chart.system chart.base).det ≠ 0 ∧
      chart.decode .eta = AbsorptionPolynomial.epsilon * MvPolynomial.X .eta

/-- The double formal lift is reduced to a finite nonsingular polynomial chart, with no
further coefficient-recursion or Laurent-series hypothesis. -/
theorem gap_absorptionDoubleFormalLift_of_polynomialChart
    (hchart : Gap_AbsorptionDoublePolynomialChart) : Gap_AbsorptionDoubleFormalLift := by
  intro A D p₀ k hbase hlinear hb
  obtain ⟨chart, hdet, hη⟩ := hchart A D p₀ k hbase hlinear hb
  obtain ⟨x, F, hε, hvalues⟩ := chart.exists_regular hdet
  refine ⟨x .eta, F.toFormal, ?_⟩
  change F.values .eta = PowerSeries.X * x .eta
  rw [hvalues, hη, MvPolynomial.eval₂_mul]
  simp [AbsorptionPolynomial.epsilon, hε]

end Maxrank444
