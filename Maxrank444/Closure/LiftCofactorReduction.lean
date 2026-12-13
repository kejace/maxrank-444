module

public import Maxrank444.Closure.LiftSpanCofactor

/-!
# Cofactor reduction from the equations of a family

The hypotheses on the coordinate set are explicit: it has no affine linear
equation, its vanishing ideal is prime, and its quadratic equations span at
most one line. Together these force a constant adjugate factor or a common
cofactor divisor of degree at least two.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step1Closure.LiftCofactorReduction

open scoped Matrix
open LiftSpanCofactor

/-- Primeness of the vanishing ideal makes one entire outer-product side
vanish, uniformly over the coordinate set. -/
theorem vanishing_side {σ ι κ : Type*} (X : Set (σ → ℂ))
    (v : ι → MvPolynomial σ ℂ) (w : κ → MvPolynomial σ ℂ)
    (hprime : ∀ p q : MvPolynomial σ ℂ,
      (∀ x ∈ X, MvPolynomial.eval x (p * q) = 0) →
      (∀ x ∈ X, MvPolynomial.eval x p = 0) ∨
        (∀ x ∈ X, MvPolynomial.eval x q = 0))
    (hz : ∀ i j x, x ∈ X → MvPolynomial.eval x (v i * w j) = 0) :
    (∀ i x, x ∈ X → MvPolynomial.eval x (v i) = 0) ∨
      (∀ j x, x ∈ X → MvPolynomial.eval x (w j) = 0) := by
  exact Classical.or_iff_not_imp_left.mpr (fun hv ↦ fun j ↦
    (hprime _ _ (hz (Classical.choose (not_forall.mp hv)) j)).resolve_left
      (Classical.choose_spec (not_forall.mp hv)))

/-- If the opposite side has positive degree, the vanishing side is quadratic
and therefore has a common divisor of degree at least two. -/
theorem divisor_of_vanishing_side {σ ι κ : Type*}
    (X : Set (σ → ℂ)) (v : ι → MvPolynomial σ ℂ)
    (w : κ → MvPolynomial σ ℂ) (hv : v ≠ 0)
    (hdegree : ∀ i j, (v i * w j).totalDegree ≤ 3)
    (hvan : ∀ i x, x ∈ X → MvPolynomial.eval x (v i) = 0)
    (hlinear : ∀ p : MvPolynomial σ ℂ, p.totalDegree ≤ 1 →
      (∀ x ∈ X, MvPolynomial.eval x p = 0) → p = 0)
    (hquadratic : ∀ p q : MvPolynomial σ ℂ,
      p.totalDegree ≤ 2 → q.totalDegree ≤ 2 → p ≠ 0 →
      (∀ x ∈ X, MvPolynomial.eval x p = 0) →
      (∀ x ∈ X, MvPolynomial.eval x q = 0) → ∃ c : ℂ, q = c • p) :
    (∀ j, w j = MvPolynomial.C ((w j).coeff 0)) ∨
      ∃ g : MvPolynomial σ ℂ, 2 ≤ g.totalDegree ∧ ∀ i, g ∣ v i := by
  classical
  by_cases hw : ∀ j, w j = MvPolynomial.C ((w j).coeff 0)
  · exact Or.inl hw
  · obtain ⟨j, hj⟩ := not_forall.mp hw
    have hpos : 0 < (w j).totalDegree :=
      Nat.pos_of_ne_zero (mt MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hj)
    exact
      let hwj : w j ≠ 0 := fun hz ↦
        (Nat.ne_of_gt hpos) ((congrArg MvPolynomial.totalDegree hz).trans
          MvPolynomial.totalDegree_zero)
      let hd : ∀ i, (v i).totalDegree ≤ 2 := fun i ↦
        if hi : v i = 0 then
          (congrArg MvPolynomial.totalDegree hi).trans
            MvPolynomial.totalDegree_zero ▸ Nat.zero_le 2
        else
          Nat.le_of_succ_le_succ ((Nat.add_le_add_left hpos _).trans
            (MvPolynomial.totalDegree_mul_of_isDomain hi hwj ▸ hdegree i j))
      let ⟨i, hi⟩ := not_forall.mp (fun hz : ∀ i, v i = 0 ↦ hv (funext hz))
      Or.inr ⟨v i,
        Nat.le_of_not_lt (fun hlt ↦ hi
          (hlinear _ (Nat.le_of_lt_succ hlt) (hvan i))),
        fun k ↦
          let ⟨c, hc⟩ := hquadratic _ _ (hd i) (hd k) hi (hvan i) (hvan k)
          ⟨MvPolynomial.C c, hc.trans
            ((MvPolynomial.smul_eq_C_mul _ _).trans (mul_comm _ _))⟩⟩

/-- A cubic outer product vanishing on the family has a constant side or
a common divisor of degree at least two in all its entries. -/
theorem constant_side_or_common_divisor {σ ι κ : Type*}
    (X : Set (σ → ℂ)) (v : ι → MvPolynomial σ ℂ)
    (w : κ → MvPolynomial σ ℂ) (hv : v ≠ 0) (hw : w ≠ 0)
    (hdegree : ∀ i j, (v i * w j).totalDegree ≤ 3)
    (hz : ∀ i j x, x ∈ X → MvPolynomial.eval x (v i * w j) = 0)
    (hlinear : ∀ p : MvPolynomial σ ℂ, p.totalDegree ≤ 1 →
      (∀ x ∈ X, MvPolynomial.eval x p = 0) → p = 0)
    (hprime : ∀ p q : MvPolynomial σ ℂ,
      (∀ x ∈ X, MvPolynomial.eval x (p * q) = 0) →
      (∀ x ∈ X, MvPolynomial.eval x p = 0) ∨
        (∀ x ∈ X, MvPolynomial.eval x q = 0))
    (hquadratic : ∀ p q : MvPolynomial σ ℂ,
      p.totalDegree ≤ 2 → q.totalDegree ≤ 2 → p ≠ 0 →
      (∀ x ∈ X, MvPolynomial.eval x p = 0) →
      (∀ x ∈ X, MvPolynomial.eval x q = 0) → ∃ c : ℂ, q = c • p) :
    (∀ i, v i = MvPolynomial.C ((v i).coeff 0)) ∨
      (∀ j, w j = MvPolynomial.C ((w j).coeff 0)) ∨
      ∃ g : MvPolynomial σ ℂ, 2 ≤ g.totalDegree ∧ ∀ i j, g ∣ v i * w j := by
  exact match vanishing_side X v w hprime hz with
    | Or.inl hvan => match divisor_of_vanishing_side X v w hv hdegree hvan
        hlinear hquadratic with
      | Or.inl hc => Or.inr (Or.inl hc)
      | Or.inr ⟨g, hg, hd⟩ => Or.inr (Or.inr
          ⟨g, hg, fun i j ↦ dvd_mul_of_dvd_left (hd i) (w j)⟩)
    | Or.inr hvan => match divisor_of_vanishing_side X w v hw
        (fun j i ↦ (congrArg MvPolynomial.totalDegree (mul_comm (w j) (v i))).le.trans
          (hdegree i j)) hvan hlinear hquadratic with
      | Or.inl hc => Or.inl hc
      | Or.inr ⟨g, hg, hd⟩ => Or.inr (Or.inr
          ⟨g, hg, fun i j ↦ dvd_mul_of_dvd_right (hd j) (v i)⟩)

private theorem constant_coeff_vector_ne_zero {σ ι : Type*}
    (v : ι → MvPolynomial σ ℂ) (hv : v ≠ 0)
    (hc : ∀ i, v i = MvPolynomial.C ((v i).coeff 0)) :
    (fun i ↦ (v i).coeff 0) ≠ 0 := by
  exact fun hz ↦ hv (funext (fun i ↦ (hc i).trans
    ((congrArg MvPolynomial.C (congrFun hz i)).trans MvPolynomial.C_0)))

/-- Constant factors of the nonzero adjugate give constant polynomial kernel
vectors on the corresponding side. -/
theorem constant_kernel_of_constant_side {σ : Type*}
    (P : Matrix (Fin 4) (Fin 4) (MvPolynomial σ ℂ))
    (v w : Fin 4 → MvPolynomial σ ℂ) (hv : v ≠ 0) (hw : w ≠ 0)
    (hdet : P.det = 0) (hfac : P.adjugate = Matrix.vecMulVec v w)
    (hc : (∀ i, v i = MvPolynomial.C ((v i).coeff 0)) ∨
      (∀ j, w j = MvPolynomial.C ((w j).coeff 0))) :
    (∃ v : AssemblyVector, v ≠ 0 ∧
      P.mulVec (fun i ↦ MvPolynomial.C (v i)) = 0) ∨
    (∃ w : AssemblyVector, w ≠ 0 ∧
      Matrix.vecMul (fun j ↦ MvPolynomial.C (w j)) P = 0) := by
  exact
    let hk := kernels_of_factorization P 1 v w one_ne_zero hv hw hdet
      (hfac.trans (one_smul (MvPolynomial σ ℂ) (Matrix.vecMulVec v w)).symm)
    match hc with
    | Or.inl hc => Or.inl ⟨fun i ↦ (v i).coeff 0,
        constant_coeff_vector_ne_zero v hv hc,
        (congrArg P.mulVec (funext hc)).symm.trans hk.1⟩
    | Or.inr hc => Or.inr ⟨fun j ↦ (w j).coeff 0,
        constant_coeff_vector_ne_zero w hw hc,
        (congrArg (fun z ↦ Matrix.vecMul z P) (funext hc)).symm.trans hk.2⟩

/-- The equations of the coordinate family force a constant kernel for any
singular polynomial matrix with a nonzero cubic adjugate. -/
theorem constant_kernel_of_vanishing_adjugate {σ : Type*}
    (P : Matrix (Fin 4) (Fin 4) (MvPolynomial σ ℂ)) (X : Set (σ → ℂ))
    (hdet : P.det = 0) (hne : P.adjugate ≠ 0)
    (hcubic : ∀ i j, (P.adjugate i j).totalDegree ≤ 3)
    (hzero : ∀ i j x, x ∈ X → MvPolynomial.eval x (P.adjugate i j) = 0)
    (hlinear : ∀ p : MvPolynomial σ ℂ, p.totalDegree ≤ 1 →
      (∀ x ∈ X, MvPolynomial.eval x p = 0) → p = 0)
    (hprime : ∀ p q : MvPolynomial σ ℂ,
      (∀ x ∈ X, MvPolynomial.eval x (p * q) = 0) →
      (∀ x ∈ X, MvPolynomial.eval x p = 0) ∨
        (∀ x ∈ X, MvPolynomial.eval x q = 0))
    (hquadratic : ∀ p q : MvPolynomial σ ℂ,
      p.totalDegree ≤ 2 → q.totalDegree ≤ 2 → p ≠ 0 →
      (∀ x ∈ X, MvPolynomial.eval x p = 0) →
      (∀ x ∈ X, MvPolynomial.eval x q = 0) → ∃ c : ℂ, q = c • p) :
    (∃ v : AssemblyVector, v ≠ 0 ∧
      P.mulVec (fun i ↦ MvPolynomial.C (v i)) = 0) ∨
    (∃ w : AssemblyVector, w ≠ 0 ∧
      Matrix.vecMul (fun j ↦ MvPolynomial.C (w j)) P = 0) := by
  exact
    letI : NormalizedGCDMonoid (MvPolynomial σ ℂ) := Classical.arbitrary _
    let ⟨v, w, hfac⟩ := outer_product_of_minors P.adjugate hne
      (adjugate_minors P hdet)
    let hvw : v ≠ 0 ∧ w ≠ 0 := not_or.mp (fun hz ↦
      hne (hfac.trans (Matrix.vecMulVec_eq_zero.mpr hz)))
    let he (i j : Fin 4) : P.adjugate i j = v i * w j :=
      congrArg (fun M ↦ M i j) hfac
    match constant_side_or_common_divisor X v w hvw.1 hvw.2
        (fun i j ↦ congrArg MvPolynomial.totalDegree (he i j) ▸ hcubic i j)
        (fun i j x hx ↦ he i j ▸ hzero i j x hx) hlinear hprime hquadratic with
    | Or.inl hc => constant_kernel_of_constant_side P v w hvw.1 hvw.2
        hdet hfac (Or.inl hc)
    | Or.inr (Or.inl hc) => constant_kernel_of_constant_side P v w hvw.1 hvw.2
        hdet hfac (Or.inr hc)
    | Or.inr (Or.inr ⟨g, hg, hd⟩) => constant_kernel_of_common_factor P
        hdet hne hcubic g hg (fun i j ↦ (he i j).symm ▸ hd i j)

/-- A singular three-space containing a rank-three matrix has a common
nonzero right or left null vector under the stated equations of its family.
The set `X` consists of coordinates relative to `b`. -/
theorem common_null_of_vanishing_adjugate (H : Submodule ℂ AssemblyMatrix)
    (b : Module.Basis (Fin 3) ℂ H) (X : Set (Fin 3 → ℂ))
    (hsing : ∀ D ∈ H, D.det = 0) (hrank : ∃ D ∈ H, D.rank = 3)
    (hzero : ∀ x ∈ X,
      ((planePolynomial (fun k ↦ (b k).val)).map (MvPolynomial.eval x)).adjugate = 0)
    (hlinear : ∀ p : PlaneRing, p.totalDegree ≤ 1 →
      (∀ x ∈ X, MvPolynomial.eval x p = 0) → p = 0)
    (hprime : ∀ p q : PlaneRing,
      (∀ x ∈ X, MvPolynomial.eval x (p * q) = 0) →
      (∀ x ∈ X, MvPolynomial.eval x p = 0) ∨
        (∀ x ∈ X, MvPolynomial.eval x q = 0))
    (hquadratic : ∀ p q : PlaneRing,
      p.totalDegree ≤ 2 → q.totalDegree ≤ 2 → p ≠ 0 →
      (∀ x ∈ X, MvPolynomial.eval x p = 0) →
      (∀ x ∈ X, MvPolynomial.eval x q = 0) → ∃ c : ℂ, q = c • p) :
    (∃ v : AssemblyVector, v ≠ 0 ∧ ∀ D ∈ H, D.mulVec v = 0) ∨
      (∃ w : AssemblyVector, w ≠ 0 ∧ ∀ D ∈ H, Matrix.vecMul w D = 0) := by
  exact
    let P := planePolynomial (fun k ↦ (b k).val)
    let hz : ∀ i j x, x ∈ X → MvPolynomial.eval x (P.adjugate i j) = 0 :=
      fun i j x hx ↦
        (congrArg (fun M : AssemblyMatrix ↦ M i j)
          ((MvPolynomial.eval x).map_adjugate P)).trans
          (congrArg (fun M : AssemblyMatrix ↦ M i j) (hzero x hx))
    match constant_kernel_of_vanishing_adjugate P X
        (planePolynomial_det_zero H b hsing) (planePolynomial_adjugate_ne_zero H b hrank)
        (planePolynomial_cofactor_degree (fun k ↦ (b k).val)) hz
        hlinear hprime hquadratic with
    | Or.inl ⟨v, hv, hk⟩ => Or.inl ⟨v, hv, fun D hD ↦ funext (fun i ↦
        let e := MvPolynomial.eval (b.repr ⟨D, hD⟩)
        let hmat : P.map e = D := eval_planePolynomial_basis H b ⟨D, hD⟩
        let hh := e.map_mulVec P (fun j ↦ MvPolynomial.C (v j)) i
        by simpa only [hk, Pi.zero_apply, map_zero, hmat, Function.comp_def,
          e, MvPolynomial.eval_C] using hh.symm)⟩
    | Or.inr ⟨w, hw, hk⟩ => Or.inr ⟨w, hw, fun D hD ↦ funext (fun j ↦
        let e := MvPolynomial.eval (b.repr ⟨D, hD⟩)
        let hmat : P.map e = D := eval_planePolynomial_basis H b ⟨D, hD⟩
        let hh := e.map_vecMul P (fun i ↦ MvPolynomial.C (w i)) j
        by simpa only [hk, Pi.zero_apply, map_zero, hmat, Function.comp_def,
          e, MvPolynomial.eval_C] using hh.symm)⟩

/-- The coordinate-family hypotheses close the high-span small-slice
reduction without assuming a common cofactor divisor in advance. -/
theorem smallSlice_of_coordinate_equations (T : Tensor3 ℂ 4 4 4)
    (r : LiftSpanHighDimension.Coeff) (a : Fin 4 → LiftSpanHighDimension.Coeff)
    (hT : AssemblyStanding T) (h : LiftFamilyData T r a) (hn : ¬ RankTwoSpanning T)
    (hd : 3 ≤ Module.finrank ℂ (liftFamilySpan T r a))
    (b : Module.Basis (Fin 3) ℂ (liftFamilySpan T r a)) (X : Set (Fin 3 → ℂ))
    (hzero : ∀ x ∈ X,
      ((planePolynomial (fun k ↦ (b k).val)).map (MvPolynomial.eval x)).adjugate = 0)
    (hlinear : ∀ p : PlaneRing, p.totalDegree ≤ 1 →
      (∀ x ∈ X, MvPolynomial.eval x p = 0) → p = 0)
    (hprime : ∀ p q : PlaneRing,
      (∀ x ∈ X, MvPolynomial.eval x (p * q) = 0) →
      (∀ x ∈ X, MvPolynomial.eval x p = 0) ∨
        (∀ x ∈ X, MvPolynomial.eval x q = 0))
    (hquadratic : ∀ p q : PlaneRing,
      p.totalDegree ≤ 2 → q.totalDegree ≤ 2 → p ≠ 0 →
      (∀ x ∈ X, MvPolynomial.eval x p = 0) →
      (∀ x ∈ X, MvPolynomial.eval x q = 0) → ∃ c : ℂ, q = c • p) :
    AssemblySmallSlice T := by
  exact
    let ⟨hd₃, hI, _hspace, hsing, hrank⟩ :=
      LiftSpanHighDimension.high_span_structure T r a hT h hn hd
    match common_null_of_vanishing_adjugate (liftFamilySpan T r a) b X
        hsing hrank hzero hlinear hprime hquadratic with
    | Or.inl ⟨v, hv, hk⟩ =>
      LiftSpanHighDimension.smallSlice_of_common_right_null T r a hT hd₃ hI v hv hk
    | Or.inr ⟨w, hw, hk⟩ =>
      LiftSpanHighDimension.smallSlice_of_common_left_null T r a hT hd₃ hI w hw hk

end Maxrank444.Step1Closure.LiftCofactorReduction
