module

public import Maxrank444.Closure.FormalLift

/-!
# Exact double-root blowup for rank-one absorption

The coordinates in §6.2 of `docs/research/step3_final_closure.md` can be
blown up without first constructing a two-variable formal solution. Write
`p = p₀ + s ζ y + s² w`, `z = s² t`, `η = s ζ`, `ε = s²`, where
`S_A y = S_D p₀`. The middle and closing equations then have an exact
factor `s²`. Reciprocal and quotient-inverse coordinates remain unscaled.
The identities below are polynomial identities, including at `s = 0`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.DoubleChart

open scoped BigOperators
open AbsorptionPolynomial

@[elab_as_elim]
private lemma fin2_rec {motive : Fin 2 → Prop} (h0 : motive 0) (h1 : motive 1) : ∀ i, motive i := by
  rintro ⟨_ | _ | n, hn⟩; exacts [h0, h1, by omega]

@[elab_as_elim]
private lemma fin4_rec {motive : Fin 4 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2)
    (h3 : motive 3) : ∀ i, motive i := by
  rintro ⟨_ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, by omega]

section Algebra

variable {R : Type*} [CommRing R]

/-- The second-order affine blowup of the normalized vector. -/
def point (p₀ y w : Fin 4 → R) (s ζ : R) : Fin 4 → R :=
  p₀ + (s * ζ) • y + s ^ 2 • w

/-- The exact divided closing equation, before choosing reciprocal coordinates. -/
def dividedClosing (S D N M : Matrix (Fin 4) (Fin 4) R)
    (y w t : Fin 4 → R) (s ζ : R) : Fin 4 → R :=
  S.mulVec w - ζ ^ 2 • D.mulVec y - (s * ζ) • D.mulVec w -
    (N - (s * ζ) • M).mulVec t

/-- No division by the blowup parameter is used in the closing equation. -/
theorem closing_factor (S D N M : Matrix (Fin 4) (Fin 4) R)
    (p₀ y w t : Fin 4 → R) (s ζ : R)
    (hp : S.mulVec p₀ = 0) (hy : S.mulVec y = D.mulVec p₀) :
    (S - (s * ζ) • D).mulVec (point p₀ y w s ζ) -
      (N - (s * ζ) • M).mulVec (s ^ 2 • t) =
      s ^ 2 • dividedClosing S D N M y w t s ζ := by
  simp only [point, dividedClosing, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, hp, hy]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  ring

/-- The exact divided middle equation. -/
def dividedMiddle (D N : Matrix (Fin 4) (Fin 4) R)
    (p t : Fin 4 → R) (s : R) : Fin 4 → R :=
  (1 + s ^ 2 • (Matrix.diagonal p * N)).mulVec t -
    (Matrix.diagonal p * D).mulVec p

theorem middle_factor (D N : Matrix (Fin 4) (Fin 4) R)
    (p t : Fin 4 → R) (s : R) :
    (1 + s ^ 2 • (Matrix.diagonal p * N)).mulVec (s ^ 2 • t) -
      s ^ 2 • (Matrix.diagonal p * D).mulVec p =
      s ^ 2 • dividedMiddle D N p t s := by
  simp only [dividedMiddle, Matrix.mulVec_smul, smul_sub]

theorem dividedClosing_zero (S D N M : Matrix (Fin 4) (Fin 4) R)
    (y w t : Fin 4 → R) (ζ : R) :
    dividedClosing S D N M y w t 0 ζ =
      S.mulVec w - ζ ^ 2 • D.mulVec y - N.mulVec t := by
  simp [dividedClosing]

end Algebra

/-! ## Finite polynomial coordinates -/

/-- `p` and `z` now name the correction vectors `w` and `t`; `eta` names `ζ`. -/
def decode (p₀ y : AssemblyVector) : Variable → AbsorptionPolynomial.Ring
  | .p i => point (fun j ↦ MvPolynomial.C (p₀ j))
      (fun j ↦ MvPolynomial.C (y j)) p epsilon eta i
  | .z i => epsilon ^ 2 * z i
  | .eta => epsilon * eta
  | .epsilon => epsilon ^ 2
  | i => MvPolynomial.X i

/-- Substitution into the original finite absorption system. -/
def readback (p₀ y : AssemblyVector) : AbsorptionPolynomial.Ring →+* AbsorptionPolynomial.Ring :=
  MvPolynomial.eval₂Hom MvPolynomial.C (decode p₀ y)

theorem readback_C (p₀ y : AssemblyVector) (c : ℂ) :
    readback p₀ y (MvPolynomial.C c) = MvPolynomial.C c := by simp [readback]

theorem readback_X (p₀ y : AssemblyVector) (i : Variable) :
    readback p₀ y (MvPolynomial.X i) = decode p₀ y i := by simp [readback]

/-- The divided equations still contain the reciprocal coordinates, so are polynomials. -/
def closingSystem (A D : AssemblyMatrix) (p₀ y : AssemblyVector) :
    Fin 4 → AbsorptionPolynomial.Ring :=
  dividedClosing (MvPolynomial.C.mapMatrix (assemblySkew A))
    (MvPolynomial.C.mapMatrix (assemblySkew D))
    ((readback p₀ y).mapMatrix (residual A))
    ((readback p₀ y).mapMatrix (residual D))
    (fun i ↦ MvPolynomial.C (y i)) p z epsilon eta

def middleSystem (D : AssemblyMatrix) (p₀ y : AssemblyVector) :
    Fin 4 → AbsorptionPolynomial.Ring :=
  dividedMiddle (MvPolynomial.C.mapMatrix (assemblySkew D))
    ((readback p₀ y).mapMatrix (residual D)) (fun i ↦ decode p₀ y (.p i)) z epsilon

/-- Exact readback of all four closing equations, including the exceptional divisor. -/
theorem closing_readback (A D : AssemblyMatrix) (p₀ y : AssemblyVector)
    (hp : (assemblySkew A).mulVec p₀ = 0)
    (hy : (assemblySkew A).mulVec y = (assemblySkew D).mulVec p₀) (i : Fin 4) :
    readback p₀ y (closing A D i) = epsilon ^ 2 * closingSystem A D p₀ y i := by
  have hp' : ((MvPolynomial.C : ℂ →+* AbsorptionPolynomial.Ring).mapMatrix
      (assemblySkew A)).mulVec
      (fun j ↦ MvPolynomial.C (p₀ j)) = 0 := by
    funext j
    simpa only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, map_mul, map_sum, map_zero, Pi.zero_apply] using
      congrArg (MvPolynomial.C : ℂ →+* AbsorptionPolynomial.Ring) (congrFun hp j)
  have hy' : ((MvPolynomial.C : ℂ →+* AbsorptionPolynomial.Ring).mapMatrix
      (assemblySkew A)).mulVec
      (fun j ↦ MvPolynomial.C (y j)) =
      (MvPolynomial.C.mapMatrix (assemblySkew D)).mulVec
        (fun j ↦ MvPolynomial.C (p₀ j)) := by
    funext j
    simpa only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, map_mul, map_sum] using
      congrArg (MvPolynomial.C : ℂ →+* AbsorptionPolynomial.Ring) (congrFun hy j)
  have h := closing_factor (MvPolynomial.C.mapMatrix (assemblySkew A))
    (MvPolynomial.C.mapMatrix (assemblySkew D))
    ((readback p₀ y).mapMatrix (residual A))
    ((readback p₀ y).mapMatrix (residual D))
    (fun j ↦ MvPolynomial.C (p₀ j)) (fun j ↦ MvPolynomial.C (y j))
    p z epsilon eta hp' hy'
  have hmap : (fun j ↦ readback p₀ y (closing A D j)) =
      (MvPolynomial.C.mapMatrix (assemblySkew A) -
        (epsilon * eta) • MvPolynomial.C.mapMatrix (assemblySkew D)).mulVec
        (point (fun j ↦ MvPolynomial.C (p₀ j)) (fun j ↦ MvPolynomial.C (y j))
          p epsilon eta) -
      ((readback p₀ y).mapMatrix (residual A) -
        (epsilon * eta) • (readback p₀ y).mapMatrix (residual D)).mulVec
        (epsilon ^ 2 • z) := by
    funext j
    simp only [closing, l₁, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub,
      map_mul, map_sum, RingHom.mapMatrix_apply, Matrix.map_apply, readback_C, p, z, eta, readback_X, decode]
  rw [← hmap] at h
  exact congrFun h i

/-- Exact readback of the middle equation, with `z = s² t`. -/
theorem middle_readback (D : AssemblyMatrix) (p₀ y : AssemblyVector) (i : Fin 4) :
    readback p₀ y (middle D i) = epsilon ^ 2 * middleSystem D p₀ y i := by
  have h := middle_factor (MvPolynomial.C.mapMatrix (assemblySkew D))
    ((readback p₀ y).mapMatrix (residual D)) (fun j ↦ decode p₀ y (.p j)) z epsilon
  have hmap : (fun j ↦ readback p₀ y (middle D j)) =
      (1 + epsilon ^ 2 • (Matrix.diagonal (fun j ↦ decode p₀ y (.p j)) *
        (readback p₀ y).mapMatrix (residual D))).mulVec (epsilon ^ 2 • z) -
      epsilon ^ 2 • (Matrix.diagonal (fun j ↦ decode p₀ y (.p j)) *
        MvPolynomial.C.mapMatrix (assemblySkew D)).mulVec
        (fun j ↦ decode p₀ y (.p j)) := by
    funext j
    simp only [middle, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.one_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_add, map_mul, map_sum, map_one, map_zero, apply_ite,
      RingHom.mapMatrix_apply, Matrix.map_apply, readback_C, p, z, epsilon, readback_X, decode]
  rw [← hmap] at h
  exact congrFun h i

theorem normalized_readback (p₀ y : AssemblyVector)
    (hp : ∑ i, p₀ i = 1) (hy : ∑ i, y i = 0) :
    readback p₀ y (generator 0 0 .normalized) = epsilon ^ 2 * (∑ i, p i) := by
  simp only [generator, map_sub, map_sum, map_one, p, readback_X, decode, point, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← map_sum, ← map_sum, hp, hy, map_one, map_zero]
  ring

/-- The square finite system: three divided closing tests, normalization, a gauge,
four divided middle tests, and the original auxiliary equations after substitution. -/
def system (A D : AssemblyMatrix) (p₀ y gauge : AssemblyVector) :
    Variable → AbsorptionPolynomial.Ring
  | .p i => if i = 3 then ∑ j, p j else closingSystem A D p₀ y i
  | .z i => middleSystem D p₀ y i
  | .q i => readback p₀ y (generator A D (.reciprocal i))
  | .v ij => readback p₀ y (generator A D (.matrixInverse ij))
  | .eta => ∑ i, MvPolynomial.C (gauge i) * p i
  | .epsilon => epsilon
  | .inverseOpen => MvPolynomial.X .inverseOpen *
      readback p₀ y (AbsorptionLift.regularOpen A D) - 1

/-- Every decoded base vector is exactly the prescribed vector. -/
theorem decode_base (p₀ y : AssemblyVector) (a : Variable → ℂ) (ha : a .epsilon = 0) :
    (∀ i, MvPolynomial.eval a (decode p₀ y (.p i)) = p₀ i) ∧
      (∀ i, MvPolynomial.eval a (decode p₀ y (.z i)) = 0) ∧
      MvPolynomial.eval a (decode p₀ y .eta) = 0 := by
  simp [decode, point, epsilon, eta, p, ha]

/-- A reciprocal, rather than domain cancellation, recovers the omitted equation.
This version also works in the quotient ring used for polynomial certificates. -/
theorem closing_last_of_reciprocal {R : Type*} [CommRing R] [Algebra ℂ R]
    (A D : AssemblyMatrix) (x : Variable → R)
    (hrecip : ∀ i, x (.p i) * x (.q i) = 1)
    (hclosing : ∀ i : Fin 4, i ≠ 3 → MvPolynomial.aeval x (closing A D i) = 0) :
    MvPolynomial.aeval x (closing A D 3) = 0 := by
  have h := AbsorptionLift.closing_dot_eq_zero A D x hrecip
  rw [Fin.sum_univ_castSucc] at h
  have hs : (∑ i : Fin 3, x (.p i.castSucc) *
      MvPolynomial.aeval x (closing A D i.castSucc)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [hclosing i.castSucc (Fin.castSucc_ne_last i), mul_zero]
  rw [hs, zero_add] at h
  change x (.p 3) * MvPolynomial.aeval x (closing A D 3) = 0 at h
  calc
    _ = (x (.p 3) * x (.q 3)) * MvPolynomial.aeval x (closing A D 3) := by
      rw [hrecip, one_mul]
    _ = x (.q 3) * (x (.p 3) * MvPolynomial.aeval x (closing A D 3)) := by ring
    _ = 0 := by rw [h, mul_zero]

/-! ## Exact finite readback certificates -/

/-- The parameter equation is excluded from the certificate ideal. -/
def equationIdeal (P : Variable → AbsorptionPolynomial.Ring) :
    Ideal AbsorptionPolynomial.Ring :=
  Ideal.span (Set.range (fun i ↦ if i = .epsilon then 0 else P i))

theorem equation_mem (P : Variable → AbsorptionPolynomial.Ring)
    (i : Variable) (hi : i ≠ .epsilon) : P i ∈ equationIdeal P := by
  apply Ideal.subset_span
  exact ⟨i, by simp [hi]⟩

/-- Ideal membership supplies exactly the finite coefficient format of `PolynomialChart`. -/
theorem certificate_of_mem (P : Variable → AbsorptionPolynomial.Ring)
    (Q : AbsorptionPolynomial.Ring) (hQ : Q ∈ equationIdeal P) :
    ∃ H : Variable → AbsorptionPolynomial.Ring, H .epsilon = 0 ∧
      Q = ∑ i, H i * P i := by
  classical
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hQ
  refine ⟨fun i ↦ if i = .epsilon then 0 else c i, by simp, ?_⟩
  rw [← hc]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = .epsilon <;> simp [hi]

/-- All original equations have finite readback certificates; none uses the parameter row. -/
theorem generator_mem (A D : AssemblyMatrix) (p₀ y gauge : AssemblyVector)
    (hp : (assemblySkew A).mulVec p₀ = 0)
    (hy : (assemblySkew A).mulVec y = (assemblySkew D).mulVec p₀)
    (hnorm : ∑ i, p₀ i = 1) (hynorm : ∑ i, y i = 0)
    (e : Equation) (he : e ≠ .openCondition) :
    readback p₀ y (generator A D e) ∈ equationIdeal (system A D p₀ y gauge) := by
  let P := system A D p₀ y gauge
  let I := equationIdeal P
  have hrow (i : Variable) (hi : i ≠ .epsilon) : P i ∈ I := equation_mem P i hi
  have hfirst (i : Fin 4) (hi : i ≠ 3) : readback p₀ y (closing A D i) ∈ I := by
    rw [closing_readback A D p₀ y hp hy i]
    apply I.mul_mem_left
    simpa only [P, system, ite_eq_right hi] using hrow (.p i) (by simp)
  cases e with
  | normalized =>
      change readback p₀ y (generator 0 0 .normalized) ∈ I
      rw [normalized_readback p₀ y hnorm hynorm]
      apply I.mul_mem_left
      simpa [P, system] using hrow (.p 3) (by simp)
  | reciprocal i => exact hrow (.q i) (by simp)
  | middle i =>
      change readback p₀ y (middle D i) ∈ I
      rw [middle_readback]
      exact I.mul_mem_left _ (hrow (.z i) (by simp))
  | closing i =>
      by_cases hi : i = 3
      · subst i
        let f := Ideal.Quotient.mk I
        let x : Variable → AbsorptionPolynomial.Ring ⧸ I := fun j ↦ f (decode p₀ y j)
        have hev (Q : AbsorptionPolynomial.Ring) :
            MvPolynomial.aeval x Q = f (readback p₀ y Q) := by
          exact (MvPolynomial.hom_eval₂ Q MvPolynomial.C f (decode p₀ y)).symm
        have hrecip (j : Fin 4) : x (.p j) * x (.q j) = 1 := by
          have hj := (Ideal.Quotient.eq_zero_iff_mem).mpr (hrow (.q j) (by simp))
          change f (readback p₀ y (generator A D (.reciprocal j))) = 0 at hj
          rw [← hev] at hj
          simpa only [generator, p, q, map_sub, map_mul, MvPolynomial.aeval_X, map_one, sub_eq_zero] using hj
        have hclose (j : Fin 4) (hj : j ≠ 3) :
            MvPolynomial.aeval x (closing A D j) = 0 := by
          rw [hev]
          exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hfirst j hj)
        apply (Ideal.Quotient.eq_zero_iff_mem).mp
        change f (readback p₀ y (closing A D 3)) = 0
        rw [← hev]
        exact closing_last_of_reciprocal A D x hrecip hclose
      · exact hfirst i hi
  | matrixInverse ij => exact hrow (.v ij) (by simp)
  | openCondition => exact (he rfl).elim

/-- The exact polynomial chart associated to a zero of the displayed square system.
The only remaining work for nonsingularity is finite-dimensional geometry at that zero. -/
def polynomialChart (A D : AssemblyMatrix) (p₀ y gauge : AssemblyVector)
    (hp : (assemblySkew A).mulVec p₀ = 0)
    (hy : (assemblySkew A).mulVec y = (assemblySkew D).mulVec p₀)
    (hnorm : ∑ i, p₀ i = 1) (hynorm : ∑ i, y i = 0)
    (a : Variable → ℂ) (ha : ∀ i, MvPolynomial.eval a (system A D p₀ y gauge i) = 0) :
    AbsorptionLift.PolynomialChart A D p₀ 2 := by
  have haε : a .epsilon = 0 := by simpa [system, epsilon] using ha .epsilon
  have hb := decode_base p₀ y a haε
  refine {
    system := system A D p₀ y gauge
    decode := decode p₀ y
    base := a
    epsilon_system := rfl
    zero := ha
    p_base := hb.1
    z_base := hb.2.1
    eta_base := hb.2.2
    epsilon_decode := rfl
    generator_certificate := ?_
    open_certificate := ?_ }
  · intro e he
    exact certificate_of_mem _ _ (generator_mem A D p₀ y gauge hp hy hnorm hynorm e he)
  · exact certificate_of_mem _ _
      (equation_mem (system A D p₀ y gauge) .inverseOpen (by decide))

theorem polynomialChart_eta (A D : AssemblyMatrix) (p₀ y gauge : AssemblyVector)
    (hp : (assemblySkew A).mulVec p₀ = 0)
    (hy : (assemblySkew A).mulVec y = (assemblySkew D).mulVec p₀)
    (hnorm : ∑ i, p₀ i = 1) (hynorm : ∑ i, y i = 0)
    (a : Variable → ℂ) (ha : ∀ i, MvPolynomial.eval a (system A D p₀ y gauge i) = 0) :
    (polynomialChart A D p₀ y gauge hp hy hnorm hynorm a ha).decode .eta =
      epsilon * MvPolynomial.X .eta := rfl

/-! ## Geometry of the exceptional divisor -/

theorem skew_pairing (A : AssemblyMatrix) (v w : AssemblyVector) :
    v ⬝ᵥ (assemblySkew A).mulVec w = -(w ⬝ᵥ (assemblySkew A).mulVec v) := by
  have hS : (assemblySkew A).transpose = -(assemblySkew A) := by
    simp [assemblySkew, Matrix.transpose_sub]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]

theorem skew_self_pairing (A : AssemblyMatrix) (v : AssemblyVector) :
    v ⬝ᵥ (assemblySkew A).mulVec v = 0 := by
  rw [assemblySkew, Matrix.sub_mulVec, dotProduct_sub, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, dotProduct_comm, sub_self]

theorem skew_left_kernel (A : AssemblyMatrix) (v : AssemblyVector)
    (hv : (assemblySkew A).mulVec v = 0) : Matrix.vecMul v (assemblySkew A) = 0 := by
  have hS : (assemblySkew A).transpose = -(assemblySkew A) := by
    simp [assemblySkew, Matrix.transpose_sub]
  rw [← Matrix.mulVec_transpose, hS, Matrix.neg_mulVec, hv, neg_zero]

/-- The last-coordinate cofactor really completes the normalized kernel vector. -/
theorem cofactor_ne_zero (A : AssemblyMatrix) (p₀ : AssemblyVector)
    (hp : p₀ 3 ≠ 0) (hker : (assemblySkew A).mulVec p₀ = 0)
    (hrank : (assemblySkew A).rank = 2) : absorptionCofactor A ≠ 0 := by
  intro ht
  have h01 : A 0 1 = A 1 0 := sub_eq_zero.mp (by
    simpa [absorptionCofactor, assemblySkew] using congrFun ht 2)
  have h02 : A 0 2 = A 2 0 := sub_eq_zero.mp (by
    simpa [absorptionCofactor, assemblySkew] using neg_eq_zero.mp (congrFun ht 1))
  have h12 : A 1 2 = A 2 1 := sub_eq_zero.mp (by
    simpa [absorptionCofactor, assemblySkew] using congrFun ht 0)
  have h03 : A 0 3 = A 3 0 := sub_eq_zero.mp ((mul_eq_zero.mp (show
      (A 0 3 - A 3 0) * p₀ 3 = 0 by
    simpa [assemblySkew, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, h01, h02]
      using congrFun hker 0)).resolve_right hp)
  have h13 : A 1 3 = A 3 1 := sub_eq_zero.mp ((mul_eq_zero.mp (show
      (A 1 3 - A 3 1) * p₀ 3 = 0 by
    simpa [assemblySkew, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, h01, h12]
      using congrFun hker 1)).resolve_right hp)
  have h23 : A 2 3 = A 3 2 := sub_eq_zero.mp ((mul_eq_zero.mp (show
      (A 2 3 - A 3 2) * p₀ 3 = 0 by
    simpa [assemblySkew, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, h02, h12]
      using congrFun hker 2)).resolve_right hp)
  have hzero : assemblySkew A = 0 := by
    funext i j
    cases i using fin4_rec <;> cases j using fin4_rec <;> simp [assemblySkew, h01, h02, h03, h12, h13, h23]
  simp [hzero] at hrank

/-- Vanishing of the linear Pfaffian coefficient makes the kernel plane isotropic for `S_D`. -/
theorem double_pairing_zero (A D : AssemblyMatrix) (p₀ k : AssemblyVector)
    (hbase : AbsorptionBaseData A D p₀ k)
    (hlinear : assemblyPfaffianLinear (assemblySkew A) (assemblySkew D) = 0) :
    k ⬝ᵥ (assemblySkew D).mulVec p₀ = 0 := by
  let t := absorptionCofactor A
  have htne : t ≠ 0 := cofactor_ne_zero A p₀ (hbase.1.1 3)
    hbase.2.1.2.2.1 hbase.2.1.1
  have ht : (assemblySkew A).mulVec t = 0 :=
    absorptionCofactor_kernel A hbase.2.1.2.1
  have hli : LinearIndependent ℂ ![p₀, t] := by
    apply linearIndependent_fin2.mpr
    change t ≠ 0 ∧ ∀ a : ℂ, a • t ≠ p₀
    refine ⟨htne, fun a ha ↦ ?_⟩
    have h₃ := congrFun ha 3
    exact hbase.1.1 3 (by simpa [t, absorptionCofactor] using h₃.symm)
  have hspan := absorption_kernel_span_pair (assemblySkew A) p₀ t hbase.2.1.1
    hbase.2.1.2.2.1 ht hli
  have hk : k ∈ Submodule.span ℂ {p₀, t} := by
    rw [← hspan]
    exact hbase.2.1.2.2.2.1
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hk
  rw [← hab, add_dotProduct, smul_dotProduct, smul_dotProduct, skew_self_pairing, show t ⬝ᵥ (assemblySkew D).mulVec p₀ = 0 from by
      simp [t, absorptionCofactor_pairing A D p₀ hbase.2.1.2.2.1, hlinear]]
  simp

private theorem ker_finrank_two (B : Matrix (Fin 2) (Fin 4) ℂ) (hrank : B.rank = 2) :
    Module.finrank ℂ (LinearMap.ker B.mulVecLin) = 2 := by
  have h := B.mulVecLin.finrank_range_add_finrank_ker
  change B.rank + Module.finrank ℂ (LinearMap.ker B.mulVecLin) =
    Module.finrank ℂ AssemblyVector at h
  have hdim : Module.finrank ℂ AssemblyVector = 4 := by simp [AssemblyVector]
  rw [hrank, hdim] at h
  omega

/-- The image of the rank-two skew matrix is the annihilator of its kernel pair. -/
theorem range_skew (A : AssemblyMatrix) (p₀ k : AssemblyVector)
    (hpair : AssemblyKernelPair A p₀ k) :
    LinearMap.range (assemblySkew A).mulVecLin =
      LinearMap.ker (Matrix.of ![p₀, k] : Matrix (Fin 2) (Fin 4) ℂ).mulVecLin := by
  rcases hpair with ⟨hrank, _, hp, hk, hli⟩
  let B : Matrix (Fin 2) (Fin 4) ℂ := Matrix.of ![p₀, k]
  have hBrank : B.rank = 2 := by
    simpa only [Fintype.card_fin] using (show LinearIndependent ℂ B.row from hli).rank_matrix
  have hle : LinearMap.range (assemblySkew A).mulVecLin ≤ LinearMap.ker B.mulVecLin := by
    rintro v ⟨w, rfl⟩
    change B.mulVec ((assemblySkew A).mulVec w) = 0
    funext i
    cases i using fin2_rec
    · change p₀ ⬝ᵥ (assemblySkew A).mulVec w = 0
      rw [Matrix.dotProduct_mulVec, skew_left_kernel A p₀ hp, zero_dotProduct]
    · change k ⬝ᵥ (assemblySkew A).mulVec w = 0
      rw [Matrix.dotProduct_mulVec, skew_left_kernel A k hk, zero_dotProduct]
  apply Submodule.eq_of_le_of_finrank_eq hle
  change (assemblySkew A).rank = Module.finrank ℂ (LinearMap.ker B.mulVecLin)
  rw [hrank, ker_finrank_two B hBrank]

/-- The first-order direction exists and can be chosen in the normalization hyperplane. -/
theorem exists_direction (A D : AssemblyMatrix) (p₀ k : AssemblyVector)
    (hbase : AbsorptionBaseData A D p₀ k)
    (hlinear : assemblyPfaffianLinear (assemblySkew A) (assemblySkew D) = 0) :
    ∃ y : AssemblyVector, (assemblySkew A).mulVec y = (assemblySkew D).mulVec p₀ ∧
      ∑ i, y i = 0 := by
  have hmem : (assemblySkew D).mulVec p₀ ∈ LinearMap.range (assemblySkew A).mulVecLin := by
    rw [range_skew A p₀ k hbase.2.1]
    change (Matrix.of ![p₀, k] : Matrix (Fin 2) (Fin 4) ℂ).mulVec
      ((assemblySkew D).mulVec p₀) = 0
    funext i
    cases i using fin2_rec
    · exact skew_self_pairing D p₀
    · exact double_pairing_zero A D p₀ k hbase hlinear
  obtain ⟨y, hy⟩ := hmem
  refine ⟨y - (∑ i, y i) • p₀, ?_, ?_⟩
  · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hbase.2.1.2.2.1, smul_zero, sub_zero]
    exact hy
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hbase.1.2, mul_one, sub_self]

/-- The coefficient `p₀ᵀ S_D y` vanishes for every first-order direction. -/
theorem direction_pairing_zero (A D : AssemblyMatrix) (p₀ y : AssemblyVector)
    (hy : (assemblySkew A).mulVec y = (assemblySkew D).mulVec p₀) :
    p₀ ⬝ᵥ (assemblySkew D).mulVec y = 0 := by
  rw [skew_pairing D p₀ y, ← hy, skew_self_pairing, neg_zero]

/-- Determinant identity in precisely the normalization of the paper's Pfaffian. -/
theorem det_skew (D : AssemblyMatrix) :
    (assemblySkew D).det = assemblyPfaffian (assemblySkew D) ^ 2 := by
  let S := assemblySkew D
  have hS : S.transpose = -S := by simp [S, assemblySkew, Matrix.transpose_sub]
  have h (i j : Fin 4) : S j i = -S i j := congrFun (congrFun hS i) j
  have hd (i : Fin 4) : S i i = 0 := CharZero.eq_neg_self_iff.mp (h i i)
  change S.det = assemblyPfaffian S ^ 2
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, hd, h 0 1, h 0 2, h 0 3, h 1 2, h 1 3, h 2 3, assemblyPfaffian]
  ring

/-- A two-dimensional isotropic plane is its own orthogonal for the nonsingular `S_D`. -/
theorem orthogonal_kernel (A D : AssemblyMatrix) (p₀ k : AssemblyVector)
    (hbase : AbsorptionBaseData A D p₀ k)
    (hlinear : assemblyPfaffianLinear (assemblySkew A) (assemblySkew D) = 0) :
    LinearMap.ker ((Matrix.of ![p₀, k] : Matrix (Fin 2) (Fin 4) ℂ) * assemblySkew D).mulVecLin =
      Submodule.span ℂ {p₀, k} := by
  let B : Matrix (Fin 2) (Fin 4) ℂ := Matrix.of ![p₀, k]
  have hBrank : B.rank = 2 := by
    simpa only [Fintype.card_fin] using
      (show LinearIndependent ℂ B.row from hbase.2.1.2.2.2.2).rank_matrix
  have hDdet : (assemblySkew D).det ≠ 0 := by
    rw [det_skew]
    exact pow_ne_zero _ hbase.2.2.1
  have hrank : (B * assemblySkew D).rank = 2 := by
    rw [Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hDdet, hBrank]
  have hpk := double_pairing_zero A D p₀ k hbase hlinear
  have hp (v : AssemblyVector) (hv : v = p₀ ∨ v = k) :
      v ∈ LinearMap.ker (B * assemblySkew D).mulVecLin := by
    change (B * assemblySkew D).mulVec v = 0
    rw [← Matrix.mulVec_mulVec]
    rcases hv with hv | hv
    · subst v
      funext i
      cases i using fin2_rec
      · exact skew_self_pairing D p₀
      · exact hpk
    · subst v
      funext i
      cases i using fin2_rec
      · change p₀ ⬝ᵥ (assemblySkew D).mulVec k = 0
        rw [skew_pairing, hpk, neg_zero]
      · exact skew_self_pairing D k
  have hle : Submodule.span ℂ {p₀, k} ≤ LinearMap.ker (B * assemblySkew D).mulVecLin := by
    apply Submodule.span_le.mpr
    intro v hv
    exact hp v (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hv)
  have hspan : Module.finrank ℂ (Submodule.span ℂ {p₀, k}) = 2 := by
    rw [← Matrix.range_cons_cons_empty p₀ k ![]]
    exact finrank_span_eq_card hbase.2.1.2.2.2.2
  exact (Submodule.eq_of_le_of_finrank_eq hle
    (hspan.trans (ker_finrank_two _ hrank).symm)).symm

/-- In particular the quadratic coefficient in the divided last test is nonzero. -/
theorem quadratic_coefficient_ne_zero (A D : AssemblyMatrix) (p₀ k y : AssemblyVector)
    (hbase : AbsorptionBaseData A D p₀ k)
    (hlinear : assemblyPfaffianLinear (assemblySkew A) (assemblySkew D) = 0)
    (hy : (assemblySkew A).mulVec y = (assemblySkew D).mulVec p₀) :
    -(k ⬝ᵥ (assemblySkew D).mulVec y) ≠ 0 := by
  intro hc
  have hk : k ⬝ᵥ (assemblySkew D).mulVec y = 0 := neg_eq_zero.mp hc
  have hmem : y ∈ Submodule.span ℂ {p₀, k} := by
    rw [← orthogonal_kernel A D p₀ k hbase hlinear]
    change ((Matrix.of ![p₀, k] : Matrix (Fin 2) (Fin 4) ℂ) * assemblySkew D).mulVec y = 0
    rw [← Matrix.mulVec_mulVec]
    funext i
    cases i using fin2_rec
    · exact direction_pairing_zero A D p₀ y hy
    · exact hk
  have hyzero : (assemblySkew A).mulVec y = 0 := by
    rw [← absorption_kernel_span_pair (assemblySkew A) p₀ k hbase.2.1.1 hbase.2.1.2.2.1 hbase.2.1.2.2.2.1 hbase.2.1.2.2.2.2] at hmem
    exact hmem
  have hDdet : (assemblySkew D).det ≠ 0 := by
    rw [det_skew]
    exact pow_ne_zero _ hbase.2.2.1
  have hunit : IsUnit (assemblySkew D) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hDdet)
  have hpzero : p₀ = 0 := Matrix.mulVec_injective_iff_isUnit.mpr hunit
    (by simpa only [Matrix.mulVec_zero] using hy.symm.trans hyzero)
  exact hbase.1.1 3 (congrFun hpzero 3)

/-- A coordinate gauge transverse to the normalized kernel line always exists. -/
theorem exists_gauge (p₀ k : AssemblyVector) (hli : LinearIndependent ℂ ![p₀, k]) :
    ∃ j : Fin 4, (k - (∑ i, k i) • p₀) j ≠ 0 := by
  have hli' := linearIndependent_fin2.mp hli
  have hne : k - (∑ i, k i) • p₀ ≠ 0 := by
    intro h
    have hk : k = (∑ i, k i) • p₀ := sub_eq_zero.mp h
    by_cases hc : (∑ i, k i) = 0
    · exact hli'.1 (by simpa [hc] using hk)
    · apply hli'.2 (∑ i, k i)⁻¹
      change (∑ i, k i)⁻¹ • k = p₀
      calc
        _ = (∑ i, k i)⁻¹ • ((∑ i, k i) • p₀) := congrArg ((∑ i, k i)⁻¹ • ·) hk
        _ = p₀ := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  by_contra h
  apply hne
  funext i
  exact not_ne_iff.mp (fun hi ↦ h ⟨i, hi⟩)

/-- The two linear normalizations cut the kernel trivially. -/
theorem plane_kernel (A : AssemblyMatrix) (p₀ k : AssemblyVector)
    (hnorm : ∑ i, p₀ i = 1) (hpair : AssemblyKernelPair A p₀ k)
    (j : Fin 4) (hj : (k - (∑ i, k i) • p₀) j ≠ 0)
    (w : AssemblyVector) (hw : (assemblySkew A).mulVec w = 0)
    (hwnorm : ∑ i, w i = 0) (hwj : w j = 0) : w = 0 := by
  have hm : w ∈ Submodule.span ℂ {p₀, k} := by
    rw [← absorption_kernel_span_pair (assemblySkew A) p₀ k hpair.1 hpair.2.2.1 hpair.2.2.2.1 hpair.2.2.2.2]
    exact hw
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hm
  have hs : a + b * (∑ i, k i) = 0 := by
    rw [← hab] at hwnorm
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hnorm, mul_one] using hwnorm
  have ha : a = -b * (∑ i, k i) := by linear_combination hs
  have hw' : w = b • (k - (∑ i, k i) • p₀) := by
    rw [← hab, ha]
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hw', Pi.smul_apply, smul_eq_mul] at hwj
  have hb : b = 0 := (mul_eq_zero.mp hwj).resolve_right hj
  rw [hw', hb, zero_smul]

/-- Every image vector has a preimage satisfying these same two normalizations. -/
theorem plane_preimage (A : AssemblyMatrix) (p₀ k : AssemblyVector)
    (hnorm : ∑ i, p₀ i = 1) (hpair : AssemblyKernelPair A p₀ k)
    (j : Fin 4) (hj : (k - (∑ i, k i) • p₀) j ≠ 0)
    (v : AssemblyVector) (hv : v ∈ LinearMap.range (assemblySkew A).mulVecLin) :
    ∃ w : AssemblyVector, (assemblySkew A).mulVec w = v ∧ (∑ i, w i) = 0 ∧ w j = 0 := by
  obtain ⟨w₀, hw₀⟩ := hv
  let u := k - (∑ i, k i) • p₀
  let w₁ := w₀ - (∑ i, w₀ i) • p₀
  have hu : (assemblySkew A).mulVec u = 0 := by
    simp [u, Matrix.mulVec_sub, Matrix.mulVec_smul, hpair.2.2.1, hpair.2.2.2.1]
  have hw₁ : (assemblySkew A).mulVec w₁ = v := by
    simpa [w₁, Matrix.mulVec_sub, Matrix.mulVec_smul, hpair.2.2.1] using hw₀
  have hunorm : (∑ i, u i) = 0 := by
    simp [u, Finset.sum_sub_distrib, ← Finset.mul_sum, hnorm]
  have hw₁norm : (∑ i, w₁ i) = 0 := by
    simp [w₁, Finset.sum_sub_distrib, ← Finset.mul_sum, hnorm]
  refine ⟨w₁ - (w₁ j / u j) • u, ?_, ?_, ?_⟩
  · simp [Matrix.mulVec_sub, Matrix.mulVec_smul, hu, hw₁]
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hunorm, hw₁norm, mul_zero, sub_self]
  · change w₁ j - w₁ j / u j * u j = 0
    rw [div_mul_cancel₀ _ hj, sub_self]

/-- The remaining scalar test on the exceptional divisor is exactly `c ζ² - b`. -/
theorem exceptional_scalar (A D : AssemblyMatrix) (p₀ k y w : AssemblyVector) (ζ : ℂ)
    (hk : (assemblySkew A).mulVec k = 0) :
    k ⬝ᵥ dividedClosing (assemblySkew A) (assemblySkew D) (assemblyResidual A p₀)
      (assemblyResidual D p₀) y w ((Matrix.diagonal p₀ * assemblySkew D).mulVec p₀) 0 ζ =
      -(k ⬝ᵥ (assemblySkew D).mulVec y) * ζ ^ 2 - assemblyDoubleCoefficient A D p₀ k := by
  rw [dividedClosing_zero, dotProduct_sub, dotProduct_sub, dotProduct_smul, Matrix.dotProduct_mulVec, skew_left_kernel A k hk, zero_dotProduct]
  have hb : k ⬝ᵥ (assemblyResidual A p₀).mulVec
      ((Matrix.diagonal p₀ * assemblySkew D).mulVec p₀) = assemblyDoubleCoefficient A D p₀ k := by
    simp only [assemblyDoubleCoefficient, Matrix.mul_assoc, Matrix.mulVec_mulVec]
  rw [hb]
  ring

/-- Both possible starting values of the rescaled parameter are simple. -/
theorem exists_exceptional_root (A D : AssemblyMatrix) (p₀ k y : AssemblyVector)
    (hbase : AbsorptionBaseData A D p₀ k)
    (hlinear : assemblyPfaffianLinear (assemblySkew A) (assemblySkew D) = 0)
    (hb : assemblyDoubleCoefficient A D p₀ k ≠ 0)
    (hy : (assemblySkew A).mulVec y = (assemblySkew D).mulVec p₀) :
    ∃ ζ : ℂ, -(k ⬝ᵥ (assemblySkew D).mulVec y) * ζ ^ 2 = assemblyDoubleCoefficient A D p₀ k ∧
      2 * -(k ⬝ᵥ (assemblySkew D).mulVec y) * ζ ≠ 0 :=
  AbsorptionLift.exists_simple_quadratic_root _ _ hb
    (quadratic_coefficient_ne_zero A D p₀ k y hbase hlinear hy)

/-- Solve all geometric equations on the exceptional divisor, with no auxiliary hypothesis. -/
theorem exists_exceptional_point (A D : AssemblyMatrix) (p₀ k : AssemblyVector)
    (hbase : AbsorptionBaseData A D p₀ k)
    (hlinear : assemblyPfaffianLinear (assemblySkew A) (assemblySkew D) = 0)
    (hb : assemblyDoubleCoefficient A D p₀ k ≠ 0) :
    ∃ (y w : AssemblyVector) (j : Fin 4) (ζ : ℂ),
      (assemblySkew A).mulVec y = (assemblySkew D).mulVec p₀ ∧
      (∑ i, y i) = 0 ∧ (k - (∑ i, k i) • p₀) j ≠ 0 ∧
      (∑ i, w i) = 0 ∧ w j = 0 ∧
      dividedClosing (assemblySkew A) (assemblySkew D) (assemblyResidual A p₀)
        (assemblyResidual D p₀) y w ((Matrix.diagonal p₀ * assemblySkew D).mulVec p₀) 0 ζ = 0 ∧
      2 * -(k ⬝ᵥ (assemblySkew D).mulVec y) * ζ ≠ 0 := by
  obtain ⟨y, hy, hynorm⟩ := exists_direction A D p₀ k hbase hlinear
  obtain ⟨j, hj⟩ := exists_gauge p₀ k hbase.2.1.2.2.2.2
  obtain ⟨ζ, hζ, hζsimple⟩ := exists_exceptional_root A D p₀ k y hbase hlinear hb hy
  let t := (Matrix.diagonal p₀ * assemblySkew D).mulVec p₀
  let v := ζ ^ 2 • (assemblySkew D).mulVec y + (assemblyResidual A p₀).mulVec t
  have hb' : k ⬝ᵥ (assemblyResidual A p₀).mulVec t = assemblyDoubleCoefficient A D p₀ k := by
    simp only [t, assemblyDoubleCoefficient, Matrix.mul_assoc, Matrix.mulVec_mulVec]
  have hv : v ∈ LinearMap.range (assemblySkew A).mulVecLin := by
    rw [range_skew A p₀ k hbase.2.1]
    change (Matrix.of ![p₀, k]).mulVec v = 0
    funext i
    cases i using fin2_rec
    · change p₀ ⬝ᵥ v = 0
      simp only [v, dotProduct_add, dotProduct_smul, direction_pairing_zero A D p₀ y hy, smul_zero, zero_add, Matrix.dotProduct_mulVec,
        assemblyResidual_vecMul A p₀ hbase.1.1, zero_dotProduct]
    · change k ⬝ᵥ v = 0
      simp only [v, dotProduct_add, dotProduct_smul, smul_eq_mul, hb']
      linear_combination -hζ
  obtain ⟨w, hw, hwnorm, hwj⟩ := plane_preimage A p₀ k hbase.1.2 hbase.2.1 j hj v hv
  refine ⟨y, w, j, ζ, hy, hynorm, hj, hwnorm, hwj, ?_, hζsimple⟩
  rw [dividedClosing_zero, hw]
  dsimp [v]
  module

/-- The five-by-five geometric Jacobian, in correction-vector and `ζ` coordinates. -/
def geometricJacobian (A D : AssemblyMatrix) (y : AssemblyVector) (j : Fin 4) (ζ : ℂ) :
    Matrix (Fin 4 ⊕ Unit) (Fin 4 ⊕ Unit) ℂ
  | .inl i, .inl l => if i = 3 then 1 else assemblySkew A i l
  | .inl i, .inr _ => if i = 3 then 0 else -(2 * ζ) * (assemblySkew D).mulVec y i
  | .inr _, .inl l => if l = j then 1 else 0
  | .inr _, .inr _ => 0

/-- Nondegeneracy of the geometric block uses precisely the simple rescaled root. -/
theorem geometricJacobian_det_ne_zero (A D : AssemblyMatrix) (p₀ k y : AssemblyVector)
    (hbase : AbsorptionBaseData A D p₀ k)
    (hy : (assemblySkew A).mulVec y = (assemblySkew D).mulVec p₀)
    (j : Fin 4) (hj : (k - (∑ i, k i) • p₀) j ≠ 0)
    (ζ : ℂ) (hζ : 2 * -(k ⬝ᵥ (assemblySkew D).mulVec y) * ζ ≠ 0) :
    (geometricJacobian A D y j ζ).det ≠ 0 := by
  classical
  let J := geometricJacobian A D y j ζ
  have hinj : Function.Injective J.mulVec := by
    change Function.Injective J.mulVecLin
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    change J.mulVec u = 0 at hu
    let w : AssemblyVector := fun i ↦ u (.inl i)
    let τ := u (.inr ())
    have hnorm : (∑ i, w i) = 0 := by
      simpa [J, geometricJacobian, Matrix.mulVec, dotProduct, w] using congrFun hu (.inl 3)
    have hwj : w j = 0 := by
      simpa [J, geometricJacobian, Matrix.mulVec, dotProduct, w] using congrFun hu (.inr ())
    let G := (assemblySkew A).mulVec w - (2 * ζ * τ) • (assemblySkew D).mulVec y
    have hfirst (i : Fin 4) (hi : i ≠ 3) : G i = 0 := by
      have he := congrFun hu (.inl i)
      simp only [J, geometricJacobian, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hi, ite_false, Fintype.sum_unique] at he
      change (∑ l, assemblySkew A i l * w l) + (-(2 * ζ) *
        (assemblySkew D).mulVec y i) * τ = 0 at he
      change (∑ l, assemblySkew A i l * w l) - (2 * ζ * τ) *
        (assemblySkew D).mulVec y i = 0
      linear_combination he
    have hdot : p₀ ⬝ᵥ G = 0 := by
      simp only [G, dotProduct_sub, dotProduct_smul, direction_pairing_zero A D p₀ y hy, smul_zero, sub_zero, Matrix.dotProduct_mulVec,
        skew_left_kernel A p₀ hbase.2.1.2.2.1, zero_dotProduct]
    have hG : G = 0 := by
      have hs : (∑ i, p₀ i * G i) = 0 := hdot
      rw [Fin.sum_univ_castSucc] at hs
      have hsum : (∑ i : Fin 3, p₀ i.castSucc * G i.castSucc) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [hfirst i.castSucc (Fin.castSucc_ne_last i), mul_zero]
      rw [hsum, zero_add] at hs
      change p₀ 3 * G 3 = 0 at hs
      have hlast := (mul_eq_zero.mp hs).resolve_left (hbase.1.1 3)
      funext i
      by_cases hi : i = 3
      · subst i; exact hlast
      · exact hfirst i hi
    have hτ : τ = 0 := by
      have he := congrArg (fun v : AssemblyVector ↦ k ⬝ᵥ v) hG
      simp only [G, dotProduct_sub, dotProduct_smul, smul_eq_mul, Matrix.dotProduct_mulVec, skew_left_kernel A k hbase.2.1.2.2.2.1, zero_dotProduct, dotProduct_zero] at he
      rw [← Matrix.dotProduct_mulVec] at he
      have he' : τ * (2 * -(k ⬝ᵥ (assemblySkew D).mulVec y) * ζ) = 0 := by
        linear_combination he
      exact (mul_eq_zero.mp he').resolve_right hζ
    have hw : w = 0 := plane_kernel A p₀ k hbase.1.2 hbase.2.1 j hj w
      (by simpa [G, hτ] using hG) hnorm hwj
    funext i
    cases i with
    | inl i => exact congrFun hw i
    | inr i => cases i; exact hτ
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det J).mp
    (Matrix.mulVec_injective_iff_isUnit.mp hinj))

private def differential (a u : Variable → ℂ) : AbsorptionPolynomial.Ring →ₗ[ℂ] ℂ :=
  (MvPolynomial.aeval a).toLinearMap.comp
    (MvPolynomial.mkDerivation ℂ (fun i ↦ MvPolynomial.C (u i))).toLinearMap

private theorem differential_C (a u : Variable → ℂ) (c : ℂ) :
    differential a u (MvPolynomial.C c) = 0 := by simp [differential, MvPolynomial.derivation_C]

private theorem differential_X (a u : Variable → ℂ) (i : Variable) :
    differential a u (MvPolynomial.X i) = u i := by simp [differential]

private theorem differential_mul (a u : Variable → ℂ) (P Q : AbsorptionPolynomial.Ring) :
    differential a u (P * Q) = differential a u P * MvPolynomial.eval a Q +
      MvPolynomial.eval a P * differential a u Q := by
  simp [differential, Derivation.leibniz, smul_eq_mul, mul_comm, add_comm]

private theorem differential_one (a u : Variable → ℂ) : differential a u 1 = 0 := differential_C a u 1

attribute [local simp] differential_C differential_X differential_mul differential_one

private theorem differential_eq_sum (a u : Variable → ℂ) (P : AbsorptionPolynomial.Ring) :
    differential a u P = ∑ j, MvPolynomial.eval a (MvPolynomial.pderiv j P) * u j := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp only [map_add, add_mul, Finset.sum_add_distrib, hP, hQ]
  | mul_X P i hP =>
      simp only [differential_mul, differential_X, MvPolynomial.eval_X, hP, MvPolynomial.pderiv_mul, map_add, map_mul]
      simp [MvPolynomial.pderiv_X, Pi.single_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_comm, mul_left_comm]

private theorem differential_decode_p (p₀ y : AssemblyVector) (a u : Variable → ℂ)
    (ha : a .epsilon = 0) (hu : u .epsilon = 0) (i : Fin 4) :
    differential a u (decode p₀ y (.p i)) = 0 := by
  simp [decode, point, epsilon, eta, p, pow_two, ha, hu]

private theorem differential_substitution (d : Variable → AbsorptionPolynomial.Ring)
    (a u : Variable → ℂ) (hd : ∀ i, differential a u (d i) = 0) (P : AbsorptionPolynomial.Ring) :
    differential a u (MvPolynomial.aeval d P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ, add_zero]
  | mul_X P i hP =>
      rw [map_mul, MvPolynomial.aeval_X, differential_mul, hP, hd]
      simp

private theorem readback_residual_entry (p₀ y : AssemblyVector) (M : AssemblyMatrix)
    (i j : Fin 4) : readback p₀ y (residual M i j) = MvPolynomial.C (M i j) -
      if i = j then (∑ l, decode p₀ y (.p l) * MvPolynomial.C (M l i)) * q i else 0 := by
  simp only [AbsorptionPolynomial.residual, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.vecMul, dotProduct,
    apply_ite, map_sub, map_mul, map_sum, map_zero, RingHom.mapMatrix_apply, Matrix.map_apply, readback_C, p, q, readback_X, decode]
  split_ifs <;> rfl

private theorem differential_residual (p₀ y : AssemblyVector) (a u : Variable → ℂ)
    (ha : a .epsilon = 0) (hu : u .epsilon = 0) (hq : ∀ i, u (.q i) = 0)
    (M : AssemblyMatrix) (i j : Fin 4) :
    differential a u ((readback p₀ y).mapMatrix (residual M) i j) = 0 := by
  change differential a u (readback p₀ y (residual M i j)) = 0
  rw [readback_residual_entry]
  split_ifs <;> simp [q, differential_decode_p p₀ y a u ha hu, hq]

private theorem constant_mulVec (M : AssemblyMatrix) (v : AssemblyVector) :
    (MvPolynomial.C.mapMatrix M).mulVec (fun i ↦ MvPolynomial.C (v i)) =
      (fun i ↦ (MvPolynomial.C (M.mulVec v i) : AbsorptionPolynomial.Ring)) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, map_sum, map_mul]

private theorem closingSystem_entry (A D : AssemblyMatrix) (p₀ y : AssemblyVector) (i : Fin 4) :
    closingSystem A D p₀ y i = (MvPolynomial.C.mapMatrix (assemblySkew A)).mulVec p i -
      eta ^ 2 * MvPolynomial.C ((assemblySkew D).mulVec y i) -
      (epsilon * eta) * (MvPolynomial.C.mapMatrix (assemblySkew D)).mulVec p i -
      ∑ l, ((readback p₀ y).mapMatrix (residual A) i l -
        (epsilon * eta) * (readback p₀ y).mapMatrix (residual D) i l) * z l := by
  simp only [closingSystem, dividedClosing, constant_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply]

private theorem differential_closing (A D : AssemblyMatrix) (p₀ y : AssemblyVector)
    (a u : Variable → ℂ) (ha : a .epsilon = 0) (hε : u .epsilon = 0)
    (hq : ∀ i, u (.q i) = 0) (hz : ∀ i, u (.z i) = 0) (i : Fin 4) :
    differential a u (closingSystem A D p₀ y i) =
      (assemblySkew A).mulVec (fun l ↦ u (.p l)) i -
        (2 * a .eta * u .eta) * (assemblySkew D).mulVec y i := by
  rw [closingSystem_entry]
  simp only [map_sub, map_sum, differential_mul, differential_C, differential_X, MvPolynomial.eval_X, MvPolynomial.eval_C, differential_residual p₀ y a u ha hε hq,
    eta, epsilon, z, pow_two, map_mul, ha, hε, hz, zero_mul, mul_zero, add_zero, sub_zero, Finset.sum_const_zero]
  simp only [Matrix.mulVec, dotProduct, map_sum, differential_mul, differential_C, RingHom.mapMatrix_apply, Matrix.map_apply, MvPolynomial.eval_C, p,
    differential_X, zero_mul, zero_add]
  ring

/-- The full finite Jacobian is nonsingular whenever its geometric block is nonsingular. -/
theorem systemJacobian_det_ne_zero (A D : AssemblyMatrix) (p₀ y : AssemblyVector)
    (a : Variable → ℂ) (j : Fin 4) (hp : ∀ i, p₀ i ≠ 0)
    (ha : a .epsilon = 0)
    (hzero : ∀ i, MvPolynomial.eval a (system A D p₀ y (Pi.single j 1) i) = 0)
    (hgeom : (geometricJacobian A D y j (a .eta)).det ≠ 0) :
    (AbsorptionLift.simpleJacobian (system A D p₀ y (Pi.single j 1)) a).det ≠ 0 := by
  classical
  let P := system A D p₀ y (Pi.single j 1)
  let J := AbsorptionLift.simpleJacobian P a
  have hinj : Function.Injective J.mulVec := by
    change Function.Injective J.mulVecLin
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    change J.mulVec u = 0 at hu
    have he (i) : differential a u (P i) = 0 := by
      rw [differential_eq_sum]
      exact congrFun hu i
    have hε : u .epsilon = 0 := by simpa [P, system, epsilon] using he .epsilon
    have hdp (i) := differential_decode_p p₀ y a u ha hε i
    have hbasep (i) := (decode_base p₀ y a ha).1 i
    have hq (i) : u (.q i) = 0 := by
      have hh := he (.q i)
      have hpoly : P (.q i) = decode p₀ y (.p i) * q i - 1 := by
        simp [P, system, generator, p, q, readback_X, decode]
      rw [hpoly] at hh
      have hz : p₀ i * u (.q i) = 0 := by simpa [q, hdp, hbasep] using hh
      exact (mul_eq_zero.mp hz).resolve_left (hp i)
    have hdr (M : AssemblyMatrix) (i l) := differential_residual p₀ y a u ha hε hq M i l
    have hz (i) : u (.z i) = 0 := by
      simpa [P, system, middleSystem, dividedMiddle, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.one_apply, apply_ite, smul_eq_mul, p, z, epsilon, pow_two, ha, hε, hdp]
        using he (.z i)
    let ug : Fin 4 ⊕ Unit → ℂ
      | .inl i => u (.p i)
      | .inr _ => u .eta
    have hug : (geometricJacobian A D y j (a .eta)).mulVec ug = 0 := by
      funext i
      cases i with
      | inl i =>
          by_cases hi : i = 3
          · subst i
            simpa [P, system, geometricJacobian, Matrix.mulVec, dotProduct, p, ug]
              using he (.p 3)
          · have hh := he (.p i)
            simp only [P, system, hi, ite_false] at hh
            rw [differential_closing A D p₀ y a u ha hε hq hz i] at hh
            simp only [geometricJacobian, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hi, ite_false, Fintype.sum_unique, ug]
            change (∑ l, assemblySkew A i l * u (.p l)) +
              (-(2 * a .eta) * (assemblySkew D).mulVec y i) * u .eta = 0
            change (∑ l, assemblySkew A i l * u (.p l)) -
              (2 * a .eta * u .eta) * (assemblySkew D).mulVec y i = 0 at hh
            linear_combination hh
      | inr i =>
          cases i
          simpa [P, system, geometricJacobian, Matrix.mulVec, dotProduct, p, ug, Pi.single_apply]
            using he .eta
    have huginj := Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hgeom))
    have hugzero : ug = 0 := huginj (by simpa using hug)
    have hwp (i) : u (.p i) = 0 := congrFun hugzero (.inl i)
    have hη : u .eta = 0 := congrFun hugzero (.inr ())
    have hdc₂ (i l) : differential a u (readback p₀ y (c₂ D i l)) = 0 := by
      simp [c₂, l₂, h, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, apply_ite, smul_eq_mul,
        RingHom.mapMatrix_apply, Matrix.map_apply, map_sum, map_add, map_mul, map_sub, readback_C, readback_X, q, epsilon, decode, ha, hε, hq, pow_two]
    let C₂ := (MvPolynomial.eval a).mapMatrix ((readback p₀ y).mapMatrix (c₂ D))
    let V : Matrix (Fin 3) (Fin 3) ℂ := fun i l ↦ a (.v (i, l))
    let W : Matrix (Fin 3) (Fin 3) ℂ := fun i l ↦ u (.v (i, l))
    have hCV : C₂ * V = 1 := by
      funext i l
      change (∑ x, MvPolynomial.eval a (readback p₀ y (c₂ D i x)) * a (.v (x, l))) =
        (1 : Matrix (Fin 3) (Fin 3) ℂ) i l
      have hh := hzero (.v (i, l))
      simpa [system, generator, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply, RingHom.mapMatrix_apply, Matrix.map_apply, map_sub, map_sum, map_mul, readback_X,
        decode, v, sub_eq_zero] using hh
    have hCW : C₂ * W = 0 := by
      funext i l
      change (∑ x, MvPolynomial.eval a (readback p₀ y (c₂ D i x)) * u (.v (x, l))) = 0
      have hh := he (.v (i, l))
      simpa [P, system, generator, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply, RingHom.mapMatrix_apply, Matrix.map_apply, map_sub, map_sum, map_mul, readback_X,
        decode, v, hdc₂, apply_ite] using hh
    have hunit : IsUnit C₂ := (Matrix.isUnit_iff_isUnit_det C₂).mpr
      (isUnit_iff_ne_zero.mpr (Matrix.det_ne_zero_of_right_inverse hCV))
    have hW : W = 0 := hunit.mul_left_cancel (by simpa using hCW)
    have hv (il) : u (.v il) = 0 := congrFun (congrFun hW il.1) il.2
    let d : Variable → AbsorptionPolynomial.Ring :=
      fun i ↦ if i = .inverseOpen then 0 else decode p₀ y i
    have hd (i) : differential a u (d i) = 0 := by
      cases i <;> simp [d, decode, point, epsilon, eta, p, z, pow_two, ha, hε, hwp, hη, hq, hv]
    have hreg : differential a u (readback p₀ y (AbsorptionLift.regularOpen A D)) = 0 := by
      have hh := AbsorptionLift.regularOpen_eval_congr A D (decode p₀ y) d (by
        intro i hi; simp [d, hi])
      change readback p₀ y (AbsorptionLift.regularOpen A D) = _ at hh
      rw [hh]
      exact differential_substitution d a u hd _
    have hopen : MvPolynomial.eval a (readback p₀ y (AbsorptionLift.regularOpen A D)) ≠ 0 := by
      have hh := hzero .inverseOpen
      simp only [system, map_sub, map_mul, MvPolynomial.eval_X, map_one, sub_eq_zero] at hh
      intro h
      rw [h, mul_zero] at hh
      exact zero_ne_one hh
    have hinv : u .inverseOpen = 0 := by
      have hh : u .inverseOpen *
          MvPolynomial.eval a (readback p₀ y (AbsorptionLift.regularOpen A D)) = 0 := by
        simpa [P, system, hreg] using he .inverseOpen
      exact (mul_eq_zero.mp hh).resolve_right hopen
    funext i
    cases i with
    | p i => exact hwp i
    | z i => exact hz i
    | q i => exact hq i
    | v il => exact hv il
    | eta => exact hη
    | epsilon => exact hε
    | inverseOpen => exact hinv
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det J).mp
    (Matrix.mulVec_injective_iff_isUnit.mp hinj))

open AbsorptionLift

-- The unscaled auxiliary base calculation is repeated here because the corresponding
-- helper in FormalLift is private; all definitions and resultant lemmas are shared.
private theorem exists_unscaled_base (A D : AssemblyMatrix) (p₀ gauge : AssemblyVector)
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
    rw [show C₂⁻¹ * C₁ = S.val * Matrix.diagonal d * S.inv from heig, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, S.inv_val, Matrix.one_mul, Matrix.charpoly_diagonal]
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
      simp [AbsorptionPolynomial.residual, assemblyResidual, RingHom.mapMatrix_apply, Matrix.vecMul, dotProduct, p, q, f, a₀, hij, div_eq_mul_inv]
  have hsmul (r : AbsorptionPolynomial.Ring)
      (M : Matrix (Fin 4) (Fin 4) AbsorptionPolynomial.Ring) :
      f.mapMatrix (r • M) = f r • f.mapMatrix M := by
    ext i j
    simp [RingHom.mapMatrix_apply, smul_eq_mul]
  have hl₁ : f.mapMatrix (l₁ A D) = assemblyResidual A p₀ := by
    rw [l₁, map_sub, hsmul, show f eta = 0 by simp [f, eta, a₀], zero_smul, sub_zero, hr]
  have hH : f.mapMatrix h = assemblyH p₀ := by
    ext i j
    by_cases hij : i = j <;>
      simp [h, assemblyH, RingHom.mapMatrix_apply, q, f, a₀, hij]
  have hl₂ : f.mapMatrix (l₂ D) = assemblyH p₀ := by
    rw [l₂, map_add, hsmul, show f epsilon = 0 by simp [f, epsilon, a₀], zero_smul, add_zero, hH]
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
    rw [regularOpen, map_mul, map_mul, map_prod, f.map_det, hc₂, map_charpoly_resultant, map_mul, hv, hc₁]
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
        simp [generator, middle, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, z, epsilon, f, a₀]
    | closing i =>
        simpa [generator, closing, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, p, z, eta, f, a₀, RingHom.mapMatrix_apply]
          using congrFun hker i
    | matrixInverse ij =>
        have hh : f.mapMatrix (c₂ D * v) = 1 := by
          rw [map_mul, hc₂, hv, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)]
        have hhij := congrFun (congrFun hh ij.1) ij.2
        by_cases hij : ij.1 = ij.2 <;>
          simpa [generator, RingHom.mapMatrix_apply, Matrix.sub_apply, Matrix.one_apply, hij, sub_eq_zero] using hhij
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


/-- Restore reciprocal, quotient-inverse and open-inverse coordinates at the exceptional point. -/
theorem exists_system_zero (A D : AssemblyMatrix) (p₀ k y w : AssemblyVector)
    (hbase : AbsorptionBaseData A D p₀ k) (j : Fin 4) (ζ : ℂ)
    (hwnorm : ∑ i, w i = 0) (hwj : w j = 0)
    (hG : dividedClosing (assemblySkew A) (assemblySkew D) (assemblyResidual A p₀)
      (assemblyResidual D p₀) y w ((Matrix.diagonal p₀ * assemblySkew D).mulVec p₀) 0 ζ = 0) :
    ∃ a : Variable → ℂ, a .epsilon = 0 ∧ a .eta = ζ ∧
      ∀ i, MvPolynomial.eval a (system A D p₀ y (Pi.single j 1) i) = 0 := by
  classical
  obtain ⟨b, hbp, hbz, hbη, hbε, hbzero⟩ := exists_unscaled_base A D p₀ 0
    hbase.1 hbase.2.1.2.2.1 hbase.2.2.2
  let t := (Matrix.diagonal p₀ * assemblySkew D).mulVec p₀
  let a : Variable → ℂ
    | .p i => w i
    | .z i => t i
    | .eta => ζ
    | i => b i
  have haε : a .epsilon = 0 := hbε
  have hdecoded (i) : MvPolynomial.eval a (decode p₀ y i) = b i := by
    cases i <;> simp [decode, point, epsilon, eta, p, z, a, hbp, hbz, hbη, hbε]
  have hread (Q : AbsorptionPolynomial.Ring) :
      MvPolynomial.eval a (readback p₀ y Q) = MvPolynomial.eval b Q := by
    change MvPolynomial.eval a (MvPolynomial.eval₂ MvPolynomial.C (decode p₀ y) Q) = _
    have hcomp : (MvPolynomial.eval a).comp (MvPolynomial.C : ℂ →+* AbsorptionPolynomial.Ring) =
        RingHom.id ℂ := by ext c; simp
    have hh := MvPolynomial.hom_eval₂ Q MvPolynomial.C (MvPolynomial.eval a) (decode p₀ y)
    rw [hcomp] at hh
    simpa only [hdecoded, MvPolynomial.eval₂_id] using hh
  have hbq (i) : b (.q i) = (p₀ i)⁻¹ := by
    have hh := hbzero (.q i)
    simp only [simpleSystem, generator, p, q, map_sub, map_mul, MvPolynomial.eval_X, hbp, map_one, sub_eq_zero] at hh
    apply mul_left_cancel₀ (hbase.1.1 i)
    rw [mul_inv_cancel₀ (hbase.1.1 i)]
    exact hh
  have hr (M : AssemblyMatrix) (i l) :
      MvPolynomial.eval a (readback p₀ y (residual M i l)) = assemblyResidual M p₀ i l := by
    rw [hread]
    by_cases hil : i = l <;>
      simp [AbsorptionPolynomial.residual, assemblyResidual, Matrix.sub_apply, RingHom.mapMatrix_apply, Matrix.vecMul, dotProduct, p, q, hbp, hbq, hil, div_eq_mul_inv]
  have hclosing (i) : MvPolynomial.eval a (closingSystem A D p₀ y i) = 0 := by
    have hap (l) : a (.p l) = w l := rfl
    have haz (l) : a (.z l) = t l := rfl
    have hconst : MvPolynomial.eval a
        ((MvPolynomial.C.mapMatrix (assemblySkew A)).mulVec p i) =
        (assemblySkew A).mulVec w i := by
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, RingHom.mapMatrix_apply, Matrix.map_apply, MvPolynomial.eval_C, p, MvPolynomial.eval_X, hap]
    rw [closingSystem_entry]
    simp only [map_sub, map_mul, map_pow, map_sum, MvPolynomial.eval_C, epsilon, eta, z, MvPolynomial.eval_X, haε, show a .eta = ζ from rfl,
      haz, RingHom.mapMatrix_apply, Matrix.map_apply, hr, zero_mul, sub_zero]
    change MvPolynomial.eval a ((MvPolynomial.C.mapMatrix (assemblySkew A)).mulVec p i) -
      ζ ^ 2 * (assemblySkew D).mulVec y i - (assemblyResidual A p₀).mulVec t i = 0
    rw [hconst]
    simpa only [dividedClosing_zero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, t] using congrFun hG i
  refine ⟨a, haε, rfl, ?_⟩
  intro i
  cases i with
  | p i =>
      by_cases hi : i = 3
      · subst i; simpa [system, p, a] using hwnorm
      · simpa only [system, hi, ite_false] using hclosing i
  | z i =>
      simp [system, middleSystem, dividedMiddle, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply,
        Matrix.diagonal_apply, apply_ite, smul_eq_mul, RingHom.mapMatrix_apply, Matrix.map_apply, decode, point, epsilon, eta, p, z, a, hbε, t]
  | q i => simpa only [system, hread, simpleSystem] using hbzero (.q i)
  | v il => simpa only [system, hread, simpleSystem] using hbzero (.v il)
  | eta => simp [system, p, a, Pi.single_apply, hwj]
  | epsilon => simpa [system, epsilon] using haε
  | inverseOpen =>
      simpa only [system, map_sub, map_mul, MvPolynomial.eval_X, map_one, hread, a, simpleSystem] using hbzero .inverseOpen

end Maxrank444.DoubleChart

namespace Maxrank444

/-- The double-root absorption chart exists unconditionally, with exact polynomial readback. -/
theorem gap_absorptionDoublePolynomialChart : Gap_AbsorptionDoublePolynomialChart := by
  intro A D p₀ k hbase hlinear hb
  obtain ⟨y, w, j, ζ, hy, hynorm, hj, hwnorm, hwj, hG, hζ⟩ :=
    DoubleChart.exists_exceptional_point A D p₀ k hbase hlinear hb
  obtain ⟨a, haε, haη, hzero⟩ :=
    DoubleChart.exists_system_zero A D p₀ k y w hbase j ζ hwnorm hwj hG
  refine ⟨DoubleChart.polynomialChart A D p₀ y (Pi.single j 1)
    hbase.2.1.2.2.1 hy hbase.1.2 hynorm a hzero, ?_, rfl⟩
  apply DoubleChart.systemJacobian_det_ne_zero A D p₀ y a j hbase.1.1 haε hzero
  rw [haη]
  exact DoubleChart.geometricJacobian_det_ne_zero A D p₀ k y hbase hy j hj ζ hζ

end Maxrank444
