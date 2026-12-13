module

public import Maxrank444.Closure.C3NonzeroProductMoments
public import Maxrank444.Closure.C3RankThree
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Homogeneous expansion of the first-moment numerator

Equation (14), multiplied by the quartic norm, expresses the first-moment
numerator using the three prescribed cubic moment numerators. The construction
and its evaluation do not divide by the zeroth moment.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3MomentExpansion

open Polynomial Step2Closure UpperBound.Step2Cyclic C3RankThree
open C3Persistence.CyclicAlgebra C3ZeroProductPairings
open scoped BigOperators Classical

abbrev R := MvPolynomial (Fin 4) ℂ

/-- The quartic norm in the original four unit coordinates. -/
def N (m : ℂ[X]) : R := (universalMultiplier m).det

/-- The polynomial representing pairing with a fixed algebra element. -/
def pairingPolynomial (m : ℂ[X]) (hm : m.Monic) (v : D m) : R :=
  ∑ i : Fin 4, MvPolynomial.C (frobeniusRow m hm v i) * MvPolynomial.X i

/-- The coefficient of the first inverse moment in equation (14). -/
def linear1 (m : ℂ[X]) (hm : m.Monic) (x : D m) (β γ : ℂ) : R :=
  MvPolynomial.C β * pairingPolynomial m hm x +
    MvPolynomial.C γ * pairingPolynomial m hm (Lz m x)

/-- The coefficient of the second inverse moment in equation (14). -/
def linear2 (m : ℂ[X]) (hm : m.Monic) (x : D m) (γ : ℂ) : R :=
  MvPolynomial.C γ * pairingPolynomial m hm x

/-- The numerator of `N * d * D_b * i`, expressed through equation (14). -/
def B (m : ℂ[X]) (hm : m.Monic) (x a d : D m) (β γ : ℂ) (T1 T2 : R) : R :=
  N m * MvPolynomial.C γ *
      MvPolynomial.C (φ m hm (AdjoinRoot.root m * x * a)) *
      MvPolynomial.C (φ m hm (AdjoinRoot.root m * x * d)) -
    linear1 m hm x β γ * T1 - linear2 m hm x γ * T2

theorem pairingPolynomial_homogeneous (m : ℂ[X]) (hm : m.Monic) (v : D m) :
    (pairingPolynomial m hm v).IsHomogeneous 1 := by
  exact MvPolynomial.IsHomogeneous.sum _ _ _
    (fun i _ ↦ MvPolynomial.isHomogeneous_C_mul_X _ i)

theorem linear1_homogeneous (m : ℂ[X]) (hm : m.Monic) (x : D m) (β γ : ℂ) :
    (linear1 m hm x β γ).IsHomogeneous 1 := by
  exact ((pairingPolynomial_homogeneous m hm x).C_mul β).add
    ((pairingPolynomial_homogeneous m hm (Lz m x)).C_mul γ)

theorem linear2_homogeneous (m : ℂ[X]) (hm : m.Monic) (x : D m) (γ : ℂ) :
    (linear2 m hm x γ).IsHomogeneous 1 := by
  exact (pairingPolynomial_homogeneous m hm x).C_mul γ

theorem universalMultiplier_homogeneous (m : ℂ[X]) (i j : Fin 4) :
    (universalMultiplier m i j).IsHomogeneous 1 := by
  simpa only [universalMultiplier, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, RingHom.mapMatrix_apply, Matrix.map_apply] using
    MvPolynomial.IsHomogeneous.sum Finset.univ
      (fun k : Fin 4 ↦ MvPolynomial.X k *
        MvPolynomial.C ((companion m ^ k.val) i j)) 1
      (fun k _ ↦ (MvPolynomial.isHomogeneous_X ℂ k).mul
        (MvPolynomial.isHomogeneous_C (Fin 4) _))

private theorem multiplierProduct_homogeneous (m : ℂ[X]) (σ : Equiv.Perm (Fin 4)) :
    (∏ i : Fin 4, universalMultiplier m (σ i) i).IsHomogeneous 4 := by
  simpa using MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun _ ↦ 1)
    (fun i _ ↦ universalMultiplier_homogeneous m (σ i) i)

theorem N_homogeneous (m : ℂ[X]) : (N m).IsHomogeneous 4 := by
  simpa only [N, Matrix.det_apply', map_intCast] using
    MvPolynomial.IsHomogeneous.sum Finset.univ
      (fun σ : Equiv.Perm (Fin 4) ↦
        MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i : Fin 4, universalMultiplier m (σ i) i) 4
      (fun σ _ ↦ (multiplierProduct_homogeneous m σ).C_mul _)

/-- Homogeneity includes the possibility that the numerator vanishes. -/
theorem B_homogeneous (m : ℂ[X]) (hm : m.Monic) (x a d : D m) (β γ : ℂ)
    (T1 T2 : R) (hT1 : T1.IsHomogeneous 3) (hT2 : T2.IsHomogeneous 3) :
    (B m hm x a d β γ T1 T2).IsHomogeneous 4 := by
  exact ((((N_homogeneous m).mul (MvPolynomial.isHomogeneous_C (Fin 4) γ)).mul
    (MvPolynomial.isHomogeneous_C (Fin 4) _)).mul
      (MvPolynomial.isHomogeneous_C (Fin 4) _)).sub
        ((linear1_homogeneous m hm x β γ).mul hT1) |>.sub
          ((linear2_homogeneous m hm x γ).mul hT2)

theorem eval_pairingPolynomial (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (v w : D m) :
    MvPolynomial.eval (coordinates m hm w) (pairingPolynomial m hm v) =
      pairing m hm w v := by
  simpa only [pairingPolynomial, map_sum, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, dotProduct] using
    (row_coordinates_pairing m hm hd v w).trans (pairing_symm m hm v w)

theorem eval_linear1 (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (x w : D m) (β γ : ℂ) :
    MvPolynomial.eval (coordinates m hm w) (linear1 m hm x β γ) =
      β * pairing m hm w x + γ * pairing m hm w (Lz m x) := by
  simp only [linear1, map_add, map_mul, MvPolynomial.eval_C,
    eval_pairingPolynomial m hm hd]

theorem eval_linear2 (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (x w : D m) (γ : ℂ) :
    MvPolynomial.eval (coordinates m hm w) (linear2 m hm x γ) =
      γ * pairing m hm w x := by
  simp only [linear2, map_mul, MvPolynomial.eval_C, eval_pairingPolynomial m hm hd]

theorem eval_B (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (x a d w : D m) (β γ : ℂ) (T1 T2 : R) :
    MvPolynomial.eval (coordinates m hm w) (B m hm x a d β γ T1 T2) =
      MvPolynomial.eval (coordinates m hm w) (N m) * γ *
          φ m hm (AdjoinRoot.root m * x * a) *
          φ m hm (AdjoinRoot.root m * x * d) -
        (β * pairing m hm w x + γ * pairing m hm w (Lz m x)) *
          MvPolynomial.eval (coordinates m hm w) T1 -
        (γ * pairing m hm w x) * MvPolynomial.eval (coordinates m hm w) T2 := by
  simp only [B, map_sub, map_mul, MvPolynomial.eval_C,
    eval_linear1 m hm hd, eval_linear2 m hm hd]

/-- Any common divisor of the norm and both higher moment numerators divides
the expansion. No primality, squarefreeness, or nonvanishing is needed. -/
theorem common_dvd_expansion {A : Type*} [CommRing A]
    (q n c l1 l2 t1 t2 : A) (hn : q ∣ n) (h1 : q ∣ t1) (h2 : q ∣ t2) :
    q ∣ n * c - l1 * t1 - l2 * t2 := by
  exact dvd_sub (dvd_sub (hn.trans (dvd_mul_right n c))
    (h1.trans (dvd_mul_left t1 l1))) (h2.trans (dvd_mul_left t2 l2))

theorem common_dvd_B (m : ℂ[X]) (hm : m.Monic) (x a d : D m) (β γ : ℂ)
    (q T1 T2 : R) (hN : q ∣ N m) (hT1 : q ∣ T1) (hT2 : q ∣ T2) :
    q ∣ B m hm x a d β γ T1 T2 := by
  exact dvd_sub (dvd_sub
    (((hN.trans (dvd_mul_right _ (MvPolynomial.C γ))).trans
      (dvd_mul_right _ (MvPolynomial.C (φ m hm (AdjoinRoot.root m * x * a))))).trans
      (dvd_mul_right _ (MvPolynomial.C (φ m hm (AdjoinRoot.root m * x * d)))))
    (hT1.trans (dvd_mul_left T1 (linear1 m hm x β γ))))
    (hT2.trans (dvd_mul_left T2 (linear2 m hm x γ)))

/-- The prescribed cubic moments evaluate the homogeneous numerator as
`T0(u) * t` under exactly the first-moment hypothesis of equation (14).
This holds also at units with zero zeroth moment. -/
theorem eval_B_of_moment_value (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (x : (D m)ˣ) (a d : D m) (u : (D m)ˣ) (t β γ : ℂ) (T0 T1 T2 : R)
    (hT0 : MvPolynomial.eval (coordinates m hm u.val) T0 =
      MvPolynomial.eval (coordinates m hm u.val) (N m) *
        φ m hm ((x.val * a * d) * u.inv))
    (hT1 : MvPolynomial.eval (coordinates m hm u.val) T1 =
      MvPolynomial.eval (coordinates m hm u.val) (N m) *
        φ m hm ((x.val * a * d) * u.inv * AdjoinRoot.root m))
    (hT2 : MvPolynomial.eval (coordinates m hm u.val) T2 =
      MvPolynomial.eval (coordinates m hm u.val) (N m) *
        φ m hm ((x.val * a * d) * u.inv * AdjoinRoot.root m ^ 2))
    (hxd : φ m hm (x.val * d) = 0)
    (hmu : frobeniusRow m hm d ⬝ᵥ
      (C3RigidityMoments.db (companion m) (coordinates m hm x.val)
        (frobeniusRow m hm u.val) β γ).mulVec
        (coordinates m hm ((↑u⁻¹ : D m) * x.val * a)) =
      (frobeniusRow m hm d ⬝ᵥ
        coordinates m hm ((↑u⁻¹ : D m) * x.val * a)) * t) :
    MvPolynomial.eval (coordinates m hm u.val) (B m hm x.val a d β γ T1 T2) =
      MvPolynomial.eval (coordinates m hm u.val) T0 * t := by
  have h14 := C3NonzeroProductMoments.equation14_of_moment_value
    m hm hd x a d u t β γ hxd hmu
  linear_combination (norm :=
    (simp only [eval_B m hm hd, hT0, hT1, hT2, pairing, mul_add,
      mul_smul_comm, map_add, map_smul, smul_eq_mul, mul_one]; ring_nf))
    -(MvPolynomial.eval (coordinates m hm u.val) (N m)) * h14

end Maxrank444.C3MomentExpansion
