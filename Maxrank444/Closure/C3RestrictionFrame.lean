module

public import Maxrank444.Closure.C3RigidityMoments

/-!
# Coordinates on the covector kernel in the rank-one calculation

The row convention is bilinear.  A nonzero coordinate of the row gives a
three-column frame and a coordinate selector.  Rectangular multiplication
then removes exactly one forced zero from the characteristic polynomial,
including for the perturbations in §7 of `step2_c2c3_proof.md` (audit P5).
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3RestrictionFrame

open scoped BigOperators

variable {K : Type*} [Field K]

/-- The three free coordinates, with the pivot solved from `v y = 0`. -/
def frame (v : Fin 4 → K) (p : Fin 4) : Matrix (Fin 4) (Fin 3) K :=
  fun r a ↦ if r = p then -v (p.succAbove a) / v p
    else if r = p.succAbove a then 1 else 0

/-- Select the coordinates other than the pivot. -/
def selector (p : Fin 4) : Matrix (Fin 3) (Fin 4) K :=
  fun a r ↦ if p.succAbove a = r then 1 else 0

theorem frame_free (v : Fin 4 → K) (p : Fin 4) (a b : Fin 3) :
    frame v p (p.succAbove a) b = if a = b then 1 else 0 := by
  simp [frame, Fin.succAbove_ne, Fin.succAbove_right_injective.eq_iff]

theorem selector_apply (p : Fin 4) (y : Fin 4 → K) :
    (selector p).mulVec y = fun a ↦ y (p.succAbove a) := by
  funext a
  simp [selector, Matrix.mulVec, dotProduct]

theorem frame_free_apply (v : Fin 4 → K) (p : Fin 4) (y : Fin 3 → K)
    (a : Fin 3) : (frame v p).mulVec y (p.succAbove a) = y a := by
  simp [Matrix.mulVec, dotProduct, frame_free]

/-- Every column of the frame lies in the covector kernel. -/
theorem frame_row (v : Fin 4 → K) (p : Fin 4) (hp : v p ≠ 0) :
    Matrix.vecMul v (frame v p) = 0 := by
  ext b
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succAbove _ p,
    frame, Fin.succAbove_ne]
  field_simp
  ring

/-- Kernel vectors are determined by the three nonpivot coordinates. -/
theorem kernel_ext (v : Fin 4 → K) (p : Fin 4) (hp : v p ≠ 0)
    (y z : Fin 4 → K) (hy : v ⬝ᵥ y = 0) (hz : v ⬝ᵥ z = 0)
    (hfree : ∀ a : Fin 3, y (p.succAbove a) = z (p.succAbove a)) : y = z := by
  have hs : (∑ a : Fin 3, v (p.succAbove a) * y (p.succAbove a)) =
      ∑ a : Fin 3, v (p.succAbove a) * z (p.succAbove a) :=
    Finset.sum_congr rfl fun a _ ↦ congrArg (v (p.succAbove a) * ·) (hfree a)
  have hpivot : y p = z p := by
    apply mul_left_cancel₀ hp
    rw [dotProduct, Fin.sum_univ_succAbove _ p] at hy hz
    linear_combination hy - hz - hs
  exact funext (Fin.succAboveCases p hpivot hfree)

/-- The selector recovers the coordinates of every framed vector. -/
theorem selector_frame (v : Fin 4 → K) (p : Fin 4) :
    selector (K := K) p * frame v p = 1 := by
  ext a b
  simp [Matrix.mul_apply, selector, frame_free, Matrix.one_apply]

/-- Every vector in `ker v` is reconstructed from its selected coordinates. -/
theorem frame_reconstruct (v : Fin 4 → K) (p : Fin 4) (hp : v p ≠ 0)
    (y : Fin 4 → K) (hy : v ⬝ᵥ y = 0) :
    (frame v p).mulVec ((selector p).mulVec y) = y := by
  apply kernel_ext v p hp _ y ?_ hy
  · intro a
    rw [frame_free_apply, selector_apply]
  · rw [Matrix.dotProduct_mulVec, frame_row v p hp, zero_dotProduct]

/-- In particular, the frame has linearly independent columns. -/
theorem frame_injective (v : Fin 4 → K) (p : Fin 4) :
    Function.Injective (frame v p).mulVec := by
  intro y z h
  have hh := congrArg (selector p |>.mulVec) h
  simpa only [Matrix.mulVec_mulVec, selector_frame, Matrix.one_mulVec] using hh

/-- The frame followed by the selector fixes any matrix with image in `ker v`. -/
theorem frame_projection (v : Fin 4 → K) (p : Fin 4) (hp : v p ≠ 0)
    (D : Matrix (Fin 4) (Fin 4) K) (hD : Matrix.vecMul v D = 0) :
    frame v p * (selector p * D) = D := by
  apply Matrix.mulVec_injective
  funext y
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  apply frame_reconstruct v p hp
  rw [Matrix.dotProduct_mulVec, hD, zero_dotProduct]

/-- The operator on the kernel in the selected three coordinates. -/
def quotient (v : Fin 4 → K) (p : Fin 4) (D : Matrix (Fin 4) (Fin 4) K) :
    Matrix (Fin 3) (Fin 3) K := selector p * D * frame v p

theorem frame_intertwines (v : Fin 4 → K) (p : Fin 4) (hp : v p ≠ 0)
    (D : Matrix (Fin 4) (Fin 4) K) (hD : Matrix.vecMul v D = 0) :
    D * frame v p = frame v p * quotient v p D := by
  rw [quotient, ← Matrix.mul_assoc, frame_projection v p hp D hD]

/-- Rectangular multiplication removes exactly one forced zero eigenvalue. -/
theorem frame_charpoly (v : Fin 4 → K) (p : Fin 4) (hp : v p ≠ 0)
    (D : Matrix (Fin 4) (Fin 4) K) (hD : Matrix.vecMul v D = 0) :
    D.charpoly = Polynomial.X * (quotient v p D).charpoly := by
  have h := Matrix.charpoly_mul_comm_of_le (frame v p) (selector p * D)
    (show Fintype.card (Fin 3) ≤ Fintype.card (Fin 4) by decide)
  rw [frame_projection v p hp D hD] at h
  simpa only [Fintype.card_fin, Nat.reduceSub, pow_one, quotient] using h

/-- Restriction commutes with the entire rank-one pencil of §7. -/
theorem quotient_update (v : Fin 4 → K) (p : Fin 4)
    (D : Matrix (Fin 4) (Fin 4) K) (i j d : Fin 4 → K) (c : K) :
    quotient v p (D + Matrix.vecMulVec (j + c • i) d) =
      quotient v p D + Matrix.vecMulVec
        ((selector p).mulVec j + c • (selector p).mulVec i)
        (Matrix.vecMul d (frame v p)) := by
  simp only [quotient, Matrix.mul_add, Matrix.add_mul, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.mulVec_add, Matrix.mulVec_smul]

/-- The full characteristic polynomial is `X` times the kernel cubic,
uniformly in the rank-one pencil parameter. -/
theorem frame_update_charpoly (v : Fin 4 → K) (p : Fin 4) (hp : v p ≠ 0)
    (D : Matrix (Fin 4) (Fin 4) K) (hD : Matrix.vecMul v D = 0)
    (i j d : Fin 4 → K) (hi : v ⬝ᵥ i = 0) (hj : v ⬝ᵥ j = 0) (c : K) :
    (D + Matrix.vecMulVec (j + c • i) d).charpoly =
      Polynomial.X * (quotient v p D + Matrix.vecMulVec
        ((selector p).mulVec j + c • (selector p).mulVec i)
        (Matrix.vecMul d (frame v p))).charpoly := by
  have hA : Matrix.vecMul v (D + Matrix.vecMulVec (j + c • i) d) = 0 := by
    simp [Matrix.vecMul_add, Matrix.vecMul_vecMulVec, hD,
      dotProduct_add, dotProduct_smul, hi, hj]
  rw [frame_charpoly v p hp _ hA, quotient_update]

/-- `divX` removes the forced zero, even when the cubic also has zero roots. -/
theorem frame_update_divX (v : Fin 4 → K) (p : Fin 4) (hp : v p ≠ 0)
    (D : Matrix (Fin 4) (Fin 4) K) (hD : Matrix.vecMul v D = 0)
    (i j d : Fin 4 → K) (hi : v ⬝ᵥ i = 0) (hj : v ⬝ᵥ j = 0) (c : K) :
    (D + Matrix.vecMulVec (j + c • i) d).charpoly.divX =
      (quotient v p D + Matrix.vecMulVec
        ((selector p).mulVec j + c • (selector p).mulVec i)
        (Matrix.vecMul d (frame v p))).charpoly := by
  rw [frame_update_charpoly v p hp D hD i j d hi hj c]
  ext n
  rw [Polynomial.coeff_divX, Polynomial.coeff_X_mul]

/-- A nonzero row admits a single frame for the operator, both distinguished
vectors, and every member of the rank-one pencil. -/
theorem exists_restriction_frame (v : Fin 4 → K) (hv : v ≠ 0)
    (D : Matrix (Fin 4) (Fin 4) K) (hD : Matrix.vecMul v D = 0)
    (i j : Fin 4 → K) (hi : v ⬝ᵥ i = 0) (hj : v ⬝ᵥ j = 0) :
    ∃ (E : Matrix (Fin 4) (Fin 3) K) (Q : Matrix (Fin 3) (Fin 3) K)
      (iq jq : Fin 3 → K),
      Function.Injective E.mulVec ∧ Matrix.vecMul v E = 0 ∧
      (∀ y, v ⬝ᵥ y = 0 → ∃ q, E.mulVec q = y) ∧
      D * E = E * Q ∧ E.mulVec iq = i ∧ E.mulVec jq = j ∧
      ∀ (d : Fin 4 → K) (c : K),
        (D + Matrix.vecMulVec (j + c • i) d).charpoly =
          Polynomial.X *
            (Q + Matrix.vecMulVec (jq + c • iq) (Matrix.vecMul d E)).charpoly := by
  classical
  obtain ⟨p, hp⟩ : ∃ p, v p ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  refine ⟨frame v p, quotient v p D, (selector p).mulVec i,
    (selector p).mulVec j, frame_injective v p, frame_row v p hp, ?_,
    frame_intertwines v p hp D hD, frame_reconstruct v p hp i hi,
    frame_reconstruct v p hp j hj, ?_⟩
  · intro y hy
    exact ⟨(selector p).mulVec y, frame_reconstruct v p hp y hy⟩
  · intro d c
    exact frame_update_charpoly v p hp D hD i j d hi hj c

/-- Equation (9) has image in the covector kernel on the entire four-space. -/
theorem db_row (M : Matrix (Fin 4) (Fin 4) K) (x v : Fin 4 → K) (β γ : K) :
    Matrix.vecMul v (C3RigidityMoments.db M x v β γ) = 0 := by
  have h (y : Fin 4 → K) :
      v ⬝ᵥ (C3RigidityMoments.db M x v β γ).mulVec y = 0 := by
    rw [C3RigidityMoments.db_apply]
    simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    ring
  ext r
  simpa only [Matrix.dotProduct_mulVec, dotProduct_single, mul_one, Pi.zero_apply] using
    h (Pi.single r 1)

/-- Coordinate-free inputs to the zero-ideal conclusion of §7.1.  The two
squared factors concern the cubic after removal of the single forced zero;
the repeated root `ρ` itself is allowed to be zero. -/
theorem coefficients_zero_of_full_common_square
    (M : Matrix (Fin 4) (Fin 4) K) (x v i j d : Fin 4 → K) (β γ : K)
    (hvi : v ⬝ᵥ i = 0) (hvj : v ⬝ᵥ j = 0)
    (hdx : d ⬝ᵥ x = 0) (h₁ : d ⬝ᵥ M.mulVec i = 0)
    (h₂ : d ⬝ᵥ (M ^ 2).mulVec i = 0) (hσ : v ⬝ᵥ x ≠ 0)
    (hαδ : (v ⬝ᵥ M.mulVec i) * (d ⬝ᵥ M.mulVec x) ≠ 0)
    (hτ : d ⬝ᵥ i = 0) (ρ : K)
    (hs₀ : (Polynomial.X - Polynomial.C ρ) ^ 2 ∣
      (C3RigidityMoments.db M x v β γ + Matrix.vecMulVec j d).charpoly.divX)
    (hs₁ : (Polynomial.X - Polynomial.C ρ) ^ 2 ∣
      (C3RigidityMoments.db M x v β γ +
        Matrix.vecMulVec (j + (1 : K) • i) d).charpoly.divX) :
    γ = 0 ∧ β = 0 := by
  have hv : v ≠ 0 := by
    intro h
    exact hσ (by simp [h])
  obtain ⟨E, Q, iq, jq, _, _, _, hE, hi, _, hchar⟩ :=
    exists_restriction_frame v hv (C3RigidityMoments.db M x v β γ)
      (db_row M x v β γ) i j hvi hvj
  have hquot (c : K) :
      (C3RigidityMoments.db M x v β γ +
        Matrix.vecMulVec (j + c • i) d).charpoly.divX =
      (Q + Matrix.vecMulVec (jq + c • iq) (Matrix.vecMul d E)).charpoly := by
    rw [hchar d c]
    ext n
    rw [Polynomial.coeff_divX, Polynomial.coeff_X_mul]
  apply C3RigidityMoments.coefficients_zero_of_common_square
    M x v i d β γ hdx h₁ h₂ hσ hαδ Q E hE iq jq hi hτ ρ
  · have hh := hquot 0
    simp only [zero_smul, add_zero] at hh
    exact hh ▸ hs₀
  · exact hquot 1 ▸ hs₁

end Maxrank444.C3RestrictionFrame
