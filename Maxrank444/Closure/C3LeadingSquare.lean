module

public import Maxrank444.Closure.C3RankThree
public import Maxrank444.Closure.C3RepeatedRoot
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ

/-!
# The squared factor of the leading quotient cubic

The unrestricted leading family in §6 of `docs/research/step2_c2c3_proof.md`.
The argument includes triple roots and nonreduced quartic algebras.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3LeadingSquare

open Polynomial C3RankThree UpperBound.Step2Cyclic
open scoped BigOperators

/-- A four-dimensional characteristic polynomial with its forced zero removed
is the monic cubic with the next three coefficients. -/
theorem quotient_as_cubic {R : Type*} [CommRing R] [Nontrivial R]
    (B : Matrix (Fin 4) (Fin 4) R) :
    B.charpoly.divX =
      (Cubic.mk 1 (B.charpoly.coeff 3) (B.charpoly.coeff 2)
        (B.charpoly.coeff 1)).toPoly := by
  have hd : B.charpoly.divX.natDegree = 3 := by
    simp [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
  have hm : B.charpoly.coeff 4 = 1 := by
    simpa using B.charpoly_monic.coeff_natDegree
  rw [B.charpoly.divX.as_sum_range_C_mul_X_pow, hd]
  simp [Finset.sum_range_succ, Polynomial.coeff_divX, Cubic.toPoly,
    hm]
  ring

/-- Substitution of linear entries preserves the expected characteristic
coefficient degrees. -/
theorem homogeneous_charpoly_coeff {σ k : Type*} [Field k]
    (B : Matrix (Fin 4) (Fin 4) (MvPolynomial σ k))
    (hB : ∀ i j, (B i j).IsHomogeneous 1) (i j : ℕ) (h : i + j = 4) :
    (B.charpoly.coeff i).IsHomogeneous j := by
  have hh := (Matrix.charpoly.univ_coeff_isHomogeneous k (Fin 4) i j
    (by simpa using h)).eval₂ MvPolynomial.C (fun p ↦ B p.1 p.2)
      (fun r ↦ MvPolynomial.isHomogeneous_C σ r) (fun p ↦ hB p.1 p.2)
  change (MvPolynomial.eval₂Hom MvPolynomial.C (fun p ↦ B p.1 p.2)
    ((Matrix.charpoly.univ k (Fin 4)).coeff i)).IsHomogeneous (1 * j) at hh
  simp only [one_mul, Matrix.charpoly.univ_coeff_eval₂Hom] at hh
  exact hh

/-- For a complex monic cubic, nonseparability forces discriminant zero. -/
theorem cubic_discr_zero (a b c : ℂ)
    (h : ¬ (Cubic.mk 1 a b c).toPoly.Separable) :
    (Cubic.mk 1 a b c).discr = 0 := by
  by_contra hd
  have hs := IsAlgClosed.splits ((Cubic.mk 1 a b c).toPoly)
  have hn := (Cubic.discr_ne_zero_iff_roots_nodup
    (φ := RingHom.id ℂ) (P := Cubic.mk 1 a b c) one_ne_zero
    (by simpa using hs)).mp hd
  apply h
  apply (Polynomial.nodup_roots_iff_of_splits
    (by exact Cubic.ne_zero_of_a_ne_zero one_ne_zero) hs).mp
  simpa [Cubic.roots, Cubic.map] using hn

/-- The universal matrix of the leading family `L_s G`. -/
def leadingMatrix {k : Type*} [Field k] (m : k[X])
    (G : Matrix (Fin 4) (Fin 4) k) :
    Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) k) :=
  universalMultiplier m *
    (MvPolynomial.C : k →+* MvPolynomial (Fin 4) k).mapMatrix G

theorem leadingMatrix_entries_homogeneous {k : Type*} [Field k] (m : k[X])
    (G : Matrix (Fin 4) (Fin 4) k) (i j : Fin 4) :
    (leadingMatrix m G i j).IsHomogeneous 1 := by
  classical
  have hU (a b : Fin 4) : (universalMultiplier m a b).IsHomogeneous 1 := by
    simp only [universalMultiplier, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, RingHom.mapMatrix_apply, Matrix.map_apply]
    apply MvPolynomial.IsHomogeneous.sum
    intro t _
    simpa using (MvPolynomial.isHomogeneous_X k t).mul
      (MvPolynomial.isHomogeneous_C (Fin 4) ((companion m ^ t.val) a b))
  change (∑ t, universalMultiplier m i t * MvPolynomial.C (G t j)).IsHomogeneous 1
  apply MvPolynomial.IsHomogeneous.sum
  intro t _
  simpa using (hU i t).mul (MvPolynomial.isHomogeneous_C (Fin 4) (G t j))

/-- Specialization of the leading matrix is the actual multiplier family. -/
theorem eval_leadingMatrix {k : Type*} [Field k] (m : k[X])
    (G : Matrix (Fin 4) (Fin 4) k) (s : Fin 4 → k) :
    (MvPolynomial.eval s).mapMatrix (leadingMatrix m G) =
      (∑ i : Fin 4, s i • companion m ^ i.val) * G := by
  rw [leadingMatrix, RingHom.mapMatrix_apply, Matrix.map_mul]
  change (MvPolynomial.eval s).mapMatrix (universalMultiplier m) *
    (MvPolynomial.eval s).mapMatrix
      ((MvPolynomial.C : k →+* MvPolynomial (Fin 4) k).mapMatrix G) = _
  rw [eval_universalMultiplier]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply, Matrix.map_apply]

/-- The power-basis multiplier acts as multiplication in the actual quotient
algebra; no reducedness condition is needed. -/
theorem encode_multiplier {k : Type*} [Field k] (m : k[X]) (hm : m.Monic)
    (hd : m.natDegree = 4) (s w : Fin 4 → k) :
    encode m ((∑ i : Fin 4, s i • companion m ^ i.val).mulVec w) =
      encode m s * encode m w := by
  have hp (n : ℕ) : encode m ((companion m ^ n).mulVec w) =
      AdjoinRoot.root m ^ n * encode m w := by
    induction n with
    | zero => simp
    | succ n hn =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, companion_represents_Lz m hm hd]
      change AdjoinRoot.root m * encode m ((companion m ^ n).mulVec w) = _
      rw [hn, pow_succ']
      exact mul_assoc _ _ _ |>.symm
  have he : encode m s = ∑ i : Fin 4, s i • AdjoinRoot.root m ^ i.val := by
    simp [encode, ofFn_eq_sum_monomial, ← C_mul_X_pow_eq_monomial,
      Algebra.smul_def, AdjoinRoot.mk_X]
  change (coordinatesEquiv m hm hd).symm
    ((∑ i : Fin 4, s i • companion m ^ i.val).mulVec w) = _
  rw [Matrix.sum_mulVec, map_sum]
  simp only [Matrix.smul_mulVec, map_smul]
  change (∑ i : Fin 4, s i • encode m ((companion m ^ i.val).mulVec w)) = _
  simp_rw [hp]
  rw [he, Finset.sum_mul]
  simp only [smul_mul_assoc]

/-- Nonzero norm gives an actual unit in the quartic algebra. This direction
is sufficient to continue a polynomial identity from the unit locus. -/
theorem unit_of_multiplier_det_ne_zero {k : Type*} [Field k]
    (m : k[X]) (hm : m.Monic) (hd : m.natDegree = 4) (s : Fin 4 → k)
    (hs : (∑ i : Fin 4, s i • companion m ^ i.val).det ≠ 0) :
    IsUnit (encode m s) := by
  have hu : IsUnit (∑ i : Fin 4, s i • companion m ^ i.val) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hs)
  obtain ⟨w, hw⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu ![1, 0, 0, 0]
  apply isUnit_iff_exists_inv.mpr
  refine ⟨encode m w, ?_⟩
  rw [← encode_multiplier m hm hd, hw, encode_one]

/-- The norm polynomial is nonzero, witnessed by the unit multiplier `1`. -/
theorem universalMultiplier_det_ne_zero {k : Type*} [Field k] (m : k[X]) :
    (universalMultiplier m).det ≠ 0 := by
  intro hz
  have he := congrArg (MvPolynomial.eval (![1, 0, 0, 0] : Fin 4 → k)) hz
  rw [RingHom.map_det, eval_universalMultiplier] at he
  simp [Fin.sum_univ_succ] at he

/-- The coefficient cubic of the unrestricted leading family. -/
def leadingCubic {k : Type*} [Field k] (m : k[X])
    (G : Matrix (Fin 4) (Fin 4) k) : Cubic (MvPolynomial (Fin 4) k) :=
  Cubic.mk 1 ((leadingMatrix m G).charpoly.coeff 3)
    ((leadingMatrix m G).charpoly.coeff 2) ((leadingMatrix m G).charpoly.coeff 1)

theorem leadingCubic_toPoly {k : Type*} [Field k] (m : k[X])
    (G : Matrix (Fin 4) (Fin 4) k) :
    (leadingCubic m G).toPoly = (leadingMatrix m G).charpoly.divX :=
  (quotient_as_cubic (leadingMatrix m G)).symm

theorem eval_leading_charpoly_coeff {k : Type*} [Field k] (m : k[X])
    (G : Matrix (Fin 4) (Fin 4) k) (s : Fin 4 → k) (i : ℕ) :
    MvPolynomial.eval s ((leadingMatrix m G).charpoly.coeff i) =
      (((∑ t : Fin 4, s t • companion m ^ t.val) * G).charpoly.coeff i) := by
  rw [← Polynomial.coeff_map, ← Matrix.charpoly_map]
  change (((MvPolynomial.eval s).mapMatrix (leadingMatrix m G)).charpoly.coeff i) = _
  rw [eval_leadingMatrix]

/-- Collision on every actual unit forces the discriminant polynomial to
vanish. Multiplication by the norm clears the open condition exactly. -/
theorem leading_discr_zero (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (G : Matrix (Fin 4) (Fin 4) ℂ)
    (hcollision : ∀ s : Fin 4 → ℂ, IsUnit (encode m s) →
      ¬ (((∑ i : Fin 4, s i • companion m ^ i.val) * G).charpoly.divX.Separable)) :
    (leadingCubic m G).discr = 0 := by
  have hz : (universalMultiplier m).det * (leadingCubic m G).discr = 0 := by
    apply MvPolynomial.funext
    intro s
    rw [map_mul, map_zero, RingHom.map_det, eval_universalMultiplier]
    by_cases hs : (∑ i : Fin 4, s i • companion m ^ i.val).det = 0
    · rw [hs, zero_mul]
    · let B := (∑ i : Fin 4, s i • companion m ^ i.val) * G
      have hc : ¬ (Cubic.mk 1 (B.charpoly.coeff 3) (B.charpoly.coeff 2)
          (B.charpoly.coeff 1)).toPoly.Separable := by
        rw [← quotient_as_cubic]
        exact hcollision s (unit_of_multiplier_det_ne_zero m hm hd s hs)
      have he : MvPolynomial.eval s (leadingCubic m G).discr =
          (Cubic.mk 1 (B.charpoly.coeff 3) (B.charpoly.coeff 2)
            (B.charpoly.coeff 1)).discr := by
        simp only [leadingCubic, Cubic.discr, map_add, map_sub, map_mul,
          map_pow, map_ofNat, map_one, eval_leading_charpoly_coeff]
        rfl
      rw [he, cubic_discr_zero _ _ _ hc, mul_zero]
  exact (mul_eq_zero.mp hz).resolve_left (universalMultiplier_det_ne_zero m)

/-- A collision for all unit multipliers supplies a polynomial repeated root
vanishing at the parameter origin, with an exact squared factor. In particular
this applies to every singular `G` in the leading rank-reduction family. -/
theorem exists_leading_square (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (G : Matrix (Fin 4) (Fin 4) ℂ)
    (hcollision : ∀ s : Fin 4 → ℂ, IsUnit (encode m s) →
      ¬ (((∑ i : Fin 4, s i • companion m ^ i.val) * G).charpoly.divX.Separable)) :
    ∃ ρ : MvPolynomial (Fin 4) ℂ, MvPolynomial.constantCoeff ρ = 0 ∧
      (X - C ρ) ^ 2 ∣ (leadingMatrix m G).charpoly.divX := by
  obtain ⟨ρ, τ, hρ, _, hf⟩ := C3RepeatedRoot.homogeneous_monic_factor
    ((leadingMatrix m G).charpoly.coeff 3)
    ((leadingMatrix m G).charpoly.coeff 2)
    ((leadingMatrix m G).charpoly.coeff 1)
    (homogeneous_charpoly_coeff _ (leadingMatrix_entries_homogeneous m G) 3 1 (by decide))
    (homogeneous_charpoly_coeff _ (leadingMatrix_entries_homogeneous m G) 2 2 (by decide))
    (leading_discr_zero m hm hd G hcollision)
  refine ⟨ρ, hρ.coeff_eq_zero (d := 0) (by simp), ?_⟩
  rw [← leadingCubic_toPoly]
  exact ⟨X - C τ, hf⟩

/-- The extracted squared factor contradicts the rank-three squarefree
numerator. This closes the leading-collision input of the rank-three exclusion;
the squarefreeness and adjugate hypotheses are precisely its existing inputs. -/
theorem cyclic_leading_collision_exclusion (m : ℂ[X]) (hm : m.Monic)
    (hd : m.natDegree = 4) (x : Fin 4 → ℂ)
    (G : Matrix (Fin 4) (Fin 4) ℂ) (c : ℂ) (hc : c ≠ 0)
    (hG : G.adjugate = c • Matrix.vecMulVec x (dualVec (fun i ↦ m.coeff i) x))
    (hF : Squarefree (cyclicNumerator m x))
    (hcollision : ∀ s : Fin 4 → ℂ, IsUnit (encode m s) →
      ¬ (((∑ i : Fin 4, s i • companion m ^ i.val) * G).charpoly.divX.Separable)) :
    False := by
  obtain ⟨ρ, hρ, hdiv⟩ := exists_leading_square m hm hd G hcollision
  exact C3RankThree.cyclic_leading_collision_exclusion m x G c hc hG hF ρ hρ hdiv

end Maxrank444.C3LeadingSquare
