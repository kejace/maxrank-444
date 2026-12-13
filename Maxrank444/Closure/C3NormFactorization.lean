module

public import Maxrank444.Closure.C3RankThree

/-!
# The quartic norm, with roots counted with multiplicity

The determinant factorization used in §6 of `step2_c2c3_proof.md`.
The Newton basis has determinant one even when roots coincide.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3NormFactorization

open Polynomial UpperBound.Step2Cyclic C3RankThree
open scoped BigOperators Classical

@[elab_as_elim]
private lemma fin4_rec {motive : Fin 4 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2)
    (h3 : motive 3) : ∀ i, motive i := by
  rintro ⟨_ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, by omega]

/-- A monic complex quartic has a list of four roots, with multiplicity. -/
theorem exists_root_factorization (m : ℂ[X]) (hm : m.Monic)
    (hd : m.natDegree = 4) :
    ∃ θ : Fin 4 → ℂ, m = ∏ i, (X - C (θ i)) := by
  obtain ⟨a, b, c, d, hr⟩ := Multiset.card_eq_four.mp
    ((IsAlgClosed.splits m).natDegree_eq_card_roots.symm.trans hd)
  refine ⟨![a, b, c, d], ?_⟩
  simpa [hr, Fin.prod_univ_succ] using
    (IsAlgClosed.splits m).eq_prod_roots_of_monic hm

/-- Every entry of a factorization list is a root; entries need not differ. -/
theorem roots_of_factorization {K : Type*} [Field K] (m : K[X])
    (θ : Fin 4 → K) (hf : m = ∏ i, (X - C (θ i))) :
    ∀ i, m.eval (θ i) = 0 := by
  intro i
  rw [hf, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

section Newton

variable {K : Type*} [Field K]

/-- Coefficients of the split quartic, with no distinctness condition. -/
theorem factorization_coefficients (m : K[X]) (θ : Fin 4 → K)
    (hf : m = ∏ i, (X - C (θ i))) (i : Fin 4) :
    m.coeff i =
      ![θ 0 * θ 1 * θ 2 * θ 3,
        -(θ 0 * θ 1 * θ 2 + θ 0 * θ 1 * θ 3 +
          θ 0 * θ 2 * θ 3 + θ 1 * θ 2 * θ 3),
        θ 0 * θ 1 + θ 0 * θ 2 + θ 0 * θ 3 +
          θ 1 * θ 2 + θ 1 * θ 3 + θ 2 * θ 3,
        -(θ 0 + θ 1 + θ 2 + θ 3)] i := by
  have he : m = X ^ 4 - C (θ 0 + θ 1 + θ 2 + θ 3) * X ^ 3 +
      C (θ 0 * θ 1 + θ 0 * θ 2 + θ 0 * θ 3 +
        θ 1 * θ 2 + θ 1 * θ 3 + θ 2 * θ 3) * X ^ 2 -
      C (θ 0 * θ 1 * θ 2 + θ 0 * θ 1 * θ 3 +
        θ 0 * θ 2 * θ 3 + θ 1 * θ 2 * θ 3) * X +
      C (θ 0 * θ 1 * θ 2 * θ 3) := by
    rw [hf]
    simp [Fin.prod_univ_succ]
    ring
  rw [he]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
  cases i using fin4_rec <;> simp

/-- Columns are the monic Newton polynomials of degrees zero through three. -/
def newtonBasis (θ : Fin 4 → K) : Matrix (Fin 4) (Fin 4) K :=
  !![1, -θ 0, θ 0 * θ 1, -(θ 0 * θ 1 * θ 2);
     0, 1, -(θ 0 + θ 1), θ 0 * θ 1 + θ 0 * θ 2 + θ 1 * θ 2;
     0, 0, 1, -(θ 0 + θ 1 + θ 2);
     0, 0, 0, 1]

/-- Multiplication by `z` in the Newton basis. -/
def newtonMatrix (θ : Fin 4 → K) : Matrix (Fin 4) (Fin 4) K :=
  !![θ 0, 0, 0, 0;
     1, θ 1, 0, 0;
     0, 1, θ 2, 0;
     0, 0, 1, θ 3]

theorem newtonBasis_det (θ : Fin 4 → K) : (newtonBasis θ).det = 1 := by
  have ht : (newtonBasis θ).IsUpperTriangular := by
    intro i j hij
    cases i using fin4_rec <;> cases j using fin4_rec <;> simp_all [newtonBasis]
  rw [Matrix.det_of_isUpperTriangular ht]
  simp [newtonBasis, Fin.prod_univ_succ]

/-- The Newton basis triangularizes the companion without root differences
in any denominator. -/
theorem companion_newton_intertwine (m : K[X]) (θ : Fin 4 → K)
    (hf : m = ∏ i, (X - C (θ i))) :
    companion m * newtonBasis θ = newtonBasis θ * newtonMatrix θ := by
  have h0 := factorization_coefficients m θ hf 0
  have h1 := factorization_coefficients m θ hf 1
  have h2 := factorization_coefficients m θ hf 2
  have h3 := factorization_coefficients m θ hf 3
  simp at h0 h1 h2 h3
  ext i j
  cases i using fin4_rec <;> cases j using fin4_rec <;>
    simp [companion, h0, h1, h2, h3, newtonBasis,
      newtonMatrix, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem newtonMatrix_lower (θ : Fin 4 → K) :
    (newtonMatrix θ).IsLowerTriangular := by
  intro i j hij
  change i < j at hij
  cases i using fin4_rec <;> cases j using fin4_rec <;> simp_all [newtonMatrix]

theorem newtonMatrix_diagonal (θ : Fin 4 → K) (i : Fin 4) :
    newtonMatrix θ i i = θ i := by
  cases i using fin4_rec <;> rfl

end Newton

section TriangularPolynomial

variable {R : Type*} [CommRing R]

/-- The diagonal of a product of lower triangular matrices is the pointwise
product of their diagonals. -/
theorem lower_mul_diagonal (A B : Matrix (Fin 4) (Fin 4) R)
    (hA : A.IsLowerTriangular) (hB : B.IsLowerTriangular) (i : Fin 4) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_single i
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hki | hik
    · rw [hB hki, mul_zero]
    · rw [hA hik, zero_mul]
  · simp

/-- Powers of a triangular matrix raise each diagonal entry to that power. -/
theorem lower_pow_diagonal (A : Matrix (Fin 4) (Fin 4) R)
    (hA : A.IsLowerTriangular) (n : ℕ) (i : Fin 4) :
    (A ^ n) i i = A i i ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, lower_mul_diagonal _ _ (hA.pow n) hA, ih, pow_succ]

/-- Polynomial evaluation on a triangular matrix has the expected norm. -/
theorem lower_polynomial_det (A : Matrix (Fin 4) (Fin 4) R)
    (hA : A.IsLowerTriangular) (s : Fin 4 → R) :
    (∑ k : Fin 4, s k • A ^ k.val).det =
      ∏ i : Fin 4, ∑ k : Fin 4, s k * A i i ^ k.val := by
  have ht : (∑ k : Fin 4, s k • A ^ k.val).IsLowerTriangular := by
    intro i j hij
    simp only [Matrix.sum_apply, Matrix.smul_apply]
    apply Finset.sum_eq_zero
    intro k _
    rw [hA.pow k.val hij, smul_zero]
  rw [Matrix.det_of_isLowerTriangular _ ht]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    lower_pow_diagonal A hA]

/-- A determinant-one intertwiner preserves determinants of polynomial
evaluations, without ever choosing an inverse. -/
theorem polynomial_det_of_intertwine (A P T : Matrix (Fin 4) (Fin 4) R)
    (hP : P.det = 1) (h : A * P = P * T) (s : Fin 4 → R) :
    (∑ i : Fin 4, s i • A ^ i.val).det =
      (∑ i : Fin 4, s i • T ^ i.val).det := by
  have hp (n : ℕ) : A ^ n * P = P * T ^ n :=
    (SemiconjBy.pow_right h.symm n).symm
  have he : (∑ i : Fin 4, s i • A ^ i.val) * P =
      P * (∑ i : Fin 4, s i • T ^ i.val) := by
    simp only [Matrix.sum_mul, Matrix.mul_sum, smul_mul_assoc,
      mul_smul_comm, hp]
  have hd := congrArg Matrix.det he
  simpa only [Matrix.det_mul, hP, mul_one, one_mul] using hd

end TriangularPolynomial

section Norm

variable {K : Type*} [Field K]

/-- The norm formula at every scalar multiplier, also for nonreduced cyclic
algebras. -/
theorem scalar_norm_factorization (m : K[X]) (θ : Fin 4 → K)
    (hf : m = ∏ i, (X - C (θ i))) (s : Fin 4 → K) :
    (∑ k : Fin 4, s k • companion m ^ k.val).det =
      ∏ i : Fin 4, ∑ k : Fin 4, s k * θ i ^ k.val := by
  rw [polynomial_det_of_intertwine (companion m) (newtonBasis θ)
    (newtonMatrix θ) (newtonBasis_det θ) (companion_newton_intertwine m θ hf) s,
    lower_polynomial_det _ (newtonMatrix_lower θ)]
  simp only [newtonMatrix_diagonal]

/-- Factor the actual universal determinant into its four hyperplanes,
counting the multiplicities of the roots of the modulus. -/
theorem universalMultiplier_det_of_factorization [Infinite K]
    (m : K[X]) (θ : Fin 4 → K) (hf : m = ∏ i, (X - C (θ i))) :
    (universalMultiplier m).det = ∏ i, determinantHyperplane (θ i) := by
  apply MvPolynomial.funext
  intro s
  rw [(MvPolynomial.eval s).map_det, eval_universalMultiplier]
  simp only [map_prod, determinantHyperplane, map_sum, map_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_X]
  simpa only [mul_comm] using scalar_norm_factorization m θ hf s

end Norm

/-- The root and norm hypotheses of
`C3RankThree.cyclicNumerator_squarefree_of_inversion` are unconditional for a
monic complex quartic. No squarefreeness of that quartic is required. -/
theorem exists_norm_factorization (m : ℂ[X]) (hm : m.Monic)
    (hd : m.natDegree = 4) :
    ∃ θ : Fin 4 → ℂ, (∀ i, m.eval (θ i) = 0) ∧
      (universalMultiplier m).det = ∏ i, determinantHyperplane (θ i) := by
  obtain ⟨θ, hf⟩ := exists_root_factorization m hm hd
  exact ⟨θ, roots_of_factorization m θ hf,
    universalMultiplier_det_of_factorization m θ hf⟩

/-- The rank-three squarefreeness argument with its norm and root
hypotheses discharged. The inversion identity remains explicit. -/
theorem cyclicNumerator_squarefree (m : ℂ[X]) (hm : m.Monic)
    (hd : m.natDegree = 4) (x : Fin 4 → ℂ) (hx : IsUnit (encode m x))
    {S : Type*} [CommRing S] [Algebra (MvPolynomial (Fin 4) ℂ) S]
    [IsLocalization (Submonoid.powers (universalMultiplier m).det) S]
    (e : S ≃+* S) (u : Sˣ)
    (he : e (algebraMap (MvPolynomial (Fin 4) ℂ) S (cyclicNumerator m x)) =
      (u : S) * algebraMap (MvPolynomial (Fin 4) ℂ) S (inverseLinearForm m x)) :
    Squarefree (cyclicNumerator m x) := by
  obtain ⟨θ, hθ, hN⟩ := exists_norm_factorization m hm hd
  exact cyclicNumerator_squarefree_of_inversion m hm hd x hx θ hθ hN e u he

end Maxrank444.C3NormFactorization
