module

public import Maxrank444.Closure.FixedQuadraticIncidence

/-!
# Selected-root descent for a residual quadric

The centered quadratic itself supplies the monic equation for the selected
root. The eliminant and constructible-locus arguments are those of
`FixedQuadraticIncidence`, with no tensor or determinant hypotheses.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.ResidualQuadraticIncidence

open scoped BigOperators Polynomial
open MvPolynomial QuadNullThreeMinors FixedQuadraticIncidence Topology

/-- The polar coefficient in the distinguished coordinate direction. -/
def polarPolynomial (Q : AssemblyMatrix) : CoeffRing :=
  ∑ i, C (Q i 0) * X i

/-- The monic equation satisfied by a shift onto the normalized quadric. -/
def rootPolynomial (Q : AssemblyMatrix) : Polynomial CoeffRing :=
  Polynomial.X ^ 2 +
    (Polynomial.C (-2 * polarPolynomial Q) * Polynomial.X +
      Polynomial.C (quadratic Q))

/-- Subtracting the root coordinate from the distinguished coefficient. -/
theorem rootPolynomial_expansion (Q : AssemblyMatrix)
    (hQ : Q.transpose = Q) (h00 : Q 0 0 = 1) :
    rootPolynomial Q = ∑ i, ∑ j,
      Polynomial.C (C (Q i j)) *
        (Polynomial.C (X i) - if i = 0 then Polynomial.X else 0) *
        (Polynomial.C (X j) - if j = 0 then Polynomial.X else 0) := by
  apply Polynomial.funext fun t ↦ MvPolynomial.funext fun c ↦ ?_
  simp only [rootPolynomial, polarPolynomial, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_finsetSum, Polynomial.eval_sub,
    apply_ite, Polynomial.eval_zero, map_add, map_pow, map_mul, map_neg,
    map_ofNat, map_sum, eval_C, eval_X, eval_quadratic, map_sub, map_zero]
  simp [Fin.sum_univ_four, dotProduct, Matrix.mulVec, h00,
    show Q 0 1 = Q 1 0 from congrFun (congrFun hQ 1) 0,
    show Q 0 2 = Q 2 0 from congrFun (congrFun hQ 2) 0,
    show Q 0 3 = Q 3 0 from congrFun (congrFun hQ 3) 0]; ring

theorem rootPolynomial_monic (Q : AssemblyMatrix) : (rootPolynomial Q).Monic := by
  exact Polynomial.monic_X_pow_add Polynomial.degree_linear_lt

/-- A centered coordinate evaluates to the original quadric coordinate. -/
theorem centeredCoordinate_eval (F : CoeffRing) (i : Fin 4) :
    Polynomial.eval₂ (coefficientMap F) Polynomial.X
      (Polynomial.C (X i) - if i = 0 then Polynomial.X else 0) =
      Polynomial.C (residue F (X i)) := by
  by_cases hi : i = 0 <;>
    simp only [hi, ite_true, ite_false, Polynomial.eval₂_sub,
      Polynomial.eval₂_C, Polynomial.eval₂_X,
      coefficientMap_X, add_sub_cancel_right, add_zero, sub_zero]

/-- The selected-root coordinate is integral using only the normalized
quadratic equation, even when the quadric is reducible. -/
theorem root_integral (Q : AssemblyMatrix) (hQ : Q.transpose = Q)
    (h00 : Q 0 0 = 1) :
    (coefficientMap (quadratic Q)).IsIntegralElem Polynomial.X := by
  refine ⟨rootPolynomial Q, rootPolynomial_monic Q, ?_⟩
  rw [rootPolynomial_expansion Q hQ h00]
  simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
    centeredCoordinate_eval, Polynomial.eval₂_C, coefficientMap_C]
  simp only [← map_mul, ← map_sum]
  change Polynomial.C (residue (quadratic Q) (quadratic Q)) = 0
  rw [residue_quadratic, Polynomial.C_0]

/-- A polynomial vanishing at good centered points vanishes on the entire
irreducible quadric. Only one good selected root at general coefficients
is required. -/
theorem dvd_of_general_exists_root (Q : AssemblyMatrix)
    (hQ : Q.transpose = Q) (h00 : Q 0 0 = 1)
    (hF : Irreducible (quadratic Q)) (P : AssemblyVector → Prop)
    (hgen : Step3GeneralOn Set.univ (fun c ↦ ∃ θ : ℂ,
      let b := c - θ • Pi.single 0 1
      b ⬝ᵥ Q.mulVec b = 0 ∧ P b))
    (p : CoeffRing)
    (hzero : ∀ b, eval b (quadratic Q) = 0 → P b → eval b p = 0) :
    quadratic Q ∣ p := by
  by_contra hp
  let F := quadratic Q
  have : (Ideal.span {F}).IsPrime := Ideal.isPrime_span_singleton_of_prime
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hF)
  have hp0 : residue F p ≠ 0 := by
    intro hz
    exact hp (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz))
  obtain ⟨r, hr, a, he⟩ := nonzero_eliminant (R := CoeffRing) (A := IncRing F)
    (coefficientMap F) (Polynomial.C (residue F p) : IncRing F)
    (Polynomial.C_ne_zero.mpr hp0)
    (centered_integral F (root_integral Q hQ h00) p)
  obtain ⟨q, ⟨c₀, _, hq₀⟩, hgood⟩ := hgen
  have hq : q ≠ 0 := by intro hz; exact hq₀ (by rw [hz, map_zero])
  have hex : ∃ c : AssemblyVector, eval c (q * r) ≠ 0 := by
    by_contra! hn
    exact mul_ne_zero hq hr (MvPolynomial.funext (by simpa only [map_zero] using hn))
  obtain ⟨c, hc⟩ := hex
  rw [map_mul, mul_ne_zero_iff] at hc
  obtain ⟨θ, hroot, hP⟩ := hgood c (Set.mem_univ c) hc.1
  have hb : eval (c - θ • Pi.single 0 1) F = 0 := by
    change eval (c - θ • Pi.single 0 1) (quadratic Q) = 0
    rw [eval_quadratic]
    exact hroot
  have he₀ := congrArg (pointIncidence F (c - θ • Pi.single 0 1) hb θ) he
  rw [map_mul, pointIncidence_centered, hzero _ hb hP, zero_mul] at he₀
  have hcomp := RingHom.congr_fun
    (pointIncidence_coefficients F (c - θ • Pi.single 0 1) hb θ) r
  simp only [RingHom.comp_apply, sub_add_cancel] at hcomp
  exact hc.2 (hcomp.symm.trans he₀)

/-- Existential selected-root descent for an arbitrary constructible
predicate on a symmetric normalized quadric of rank greater than two.
Constructibility has the same spectral complex-point interface as in
`FixedQuadraticIncidence.general_quadric_of_general_exists_root`. -/
theorem general_quadric_of_general_exists_root (Q : AssemblyMatrix)
    (hQ : Q.transpose = Q) (h00 : Q 0 0 = 1) (hrank : 2 < Q.rank)
    (P : AssemblyVector → Prop)
    (hconstructible : ∃ s : Set (PrimeSpectrum CoeffRing), IsConstructible s ∧
      ∀ b, (MvPolynomial.pointToPoint (k := ℂ) b ∈ s ↔ P b))
    (hgen : Step3GeneralOn Set.univ (fun c ↦ ∃ θ : ℂ,
      let b := c - θ • Pi.single 0 1
      b ⬝ᵥ Q.mulVec b = 0 ∧ P b)) :
    Step3GeneralOn {b | b ⬝ᵥ Q.mulVec b = 0} P := by
  obtain ⟨s, hs, hP⟩ := hconstructible
  have hF := QuadNullNonvanishing.quadratic_irreducible_of_rank_gt_two
    Q hQ hrank (by rw [h00]; exact one_ne_zero)
  rcases constructible_alternative (quadratic Q) hF s hs with
    ⟨q, hq, hg⟩ | ⟨p, hp, hzero⟩
  · refine ⟨q, ?_, ?_⟩
    · simpa only [eval_quadratic] using hq
    · intro b hb hn
      exact (hP b).mp (hg b (by simpa only [eval_quadratic] using hb) hn)
  · exact False.elim (hp (dvd_of_general_exists_root Q hQ h00 hF P hgen p
      (fun b hb hPb ↦ hzero b hb ((hP b).mpr hPb))))

end Maxrank444.ResidualQuadraticIncidence
