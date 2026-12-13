module

public import Maxrank444.Closure.FixedQuadraticDescent
public import Maxrank444.Closure.MovingProjection
public import Maxrank444.Closure.QuadNullNonvanishing
public import Mathlib.RingTheory.Ideal.GoingUp

/-!
# Existential selected-root descent

The selected root in Step 3 §2.2 need only exist at general coefficients.
Constructibility and the irreducibility of the determinant quadric then
give a nonempty principal open on the quadric. The finiteness argument uses
the monic characteristic polynomial, without requiring both roots to be good.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.FixedQuadraticIncidence

open scoped BigOperators Polynomial
open MvPolynomial
open QuadNullThreeMinors
open Topology Step3Closure.MovingProjection

abbrev CoeffRing := MvPolynomial (Fin 4) ℂ

/-- The coordinate ring of the quadric. -/
def QuadRing (F : CoeffRing) := CoeffRing ⧸ Ideal.span {F}

instance quadRingCommRing (F : CoeffRing) : CommRing (QuadRing F) :=
  inferInstanceAs (CommRing (CoeffRing ⧸ Ideal.span {F}))

instance quadRingIsDomain (F : CoeffRing) [(Ideal.span {F}).IsPrime] :
    IsDomain (QuadRing F) :=
  inferInstanceAs (IsDomain (CoeffRing ⧸ Ideal.span {F}))

/-- Adding the eigenvalue coordinate gives the selected-root incidence. -/
abbrev IncRing (F : CoeffRing) := Polynomial (QuadRing F)

def residue (F : CoeffRing) : CoeffRing →+* QuadRing F :=
  Ideal.Quotient.mk _

/-- Pullback of `c = b + θ e₀` to coordinate rings. -/
def coefficientMap (F : CoeffRing) : CoeffRing →+* IncRing F :=
  eval₂Hom (Polynomial.C.comp ((residue F).comp C))
    (fun i ↦ Polynomial.C (residue F (X i)) +
      if i = 0 then Polynomial.X else 0)

theorem coefficientMap_C (F : CoeffRing) (a : ℂ) :
    coefficientMap F (C a) = Polynomial.C (residue F (C a)) := by
  simp [coefficientMap]

theorem coefficientMap_X (F : CoeffRing) (i : Fin 4) :
    coefficientMap F (X i) = Polynomial.C (residue F (X i)) +
      if i = 0 then Polynomial.X else 0 := by
  simp [coefficientMap]

def universalMatrix (T : Tensor3 ℂ 4 4 4) : Matrix (Fin 4) (Fin 4) CoeffRing :=
  ∑ i, (X i : CoeffRing) • (T i).map C

theorem universalMatrix_eval (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector) :
    (universalMatrix T).map (eval c) = assemblyCombination T c := by
  ext i j
  simp [universalMatrix, assemblyCombination, Matrix.sum_apply, Matrix.smul_apply]

theorem universalMatrix_det (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hQ : Step3Quadratic T Q) : (universalMatrix T).det = quadratic Q ^ 2 := by
  apply MvPolynomial.funext
  intro c
  rw [RingHom.map_det, RingHom.mapMatrix_apply, universalMatrix_eval,
    map_pow, eval_quadratic, hQ.2.2]

theorem coefficientMap_matrix (F : CoeffRing) (T : Tensor3 ℂ 4 4 4)
    (hT : T 0 = 1) :
    (universalMatrix T).map (coefficientMap F) =
      ((universalMatrix T).map (residue F)).map
        (Polynomial.C : QuadRing F →+* IncRing F) + (Polynomial.X : IncRing F) • 1 := by
  ext i j
  simp [universalMatrix, coefficientMap, Matrix.sum_apply, Matrix.smul_apply,
    add_mul, Finset.sum_add_distrib, hT, Matrix.one_apply]

theorem residue_quadratic (Q : AssemblyMatrix) :
    residue (quadratic Q) (quadratic Q) = 0 := by
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

theorem residue_matrix_det (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hQ : Step3Quadratic T Q) :
    ((universalMatrix T).map (residue (quadratic Q))).det = 0 := by
  change ((residue (quadratic Q)).mapMatrix (universalMatrix T)).det = 0
  rw [← RingHom.map_det, universalMatrix_det T Q hQ, map_pow, residue_quadratic]
  simp

/-- The selected-root coordinate is integral over the original coefficients.
The characteristic polynomial supplies a monic equation even at double roots. -/
theorem root_integral (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : T 0 = 1) (hQ : Step3Quadratic T Q) :
    (coefficientMap (quadratic Q)).IsIntegralElem Polynomial.X := by
  refine ⟨(universalMatrix T).charpoly, Matrix.charpoly_monic _, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map]
  have hmap := Matrix.charpoly_map (S := IncRing (quadratic Q))
    (universalMatrix T) (coefficientMap (quadratic Q))
  rw [← hmap, Matrix.eval_charpoly, coefficientMap_matrix _ T hT]
  have he : Matrix.scalar (Fin 4) (Polynomial.X : IncRing (quadratic Q)) -
      (((universalMatrix T).map (residue (quadratic Q))).map
        (Polynomial.C : QuadRing (quadratic Q) →+* IncRing (quadratic Q)) +
        (Polynomial.X : IncRing (quadratic Q)) • 1) =
      -((universalMatrix T).map (residue (quadratic Q))).map
        (Polynomial.C : QuadRing (quadratic Q) →+* IncRing (quadratic Q)) := by
    ext i j
    simp [Matrix.scalar, Matrix.diagonal, Matrix.one_apply, Matrix.smul_apply]
  have hdet : (((universalMatrix T).map (residue (quadratic Q))).map
      (Polynomial.C : QuadRing (quadratic Q) →+* IncRing (quadratic Q))).det = 0 := by
    rw [← RingHom.mapMatrix_apply (Polynomial.C : QuadRing (quadratic Q) →+*
      IncRing (quadratic Q)), ← RingHom.map_det]
    rw [residue_matrix_det T Q hQ, map_zero]
  rw [he, Matrix.det_neg, hdet, mul_zero]

/-- Centering a tuple by one integral coordinate preserves integrality of
every polynomial in the tuple. -/
theorem integral_centering {A : Type*} [CommRing A]
    (f g : CoeffRing →+* A) (t : A) (ht : f.IsIntegralElem t)
    (hC : ∀ a, g (C a) = f (C a))
    (hX : ∀ i, g (X i) = f (X i) - if i = 0 then t else 0)
    (p : CoeffRing) : f.IsIntegralElem (g p) := by
  have hv (i : Fin 4) : f.IsIntegralElem (g (X i)) := by
    rw [hX]
    by_cases hi : i = 0
    · rw [ite_eq_left hi]
      exact RingHom.IsIntegralElem.sub f (f.isIntegralElem_map) ht
    · rw [ite_eq_right hi, sub_zero]
      exact f.isIntegralElem_map
  induction p using MvPolynomial.induction_on with
  | C a => rw [hC]; exact f.isIntegralElem_map
  | add p q hp hq => rw [map_add]; exact RingHom.IsIntegralElem.add f hp hq
  | mul_X p i hp => rw [map_mul]; exact RingHom.IsIntegralElem.mul f hp (hv i)

/-- Every polynomial in centered coefficients is integral over coefficients. -/
theorem centered_integral (F : CoeffRing)
    (hX : (coefficientMap F).IsIntegralElem Polynomial.X) (p : CoeffRing) :
    (coefficientMap F).IsIntegralElem (Polynomial.C (residue F p)) := by
  apply integral_centering (A := IncRing F) (coefficientMap F)
    ((Polynomial.C : QuadRing F →+* IncRing F).comp (residue F))
    (Polynomial.X : IncRing F) hX _ _ p
  · intro a
    simp only [RingHom.comp_apply, coefficientMap_C]
  · intro i
    rw [RingHom.comp_apply, coefficientMap_X, add_sub_cancel_right]

/-- A nonzero integral element has a nonzero polynomial eliminant in the
base. This is the finite-map step of the density argument. -/
theorem nonzero_eliminant {R A : Type*} [CommRing R] [CommRing A] [Nontrivial R] [IsDomain A]
    (f : R →+* A) (p : A) (hp : p ≠ 0) (hi : f.IsIntegralElem p) :
    ∃ r : R, r ≠ 0 ∧ ∃ a : A, f r = p * a := by
  obtain ⟨m, hm, hroot⟩ := hi
  have hn : (Ideal.span {p}).comap f ≠ ⊥ :=
    Ideal.comap_ne_bot_of_root_mem hp (Ideal.subset_span (Set.mem_singleton p))
      hm.ne_zero hroot
  obtain ⟨r, hr, hr0⟩ := (Submodule.ne_bot_iff _).mp hn
  exact ⟨r, hr0, Ideal.mem_span_singleton.mp hr⟩

theorem eval_zero_of_dvd {F p : CoeffRing} (hp : F ∣ p)
    {b : AssemblyVector} (hb : eval b F = 0) : eval b p = 0 := by
  obtain ⟨a, rfl⟩ := hp
  simp [hb]

/-- Evaluation at a point of the quadric factors through its coordinate ring. -/
def pointResidue (F : CoeffRing) (b : AssemblyVector) (hb : eval b F = 0) :
    QuadRing F →+* ℂ :=
  Ideal.Quotient.lift _ (eval b) (fun _ hp ↦
    eval_zero_of_dvd (Ideal.mem_span_singleton.mp hp) hb)

def pointIncidence (F : CoeffRing) (b : AssemblyVector) (hb : eval b F = 0) (θ : ℂ) :
    IncRing F →+* ℂ :=
  Polynomial.eval₂RingHom (pointResidue F b hb) θ

theorem pointIncidence_centered (F : CoeffRing) (b : AssemblyVector)
    (hb : eval b F = 0) (θ : ℂ) (p : CoeffRing) :
    pointIncidence F b hb θ (Polynomial.C (residue F p)) = eval b p := by
  change Polynomial.eval₂ (pointResidue F b hb) θ (Polynomial.C (residue F p)) = _
  rw [Polynomial.eval₂_C]
  rfl

theorem pointIncidence_coefficients (F : CoeffRing) (b : AssemblyVector)
    (hb : eval b F = 0) (θ : ℂ) :
    (pointIncidence F b hb θ).comp (coefficientMap F) =
      eval (b + θ • Pi.single 0 1) := by
  have hθ : pointIncidence F b hb θ (Polynomial.X : IncRing F) = θ := by
    change Polynomial.eval₂ (pointResidue F b hb) θ Polynomial.X = θ
    exact Polynomial.eval₂_X _ _
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply, coefficientMap_C, pointIncidence_centered, eval_C, eval_C]
  · intro i
    simp only [RingHom.comp_apply, coefficientMap_X, map_add,
      pointIncidence_centered, eval_X]
    by_cases hi : i = 0 <;> simp [hi, hθ]

/-- A general coefficient vector with one good selected root forces every
polynomial vanishing at good centered points to vanish on the whole quadric.
No assertion about the other root is used. -/
theorem dvd_of_general_exists_root (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : T 0 = 1) (hQ : Step3Quadratic T Q)
    (hF : Irreducible (quadratic Q)) (P : AssemblyVector → Prop)
    (hgen : Step3GeneralOn Set.univ (fun c ↦ ∃ θ : ℂ,
      (assemblyCombination T c - θ • 1).det = 0 ∧ P (c - θ • Pi.single 0 1)))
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
    (centered_integral F (root_integral T Q hT hQ) p)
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
    exact (FixedQuadraticDescent.root_iff_centered_quadric T Q hT hQ c θ).mp hroot
  have he₀ := congrArg (pointIncidence F (c - θ • Pi.single 0 1) hb θ) he
  rw [map_mul, pointIncidence_centered, hzero _ hb hP, zero_mul] at he₀
  have hcomp := RingHom.congr_fun
    (pointIncidence_coefficients F (c - θ • Pi.single 0 1) hb θ) r
  simp only [RingHom.comp_apply, sub_add_cancel] at hcomp
  exact hc.2 (hcomp.symm.trans he₀)

/-- A basic constructible locus either contains a hypersurface open, or
is annihilated there by a polynomial nonzero in the hypersurface ring. -/
theorem basic_constructible_alternative (F : CoeffRing) (hF : Irreducible F)
    (B : PrimeSpectrum.BasicConstructibleSetData CoeffRing) :
    Step3GeneralOn {b | eval b F = 0}
      (fun b ↦ MvPolynomial.pointToPoint (k := ℂ) b ∈ B.toSet) ∨
    ∃ p : CoeffRing, ¬ F ∣ p ∧ ∀ b, eval b F = 0 →
      MvPolynomial.pointToPoint (k := ℂ) b ∈ B.toSet → eval b p = 0 := by
  classical
  by_cases hg : ∀ i, F ∣ B.g i
  · by_cases hf : F ∣ B.f
    · refine Or.inr ⟨1, fun h ↦ hF.not_isUnit (isUnit_of_dvd_one h), ?_⟩
      intro b hb hB
      exact False.elim (((mem_basic_iff B b).mp hB).2 (eval_zero_of_dvd hf hb))
    · let I : Ideal CoeffRing := Ideal.span {F}
      have hI : I.IsPrime := Ideal.isPrime_span_singleton_of_prime
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp hF)
      have hfI : B.f ∉ I := fun h ↦ hf (Ideal.mem_span_singleton.mp h)
      obtain ⟨b, hb, hbf⟩ := exists_point_avoiding ⟨I, hI⟩ I le_rfl B.f hfI
      refine Or.inl ⟨B.f,
        ⟨b, hb F (Ideal.subset_span (Set.mem_singleton F)), hbf⟩, ?_⟩
      intro b hb hbf
      exact (mem_basic_iff B b).mpr
        ⟨fun i ↦ eval_zero_of_dvd (hg i) hb, hbf⟩
  · obtain ⟨i, hi⟩ := not_forall.mp hg
    exact Or.inr ⟨B.g i, hi, fun b _ hB ↦ ((mem_basic_iff B b).mp hB).1 i⟩

/-- On an irreducible complex hypersurface, a constructible locus either
contains a principal open or has a nonzero polynomial annihilator. -/
theorem constructible_alternative (F : CoeffRing) (hF : Irreducible F)
    (s : Set (PrimeSpectrum CoeffRing)) (hs : IsConstructible s) :
    Step3GeneralOn {b | eval b F = 0}
      (fun b ↦ MvPolynomial.pointToPoint (k := ℂ) b ∈ s) ∨
    ∃ p : CoeffRing, ¬ F ∣ p ∧ ∀ b, eval b F = 0 →
      MvPolynomial.pointToPoint (k := ℂ) b ∈ s → eval b p = 0 := by
  classical
  obtain ⟨S, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hs
  clear hs
  induction S using Finset.induction_on with
  | empty =>
    refine Or.inr ⟨1, fun h ↦ hF.not_isUnit (isUnit_of_dvd_one h), ?_⟩
    intro b _ hb
    simp [PrimeSpectrum.ConstructibleSetData.toSet] at hb
  | @insert B S _ ih =>
    have hUnion : PrimeSpectrum.ConstructibleSetData.toSet (insert B S) =
        B.toSet ∪ PrimeSpectrum.ConstructibleSetData.toSet S := by
      simp only [PrimeSpectrum.ConstructibleSetData.toSet, ← Finset.mem_coe,
        Finset.coe_insert, Set.biUnion_insert]
    rcases basic_constructible_alternative F hF B with hgB | ⟨p, hp, hzp⟩
    · obtain ⟨q, hq, hg⟩ := hgB
      refine Or.inl ⟨q, hq, ?_⟩
      intro b hb hq
      rw [hUnion]
      exact Or.inl (hg b hb hq)
    · rcases ih with hgS | ⟨r, hr, hzr⟩
      · obtain ⟨q, hq, hg⟩ := hgS
        refine Or.inl ⟨q, hq, ?_⟩
        intro b hb hq
        rw [hUnion]
        exact Or.inr (hg b hb hq)
      · refine Or.inr ⟨p * r, ?_, ?_⟩
        · intro hdiv
          exact ((UniqueFactorizationMonoid.irreducible_iff_prime.mp hF).dvd_mul.mp
            hdiv).elim hp hr
        · intro b hb hmem
          rw [hUnion] at hmem
          rw [map_mul]
          rcases hmem with hB | hS
          · rw [hzp b hb hB, zero_mul]
          · rw [hzr b hb hS, mul_zero]

/-- Existential generic selected-root descent for a constructible predicate.
Constructibility is given by a spectral constructible set with its exact
complex-point semantics, as supplied by `MovingProjection`.

Only the existence of one good selected eigenvalue is assumed. -/
theorem general_quadric_of_general_exists_root
    (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : T 0 = 1) (hQ : Step3Quadratic T Q) (P : AssemblyVector → Prop)
    (hconstructible : ∃ s : Set (PrimeSpectrum CoeffRing), IsConstructible s ∧
      ∀ b, (MvPolynomial.pointToPoint (k := ℂ) b ∈ s ↔ P b))
    (hgen : Step3GeneralOn Set.univ (fun c ↦ ∃ θ : ℂ,
      (assemblyCombination T c - θ • 1).det = 0 ∧ P (c - θ • Pi.single 0 1))) :
    Step3GeneralOn {b | b ⬝ᵥ Q.mulVec b = 0} P := by
  obtain ⟨s, hs, hP⟩ := hconstructible
  have h00 := (step3_quadratic_identity_value T Q hT hQ).2
  have hrank : 2 < Q.rank := by rcases hQ.2.1 with h | h <;> omega
  have hF := QuadNullNonvanishing.quadratic_irreducible_of_rank_gt_two
    Q hQ.1 hrank h00
  rcases constructible_alternative (quadratic Q) hF s hs with
    ⟨q, hq, hg⟩ | ⟨p, hp, hzero⟩
  · refine ⟨q, ?_, ?_⟩
    · simpa only [eval_quadratic] using hq
    · intro b hb hn
      exact (hP b).mp (hg b (by simpa only [eval_quadratic] using hb) hn)
  · exact False.elim (hp (dvd_of_general_exists_root T Q hT hQ hF P hgen p
      (fun b hb hPb ↦ hzero b hb ((hP b).mpr hPb))))

end Maxrank444.FixedQuadraticIncidence
