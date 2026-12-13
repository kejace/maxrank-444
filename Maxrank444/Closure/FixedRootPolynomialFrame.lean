module

public import Maxrank444.Closure.FixedRootSystem
public import Maxrank444.Closure.PfaffianDiscriminantStrata

/-!
# Polynomial frames for the fixed double root

The complement is chosen once, at a point of the joint chart. The radical
`2 Pf(D) A - polar(A,D) D` requires no division. One additional cyclic-frame
denominator in its coefficient vector makes its skew matrix polynomial too.
No nonvanishing assertion about that skew matrix is made here.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.FixedRootPolynomialFrame

open scoped BigOperators Matrix
open Step1Closure
open UpperBound.Step1Pfaffian
open HyperplanePersistence
open FixedSymmetrizerChart (Polynomial chart denominator numerator)

theorem pf_smul {R : Type*} [CommRing R]
    (S : Matrix (Fin 4) (Fin 4) R) (t : R) :
    pf4 (t • S) = t ^ 2 * pf4 S := by
  simp only [pf4, Matrix.smul_apply, smul_eq_mul]
  ring

theorem polar_smul {R : Type*} [CommRing R]
    (S H : Matrix (Fin 4) (Fin 4) R) (s t : R) :
    pf4Polar (s • S) (t • H) = s * t * pf4Polar S H := by
  simp only [pf4Polar, Matrix.smul_apply, smul_eq_mul]
  ring

theorem polar_combination (U V : AssemblyMatrix) (a b c d : ℂ) :
    pf4Polar (a • U + b • V) (c • U + d • V) =
      2 * a * c * pf4 U + (a * d + b * c) * pf4Polar U V +
        2 * b * d * pf4 V := by
  simp only [pf4Polar, pf4, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem skew_smul_form {R : Type*} [CommRing R]
    (ω A : Matrix (Fin 4) (Fin 4) R) (t : R) :
    Ω (t • ω) A = t • Ω ω A := by
  simp only [Ω, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

theorem map_skew {R F : Type*} [CommRing R] [CommRing F] (f : R →+* F)
    (ω A : Matrix (Fin 4) (Fin 4) R) :
    (Ω ω A).map f = Ω (ω.map f) (A.map f) := by
  ext i j
  simp [Ω, Matrix.mul_apply, map_sum]

/-- Independence of slice images already certifies the coefficient frame. -/
theorem coefficientFrame_isUnit (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (c a d : AssemblyVector)
    (hli : LinearIndependent ℂ ![1, assemblyCombination T c,
      assemblyCombination T a, assemblyCombination T d]) :
    IsUnit (PfaffianDiscriminantStrata.coefficientFrame c a d) := by
  apply Matrix.linearIndependent_col_iff_isUnit.mp
  apply LinearIndependent.of_comp (combinationLinear T)
  have he : (combinationLinear T ∘ ![Pi.single 0 1, c, a, d]) =
      ![1, assemblyCombination T c, assemblyCombination T a, assemblyCombination T d] := by
    funext i
    fin_cases i <;>
      simp [combinationLinear_apply, assemblyCombination, Pi.single_apply, hT]
  exact he ▸ hli

/-- Fixedness forces the discriminant to vanish in every complement. -/
theorem fixed_discriminant (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (c a d : AssemblyVector) (ω : AssemblyMatrix) (hc : AssemblyCyclicData T c ω)
    (hf : FixedDoubleRoot T c ω) :
    pf4Polar (assemblySkewFor ω (assemblyCombination T a))
        (assemblySkewFor ω (assemblyCombination T d)) ^ 2 -
      4 * pf4 (assemblySkewFor ω (assemblyCombination T a)) *
        pf4 (assemblySkewFor ω (assemblyCombination T d)) = 0 := by
  obtain ⟨u, v, hli, _, hroot⟩ := hf
  let F := PfaffianDiscriminantStrata.coefficientFrame c u v
  have hF : IsUnit F := coefficientFrame_isUnit T hT c u v hli
  have hI : assemblyCombination T (F.col 0) = 1 := by
    simp [F, PfaffianDiscriminantStrata.coefficientFrame,
      Matrix.col, assemblyCombination, Pi.single_apply, hT]
  obtain ⟨p, hp⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hF a
  obtain ⟨q, hq⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hF d
  have ha := FixedRootSystem.frame_skew T F c p ω hc hI (by rfl)
  have hd := FixedRootSystem.frame_skew T F c q ω hc hI (by rfl)
  rw [hp] at ha
  rw [hq] at hd
  change assemblySkewFor ω (assemblyCombination T a) =
    p 2 • assemblySkewFor ω (assemblyCombination T u) +
      p 3 • assemblySkewFor ω (assemblyCombination T v) at ha
  change assemblySkewFor ω (assemblyCombination T d) =
    q 2 • assemblySkewFor ω (assemblyCombination T u) +
      q 3 • assemblySkewFor ω (assemblyCombination T v) at hd
  have hz := hroot ω hc
  have hz' : pf4Polar (assemblySkewFor ω (assemblyCombination T u))
      (assemblySkewFor ω (assemblyCombination T v)) = 0 := by
    rw [FixedRootSystem.polar_eq_neg_pfaffianLinear, hz.2, neg_zero]
  rw [ha, hd, polar_combination, pf4_linear_combination, pf4_linear_combination]
  simp only [show pf4 (assemblySkewFor ω (assemblyCombination T u)) = 0 from hz.1,
    hz', zero_mul, zero_add]
  ring

/-- Polynomial skew of a constant slice against the numerator of the form. -/
def numeratorSkew (T : Tensor3 ℂ 4 4 4) (x a : AssemblyVector) :
    Matrix (Fin 4) (Fin 4) Polynomial :=
  Ω (numerator T x) ((assemblyCombination T a).map MvPolynomial.C)

/-- The radical coefficient vector before its final denominator factor. -/
def radical (T : Tensor3 ℂ 4 4 4) (x a d : AssemblyVector) : Fin 4 → Polynomial :=
  fun i ↦ (2 * pf4 (numeratorSkew T x d)) * MvPolynomial.C (a i) -
    pf4Polar (numeratorSkew T x a) (numeratorSkew T x d) * MvPolynomial.C (d i)

/-- Columns are `I,M,δ radical,D`; all entries are polynomials. -/
def coefficientFrame (T : Tensor3 ℂ 4 4 4) (x a d : AssemblyVector) :
    Matrix (Fin 4) (Fin 4) Polynomial := fun i j ↦
  (![MvPolynomial.C ((Pi.single 0 1 : AssemblyVector) i),
    MvPolynomial.X (Sum.inl i), denominator T x * radical T x a d i,
    MvPolynomial.C (d i)] : Fin 4 → Polynomial) j

/-- The extra denominator in column two cancels the form denominator. -/
def skew (T : Tensor3 ℂ 4 4 4) (x a d : AssemblyVector) :
    Matrix (Fin 4) (Fin 4) Polynomial :=
  Ω (numerator T x) (∑ k : Fin 4, radical T x a d k •
    ((T k).map (MvPolynomial.C : ℂ →+* Polynomial)))

theorem eval_numeratorSkew (T : Tensor3 ℂ 4 4 4) (x a c s : AssemblyVector)
    (hδ : MvPolynomial.eval (Sum.elim c s) (denominator T x) ≠ 0) :
    (numeratorSkew T x a).map (MvPolynomial.eval (Sum.elim c s)) =
      MvPolynomial.eval (Sum.elim c s) (denominator T x) •
        assemblySkewFor (chart T x c s) (assemblyCombination T a) := by
  rw [numeratorSkew, map_skew,
    FixedSymmetrizerChart.eval_numerator_eq_smul T x c s hδ]
  have he : ((assemblyCombination T a).map MvPolynomial.C).map
      (MvPolynomial.eval (Sum.elim c s)) = assemblyCombination T a := by
    ext i j
    exact MvPolynomial.eval_C _
  rw [he]
  exact skew_smul_form _ _ _

theorem eval_radical (T : Tensor3 ℂ 4 4 4) (x a d c s : AssemblyVector)
    (hδ : MvPolynomial.eval (Sum.elim c s) (denominator T x) ≠ 0) :
    (fun i ↦ MvPolynomial.eval (Sum.elim c s) (radical T x a d i)) =
      let δ := MvPolynomial.eval (Sum.elim c s) (denominator T x)
      let U := assemblySkewFor (chart T x c s) (assemblyCombination T a)
      let V := assemblySkewFor (chart T x c s) (assemblyCombination T d)
      δ ^ 2 • ((2 * pf4 V) • a - pf4Polar U V • d) := by
  have hpf (b : AssemblyVector) :
      MvPolynomial.eval (Sum.elim c s) (pf4 (numeratorSkew T x b)) =
        MvPolynomial.eval (Sum.elim c s) (denominator T x) ^ 2 *
          pf4 (assemblySkewFor (chart T x c s) (assemblyCombination T b)) := by
    rw [show MvPolynomial.eval (Sum.elim c s) (pf4 (numeratorSkew T x b)) =
      pf4 ((numeratorSkew T x b).map (MvPolynomial.eval (Sum.elim c s))) by
        simp [pf4], eval_numeratorSkew T x b c s hδ, pf_smul]
  have hpol : MvPolynomial.eval (Sum.elim c s)
      (pf4Polar (numeratorSkew T x a) (numeratorSkew T x d)) =
      MvPolynomial.eval (Sum.elim c s) (denominator T x) ^ 2 *
        pf4Polar (assemblySkewFor (chart T x c s) (assemblyCombination T a))
          (assemblySkewFor (chart T x c s) (assemblyCombination T d)) := by
    rw [show MvPolynomial.eval (Sum.elim c s)
      (pf4Polar (numeratorSkew T x a) (numeratorSkew T x d)) =
      pf4Polar ((numeratorSkew T x a).map (MvPolynomial.eval (Sum.elim c s)))
        ((numeratorSkew T x d).map (MvPolynomial.eval (Sum.elim c s))) by
          simp [pf4Polar], eval_numeratorSkew T x a c s hδ,
      eval_numeratorSkew T x d c s hδ, polar_smul, pow_two]
  ext i
  simp only [radical, map_sub, map_mul, map_ofNat, MvPolynomial.eval_C, hpf, hpol,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- The evaluated columns, including the precise harmless scalar factor. -/
theorem eval_coefficientFrame (T : Tensor3 ℂ 4 4 4) (x a d c s : AssemblyVector)
    (hδ : MvPolynomial.eval (Sum.elim c s) (denominator T x) ≠ 0) :
    (coefficientFrame T x a d).map (MvPolynomial.eval (Sum.elim c s)) =
      let δ := MvPolynomial.eval (Sum.elim c s) (denominator T x)
      let U := assemblySkewFor (chart T x c s) (assemblyCombination T a)
      let V := assemblySkewFor (chart T x c s) (assemblyCombination T d)
      PfaffianDiscriminantStrata.coefficientFrame c
        (δ ^ 3 • ((2 * pf4 V) • a - pf4Polar U V • d)) d := by
  have hr := eval_radical T x a d c s hδ
  ext i j
  fin_cases j <;>
    simp [coefficientFrame, PfaffianDiscriminantStrata.coefficientFrame]
  have hi := congrFun hr i
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hi ⊢
  rw [hi]
  ring

/-- The skew matrix evaluates without any scalar discrepancy. -/
theorem eval_skew (T : Tensor3 ℂ 4 4 4) (x a d c s : AssemblyVector)
    (hδ : MvPolynomial.eval (Sum.elim c s) (denominator T x) ≠ 0) :
    (skew T x a d).map (MvPolynomial.eval (Sum.elim c s)) =
      assemblySkewFor (chart T x c s)
        (assemblyCombination T
          (((coefficientFrame T x a d).map (MvPolynomial.eval (Sum.elim c s))).col 2)) := by
  let ev := MvPolynomial.eval (Sum.elim c s)
  let b : AssemblyVector := fun i ↦ ev (radical T x a d i)
  have he : (∑ k : Fin 4, radical T x a d k •
      ((T k).map (MvPolynomial.C : ℂ →+* Polynomial))).map ev =
      assemblyCombination T b := by
    ext i j
    simp [assemblyCombination, b, ev, Matrix.sum_apply, Matrix.smul_apply, map_sum]
  have hb : ((coefficientFrame T x a d).map ev).col 2 =
      ev (denominator T x) • b := by
    ext i
    simp [coefficientFrame, b, Matrix.col_apply]
  rw [skew, map_skew, he,
    FixedSymmetrizerChart.eval_numerator_eq_smul T x c s hδ]
  rw [hb]
  change Ω _ _ = Ω _ (combinationLinear T (_ • b))
  rw [map_smul, Ω_smul, skew_smul_form]
  rfl

/-- The radical construction preserves the complement and satisfies both
root equations, even if its skew form happens to vanish. -/
theorem radical_conditions (T : Tensor3 ℂ 4 4 4)
    (c a d : AssemblyVector) (ω : AssemblyMatrix) (t : ℂ) (ht : t ≠ 0)
    (hli : LinearIndependent ℂ ![1, assemblyCombination T c,
      assemblyCombination T a, assemblyCombination T d])
    (hD : pf4 (assemblySkewFor ω (assemblyCombination T d)) ≠ 0)
    (hdisc : pf4Polar (assemblySkewFor ω (assemblyCombination T a))
        (assemblySkewFor ω (assemblyCombination T d)) ^ 2 -
      4 * pf4 (assemblySkewFor ω (assemblyCombination T a)) *
        pf4 (assemblySkewFor ω (assemblyCombination T d)) = 0) :
    let U := assemblySkewFor ω (assemblyCombination T a)
    let V := assemblySkewFor ω (assemblyCombination T d)
    let b := t • ((2 * pf4 V) • a - pf4Polar U V • d)
    LinearIndependent ℂ ![1, assemblyCombination T c,
      assemblyCombination T b, assemblyCombination T d] ∧
      assemblyPfaffian (assemblySkewFor ω (assemblyCombination T b)) = 0 ∧
      assemblyPfaffianLinear (assemblySkewFor ω (assemblyCombination T b)) V = 0 := by
  dsimp only
  let U := assemblySkewFor ω (assemblyCombination T a)
  let V := assemblySkewFor ω (assemblyCombination T d)
  have hb : assemblyCombination T (t • ((2 * pf4 V) • a - pf4Polar U V • d)) =
      t • ((2 * pf4 V) • assemblyCombination T a -
        pf4Polar U V • assemblyCombination T d) := by
    change combinationLinear T _ = _
    simp only [map_smul, map_sub, combinationLinear_apply]
  have hs : assemblySkewFor ω
      (assemblyCombination T (t • ((2 * pf4 V) • a - pf4Polar U V • d))) =
      t • FixedRootSystem.rootMatrix U V := by
    rw [hb]
    change Ω ω _ = _
    simp only [sub_eq_add_neg, ← neg_smul, Ω_smul, Ω_add,
      FixedRootSystem.rootMatrix]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hb]
    have hf := PfaffianDiscriminantStrata.frame_change _ _ _ hli
      (t * (2 * pf4 V)) (-(t * pf4Polar U V)) 0 1 (by
        simpa only [mul_one, mul_zero, sub_zero] using
          mul_ne_zero ht (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hD))
    have hf' : LinearIndependent ℂ ![1, assemblyCombination T c,
        (t * (2 * pf4 V)) • assemblyCombination T a +
          (-(t * pf4Polar U V)) • assemblyCombination T d,
        assemblyCombination T d] := by
      simpa only [zero_smul, one_smul, zero_add] using hf
    have he : t • ((2 * pf4 V) • assemblyCombination T a -
        pf4Polar U V • assemblyCombination T d) =
        (t * (2 * pf4 V)) • assemblyCombination T a +
          (-(t * pf4Polar U V)) • assemblyCombination T d := by module
    rw [he]
    exact hf'
  · rw [hs]
    change pf4 _ = 0
    rw [pf_smul, FixedRootSystem.rootMatrix_pfaffian U V hdisc, mul_zero]
  · have hp : pf4Polar (t • FixedRootSystem.rootMatrix U V) V = 0 := by
      calc
        _ = t * pf4Polar (FixedRootSystem.rootMatrix U V) V := by
          simpa only [one_smul, mul_one] using
            polar_smul (FixedRootSystem.rootMatrix U V) V t 1
        _ = 0 := by rw [FixedRootSystem.rootMatrix_polar, mul_zero]
    rw [← hs, FixedRootSystem.polar_eq_neg_pfaffianLinear] at hp
    exact neg_eq_zero.mp hp

/-- A zero cyclic denominator makes this chart the zero form. -/
theorem denominator_ne_zero_of_data (T : Tensor3 ℂ 4 4 4) (x c s : AssemblyVector)
    (hc : AssemblyCyclicData T c (chart T x c s)) :
    MvPolynomial.eval (Sum.elim c s) (denominator T x) ≠ 0 := by
  intro hz
  have he : chart T x c s = 0 := by
    ext i j
    simp [chart, hz]
  apply hc.2.2.1
  rw [he]
  simp

/-- The determinant polynomial of the original constant complement. -/
def baseFrame (a d : AssemblyVector) : Matrix (Fin 4) (Fin 4) Polynomial :=
  fun i j ↦ (![MvPolynomial.C ((Pi.single 0 1 : AssemblyVector) i),
    MvPolynomial.X (Sum.inl i), MvPolynomial.C (a i), MvPolynomial.C (d i)] :
      Fin 4 → Polynomial) j

theorem eval_baseFrame (a d c s : AssemblyVector) :
    (baseFrame a d).map (MvPolynomial.eval (Sum.elim c s)) =
      PfaffianDiscriminantStrata.coefficientFrame c a d := by
  ext i j
  fin_cases j <;> simp [baseFrame, PfaffianDiscriminantStrata.coefficientFrame]

theorem eval_pf_numeratorSkew (T : Tensor3 ℂ 4 4 4) (x d c s : AssemblyVector)
    (hδ : MvPolynomial.eval (Sum.elim c s) (denominator T x) ≠ 0) :
    MvPolynomial.eval (Sum.elim c s) (pf4 (numeratorSkew T x d)) =
      MvPolynomial.eval (Sum.elim c s) (denominator T x) ^ 2 *
        assemblyPfaffian (assemblySkewFor (chart T x c s) (assemblyCombination T d)) := by
  rw [show MvPolynomial.eval (Sum.elim c s) (pf4 (numeratorSkew T x d)) =
    pf4 ((numeratorSkew T x d).map (MvPolynomial.eval (Sum.elim c s))) by simp [pf4],
    eval_numeratorSkew T x d c s hδ, pf_smul]
  rfl

/-- All frame conditions in the fixed-root chart interface, except the pivot. -/
theorem frame_conditions (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (x a d c s : AssemblyVector)
    (hc : AssemblyCyclicData T c (chart T x c s))
    (hf : FixedDoubleRoot T c (chart T x c s))
    (hbase : IsUnit (PfaffianDiscriminantStrata.coefficientFrame c a d))
    (hD : assemblyPfaffian
      (assemblySkewFor (chart T x c s) (assemblyCombination T d)) ≠ 0) :
    let ev := MvPolynomial.eval (Sum.elim c s)
    let F := (coefficientFrame T x a d).map ev
    let ω := chart T x c s
    let A := assemblyCombination T (F.col 2)
    let D := assemblyCombination T (F.col 3)
    IsUnit F ∧ assemblyCombination T (F.col 0) = 1 ∧
      assemblyCombination T (F.col 1) = assemblyCombination T c ∧
      assemblyPfaffian (assemblySkewFor ω A) = 0 ∧
      assemblyPfaffianLinear (assemblySkewFor ω A) (assemblySkewFor ω D) = 0 ∧
      assemblyPfaffian (assemblySkewFor ω D) ≠ 0 ∧
      (skew T x a d).map ev = assemblySkewFor ω A := by
  have hδ := denominator_ne_zero_of_data T x c s hc
  have hli := (Matrix.linearIndependent_col_iff_isUnit.mpr hbase).map'
    (combinationLinear T) (LinearMap.ker_eq_bot.mpr (combination_injective T hT))
  change LinearIndependent ℂ (combinationLinear T ∘ ![Pi.single 0 1, c, a, d]) at hli
  rw [PfaffianDiscriminantStrata.combination_frame T hT] at hli
  have hdisc := fixed_discriminant T hT.1 c a d _ hc hf
  have hrad := radical_conditions T c a d (chart T x c s)
    (MvPolynomial.eval (Sum.elim c s) (denominator T x) ^ 3)
    (pow_ne_zero _ hδ) hli hD hdisc
  dsimp only
  have he := eval_coefficientFrame T x a d c s hδ
  rw [he]
  dsimp only at he ⊢
  refine ⟨coefficientFrame_isUnit T hT.1 _ _ _ hrad.1, ?_, ?_, hrad.2.1,
    hrad.2.2, hD, ?_⟩
  · simp [PfaffianDiscriminantStrata.coefficientFrame, Matrix.col,
      assemblyCombination, Pi.single_apply, hT.1]
  · rfl
  · rw [← he]
    exact eval_skew T x a d c s hδ

/-- Shrink by the cyclic denominator, complement determinant and transverse
Pfaffian. Each factor is an explicit polynomial in the eight chart coordinates. -/
def frameOpen (T : Tensor3 ℂ 4 4 4) (x a d : AssemblyVector) (r : Polynomial) :
    Polynomial :=
  r * (denominator T x * ((baseFrame a d).det * pf4 (numeratorSkew T x d)))

theorem eval_frameOpen (T : Tensor3 ℂ 4 4 4) (x a d c s : AssemblyVector)
    (r : Polynomial) :
    MvPolynomial.eval (Sum.elim c s) (frameOpen T x a d r) ≠ 0 ↔
      MvPolynomial.eval (Sum.elim c s) r ≠ 0 ∧
      MvPolynomial.eval (Sum.elim c s) (denominator T x) ≠ 0 ∧
      (PfaffianDiscriminantStrata.coefficientFrame c a d).det ≠ 0 ∧
      MvPolynomial.eval (Sum.elim c s) (pf4 (numeratorSkew T x d)) ≠ 0 := by
  have he : MvPolynomial.eval (Sum.elim c s) (baseFrame a d).det =
      (PfaffianDiscriminantStrata.coefficientFrame c a d).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, eval_baseFrame]
  simp only [frameOpen, map_mul, he, mul_ne_zero_iff]

/-- A joint chart admits a constant complement and a polynomial fixed-root
frame on a smaller nonempty open. Skew nonvanishing and a pivot are deliberately
absent: these are the remaining inputs to the kernel chart. -/
theorem polynomial_frame_of_joint_chart
    (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T) (x : AssemblyVector) (r : Polynomial)
    (hne : ∃ c s : AssemblyVector, MvPolynomial.eval (Sum.elim c s) r ≠ 0)
    (hchart : ∀ c s : AssemblyVector, MvPolynomial.eval (Sum.elim c s) r ≠ 0 →
      AssemblyCyclicData T c (chart T x c s) ∧
        FixedDoubleRoot T c (chart T x c s) ∧ ∃ b, InvariantLiftAt T c b) :
    ∃ a d : AssemblyVector,
      (∃ c s : AssemblyVector,
        MvPolynomial.eval (Sum.elim c s) (frameOpen T x a d r) ≠ 0) ∧
      ∀ c s : AssemblyVector,
        MvPolynomial.eval (Sum.elim c s) (frameOpen T x a d r) ≠ 0 →
        let ev := MvPolynomial.eval (Sum.elim c s)
        let F := (coefficientFrame T x a d).map ev
        let ω := chart T x c s
        let A := assemblyCombination T (F.col 2)
        let D := assemblyCombination T (F.col 3)
        AssemblyCyclicData T c ω ∧ IsUnit F ∧
          assemblyCombination T (F.col 0) = 1 ∧
          assemblyCombination T (F.col 1) = assemblyCombination T c ∧
          assemblyPfaffian (assemblySkewFor ω A) = 0 ∧
          assemblyPfaffianLinear (assemblySkewFor ω A) (assemblySkewFor ω D) = 0 ∧
          assemblyPfaffian (assemblySkewFor ω D) ≠ 0 ∧
          (skew T x a d).map ev = assemblySkewFor ω A ∧
          ∃ b, InvariantLiftAt T c b := by
  obtain ⟨c₀, s₀, hr₀⟩ := hne
  obtain ⟨hc₀, hf₀, _⟩ := hchart c₀ s₀ hr₀
  obtain ⟨a, d, hli₀, hD₀, _⟩ := hf₀
  have hδ₀ := denominator_ne_zero_of_data T x c₀ s₀ hc₀
  have hbase₀ := coefficientFrame_isUnit T hT.1 c₀ a d hli₀
  refine ⟨a, d, ⟨c₀, s₀, ?_⟩, ?_⟩
  · apply (eval_frameOpen T x a d c₀ s₀ r).mpr
    refine ⟨hr₀, hδ₀, ((Matrix.isUnit_iff_isUnit_det _).mp hbase₀).ne_zero, ?_⟩
    rw [eval_pf_numeratorSkew T x d c₀ s₀ hδ₀]
    exact mul_ne_zero (pow_ne_zero _ hδ₀) hD₀
  · intro c s hq
    obtain ⟨hr, hδ, hbase, hpf⟩ := (eval_frameOpen T x a d c s r).mp hq
    obtain ⟨hc, hf, hlift⟩ := hchart c s hr
    have hD : assemblyPfaffian
        (assemblySkewFor (chart T x c s) (assemblyCombination T d)) ≠ 0 := by
      rw [eval_pf_numeratorSkew T x d c s hδ] at hpf
      exact (mul_ne_zero_iff.mp hpf).2
    obtain ⟨hE, hI, hM, hroot, hpolar, htrans, hS⟩ :=
      frame_conditions T hT x a d c s hc hf
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hbase)) hD
    exact ⟨hc, hE, hI, hM, hroot, hpolar, htrans, hS, hlift⟩

/-- The two original general hypotheses supply the polynomial coefficient
frame and its exact skew matrix. The conclusion is the interface of
`rankTwoLiftFamily_of_fixed_root_chart` with just its pivot field omitted. -/
theorem exists_polynomial_frame (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (hfixed : AssemblyGeneral T (FixedDoubleRoot T))
    (hlift : AssemblyGeneral T (fun c _ ↦ ∃ b, InvariantLiftAt T c b)) :
    ∃ (x a d : AssemblyVector) (r : Polynomial),
      (∃ c s : AssemblyVector, MvPolynomial.eval (Sum.elim c s) r ≠ 0) ∧
      ∀ c s : AssemblyVector, MvPolynomial.eval (Sum.elim c s) r ≠ 0 →
        let ev := MvPolynomial.eval (Sum.elim c s)
        let F := (coefficientFrame T x a d).map ev
        let ω := chart T x c s
        let A := assemblyCombination T (F.col 2)
        let D := assemblyCombination T (F.col 3)
        AssemblyCyclicData T c ω ∧ IsUnit F ∧
          assemblyCombination T (F.col 0) = 1 ∧
          assemblyCombination T (F.col 1) = assemblyCombination T c ∧
          assemblyPfaffian (assemblySkewFor ω A) = 0 ∧
          assemblyPfaffianLinear (assemblySkewFor ω A) (assemblySkewFor ω D) = 0 ∧
          assemblyPfaffian (assemblySkewFor ω D) ≠ 0 ∧
          (skew T x a d).map ev = assemblySkewFor ω A ∧
          ∃ b, InvariantLiftAt T c b := by
  obtain ⟨x, r, hne, hchart⟩ := FixedRootSystem.fixedRoot_lift_joint_chart T hfixed hlift
  obtain ⟨a, d, hne, hframe⟩ := polynomial_frame_of_joint_chart T hT x r hne hchart
  exact ⟨x, a, d, frameOpen T x a d r, hne, hframe⟩

end Maxrank444.FixedRootPolynomialFrame
