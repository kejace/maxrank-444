module

public import Maxrank444.Main
public import Maxrank444.UpperBound.Step2Cyclic
public import Maxrank444.UpperBound.Step1Pfaffian
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Polynomial.Wronskian

/-!
# Simultaneous open conditions in Step 2

The parameters are the four coordinates of `u` and affine coordinates on the kernel
plane. All open conditions below use these same intrinsic parameters, rather than
an ordered-root cover. The unfinished statements isolate selection of general data,
the secular spectral argument, cubic rigidity, and the coefficient test of §6.1.
The source is `docs/research/step2_c2c3_proof.md`, with audit patches P1–P8.
-/

@[expose] public section

noncomputable section

namespace Maxrank444

open scoped BigOperators

namespace Step2Closure

/-- A specified nonempty principal open on affine space, contained in `P`. -/
def PolynomialOpen {σ : Type*} (P : (σ → ℂ) → Prop) : Prop :=
  ∃ q : MvPolynomial σ ℂ, q ≠ 0 ∧ ∀ t, MvPolynomial.eval t q ≠ 0 → P t

/-- Affine coordinates on a linear subspace; no projective representative is chosen. -/
def vector {n : ℕ} (b : Fin n → AssemblyVector) (t : Fin n → ℂ) : AssemblyVector :=
  ∑ i, t i • b i

abbrev Parameters (n : ℕ) := (Fin 4 ⊕ Fin n) → ℂ

def parameterU {n : ℕ} (t : Parameters n) : AssemblyVector := t ∘ Sum.inl

def parameterX {n : ℕ} (b : Fin n → AssemblyVector) (t : Parameters n) : AssemblyVector :=
  vector b (t ∘ Sum.inr)

/-- The resolvent frame and normalization belonging to the particular pair `(u,x)`.
The last equation fixes the column normalization, so different witnesses only permute columns. -/
def Coordinates (M ω : AssemblyMatrix) (u x : AssemblyVector) (R : AssemblyMatrixˣ)
    (d e p : AssemblyVector) : Prop :=
  AssemblyC2Coordinates M ω R d e ∧ AssemblyNormalizedPoint p ∧
    u ⬝ᵥ ω.mulVec x ≠ 0 ∧
    R.val.mulVec p = (u ⬝ᵥ ω.mulVec x)⁻¹ • x ∧
    R.val.transpose.mulVec (ω.mulVec u) = fun _ ↦ 1

def C2At (M ω : AssemblyMatrix) (u x : AssemblyVector) : Prop :=
  ∃ (R : AssemblyMatrixˣ) (d e p : AssemblyVector), Coordinates M ω u x R d e p

/-- (C3) is required in every resolvent frame over the given intrinsic parameters. -/
def C3At (M ω A : AssemblyMatrix) (u x : AssemblyVector) : Prop :=
  ∀ (R : AssemblyMatrixˣ) (d e p : AssemblyVector), Coordinates M ω u x R d e p →
    AssemblyQuotientSimple (R.val.transpose * ω * A * R.val) p

/-- The kernel pair and (C1)/(C1′), in the same frame as (C2) and (C3). -/
def CoefficientAt (M ω A D : AssemblyMatrix) (u x : AssemblyVector) : Prop :=
  ∀ (R : AssemblyMatrixˣ) (d e p : AssemblyVector), Coordinates M ω u x R d e p →
    ∃ k : AssemblyVector,
      AssemblyKernelPair (R.val.transpose * ω * A * R.val) p k ∧
      assemblyPfaffian (assemblySkew (R.val.transpose * ω * D * R.val)) ≠ 0 ∧
      (assemblyPfaffianLinear (assemblySkew (R.val.transpose * ω * A * R.val))
          (assemblySkew (R.val.transpose * ω * D * R.val)) ≠ 0 ∨
        (assemblyPfaffianLinear (assemblySkew (R.val.transpose * ω * A * R.val))
            (assemblySkew (R.val.transpose * ω * D * R.val)) = 0 ∧
          assemblyDoubleCoefficient (R.val.transpose * ω * A * R.val)
            (R.val.transpose * ω * D * R.val) p k ≠ 0))

/-- Fixed data after selecting a good root outside the noncyclic obstruction.
The basis and kernel equations make the parameter space literally affine six-space. -/
structure RootData (T : Tensor3 ℂ 4 4 4) (c a δ : AssemblyVector)
    (ω : AssemblyMatrix) (b : Fin 2 → AssemblyVector) : Prop where
  cyclicData : AssemblyCyclicData T c ω
  independent : LinearIndependent ℂ
    ![1, assemblyCombination T c, assemblyCombination T a, assemblyCombination T δ]
  skewRank : (assemblySkewFor ω (assemblyCombination T a)).rank = 2
  pfaffian : assemblyPfaffian (assemblySkewFor ω (assemblyCombination T a)) = 0
  transverse : assemblyPfaffian (assemblySkewFor ω (assemblyCombination T δ)) ≠ 0
  coefficient :
    assemblyPfaffianLinear (assemblySkewFor ω (assemblyCombination T a))
        (assemblySkewFor ω (assemblyCombination T δ)) ≠ 0 ∨
      (assemblyPfaffianLinear (assemblySkewFor ω (assemblyCombination T a))
          (assemblySkewFor ω (assemblyCombination T δ)) = 0 ∧
        AssemblyCoefficientTest (assemblyCombination T c) ω
          (assemblyCombination T a) (assemblyCombination T δ))
  basisIndependent : LinearIndependent ℂ b
  kernel : ∀ t, (assemblySkewFor ω (assemblyCombination T a)).mulVec (vector b t) = 0
  spansKernel : ∀ x, (assemblySkewFor ω (assemblyCombination T a)).mulVec x = 0 →
    ∃ t, vector b t = x
  cyclicVector : ∃ t, AssemblyCyclicVector (assemblyCombination T c) (vector b t)

/-- The tensor obtained by the slice basis `(I,M,A,D)` and the `R_u` congruence. -/
def transformed (T : Tensor3 ℂ 4 4 4) (c a δ : AssemblyVector)
    (ω : AssemblyMatrix) (R : AssemblyMatrixˣ) : Tensor3 ℂ 4 4 4 :=
  fun k ↦ R.val.transpose * ω *
    ![1, assemblyCombination T c, assemblyCombination T a, assemblyCombination T δ] k * R.val

end Step2Closure

open Step2Closure

/-- Finite principal opens on complex affine space have a common point.
This is an elementary polynomial statement, without a constructibility hypothesis. -/
def Gap_Step2Intersection : Prop :=
  ∀ (n k : ℕ) (q : Fin k → MvPolynomial (Fin n) ℂ),
    (∀ i, q i ≠ 0) → ∃ t, ∀ i, MvPolynomial.eval t (q i) ≠ 0

/-- Good Pfaffian data and absence of the persistent noncyclic obstruction admit
one common specialization, with a cyclic kernel plane. Only a point is required;
the known good open itself rules out persistence of the obstruction on all its points. -/
def Gap_Step2GeneralPosition : Prop :=
  ∀ T : Tensor3 ℂ 4 4 4, AssemblyStanding T →
    (∃ c, AssemblyCyclic (assemblyCombination T c)) →
    AssemblyGeneral T (AssemblyGoodPfaffian T) →
    ¬ AssemblyGeneral T (AssemblyNoncyclicRoot T) →
    ∃ c a δ ω b, RootData T c a δ ω b

/-- Lemma `lem:C2`: the secular equation gives a nonempty polynomial open in `(u,x)`.
It applies to any nonzero linear family of `x`, independently of a Pfaffian root. -/
def Gap_Step2C2 : Prop :=
  ∀ M ω : AssemblyMatrix, AssemblyCyclic M → ω.transpose = ω → ω.det ≠ 0 →
    ω * M = M.transpose * ω →
    ∀ (n : ℕ) (b : Fin n → AssemblyVector), (∃ t, vector b t ≠ 0) →
      PolynomialOpen (fun t : Parameters n ↦ C2At M ω (parameterU t) (parameterX b t))

/-- Proposition `prop:cubic`, including its exact exception. Taking a one-vector family
gives the assertion for each fixed cyclic `x`; taking a kernel basis gives §6.1.
The proof must include the rank-one calculation and audit patch P5. -/
def Gap_Step2C3Cyclic : Prop :=
  ∀ M ω A : AssemblyMatrix, AssemblyCyclic M → ω.transpose = ω → ω.det ≠ 0 →
    ω * M = M.transpose * ω → (assemblySkewFor ω A).rank = 2 →
    ∀ (n : ℕ) (b : Fin n → AssemblyVector),
      (∀ t, (assemblySkewFor ω A).mulVec (vector b t) = 0) →
      (∃ t, AssemblyCyclicVector M (vector b t)) →
      (PolynomialOpen (fun t : Parameters n ↦ C3At M ω A (parameterU t) (parameterX b t)) ↔
        ¬ ∃ α β : ℂ, (A - α • (1 : AssemblyMatrix) - β • M).rank = 1)

/-- Regularity and nonemptiness of (C1)/(C1′) in the intrinsic parameters, including
the kernel-pair transport. Nonemptiness in the double case comes from Step 1's test;
it does not assert that its original witness already satisfies (C3). -/
def Gap_Step2CoefficientOpen : Prop :=
  ∀ (T : Tensor3 ℂ 4 4 4) (c a δ : AssemblyVector) (ω : AssemblyMatrix)
    (b : Fin 2 → AssemblyVector), RootData T c a δ ω b →
    PolynomialOpen (fun t : Parameters 2 ↦
      CoefficientAt (assemblyCombination T c) ω (assemblyCombination T a)
        (assemblyCombination T δ) (parameterU t) (parameterX b t))

/-- The invertible slice basis and congruence give the concrete reduction required by Main. -/
def Gap_Step2Coordinates : Prop :=
  ∀ (T : Tensor3 ℂ 4 4 4) (c a δ : AssemblyVector) (ω : AssemblyMatrix)
    (R : AssemblyMatrixˣ), T 0 = 1 →
    LinearIndependent ℂ
      ![1, assemblyCombination T c, assemblyCombination T a, assemblyCombination T δ] →
    ω.det ≠ 0 → AssemblyReducesTo T (transformed T c a δ ω R)

/-- Genuine assembly: specialize three nonzero polynomials at the same point, use its
one resolvent frame for all conditions, and apply the explicit coordinate reduction. -/
theorem gap_step2Simultaneous_of_subgaps
    (hgeneral : Gap_Step2GeneralPosition) (hc2 : Gap_Step2C2)
    (hc3 : Gap_Step2C3Cyclic) (hcoefficient : Gap_Step2CoefficientOpen)
    (hintersection : Gap_Step2Intersection) (hcoordinates : Gap_Step2Coordinates) :
    Gap_Step2Simultaneous := by
  classical
  intro T hstanding hcyclic hgood hnoncyclic
  obtain ⟨c, a, δ, ω, b, h⟩ := hgeneral T hstanding hcyclic hgood hnoncyclic
  have hnonzero : ∃ t, vector b t ≠ 0 := by
    obtain ⟨t, ht⟩ := h.cyclicVector
    refine ⟨t, ?_⟩
    intro hz
    have hi := ht.ne_zero (0 : Fin 4)
    exact hi (by simp [hz])
  obtain ⟨q₂, hq₂, hp₂⟩ := hc2 _ _ h.cyclicData.1 h.cyclicData.2.1
    h.cyclicData.2.2.1 h.cyclicData.2.2.2 2 b hnonzero
  have hnoRankOne : ¬ ∃ α β : ℂ,
      (assemblyCombination T a - α • (1 : AssemblyMatrix) -
        β • assemblyCombination T c).rank = 1 := by
    rintro ⟨α, β, hr⟩
    let v : AssemblyVector := a - α • Pi.single 0 1 - β • c
    have hv : assemblyCombination T v = assemblyCombination T a -
        α • (1 : AssemblyMatrix) - β • assemblyCombination T c := by
      simp [v, assemblyCombination, sub_smul, smul_smul, Finset.sum_sub_distrib,
        Finset.smul_sum, Pi.single_apply, mul_ite, ite_smul, hstanding.1]
    have hv0 : v ≠ 0 := by
      intro hz
      rw [← hv, hz] at hr
      simp [assemblyCombination] at hr
    apply hstanding.2.1
    refine ⟨0, v, hv0, ?_⟩
    change (assemblyCombination T v).rank ≤ 1
    rw [hv, hr]
  obtain ⟨q₃, hq₃, hp₃⟩ := (hc3 _ _ _ h.cyclicData.1 h.cyclicData.2.1
    h.cyclicData.2.2.1 h.cyclicData.2.2.2 h.skewRank 2 b h.kernel h.cyclicVector).mpr hnoRankOne
  obtain ⟨q₁, hq₁, hp₁⟩ := hcoefficient T c a δ ω b h
  let e : (Fin 4 ⊕ Fin 2) ≃ Fin 6 := finSumFinEquiv
  let q : Fin 3 → MvPolynomial (Fin 6) ℂ :=
    ![MvPolynomial.rename e q₂, MvPolynomial.rename e q₃, MvPolynomial.rename e q₁]
  have hq : ∀ i, q i ≠ 0 := by
    intro i
    fin_cases i <;>
      simp [q, MvPolynomial.rename_eq_zero_iff_of_injective _ e.injective, hq₂, hq₃, hq₁]
  obtain ⟨t, ht⟩ := hintersection 6 3 q hq
  have heval (f : MvPolynomial (Fin 4 ⊕ Fin 2) ℂ) :
      MvPolynomial.eval t (MvPolynomial.rename e f) = MvPolynomial.eval (t ∘ e) f := by
    simp [MvPolynomial.eval_rename]
  have ht₂ : MvPolynomial.eval (t ∘ e) q₂ ≠ 0 := by
    simpa [q, heval] using ht 0
  have ht₃ : MvPolynomial.eval (t ∘ e) q₃ ≠ 0 := by
    simpa [q, heval] using ht 1
  have ht₁ : MvPolynomial.eval (t ∘ e) q₁ ≠ 0 := by
    simpa [q, heval] using ht 2
  obtain ⟨R, d, e', p, hR⟩ := hp₂ (t ∘ e) ht₂
  obtain ⟨k, hk, hpf, hcoef⟩ := hp₁ (t ∘ e) ht₁ R d e' p hR
  refine ⟨transformed T c a δ ω R,
    hcoordinates T c a δ ω R hstanding.1 h.independent h.cyclicData.2.2.1,
    d, e', p, k, ?_⟩
  refine ⟨?_, ?_, hR.2.1, ?_, ?_, ?_, ?_⟩
  · simpa [transformed] using hR.1.1
  · simpa [transformed] using hR.1.2.1
  · simpa [transformed] using hk
  · simpa [transformed] using hpf
  · simpa [transformed] using hcoef
  · simpa [transformed] using hp₃ (t ∘ e) ht₃ R d e' p hR

/-- A nonzero product cannot vanish on every complex point, by polynomial extensionality. -/
theorem gap_step2Intersection : Gap_Step2Intersection := by
  classical
  intro n k q hq
  have hprod : (∏ i, q i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hq i)
  have hex : ∃ t : Fin n → ℂ, MvPolynomial.eval t (∏ i, q i) ≠ 0 := by
    by_contra h
    push Not at h
    apply hprod
    apply MvPolynomial.funext
    intro t
    simpa only [map_zero] using h t
  obtain ⟨t, ht⟩ := hex
  refine ⟨t, fun i ↦ ?_⟩
  have ht' : (∏ j, MvPolynomial.eval t (q j)) ≠ 0 := by simpa only [map_prod] using ht
  exact Finset.prod_ne_zero_iff.mp ht' i (Finset.mem_univ i)

/-- Inverse units undo a slice basis change and the two matrix basis changes. -/
theorem step2_reducesTo_of_units (T : Tensor3 ℂ 4 4 4) (P Q S : AssemblyMatrixˣ) :
    AssemblyReducesTo T (fun k ↦ P.val * (∑ j, S.val k j • T j) * Q.val) := by
  classical
  refine ⟨P⁻¹, Q⁻¹, S⁻¹, 0, ?_⟩
  change T = fun k ↦ P.inv *
    (∑ l, S.inv k l • (P.val * (∑ j, S.val l j • T j) * Q.val)) * Q.inv
  funext k
  have hsum : (∑ l, S.inv k l • (∑ j, S.val l j • T j)) = T k := by
    calc
      _ = ∑ j, (S.inv * S.val) k j • T j := by
        simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
        exact Finset.sum_comm
      _ = T k := by simp only [S.inv_val, Matrix.one_apply, ite_smul, one_smul,
          zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hmiddle :
      (∑ l, S.inv k l • (P.val * (∑ j, S.val l j • T j) * Q.val)) =
        P.val * T k * Q.val := by
    rw [← hsum]
    simp only [Finset.mul_sum, Finset.sum_mul, Matrix.smul_mul, Matrix.mul_smul]
  rw [hmiddle]
  calc
    T k = (P.inv * P.val) * T k * (Q.val * Q.inv) := by
      rw [P.inv_val, Q.val_inv, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The `R_u` change of coordinates, with all three inverse units exhibited.
Independence of `(I,M,A,D)` implies that their coefficient rows form a slice basis. -/
theorem gap_step2Coordinates : Gap_Step2Coordinates := by
  classical
  intro T c a δ ω R hT hi hω
  let f : AssemblyVector →ₗ[ℂ] AssemblyMatrix :=
    { toFun := assemblyCombination T
      map_add' := fun v w ↦ by
        simp [assemblyCombination, add_smul, Finset.sum_add_distrib]
      map_smul' := fun t v ↦ by
        simp [assemblyCombination, Finset.smul_sum, smul_smul] }
  let S : AssemblyMatrix := ![Pi.single 0 1, c, a, δ]
  have hframe : f ∘ S =
      ![1, assemblyCombination T c, assemblyCombination T a, assemblyCombination T δ] := by
    funext k
    change assemblyCombination T (S k) = _
    fin_cases k <;> simp [S, assemblyCombination, Pi.single_apply, hT]
  have hrows : LinearIndependent ℂ S.row := by
    apply LinearIndependent.of_comp f
    change LinearIndependent ℂ (f ∘ S)
    rw [hframe]
    exact hi
  obtain ⟨S', hS'⟩ := Matrix.linearIndependent_row_iff_isUnit.mp hrows
  have hleft : IsUnit (R.val.transpose * ω) :=
    ((Matrix.isUnit_iff_isUnit_det _).mpr
      (by simpa only [Matrix.det_transpose] using
        ((Matrix.isUnit_iff_isUnit_det _).mp R.isUnit))).mul
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hω))
  obtain ⟨P, hP⟩ := hleft
  have heq : transformed T c a δ ω R =
      fun k ↦ P.val * (∑ j, S'.val k j • T j) * R.val := by
    funext k
    rw [hP, hS']
    change (R.val.transpose * ω) *
        ![1, assemblyCombination T c, assemblyCombination T a, assemblyCombination T δ] k *
          R.val = (R.val.transpose * ω) * f (S k) * R.val
    rw [show f (S k) = _ from congrFun hframe k]
  rw [heq]
  exact step2_reducesTo_of_units T P R S'

/-- Only finitely many scalars in a coprime secular pencil can give a multiple root
or a root of a prescribed nonzero polynomial. The old spectrum is avoided as well.
The exceptional values are explicit images of roots of the Wronskian and `q`. -/
theorem step2_secular_finite_exceptions (m h q : Polynomial ℂ)
    (hcop : IsCoprime m h) (hm : m.natDegree ≠ 0) (hq : q ≠ 0) :
    ∃ E : Set ℂ, E.Finite ∧ ∀ τ ∉ E, ∀ s,
      (m + Polynomial.C τ * h).eval s = 0 →
        (m + Polynomial.C τ * h).derivative.eval s ≠ 0 ∧
          m.eval s ≠ 0 ∧ q.eval s ≠ 0 := by
  classical
  let W := Polynomial.wronskian m h
  have hW : W ≠ 0 := by
    intro hz
    exact hm (Polynomial.derivative_eq_zero.mp ((hcop.wronskian_eq_zero_iff.mp hz).1))
  let bad : Set ℂ := {s | W.IsRoot s} ∪ {s | q.IsRoot s}
  let value : ℂ → ℂ := fun s ↦ -m.eval s / h.eval s
  refine ⟨insert 0 (value '' bad), ?_, ?_⟩
  · exact ((Polynomial.finite_setOfPred_isRoot hW).union
      (Polynomial.finite_setOfPred_isRoot hq)).image value |>.insert 0
  · intro τ hτ s hs
    have hτ0 : τ ≠ 0 := by
      intro hz
      exact hτ (Set.mem_insert_iff.mpr (Or.inl hz))
    have hs' : m.eval s + τ * h.eval s = 0 := by simpa using hs
    have hh : h.eval s ≠ 0 := by
      intro hh
      have hm0 : m.eval s = 0 := by simpa [hh] using hs'
      obtain ⟨a, b, hab⟩ := hcop
      have he := congrArg (Polynomial.eval s) hab
      simp [hm0, hh] at he
    have hvalue : τ = value s := by
      apply (eq_div_iff hh).mpr
      linear_combination hs'
    have havoid : s ∉ bad := by
      intro hb
      exact hτ (Set.mem_insert_iff.mpr (Or.inr ⟨s, hb, hvalue.symm⟩))
    refine ⟨?_, ?_, ?_⟩
    · intro hd
      have hd' : m.derivative.eval s + τ * h.derivative.eval s = 0 := by
        simpa using hd
      apply havoid
      left
      change W.eval s = 0
      dsimp [W, Polynomial.wronskian]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul]
      linear_combination h.derivative.eval s * hs' - h.eval s * hd'
    · intro hm0
      exact mul_ne_zero hτ0 hh (by simpa only [hm0, zero_add] using hs')
    · intro hq0
      exact havoid (Or.inr hq0)

/-- The pointwise secular identity from `Step2Cyclic` is an equality of polynomials. -/
theorem step2_secular_charpoly (m : Polynomial ℂ) (hm : m.Monic) (hd : m.natDegree = 4)
    (u : UpperBound.Step2Cyclic.D m) :
    (UpperBound.Step2Cyclic.matrixF m hm u).charpoly =
      m + UpperBound.Step2Cyclic.representative m hm (u * u) := by
  apply Polynomial.funext
  intro s
  have hscalar : Matrix.scalar (Fin 4) s = s • (1 : AssemblyMatrix) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
  rw [Matrix.eval_charpoly, hscalar, UpperBound.Step2Cyclic.secular_determinant m hm hd]
  simp only [Polynomial.eval_add]

/-- Spectral part of (C2) along `u = t w`: simple spectrum, avoiding both the old
spectrum and the zeros of any prescribed nonzero projection polynomial.
No separability of the original quartic is assumed. -/
theorem step2_secular_good_scale (m : Polynomial ℂ) (hm : m.Monic)
    (hd : m.natDegree = 4) (w : UpperBound.Step2Cyclic.D m)
    (hcop : IsCoprime m (UpperBound.Step2Cyclic.representative m hm (w * w)))
    (q : Polynomial ℂ) (hq : q ≠ 0) :
    ∃ t : ℂ, t ≠ 0 ∧
      (UpperBound.Step2Cyclic.matrixF m hm (t • w)).charpoly.Separable ∧
      IsCoprime (UpperBound.Step2Cyclic.matrixF m hm (t • w)).charpoly (m * q) := by
  classical
  obtain ⟨E, hE, hgood⟩ := step2_secular_finite_exceptions m
    (UpperBound.Step2Cyclic.representative m hm (w * w)) q hcop (by omega) hq
  obtain ⟨τ, hτ⟩ := (hE.insert 0).exists_notMem
  have hτE : τ ∉ E := fun he ↦ hτ (Set.mem_insert_iff.mpr (Or.inr he))
  have hτ0 : τ ≠ 0 := fun he ↦ hτ (Set.mem_insert_iff.mpr (Or.inl he))
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq τ (by decide : 0 < 2)
  have ht0 : t ≠ 0 := by
    intro hz
    exact hτ0 (by simpa [hz] using ht.symm)
  have hpoly : (UpperBound.Step2Cyclic.matrixF m hm (t • w)).charpoly =
      m + Polynomial.C τ * UpperBound.Step2Cyclic.representative m hm (w * w) := by
    rw [step2_secular_charpoly m hm hd, smul_mul_smul_comm, map_smul,
      Polynomial.smul_eq_C_mul, ← pow_two, ht]
  refine ⟨t, ht0, ?_, ?_⟩
  · rw [hpoly, Polynomial.separable_def,
      Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (K := ℂ) ℂ]
    intro s
    simp only [Polynomial.coe_aeval_eq_eval]
    by_cases hs :
        (m + Polynomial.C τ * UpperBound.Step2Cyclic.representative m hm (w * w)).eval s = 0
    · exact Or.inr (hgood τ hτE s hs).1
    · exact Or.inl hs
  · rw [hpoly, Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (K := ℂ) ℂ]
    intro s
    simp only [Polynomial.coe_aeval_eq_eval]
    by_cases hs :
        (m + Polynomial.C τ * UpperBound.Step2Cyclic.representative m hm (w * w)).eval s = 0
    · exact Or.inr (by
        rw [Polynomial.eval_mul]
        exact mul_ne_zero (hgood τ hτE s hs).2.1 (hgood τ hτE s hs).2.2)
    · exact Or.inl hs

/-- A unit in the cyclic algebra has a representative coprime to the modulus.
This remains valid when the modulus has repeated roots. -/
theorem step2_coprime_of_unit (m : Polynomial ℂ) (hm : m.Monic)
    (w : UpperBound.Step2Cyclic.D m) (hw : IsUnit w) :
    IsCoprime m (UpperBound.Step2Cyclic.representative m hm w) := by
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (K := ℂ) ℂ]
  intro s
  simp only [Polynomial.coe_aeval_eq_eval]
  by_cases hs : m.eval s = 0
  · right
    let f : AdjoinRoot m →+* ℂ :=
      AdjoinRoot.lift (RingHom.id ℂ) s (by simpa using hs)
    have hf : f w = (UpperBound.Step2Cyclic.representative m hm w).eval s := by
      calc
        f w = f (AdjoinRoot.mk m (UpperBound.Step2Cyclic.representative m hm w)) :=
          congrArg f (UpperBound.Step2Cyclic.mk_representative m hm w).symm
        _ = _ := AdjoinRoot.lift_mk _ _
    exact isUnit_iff_ne_zero.mp (hf ▸ hw.map f)
  · exact Or.inl hs

namespace Step2Closure

open UpperBound.Step2Cyclic

/-- The unit directions are not contained in the hyperplane perpendicular to `x`.
Choose `t + y`, avoiding the finitely many roots of the modulus and one pairing zero. -/
theorem exists_unit_pairing (m : Polynomial ℂ) (hm : m.Monic) (hd : m.natDegree = 4)
    (x : D m) (hx : x ≠ 0) : ∃ w : D m, IsUnit w ∧ pairing m hm w x ≠ 0 := by
  classical
  have hyex : ∃ y : D m, pairing m hm y x ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    apply pairing_nondegenerate m hm hd x
    intro y
    rw [pairing_symm m hm]
    exact h y
  obtain ⟨y, hy⟩ := hyex
  have hr1 : representative m hm (1 : D m) = 1 := by
    rw [← encode_one m, representative_encode m hm hd]
    simp [Polynomial.ofFn_eq_sum_monomial, Fin.sum_univ_succ]
  let E : Set ℂ := insert (-pairing m hm y x / pairing m hm (1 : D m) x)
    ((fun s ↦ -(representative m hm y).eval s) '' {s | m.IsRoot s})
  have hE : E.Finite :=
    ((Polynomial.finite_setOfPred_isRoot hm.ne_zero).image _).insert _
  obtain ⟨t, ht⟩ := hE.exists_notMem
  let w : D m := t • (1 : D m) + y
  have hr : representative m hm w = Polynomial.C t + representative m hm y := by
    simp only [w, map_add, map_smul, hr1, Polynomial.smul_eq_C_mul, mul_one]
  have hcop : IsCoprime m (representative m hm w) := by
    rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (K := ℂ) ℂ]
    intro s
    simp only [Polynomial.coe_aeval_eq_eval]
    by_cases hs : m.eval s = 0
    · right
      rw [hr, Polynomial.eval_add, Polynomial.eval_C]
      intro he
      apply ht
      refine Set.mem_insert_iff.mpr (Or.inr ⟨s, hs, ?_⟩)
      linear_combination -he
    · exact Or.inl hs
  have hw : IsUnit w := by
    simpa only [AdjoinRoot.mk_self, mk_representative m hm, isCoprime_zero_left] using
      hcop.map (AdjoinRoot.mk m)
  refine ⟨w, hw, ?_⟩
  have hp : pairing m hm w x =
      t * pairing m hm (1 : D m) x + pairing m hm y x := by
    simp [w, pairing, add_mul]
  intro hz
  rw [hp] at hz
  by_cases h1 : pairing m hm (1 : D m) x = 0
  · exact hy (by simpa [h1] using hz)
  · apply ht
    refine Set.mem_insert_iff.mpr (Or.inl ?_)
    apply (eq_div_iff h1).mpr
    linear_combination hz

/-- All intrinsic spectral tests in (C2) hold simultaneously in the cyclic algebra
for each fixed nonzero `x`. The remaining C2 interface also asks for normalized
resolvent coordinates and a polynomial open in the original matrix coordinates. -/
theorem exists_c2_algebraic_parameters (m : Polynomial ℂ) (hm : m.Monic)
    (hd : m.natDegree = 4) (x : D m) (hx : x ≠ 0) :
    ∃ u : D m, IsUnit u ∧ pairing m hm u x ≠ 0 ∧
      (matrixF m hm u).charpoly.Separable ∧
      IsCoprime (matrixF m hm u).charpoly m ∧
      IsCoprime (matrixF m hm u).charpoly (representative m hm (u * x)) := by
  obtain ⟨w, hw, hpair⟩ := exists_unit_pairing m hm hd x hx
  have hq : representative m hm (w * x) ≠ 0 := by
    intro hz
    apply hpair
    change (representative m hm (w * x)).coeff 3 = 0
    rw [hz, Polynomial.coeff_zero]
  obtain ⟨t, ht, hsep, hcop⟩ := step2_secular_good_scale m hm hd w
    (step2_coprime_of_unit m hm (w * w) (hw.mul hw)) _ hq
  have hunit : IsUnit (t • w) := by
    rw [Algebra.smul_def]
    exact ((isUnit_iff_ne_zero.mpr ht).map (algebraMap ℂ (D m))).mul hw
  refine ⟨t • w, hunit, ?_, hsep, hcop.of_mul_right_left, ?_⟩
  · have he : pairing m hm (t • w) x = t * pairing m hm w x := by
      simp [pairing]
    rw [he]
    exact mul_ne_zero ht hpair
  · rw [smul_mul_assoc, map_smul, Polynomial.smul_eq_C_mul]
    apply (isCoprime_mul_unit_left_right
      ((isUnit_iff_ne_zero.mpr ht).map Polynomial.C) _ _).mpr
    exact hcop.of_mul_right_right

end Step2Closure

/-- A property that is not general cannot hold at every point of the known good open.
Only a single good specialization is needed, so no constructibility or irreducibility
argument is required to remove the noncyclic obstruction here. -/
theorem step2_exists_good_without_obstruction (T : Tensor3 ℂ 4 4 4)
    (hgood : AssemblyGeneral T (AssemblyGoodPfaffian T))
    (hnot : ¬ AssemblyGeneral T (AssemblyNoncyclicRoot T)) :
    ∃ c ω, AssemblyCyclicData T c ω ∧ AssemblyGoodPfaffian T c ω ∧
      ¬ AssemblyNoncyclicRoot T c ω := by
  classical
  obtain ⟨q, hq, hP⟩ := hgood
  by_contra hn
  apply hnot
  refine ⟨q, hq, ?_⟩
  intro c ω hc heval
  by_contra hobs
  exact hn ⟨c, ω, hc, hP c ω hc heval, hobs⟩

/-- Rank-nullity supplies actual two-dimensional affine coordinates on the kernel. -/
theorem step2_kernel_plane (S : AssemblyMatrix) (hS : S.rank = 2) :
    ∃ b : Fin 2 → AssemblyVector, LinearIndependent ℂ b ∧
      (∀ t, S.mulVec (vector b t) = 0) ∧
      ∀ x, S.mulVec x = 0 → ∃ t, vector b t = x := by
  classical
  let K := LinearMap.ker S.mulVecLin
  have hrange : Module.finrank ℂ (LinearMap.range S.mulVecLin) = 2 := hS
  have hdim : Module.finrank ℂ K = 2 := by
    have he : 2 + Module.finrank ℂ K = 4 := by
      simpa [hrange] using S.mulVecLin.finrank_range_add_finrank_ker
    omega
  let B := Module.finBasisOfFinrankEq ℂ K hdim
  let b : Fin 2 → AssemblyVector := fun i ↦ (B i).val
  refine ⟨b, B.linearIndependent.map' K.subtype K.ker_subtype, ?_, ?_⟩
  · intro t
    have hmem : vector b t ∈ K :=
      K.sum_mem (fun i _ ↦ K.smul_mem (t i) (B i).property)
    exact hmem
  · intro x hx
    let x' : K := ⟨x, hx⟩
    refine ⟨fun i ↦ B.repr x' i, ?_⟩
    have he := congrArg K.subtype (B.sum_repr x')
    simp only [map_sum, map_smul] at he
    exact he

/-- Select the good root outside the obstruction, then coordinatize its kernel.
The obstruction excludes every rank-two root at this specialization. -/
theorem gap_step2GeneralPosition : Gap_Step2GeneralPosition := by
  classical
  intro T _ _ hgood hnot
  obtain ⟨c, ω, hc, hroot, hobs⟩ :=
    step2_exists_good_without_obstruction T hgood hnot
  obtain ⟨a, δ, hi, hr, hpf, htrans, hcoef⟩ := hroot
  obtain ⟨b, hb, hker, hspan⟩ :=
    step2_kernel_plane (assemblySkewFor ω (assemblyCombination T a)) hr
  have hx : ∃ x, (assemblySkewFor ω (assemblyCombination T a)).mulVec x = 0 ∧
      AssemblyCyclicVector (assemblyCombination T c) x := by
    by_contra hn
    apply hobs
    refine ⟨a, hr, ?_⟩
    intro x hk hx
    exact hn ⟨x, hk, hx⟩
  obtain ⟨x, hxker, hxcyclic⟩ := hx
  obtain ⟨t, ht⟩ := hspan x hxker
  refine ⟨c, a, δ, ω, b, hc, hi, hr, hpf, htrans, hcoef, hb, hker, hspan, t, ?_⟩
  rwa [ht]

/-- Audit P5 on the quotient three-space, as a polynomial identity over any
commutative ring. No invertibility or density assumption is needed. -/
theorem step2_adjugate_rank_one_row {K : Type*} [CommRing K]
    (X : Matrix (Fin 3) (Fin 3) K) (j d : Fin 3 → K) :
    Matrix.vecMul d (X - Matrix.vecMulVec j d).adjugate =
      Matrix.vecMul d X.adjugate := by
  ext k
  rw [Matrix.adjugate_fin_three, Matrix.adjugate_fin_three]
  fin_cases k <;>
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Matrix.vecMulVec] <;> ring

/-- The scalar adjugate identity used to remove `j d*` in equation (12). -/
theorem step2_adjugate_rank_one {K : Type*} [CommRing K]
    (X : Matrix (Fin 3) (Fin 3) K) (i j d : Fin 3 → K) :
    d ⬝ᵥ (X - Matrix.vecMulVec j d).adjugate.mulVec i = d ⬝ᵥ X.adjugate.mulVec i := by
  rw [Matrix.dotProduct_mulVec, step2_adjugate_rank_one_row, ← Matrix.dotProduct_mulVec]

/-- Two principal opens in the same intrinsic parameters have a common point. -/
theorem step2_polynomialOpen_common {σ : Type*} {P Q : (σ → ℂ) → Prop}
    (hP : PolynomialOpen P) (hQ : PolynomialOpen Q) : ∃ t, P t ∧ Q t := by
  classical
  obtain ⟨p, hp, hP⟩ := hP
  obtain ⟨q, hq, hQ⟩ := hQ
  have hpq : p * q ≠ 0 := mul_ne_zero hp hq
  have hex : ∃ t, MvPolynomial.eval t (p * q) ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hpq
    apply MvPolynomial.funext
    intro t
    simpa only [map_zero] using hn t
  obtain ⟨t, ht⟩ := hex
  rw [map_mul] at ht
  exact ⟨t, hP t (mul_ne_zero_iff.mp ht).1, hQ t (mul_ne_zero_iff.mp ht).2⟩

namespace Step2Closure

/-- The self-adjoint rank-one perturbation in the original coordinates. -/
def secularMatrix (M ω : AssemblyMatrix) (u : AssemblyVector) : AssemblyMatrix :=
  M - Matrix.vecMulVec u (ω.mulVec u)

/-- The Krylov matrix has the iterated vectors as its columns. -/
def krylov (M : AssemblyMatrix) (x : AssemblyVector) : AssemblyMatrix :=
  fun i j ↦ ((M ^ j.val).mulVec x) i

/-- Intrinsic spectral tests: simple new spectrum, disjoint old spectrum, cyclic
vectors `u,x` for the perturbation, and the nonzero normalization pairing. -/
def SpectralAt (M ω : AssemblyMatrix) (u x : AssemblyVector) : Prop :=
  let F := secularMatrix M ω u
  F.charpoly.Separable ∧ IsCoprime F.charpoly M.charpoly ∧
    (krylov F u).det ≠ 0 ∧ (krylov F x).det ≠ 0 ∧ u ⬝ᵥ ω.mulVec x ≠ 0

/-- The commuting interpolation operator `J_y = [F,y][F,u]⁻¹`. -/
def interpolator (M ω : AssemblyMatrix) (u y : AssemblyVector) : AssemblyMatrix :=
  krylov (secularMatrix M ω u) y * (krylov (secularMatrix M ω u) u)⁻¹

/-- The operator in equation (3), before dividing by the normalization pairing. -/
def quotientOperator (M ω A : AssemblyMatrix) (u x : AssemblyVector) : AssemblyMatrix :=
  interpolator M ω u x * A - interpolator M ω u (A.mulVec x)

/-- Remove one forced zero from the quartic, allowing a simple zero in the cubic. -/
def CubicSimple (M ω A : AssemblyMatrix) (u x : AssemblyVector) : Prop :=
  (quotientOperator M ω A u x).charpoly.divX.Separable

/-- Persistent collision for a fixed vector, restricted to the explicit spectral chart. -/
def PersistentCollision (M ω A : AssemblyMatrix) (x : AssemblyVector) : Prop :=
  ∀ u, SpectralAt M ω u x → ¬ CubicSimple M ω A u x

/-- For cyclic `x`, the subtracted matrix is the unique operator commuting with
`M` and sending `x` to `Ax`; it is multiplication by `(Ax)/x` in the cyclic algebra. -/
def cyclicDifference (M A : AssemblyMatrix) (x : AssemblyVector) : AssemblyMatrix :=
  A - krylov M (A.mulVec x) * (krylov M x)⁻¹

end Step2Closure

/-- C2, spectral part only: transport the cyclic-algebra construction and express
its exclusions by polynomial nonvanishings. No eigenframe is selected here. -/
def Gap_Step2C2SpectralOpen : Prop :=
  ∀ M ω : AssemblyMatrix, AssemblyCyclic M → ω.transpose = ω → ω.det ≠ 0 →
    ω * M = M.transpose * ω →
    ∀ (n : ℕ) (b : Fin n → AssemblyVector), (∃ t, vector b t ≠ 0) →
      PolynomialOpen (fun t : Parameters n ↦
        SpectralAt M ω (parameterU t) (parameterX b t))

/-- C2, pointwise linear algebra only: normalize the resolvent eigenvectors and
the nonzero projections of `x`. No openness or choice of parameters is asserted. -/
def Gap_Step2C2ResolventFrame : Prop :=
  ∀ M ω : AssemblyMatrix, ω.transpose = ω → ω.det ≠ 0 →
    ω * M = M.transpose * ω → ∀ u x,
      SpectralAt M ω u x → C2At M ω u x

/-- Equation (3) and restriction to the quotient identify the normalized C3 test
with the intrinsic cubic, in every normalized resolvent frame. -/
def Gap_Step2C3QuotientTransport : Prop :=
  ∀ M ω A : AssemblyMatrix, ω.transpose = ω → ω.det ≠ 0 →
    ω * M = M.transpose * ω → ∀ u x,
      SpectralAt M ω u x → (assemblySkewFor ω A).mulVec x = 0 →
      ∀ (R : AssemblyMatrixˣ) (d e p : AssemblyVector), Coordinates M ω u x R d e p →
        (AssemblyQuotientSimple (R.val.transpose * ω * A * R.val) p ↔
          CubicSimple M ω A u x)

/-- Polynomial regularity on the Krylov chart: a single separable quotient cubic
gives a principal open in the same intrinsic parameters. This contains no rigidity claim. -/
def Gap_Step2C3CubicRegularity : Prop :=
  ∀ (M ω A : AssemblyMatrix) (n : ℕ) (b : Fin n → AssemblyVector),
    (∃ t : Parameters n, SpectralAt M ω (parameterU t) (parameterX b t) ∧
      CubicSimple M ω A (parameterU t) (parameterX b t)) →
    PolynomialOpen (fun t : Parameters n ↦
      SpectralAt M ω (parameterU t) (parameterX b t) ∧
        CubicSimple M ω A (parameterU t) (parameterX b t))

/-- Sections 5–6: persistence rules out ranks three and two for `A-L_(Ax/x)`.
Rank zero is excluded by the rank-two skew part. The vector is fixed and cyclic. -/
def Gap_Step2C3RankReduction : Prop :=
  ∀ M ω A : AssemblyMatrix, AssemblyCyclic M → ω.transpose = ω → ω.det ≠ 0 →
    ω * M = M.transpose * ω → (assemblySkewFor ω A).rank = 2 →
    ∀ x, (assemblySkewFor ω A).mulVec x = 0 → AssemblyCyclicVector M x →
      PersistentCollision M ω A x → (cyclicDifference M A x).rank = 1

/-- Section 7: once the canonical difference has rank one, persistence forces an
affine multiplier, including all five values of `dim(gD)` and audit P5. -/
def Gap_Step2C3RankOneRigidity : Prop :=
  ∀ M ω A : AssemblyMatrix, AssemblyCyclic M → ω.transpose = ω → ω.det ≠ 0 →
    ω * M = M.transpose * ω → (assemblySkewFor ω A).rank = 2 →
    ∀ x, (assemblySkewFor ω A).mulVec x = 0 → AssemblyCyclicVector M x →
      (cyclicDifference M A x).rank = 1 → PersistentCollision M ω A x →
        ∃ α β : ℂ, (A - α • (1 : AssemblyMatrix) - β • M).rank = 1

/-- The converse, for every kernel vector: an affine-plus-rank-one matrix induces
a scalar plus rank-at-most-one operator on the quotient three-space. -/
def Gap_Step2C3RankOneCollision : Prop :=
  ∀ M ω A : AssemblyMatrix, ω.transpose = ω → ω.det ≠ 0 →
    ω * M = M.transpose * ω → (assemblySkewFor ω A).rank = 2 →
    (∃ α β : ℂ, (A - α • (1 : AssemblyMatrix) - β • M).rank = 1) →
    ∀ x, (assemblySkewFor ω A).mulVec x = 0 → PersistentCollision M ω A x

/-- Simple-root coefficient transport: congruence preserves the rank-two kernel
pair, transverse Pfaffian, and nonzero mixed Pfaffian coefficient, at every frame. -/
def Gap_Step2CoefficientSimple : Prop :=
  ∀ (T : Tensor3 ℂ 4 4 4) (c a δ : AssemblyVector) (ω : AssemblyMatrix)
    (b : Fin 2 → AssemblyVector), RootData T c a δ ω b →
    assemblyPfaffianLinear (assemblySkewFor ω (assemblyCombination T a))
      (assemblySkewFor ω (assemblyCombination T δ)) ≠ 0 →
    ∀ t : Parameters 2,
      CoefficientAt (assemblyCombination T c) ω (assemblyCombination T a)
        (assemblyCombination T δ) (parameterU t) (parameterX b t)

/-- Normalize a successful Step 1 coefficient witness into the intrinsic kernel
parameters, and transport its coefficient to every normalized resolvent frame. -/
def Gap_Step2CoefficientWitnessTransport : Prop :=
  ∀ (T : Tensor3 ℂ 4 4 4) (c a δ : AssemblyVector) (ω : AssemblyMatrix)
    (b : Fin 2 → AssemblyVector), RootData T c a δ ω b →
    AssemblyCoefficientTest (assemblyCombination T c) ω
      (assemblyCombination T a) (assemblyCombination T δ) →
    ∃ t : Parameters 2,
      C2At (assemblyCombination T c) ω (parameterU t) (parameterX b t) ∧
      CoefficientAt (assemblyCombination T c) ω (assemblyCombination T a)
        (assemblyCombination T δ) (parameterU t) (parameterX b t)

/-- Double-root regularity only: an admissible nonzero coefficient witness gives
a principal open by the basis determinant and the intrinsic expression (10) of §6.1. -/
def Gap_Step2CoefficientDoubleRegularity : Prop :=
  ∀ (T : Tensor3 ℂ 4 4 4) (c a δ : AssemblyVector) (ω : AssemblyMatrix)
    (b : Fin 2 → AssemblyVector), RootData T c a δ ω b →
    assemblyPfaffianLinear (assemblySkewFor ω (assemblyCombination T a))
      (assemblySkewFor ω (assemblyCombination T δ)) = 0 →
    (∃ t : Parameters 2,
      C2At (assemblyCombination T c) ω (parameterU t) (parameterX b t) ∧
      CoefficientAt (assemblyCombination T c) ω (assemblyCombination T a)
        (assemblyCombination T δ) (parameterU t) (parameterX b t)) →
    PolynomialOpen (fun t : Parameters 2 ↦
      CoefficientAt (assemblyCombination T c) ω (assemblyCombination T a)
        (assemblyCombination T δ) (parameterU t) (parameterX b t))

/-- Congruence transports the skew form of an endomorphism. -/
theorem step2_skew_congruence (ω A R : AssemblyMatrix) (hω : ω.transpose = ω) :
    assemblySkew (R.transpose * ω * A * R) =
      R.transpose * assemblySkewFor ω A * R := by
  simp [assemblySkew, assemblySkewFor, Matrix.transpose_mul, hω, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_assoc]

/-- The squared Pfaffian transforms by the squared volume factor. -/
theorem step2_pfaffian_congruence_sq (S R : AssemblyMatrix) (hS : S.transpose = -S) :
    assemblyPfaffian (R.transpose * S * R) ^ 2 = R.det ^ 2 * assemblyPfaffian S ^ 2 := by
  have hcong : (R.transpose * S * R).transpose = -(R.transpose * S * R) := by
    simp [Matrix.transpose_mul, hS, Matrix.mul_assoc]
  calc
    _ = (R.transpose * S * R).det :=
      (UpperBound.Step1Pfaffian.det_eq_pf4_sq _ hcong).symm
    _ = _ := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
        UpperBound.Step1Pfaffian.det_eq_pf4_sq S hS]
      change R.det * assemblyPfaffian S ^ 2 * R.det = _
      ring

/-- A simple Pfaffian root and a transverse direction survive invertible congruence. -/
theorem step2_pfaffian_simple_congruence (S H R : AssemblyMatrix)
    (hS : S.transpose = -S) (hH : H.transpose = -H) (hR : R.det ≠ 0)
    (hzero : assemblyPfaffian S = 0) (htrans : assemblyPfaffian H ≠ 0)
    (hlinear : assemblyPfaffianLinear S H ≠ 0) :
    assemblyPfaffian (R.transpose * S * R) = 0 ∧
      assemblyPfaffian (R.transpose * H * R) ≠ 0 ∧
      assemblyPfaffianLinear (R.transpose * S * R) (R.transpose * H * R) ≠ 0 := by
  let S' := R.transpose * S * R
  let H' := R.transpose * H * R
  have hzero' : assemblyPfaffian S' = 0 := by
    apply sq_eq_zero_iff.mp
    simpa only [hzero, zero_pow two_ne_zero, mul_zero] using
      step2_pfaffian_congruence_sq S R hS
  have hHsq := step2_pfaffian_congruence_sq H R hH
  have htrans' : assemblyPfaffian H' ≠ 0 := by
    intro hz
    have he : assemblyPfaffian H' ^ 2 ≠ 0 := by
      rw [step2_pfaffian_congruence_sq H R hH]
      exact mul_ne_zero (pow_ne_zero 2 hR) (pow_ne_zero 2 htrans)
    exact he (by rw [hz, zero_pow two_ne_zero])
  have hplus (U V : AssemblyMatrix) : assemblyPfaffian (U + V) =
      assemblyPfaffian U + assemblyPfaffian V - assemblyPfaffianLinear U V := by
    simp only [assemblyPfaffianLinear, assemblyPfaffian, Matrix.sub_apply, Matrix.add_apply]
    ring
  have hminus (U V : AssemblyMatrix) : assemblyPfaffian (U - V) =
      assemblyPfaffianLinear U V + assemblyPfaffian U + assemblyPfaffian V := by
    unfold assemblyPfaffianLinear
    ring
  have hp := step2_pfaffian_congruence_sq (S + H) R
    (by rw [Matrix.transpose_add, hS, hH]; abel)
  have hm := step2_pfaffian_congruence_sq (S - H) R
    (by rw [Matrix.transpose_sub, hS, hH]; abel)
  simp only [Matrix.mul_add, Matrix.add_mul] at hp
  simp only [Matrix.mul_sub, Matrix.sub_mul] at hm
  change assemblyPfaffian (S' + H') ^ 2 = _ at hp
  change assemblyPfaffian (S' - H') ^ 2 = _ at hm
  rw [hplus, hplus, hzero', hzero, zero_add, zero_add] at hp
  rw [hminus, hminus, hzero', hzero, add_zero, add_zero] at hm
  have hlinearSq : assemblyPfaffianLinear S' H' ^ 2 =
      R.det ^ 2 * assemblyPfaffianLinear S H ^ 2 := by
    linear_combination hp / 2 + hm / 2 - hHsq
  refine ⟨hzero', htrans', ?_⟩
  intro hz
  have he := mul_ne_zero (pow_ne_zero 2 hR) (pow_ne_zero 2 hlinear)
  apply he
  rw [← hlinearSq, hz, zero_pow two_ne_zero]

/-- At a simple root, the coefficient condition holds in every normalized frame. -/
theorem gap_step2CoefficientSimple : Gap_Step2CoefficientSimple := by
  classical
  intro T c a δ ω b h hlinear t R d e p hcoords
  let A := assemblyCombination T a
  let D := assemblyCombination T δ
  let B := R.val.transpose * ω * A * R.val
  have hω : ω.transpose = ω := h.cyclicData.2.1
  have hR : R.val.det ≠ 0 := Matrix.det_ne_zero_of_left_inverse R.inv_val
  have hskew (X : AssemblyMatrix) :
      (assemblySkewFor ω X).transpose = -assemblySkewFor ω X := by
    simp [assemblySkewFor, Matrix.transpose_mul, hω]
  obtain ⟨hpf, htrans, hlin⟩ := step2_pfaffian_simple_congruence
    (assemblySkewFor ω A) (assemblySkewFor ω D) R.val
    (hskew A) (hskew D) hR h.pfaffian h.transverse hlinear
  rw [← step2_skew_congruence ω A R.val hω] at hpf hlin
  rw [← step2_skew_congruence ω D R.val hω] at htrans hlin
  have hrank : (assemblySkew B).rank = 2 := by
    rw [step2_skew_congruence ω A R.val hω,
      Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hR,
      Matrix.rank_mul_eq_right_of_det_ne_zero _ _ (by simpa using hR)]
    exact h.skewRank
  have hp : p ≠ 0 := by
    intro hz
    exact hcoords.2.1.1 0 (congrFun hz 0)
  have hkernel : (assemblySkew B).mulVec p = 0 := by
    rw [step2_skew_congruence ω A R.val hω, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hcoords.2.2.2.1, Matrix.mulVec_smul]
    change R.val.transpose.mulVec
      ((parameterU t ⬝ᵥ ω.mulVec (parameterX b t))⁻¹ •
        (assemblySkewFor ω A).mulVec (vector b (t ∘ Sum.inr))) = 0
    rw [h.kernel, smul_zero, Matrix.mulVec_zero]
  let K := LinearMap.ker (assemblySkew B).mulVecLin
  have hdim : Module.finrank ℂ K = 2 := by
    have he := (assemblySkew B).mulVecLin.finrank_range_add_finrank_ker
    change (assemblySkew B).rank + Module.finrank ℂ K = _ at he
    simp only [hrank, Module.finrank_pi, Fintype.card_fin] at he
    omega
  let p' : K := ⟨p, hkernel⟩
  have hp' : p' ≠ 0 := fun hz ↦ hp (congrArg Subtype.val hz)
  obtain ⟨k, hk⟩ := exists_linearIndependent_pair_of_one_lt_finrank
    (R := ℂ) (M := K) (by omega) hp'
  have hpair : LinearIndependent ℂ ![p, k.val] := by
    convert hk.map' K.subtype K.ker_subtype using 1
    ext i
    fin_cases i <;> rfl
  exact ⟨k.val, ⟨hrank, hpf, hkernel, k.property, hpair⟩, htrans, Or.inl hlin⟩

/-- A separable characteristic polynomial gives an eigenbasis with indexed distinct roots. -/
theorem step2_simple_eigenbasis (F : AssemblyMatrix) (hF : F.charpoly.Separable) :
    ∃ (S : AssemblyMatrixˣ) (μ : AssemblyVector), Function.Injective μ ∧
      F * S.val = S.val * Matrix.diagonal μ ∧ ∀ i, F.charpoly.eval (μ i) = 0 := by
  classical
  have hc : Fintype.card (F.charpoly.rootSet ℂ) = Fintype.card (Fin 4) := by
    rw [Polynomial.card_rootSet_eq_natDegree hF (IsAlgClosed.splits _)]
    simp
  let e : Fin 4 ≃ F.charpoly.rootSet ℂ := (Fintype.equivOfCardEq hc).symm
  let μ : AssemblyVector := fun i ↦ (e i).val
  have hμ : Function.Injective μ := Subtype.val_injective.comp e.injective
  have he (i : Fin 4) : Module.End.HasEigenvalue F.toLin' (μ i) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    simpa [μ, Polynomial.IsRoot, Polynomial.aeval_def] using
      Polynomial.aeval_eq_zero_of_mem_rootSet (e i).property
  choose v hv using fun i ↦ (he i).exists_hasEigenvector
  let b := basisOfPiSpaceOfLinearIndependent
    (Module.End.eigenvectors_linearIndependent' F.toLin' μ hμ v hv)
  have hb (i : Fin 4) : F.toLin' (b i) = μ i • b i := by
    simpa [b] using (hv i).apply_eq_smul
  let b₀ := Pi.basisFun ℂ (Fin 4)
  let S : AssemblyMatrixˣ :=
    ⟨b₀.toMatrix b, b.toMatrix b₀, b₀.toMatrix_mul_toMatrix_flip b,
      b.toMatrix_mul_toMatrix_flip b₀⟩
  refine ⟨S, μ, hμ, ?_, ?_⟩
  · ext i j
    rw [Matrix.mul_diagonal]
    have hij := congrFun (hb j) i
    simpa [S, b₀, Module.Basis.toMatrix_apply, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm] using hij
  · intro i
    simpa [μ, Polynomial.aeval_def] using
      Polynomial.aeval_eq_zero_of_mem_rootSet (e i).property

/-- A cyclic vector has nonzero coordinates in every invertible left eigenframe. -/
theorem step2_krylov_projection (F W : AssemblyMatrix) (μ y : AssemblyVector)
    (hW : W.det ≠ 0) (hWF : W * F = Matrix.diagonal μ * W)
    (hy : (krylov F y).det ≠ 0) : ∀ i, (W.mulVec y) i ≠ 0 := by
  intro i hi
  have hp (n : ℕ) : W * F ^ n = Matrix.diagonal μ ^ n * W :=
    SemiconjBy.pow_right hWF n
  have hrow : ∀ j, (W * krylov F y) i j = 0 := by
    intro j
    change (W.mulVec ((F ^ j.val).mulVec y)) i = 0
    rw [Matrix.mulVec_mulVec, hp, ← Matrix.mulVec_mulVec, Matrix.diagonal_pow,
      Matrix.mulVec_diagonal]
    simp only [Pi.pow_apply, hi, mul_zero]
  apply mul_ne_zero hW hy
  rw [← Matrix.det_mul]
  exact Matrix.det_eq_zero_of_row_eq_zero i hrow

/-- Distinct eigenvalues make a self-adjoint eigenbasis orthogonal and nonisotropic. -/
theorem step2_orthogonal_eigenbasis (F ω : AssemblyMatrix) (hω : ω.det ≠ 0)
    (hself : ω * F = F.transpose * ω) (S : AssemblyMatrixˣ) (μ : AssemblyVector)
    (hμ : Function.Injective μ) (heigen : F * S.val = S.val * Matrix.diagonal μ) :
    ∃ d : AssemblyVector, S.val.transpose * ω * S.val = Matrix.diagonal d ∧
      (∀ i, d i ≠ 0) ∧
      (S.val.transpose * ω) * F = Matrix.diagonal μ * (S.val.transpose * ω) := by
  let W := S.val.transpose * ω
  let G := W * S.val
  have hleft : W * F = Matrix.diagonal μ * W := by
    calc
      _ = S.val.transpose * (ω * F) := Matrix.mul_assoc _ _ _
      _ = S.val.transpose * (F.transpose * ω) := by rw [hself]
      _ = (F * S.val).transpose * ω := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = _ := by
        rw [heigen, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hcomm : G * Matrix.diagonal μ = Matrix.diagonal μ * G := by
    change (W * S.val) * Matrix.diagonal μ = Matrix.diagonal μ * (W * S.val)
    rw [Matrix.mul_assoc, ← heigen, ← Matrix.mul_assoc, hleft, Matrix.mul_assoc]
  have hdiag : G = Matrix.diagonal (fun i ↦ G i i) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · rw [Matrix.diagonal_apply_ne _ hij]
      have he := congrFun (congrFun hcomm i) j
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
      have hμij : μ j - μ i ≠ 0 := sub_ne_zero.mpr (fun hh ↦ hij (hμ hh).symm)
      apply (mul_eq_zero.mp (show G i j * (μ j - μ i) = 0 by
        linear_combination he)).resolve_right hμij
  refine ⟨fun i ↦ G i i, hdiag, ?_, hleft⟩
  intro i hi
  have hS : S.val.det ≠ 0 := Matrix.det_ne_zero_of_left_inverse S.inv_val
  have hG : G.det ≠ 0 := by
    change (S.val.transpose * ω * S.val).det ≠ 0
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hS hω) hS
  apply hG
  rw [hdiag, Matrix.det_diagonal]
  exact Finset.prod_eq_zero (Finset.mem_univ i) hi

/-- The spectral chart supplies a normalized resolvent frame pointwise. -/
theorem gap_step2C2ResolventFrame : Gap_Step2C2ResolventFrame := by
  classical
  intro M ω hsym hdet hself u x hspec
  let F := secularMatrix M ω u
  have hvec : Matrix.vecMul u ω = ω.mulVec u := by
    rw [← Matrix.mulVec_transpose, hsym]
  have hFself : ω * F = F.transpose * ω := by
    simp only [F, secularMatrix, Matrix.mul_sub, Matrix.transpose_sub,
      Matrix.transpose_vecMulVec, Matrix.sub_mul, Matrix.mul_vecMulVec,
      Matrix.vecMulVec_mul, hvec, hself]
  obtain ⟨S, μ, hμ, hFS, hroots⟩ := step2_simple_eigenbasis F hspec.1
  obtain ⟨d₀, _, _, hleft₀⟩ :=
    step2_orthogonal_eigenbasis F ω hdet hFself S μ hμ hFS
  have hSdet : S.val.det ≠ 0 := Matrix.det_ne_zero_of_left_inverse S.inv_val
  have hWdet : (S.val.transpose * ω).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero hSdet hdet
  let l := (S.val.transpose * ω).mulVec u
  have hl : ∀ i, l i ≠ 0 :=
    step2_krylov_projection F _ μ u hWdet hleft₀ hspec.2.2.1
  let L : AssemblyMatrix := Matrix.diagonal (fun i ↦ (l i)⁻¹)
  have hLi : L * Matrix.diagonal l = 1 := by
    simp [L, Matrix.diagonal_mul_diagonal, hl]
  have hiL : Matrix.diagonal l * L = 1 := by
    simp [L, Matrix.diagonal_mul_diagonal, hl]
  let R : AssemblyMatrixˣ :=
    ⟨S.val * L, Matrix.diagonal l * S.inv,
      by calc
        _ = S.val * (L * Matrix.diagonal l) * S.inv := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hLi, Matrix.mul_one, S.val_inv],
      by calc
        _ = Matrix.diagonal l * (S.inv * S.val) * L := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [S.inv_val, Matrix.mul_one, hiL]⟩
  have hFR : F * R.val = R.val * Matrix.diagonal μ := by
    have hcomm : Matrix.diagonal μ * L = L * Matrix.diagonal μ := by
      simp [L, Matrix.diagonal_mul_diagonal, mul_comm]
    change F * (S.val * L) = (S.val * L) * Matrix.diagonal μ
    rw [← Matrix.mul_assoc, hFS, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc]
  have hnorm : R.val.transpose.mulVec (ω.mulVec u) = fun _ ↦ 1 := by
    rw [Matrix.mulVec_mulVec]
    change ((S.val * L).transpose * ω).mulVec u = _
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    change L.transpose.mulVec l = _
    ext i
    simp [L, Matrix.mulVec_diagonal, hl]
  obtain ⟨d, hGram, hd, hleft⟩ :=
    step2_orthogonal_eigenbasis F ω hdet hFself R μ hμ hFR
  have hRdet : R.val.det ≠ 0 := Matrix.det_ne_zero_of_left_inverse R.inv_val
  have hRWdet : (R.val.transpose * ω).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero hRdet hdet
  have hxproj : ∀ i, ((R.val.transpose * ω).mulVec x) i ≠ 0 :=
    step2_krylov_projection F _ μ x hRWdet hleft hspec.2.2.2.1
  let σ := u ⬝ᵥ ω.mulVec x
  have hσ : σ ≠ 0 := hspec.2.2.2.2
  let p := σ⁻¹ • R.inv.mulVec x
  have hpimage : R.val.mulVec p = σ⁻¹ • x := by
    change R.val.mulVec (σ⁻¹ • R.inv.mulVec x) = _
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, R.val_inv, Matrix.one_mulVec]
  have hcoord : (Matrix.diagonal d).mulVec p =
      σ⁻¹ • (R.val.transpose * ω).mulVec x := by
    rw [← hGram, ← Matrix.mulVec_mulVec, hpimage, Matrix.mulVec_smul]
  have hp : ∀ i, p i ≠ 0 := by
    intro i hi
    have he := congrFun hcoord i
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, hi, mul_zero] at he
    exact mul_ne_zero (inv_ne_zero hσ) (hxproj i) he.symm
  have hsum : ∑ i, p i = 1 := by
    have he : (R.val.transpose.mulVec (ω.mulVec u)) ⬝ᵥ p =
        u ⬝ᵥ ω.mulVec (R.val.mulVec p) := by
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
        Matrix.dotProduct_mulVec u ω, hvec]
    have hpair : u ⬝ᵥ ω.mulVec (R.val.mulVec p) = 1 := by
      rw [hpimage, Matrix.mulVec_smul, dotProduct_smul]
      exact inv_mul_cancel₀ hσ
    rw [hnorm, hpair] at he
    simpa [dotProduct] using he
  have hcong : R.val.transpose * ω * M * R.val =
      Matrix.diagonal (fun i ↦ d i * μ i) + assemblyOnes := by
    have hM : M = F + Matrix.vecMulVec u (ω.mulVec u) := by
      dsimp [F, secularMatrix]
      abel
    have hones : R.val.transpose * ω * Matrix.vecMulVec u (ω.mulVec u) * R.val =
        assemblyOnes := by
      rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_transpose, hnorm]
      ext i j
      simp [Matrix.vecMulVec, assemblyOnes]
    rw [hM, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc _ F R.val, hFR,
      ← Matrix.mul_assoc, hGram, Matrix.diagonal_mul_diagonal, hones]
  have hratio (i : Fin 4) : d i * μ i / d i = μ i := mul_div_cancel_left₀ _ (hd i)
  refine ⟨R, d, fun i ↦ d i * μ i, p, ⟨?_, ⟨hp, hsum⟩, hσ, hpimage, hnorm⟩⟩
  refine ⟨hGram, hcong, hd, ?_, ?_⟩
  · simpa only [hratio] using hμ
  · intro i
    rw [hratio]
    have hMroot : M.charpoly.eval (μ i) ≠ 0 := by
      have hc := (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed
        (K := ℂ) ℂ F.charpoly M.charpoly).mp hspec.2.1 (μ i)
      simpa only [Polynomial.coe_aeval_eq_eval, hroots i, ne_eq, not_true_eq_false,
        false_or] using hc
    have hscalar : Matrix.scalar (Fin 4) (μ i) = μ i • (1 : AssemblyMatrix) := by
      ext j k
      by_cases hjk : j = k <;> simp [Matrix.scalar_apply, hjk]
    have he : M - μ i • (1 : AssemblyMatrix) = -(Matrix.scalar (Fin 4) (μ i) - M) := by
      rw [hscalar]
      abel
    have hsign : (-1 : ℂ) ^ Fintype.card (Fin 4) = 1 := by norm_num
    simpa only [he, Matrix.det_neg, hsign, one_mul,
      ← Matrix.eval_charpoly] using hMroot

/-- Spectral openness and pointwise resolvent normalization recover all of C2. -/
theorem gap_step2C2_of_spectralOpen_resolventFrame
    (hspectral : Gap_Step2C2SpectralOpen) (hframe : Gap_Step2C2ResolventFrame) :
    Gap_Step2C2 := by
  intro M ω hcyclic hsym hdet hself n b hb
  obtain ⟨q, hq, hgood⟩ := hspectral M ω hcyclic hsym hdet hself n b hb
  exact ⟨q, hq, fun t ht ↦ hframe M ω hsym hdet hself _ _ (hgood t ht)⟩

/-- The simple coefficient is automatic; the double coefficient uses the
transported Step 1 witness and its separate regularity statement. -/
theorem gap_step2CoefficientOpen_of_simple_witnessTransport_doubleRegularity
    (hsimple : Gap_Step2CoefficientSimple)
    (htransport : Gap_Step2CoefficientWitnessTransport)
    (hregular : Gap_Step2CoefficientDoubleRegularity) : Gap_Step2CoefficientOpen := by
  intro T c a δ ω b h
  rcases h.coefficient with hlinear | ⟨hzero, htest⟩
  · exact ⟨1, one_ne_zero, fun t _ ↦ hsimple T c a δ ω b h hlinear t⟩
  · exact hregular T c a δ ω b h hzero (htransport T c a δ ω b h htest)

/-- Quotient transport and regularity separate the geometric part from the two
rigidity steps. The reverse implication uses a fixed cyclic kernel vector;
the forward implication intersects the C3 open with the same spectral chart. -/
theorem gap_step2C3Cyclic_of_transport_regularity_rankReduction_rankOne
    (hspectral : Gap_Step2C2SpectralOpen) (hframe : Gap_Step2C2ResolventFrame)
    (hquotient : Gap_Step2C3QuotientTransport) (hregular : Gap_Step2C3CubicRegularity)
    (hreduction : Gap_Step2C3RankReduction) (hrigidity : Gap_Step2C3RankOneRigidity)
    (hcollision : Gap_Step2C3RankOneCollision) : Gap_Step2C3Cyclic := by
  classical
  intro M ω A hcyclic hsym hdet hself hrank n b hkernel hvector
  constructor
  · intro hopen hexception
    have hnonzero : ∃ t, vector b t ≠ 0 := by
      obtain ⟨t, ht⟩ := hvector
      refine ⟨t, ?_⟩
      intro hz
      exact ht.ne_zero (0 : Fin 4) (by simp [hz])
    obtain ⟨t, hspec, hc3⟩ := step2_polynomialOpen_common
      (hspectral M ω hcyclic hsym hdet hself n b hnonzero) hopen
    obtain ⟨R, d, e, p, hR⟩ := hframe M ω hsym hdet hself _ _ hspec
    have hcubic := (hquotient M ω A hsym hdet hself _ _ hspec
      (hkernel _) R d e p hR).mp (hc3 R d e p hR)
    exact hcollision M ω A hsym hdet hself hrank hexception _ (hkernel _) _ hspec hcubic
  · intro hnoRankOne
    obtain ⟨s, hs⟩ := hvector
    have hex : ∃ u, SpectralAt M ω u (vector b s) ∧
        CubicSimple M ω A u (vector b s) := by
      by_contra hn
      have hpersistent : PersistentCollision M ω A (vector b s) := by
        intro u hu hcubic
        exact hn ⟨u, hu, hcubic⟩
      have hcanonical := hreduction M ω A hcyclic hsym hdet hself hrank
        _ (hkernel s) hs hpersistent
      exact hnoRankOne (hrigidity M ω A hcyclic hsym hdet hself hrank
        _ (hkernel s) hs hcanonical hpersistent)
    have hpoint : ∃ t : Parameters n,
        SpectralAt M ω (parameterU t) (parameterX b t) ∧
          CubicSimple M ω A (parameterU t) (parameterX b t) := by
      obtain ⟨u, hu, hcubic⟩ := hex
      exact ⟨Sum.elim u s, hu, hcubic⟩
    obtain ⟨q, hq, hgood⟩ := hregular M ω A n b hpoint
    refine ⟨q, hq, ?_⟩
    intro t ht R d e p hR
    obtain ⟨hspec, hcubic⟩ := hgood t ht
    exact (hquotient M ω A hsym hdet hself _ _ hspec
      (hkernel _) R d e p hR).mpr hcubic

/-- Step 2 assembled from the remaining ten focused obligations. General position,
intersection of opens, and the concrete coordinate reduction are unconditional. -/
theorem gap_step2Simultaneous_of_refined_subgaps
    (hspectral : Gap_Step2C2SpectralOpen) (hframe : Gap_Step2C2ResolventFrame)
    (hquotient : Gap_Step2C3QuotientTransport) (hcubic : Gap_Step2C3CubicRegularity)
    (hreduction : Gap_Step2C3RankReduction) (hrigidity : Gap_Step2C3RankOneRigidity)
    (hcollision : Gap_Step2C3RankOneCollision) (hsimple : Gap_Step2CoefficientSimple)
    (htransport : Gap_Step2CoefficientWitnessTransport)
    (hcoefficient : Gap_Step2CoefficientDoubleRegularity) : Gap_Step2Simultaneous := by
  exact gap_step2Simultaneous_of_subgaps gap_step2GeneralPosition
    (gap_step2C2_of_spectralOpen_resolventFrame hspectral hframe)
    (gap_step2C3Cyclic_of_transport_regularity_rankReduction_rankOne hspectral hframe
      hquotient hcubic hreduction hrigidity hcollision)
    (gap_step2CoefficientOpen_of_simple_witnessTransport_doubleRegularity
      hsimple htransport hcoefficient)
    gap_step2Intersection gap_step2Coordinates

end Maxrank444
