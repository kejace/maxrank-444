module

public import Maxrank444.Closure.Step1Pfaffian
public import Maxrank444.Closure.Step3Geometry
public import Maxrank444.Closure.MovingProjection
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Repeated Pfaffian factorization

Exact algebra for §3 of `docs/research/step1_omega_pfaffian.md` and audit B,
patch P1. Helpers are confined to `Step1Closure.RepeatedPfaffianFactorization`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step1Closure.RepeatedPfaffianFactorization

open scoped Matrix
open MvPolynomial
open UpperBound.Step1Pfaffian

/-- A polynomial of degree at most one with zero constant term is linear
homogeneous. This includes the zero polynomial. -/
theorem homogeneous_one_of_degree_le_one {σ : Type*} (p : MvPolynomial σ ℂ)
    (hp : p.totalDegree ≤ 1) (h0 : p.coeff 0 = 0) : p.IsHomogeneous 1 := by
  intro d hd
  have hle := (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hd)).trans hp
  have hne : d ≠ 0 := by
    intro h
    exact hd (h ▸ h0)
  have hpos : d.degree ≠ 0 := by
    exact fun h ↦ hne ((Finsupp.degree_eq_zero_iff d).mp h)
  change Finsupp.weight (fun _ : σ ↦ (1 : ℕ)) d = 1
  rw [← Finsupp.degree_eq_weight_one]
  change d.degree = 1
  change d.degree ≤ 1 at hle
  omega

/-- The degree restriction in §3: a nonzero quadratic square factorization
has either constant primitive coefficients, or a constant scalar factor
and linear homogeneous primitive coefficients. -/
theorem homogeneous_factor_degrees {σ : Type*}
    (a d g α β : MvPolynomial σ ℂ)
    (ha : a.IsHomogeneous 2) (hd : d.IsHomogeneous 2)
    (ha0 : a ≠ 0) (hd0 : d ≠ 0)
    (hα : a = g * α ^ 2) (hβ : d = g * β ^ 2) :
    (α.totalDegree = 0 ∧ β.totalDegree = 0) ∨
      (g.totalDegree = 0 ∧ α.IsHomogeneous 1 ∧ β.IsHomogeneous 1) := by
  have hg0 : g ≠ 0 := by
    intro h
    simp [h] at hα
    exact ha0 hα
  have hα0 : α ≠ 0 := by
    intro h
    simp [h] at hα
    exact ha0 hα
  have hβ0 : β ≠ 0 := by
    intro h
    simp [h] at hβ
    exact hd0 hβ
  have hda : g.totalDegree + (α.totalDegree + α.totalDegree) = 2 := by
    have h := ha.totalDegree ha0
    rw [hα, pow_two, totalDegree_mul_of_isDomain hg0 (mul_ne_zero hα0 hα0),
      totalDegree_mul_of_isDomain hα0 hα0] at h
    exact h
  have hdd : g.totalDegree + (β.totalDegree + β.totalDegree) = 2 := by
    have h := hd.totalDegree hd0
    rw [hβ, pow_two, totalDegree_mul_of_isDomain hg0 (mul_ne_zero hβ0 hβ0),
      totalDegree_mul_of_isDomain hβ0 hβ0] at h
    exact h
  by_cases hconst : α.totalDegree = 0
  · exact Or.inl ⟨hconst, by omega⟩
  right
  have hg : g.totalDegree = 0 := by omega
  have hgC := totalDegree_eq_zero_iff_eq_C.mp hg
  have hgc : g.coeff 0 ≠ 0 := by
    intro h
    apply hg0
    rw [hgC, h, map_zero]
  have hαc : α.coeff 0 = 0 := by
    have h := congrArg (MvPolynomial.constantCoeff (σ := σ) (R := ℂ)) hα
    rw [hgC, map_mul, constantCoeff_C, map_pow] at h
    rw [constantCoeff_eq, ha.coeff_eq_zero (by simp), constantCoeff_eq] at h
    exact (pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.mp h.symm).resolve_left hgc)
  have hβc : β.coeff 0 = 0 := by
    have h := congrArg (MvPolynomial.constantCoeff (σ := σ) (R := ℂ)) hβ
    rw [hgC, map_mul, constantCoeff_C, map_pow] at h
    rw [constantCoeff_eq, hd.coeff_eq_zero (by simp), constantCoeff_eq] at h
    exact (pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.mp h.symm).resolve_left hgc)
  exact ⟨hg, homogeneous_one_of_degree_le_one α (by omega) hαc,
    homogeneous_one_of_degree_le_one β (by omega) hβc⟩

/-- A polynomial identity on a nonempty principal open is an identity
everywhere. Multiplication by the domain polynomial avoids any choice of
limits or of nonsingular points. -/
theorem zero_of_principal_open {σ : Type*} (p q : MvPolynomial σ ℂ)
    (hq : q ≠ 0) (h : ∀ x, MvPolynomial.eval x q ≠ 0 → MvPolynomial.eval x p = 0) :
    p = 0 := by
  apply (mul_eq_zero.mp (show q * p = 0 from ?_)).resolve_left hq
  apply MvPolynomial.funext
  intro x
  simp only [map_mul, map_zero]
  by_cases hx : MvPolynomial.eval x q = 0
  · simp [hx]
  · rw [h x hx, mul_zero]

/-- Homogeneous quadratic coefficients with zero discriminant have either
a constant double-root direction, or a square with linear homogeneous
coefficients. The nonzero transverse coefficient handles all zero cases. -/
theorem homogeneous_quadratic_dichotomy {σ : Type*}
    (a b d : MvPolynomial σ ℂ) (ha : a.IsHomogeneous 2) (hd : d.IsHomogeneous 2)
    (hd0 : d ≠ 0) (h : b ^ 2 = a * d) :
    (∃ r : ℂ, a = C (r ^ 2) * d ∧ b = C r * d) ∨
      ∃ l₁ l₂ : MvPolynomial σ ℂ,
        l₁.IsHomogeneous 1 ∧ l₂.IsHomogeneous 1 ∧
        a = l₁ ^ 2 ∧ b = l₁ * l₂ ∧ d = l₂ ^ 2 := by
  by_cases ha0 : a = 0
  · left
    have hb0 : b = 0 := by
      apply (pow_eq_zero_iff two_ne_zero).mp
      simpa [ha0] using h
    exact ⟨0, by simp [ha0], by simp [hb0]⟩
  let _ : GCDMonoid (MvPolynomial σ ℂ) :=
    UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial σ ℂ)
  obtain ⟨g, α, β, hα, hb, hβ⟩ := quadratic_coefficients_factor a b d h
  rcases homogeneous_factor_degrees a d g α β ha hd ha0 hd0 hα hβ with hc | hl
  · left
    have hαC := totalDegree_eq_zero_iff_eq_C.mp hc.1
    have hβC := totalDegree_eq_zero_iff_eq_C.mp hc.2
    have hβ0 : β.coeff 0 ≠ 0 := by
      intro hz
      apply hd0
      rw [hβ, hβC, hz, map_zero, zero_pow two_ne_zero, mul_zero]
    let r : ℂ := α.coeff 0 / β.coeff 0
    have hr : α = C r * β := by
      rw [hαC, hβC, ← map_mul]
      congr 1
      exact (div_mul_cancel₀ _ hβ0).symm
    refine ⟨r, ?_, ?_⟩
    · rw [hα, hβ, hr, map_pow]
      ring
    · rw [hb, hβ, hr]
      ring
  · right
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (g.coeff 0) (by decide : 0 < 2)
    have hg : g = (C u) ^ 2 := by
      rw [totalDegree_eq_zero_iff_eq_C.mp hl.1, ← hu, map_pow]
    refine ⟨C u * α, C u * β, hl.2.1.C_mul u, hl.2.2.C_mul u, ?_, ?_, ?_⟩
    · rw [hα, hg]
      ring
    · rw [hb, hg]
      ring
    · rw [hβ, hg]
      ring

/-- Evaluation of a homogeneous linear polynomial respects linear
combinations of its coordinate tuples. -/
theorem eval_homogeneous_one {σ : Type*} (p : MvPolynomial σ ℂ)
    (hp : p.IsHomogeneous 1) (x y : σ → ℂ) (s t : ℂ) :
    MvPolynomial.eval (s • x + t • y) p =
      s * MvPolynomial.eval x p + t * MvPolynomial.eval y p := by
  have hm : p ∈ Submodule.span ℂ (Set.range (X : σ → MvPolynomial σ ℂ)) := by
    rw [← homogeneousSubmodule_one_eq_span_X]
    exact hp
  clear hp
  induction hm using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨i, rfl⟩ := hp
    simp
  | zero => simp
  | add p q _ _ hp hq =>
    simp only [map_add, hp, hq]
    ring
  | smul c p _ hp =>
    simp only [MvPolynomial.smul_eq_C_mul, map_mul, eval_C, hp]
    ring

/-- A homogeneous linear polynomial gives an actual linear functional,
including when its variable type is empty. -/
def linearEvaluation {σ : Type*} (p : MvPolynomial σ ℂ) (hp : p.IsHomogeneous 1) :
    (σ → ℂ) →ₗ[ℂ] ℂ where
  toFun x := MvPolynomial.eval x p
  map_add' x y := by simpa using eval_homogeneous_one p hp x y 1 1
  map_smul' s x := by
    simpa using eval_homogeneous_one p hp x x s 0

/-- Coordinates for a linear functional on a finite-dimensional space. -/
def linearPolynomial {ι : Type*} [Fintype ι] (v : ι → ℂ) : MvPolynomial ι ℂ :=
  ∑ i, C (v i) * X i

theorem linearPolynomial_homogeneous {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (linearPolynomial v).IsHomogeneous 1 := by
  exact IsHomogeneous.sum _ _ _ (fun i _ ↦ (isHomogeneous_X ℂ i).C_mul (v i))

theorem eval_linearPolynomial {ι : Type*} [Fintype ι] (v x : ι → ℂ) :
    MvPolynomial.eval x (linearPolynomial v) = ∑ i, v i * x i := by
  simp [linearPolynomial]

/-- The universal linear matrix with the given coefficient matrices. -/
def matrixPolynomial {ι : Type*} [Fintype ι] (v : ι → AssemblyMatrix) :
    Matrix (Fin 4) (Fin 4) (MvPolynomial ι ℂ) :=
  fun i j ↦ linearPolynomial (fun k ↦ v k i j)

theorem eval_matrixPolynomial {ι : Type*} [Fintype ι]
    (v : ι → AssemblyMatrix) (x : ι → ℂ) :
    (matrixPolynomial v).map (MvPolynomial.eval x) = ∑ i, x i • v i := by
  ext i j
  simp [matrixPolynomial, eval_linearPolynomial, mul_comm]

/-- The Pfaffian polynomial in arbitrary linear matrix coordinates. -/
def pfaffianPolynomial {ι : Type*} [Fintype ι] (v : ι → AssemblyMatrix) :
    MvPolynomial ι ℂ := pf4 (matrixPolynomial v)

theorem pfaffianPolynomial_homogeneous {ι : Type*} [Fintype ι]
    (v : ι → AssemblyMatrix) : (pfaffianPolynomial v).IsHomogeneous 2 := by
  exact (((linearPolynomial_homogeneous _).mul (linearPolynomial_homogeneous _)).sub
    ((linearPolynomial_homogeneous _).mul (linearPolynomial_homogeneous _))).add
      ((linearPolynomial_homogeneous _).mul (linearPolynomial_homogeneous _))

theorem eval_pfaffianPolynomial {ι : Type*} [Fintype ι]
    (v : ι → AssemblyMatrix) (x : ι → ℂ) :
    MvPolynomial.eval x (pfaffianPolynomial v) =
      assemblyPfaffian (∑ i, x i • v i) := by
  have hm := eval_matrixPolynomial v x
  change _ = pf4 _
  rw [← hm]
  simp [pfaffianPolynomial, pf4]

/-- The assembly convention uses the negative of the usual polarization. -/
theorem pfaffianLinear_eq_neg_polar (S D : AssemblyMatrix) :
    assemblyPfaffianLinear S D = -pf4Polar S D := by
  simp only [assemblyPfaffianLinear, assemblyPfaffian, pf4Polar, Matrix.sub_apply]
  ring

theorem skewFor_sum {ι : Type*} [Fintype ι]
    (v : ι → AssemblyMatrix) (x : ι → ℂ) (A : AssemblyMatrix) :
    assemblySkewFor (∑ i, x i • v i) A = ∑ i, x i • assemblySkewFor (v i) A := by
  simp [assemblySkewFor, Finset.sum_mul, Finset.mul_sum, smul_sub, Finset.sum_sub_distrib]

def polarPolynomial {ι : Type*} [Fintype ι] (v w : ι → AssemblyMatrix) :
    MvPolynomial ι ℂ := pf4Polar (matrixPolynomial v) (matrixPolynomial w)

theorem eval_polarPolynomial {ι : Type*} [Fintype ι]
    (v w : ι → AssemblyMatrix) (x : ι → ℂ) :
    MvPolynomial.eval x (polarPolynomial v w) =
      pf4Polar (∑ i, x i • v i) (∑ i, x i • w i) := by
  rw [← eval_matrixPolynomial v x, ← eval_matrixPolynomial w x]
  simp [polarPolynomial, pf4Polar]

theorem basis_matrix_sum {S : Submodule ℂ AssemblyMatrix} {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℂ S) (x : ι → ℂ) :
    ∑ i, x i • (b i).val = (b.equivFun.symm x).val := by
  rw [b.equivFun_symm_apply]
  simp

theorem eval_basis_pfaffian {S : Submodule ℂ AssemblyMatrix} {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℂ S) (A : AssemblyMatrix) (x : ι → ℂ) :
    MvPolynomial.eval x (pfaffianPolynomial (fun i ↦ assemblySkewFor (b i).val A)) =
      assemblyPfaffian (assemblySkewFor (b.equivFun.symm x).val A) := by
  rw [eval_pfaffianPolynomial, ← skewFor_sum, basis_matrix_sum]

theorem eval_basis_polar {S : Submodule ℂ AssemblyMatrix} {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℂ S) (A D : AssemblyMatrix) (x : ι → ℂ) :
    MvPolynomial.eval x (polarPolynomial (fun i ↦ assemblySkewFor (b i).val A)
      (fun i ↦ assemblySkewFor (b i).val D)) =
      -assemblyPfaffianLinear (assemblySkewFor (b.equivFun.symm x).val A)
        (assemblySkewFor (b.equivFun.symm x).val D) := by
  rw [eval_polarPolynomial, ← skewFor_sum, ← skewFor_sum, basis_matrix_sum,
    pfaffianLinear_eq_neg_polar, neg_neg]

/-- Factorization on a linear space of forms. The discriminant only needs
to vanish on its nonsingular locus; the resulting identities hold even
at singular forms. The linear square roots extend to the ambient matrix space. -/
theorem subspace_quadratic_dichotomy (S : Submodule ℂ AssemblyMatrix)
    (A D ω : AssemblyMatrix) (hω : ω ∈ S) (hdet : ω.det ≠ 0)
    (hD : assemblyPfaffian (assemblySkewFor ω D) ≠ 0)
    (hdisc : ∀ ρ ∈ S, ρ.det ≠ 0 →
      assemblyPfaffianLinear (assemblySkewFor ρ A) (assemblySkewFor ρ D) ^ 2 =
        4 * assemblyPfaffian (assemblySkewFor ρ A) *
          assemblyPfaffian (assemblySkewFor ρ D)) :
    (∃ r : ℂ, ∀ ρ ∈ S,
      assemblyPfaffian (assemblySkewFor ρ A) = r ^ 2 *
        assemblyPfaffian (assemblySkewFor ρ D) ∧
      assemblyPfaffianLinear (assemblySkewFor ρ A) (assemblySkewFor ρ D) =
        -2 * r * assemblyPfaffian (assemblySkewFor ρ D)) ∨
    ∃ l₁ l₂ : AssemblyMatrix →ₗ[ℂ] ℂ, ∀ ρ ∈ S,
      assemblyPfaffian (assemblySkewFor ρ A) = (l₁ ρ) ^ 2 ∧
      assemblyPfaffianLinear (assemblySkewFor ρ A) (assemblySkewFor ρ D) =
        -2 * l₁ ρ * l₂ ρ ∧
      assemblyPfaffian (assemblySkewFor ρ D) = (l₂ ρ) ^ 2 := by
  let B := Module.finBasis ℂ S
  let v := fun i ↦ assemblySkewFor (B i).val A
  let w := fun i ↦ assemblySkewFor (B i).val D
  let a := pfaffianPolynomial v
  let b := (1 / 2 : ℂ) • polarPolynomial v w
  let d := pfaffianPolynomial w
  let q := (matrixPolynomial (fun i ↦ (B i).val)).det
  have hq (x : Fin (Module.finrank ℂ S) → ℂ) :
      MvPolynomial.eval x q = (B.equivFun.symm x).val.det := by
    dsimp only [q]
    rw [(MvPolynomial.eval x).map_det]
    change ((matrixPolynomial (fun i ↦ (B i).val)).map (MvPolynomial.eval x)).det = _
    rw [eval_matrixPolynomial, basis_matrix_sum]
  have hq0 : q ≠ 0 := by
    intro hz
    have he := hq (B.equivFun ⟨ω, hω⟩)
    simp only [hz, map_zero, B.equivFun.symm_apply_apply] at he
    exact hdet he.symm
  have hd0 : d ≠ 0 := by
    intro hz
    have he := eval_basis_pfaffian B D (B.equivFun ⟨ω, hω⟩)
    change MvPolynomial.eval _ d = _ at he
    simp only [hz, map_zero, B.equivFun.symm_apply_apply] at he
    exact hD he.symm
  have hab : b ^ 2 = a * d := by
    apply sub_eq_zero.mp
    apply zero_of_principal_open _ q hq0
    intro x hx
    have hh := hdisc (B.equivFun.symm x).val (B.equivFun.symm x).property
      (by rwa [← hq])
    simp only [map_sub, map_pow, map_mul, b, a, d, smul_eval,
      v, w, eval_basis_pfaffian, eval_basis_polar]
    linear_combination hh / 4
  rcases homogeneous_quadratic_dichotomy a b d
      (pfaffianPolynomial_homogeneous v) (pfaffianPolynomial_homogeneous w) hd0 hab
      with ⟨r, ha, hb⟩ | ⟨l₁, l₂, hl₁, hl₂, ha, hb, hd⟩
  · left
    refine ⟨r, fun ρ hρ ↦ ?_⟩
    have h₁ := congrArg (MvPolynomial.eval (B.equivFun ⟨ρ, hρ⟩)) ha
    have h₂ := congrArg (MvPolynomial.eval (B.equivFun ⟨ρ, hρ⟩)) hb
    simp only [a, b, d, v, w, map_mul, eval_C, smul_eval, eval_basis_pfaffian,
      eval_basis_polar, B.equivFun.symm_apply_apply] at h₁ h₂
    exact ⟨h₁, by linear_combination -2 * h₂⟩
  · right
    let f₁ := (linearEvaluation l₁ hl₁).comp B.equivFun.toLinearMap
    let f₂ := (linearEvaluation l₂ hl₂).comp B.equivFun.toLinearMap
    obtain ⟨L₁, hL₁⟩ := f₁.exists_extend
    obtain ⟨L₂, hL₂⟩ := f₂.exists_extend
    refine ⟨L₁, L₂, fun ρ hρ ↦ ?_⟩
    have he₁ : L₁ ρ = MvPolynomial.eval (B.equivFun ⟨ρ, hρ⟩) l₁ :=
      LinearMap.congr_fun hL₁ ⟨ρ, hρ⟩
    have he₂ : L₂ ρ = MvPolynomial.eval (B.equivFun ⟨ρ, hρ⟩) l₂ :=
      LinearMap.congr_fun hL₂ ⟨ρ, hρ⟩
    have h₁ := congrArg (MvPolynomial.eval (B.equivFun ⟨ρ, hρ⟩)) ha
    have h₂ := congrArg (MvPolynomial.eval (B.equivFun ⟨ρ, hρ⟩)) hb
    have h₃ := congrArg (MvPolynomial.eval (B.equivFun ⟨ρ, hρ⟩)) hd
    simp only [a, b, d, v, w, map_mul, map_pow, smul_eval, eval_basis_pfaffian,
      eval_basis_polar, B.equivFun.symm_apply_apply, ← he₁, ← he₂] at h₁ h₂ h₃
    exact ⟨h₁, by linear_combination -2 * h₂, h₃⟩

theorem combination_sub_smul (T : Tensor3 ℂ 4 4 4) (a d : AssemblyVector) (r : ℂ) :
    assemblyCombination T (a - r • d) =
      assemblyCombination T a - r • assemblyCombination T d := by
  simp [assemblyCombination, sub_smul, Finset.sum_sub_distrib, Finset.smul_sum,
    smul_smul]

theorem skewFor_sub_smul (ρ A D : AssemblyMatrix) (r : ℂ) :
    assemblySkewFor ρ (A - r • D) =
      assemblySkewFor ρ A - r • assemblySkewFor ρ D := by
  change Ω ρ (A - r • D) = Ω ρ A - r • Ω ρ D
  simp only [sub_eq_add_neg, ← neg_smul, Ω_add, Ω_smul]

theorem pfaffian_shear (S H : AssemblyMatrix) (r : ℂ) :
    assemblyPfaffian (S - r • H) = assemblyPfaffian S +
      r * assemblyPfaffianLinear S H + r ^ 2 * assemblyPfaffian H := by
  rw [pfaffianLinear_eq_neg_polar]
  simp only [assemblyPfaffian, pf4Polar, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem pfaffianLinear_shear (S H : AssemblyMatrix) (r : ℂ) :
    assemblyPfaffianLinear (S - r • H) H =
      assemblyPfaffianLinear S H + 2 * r * assemblyPfaffian H := by
  rw [pfaffianLinear_eq_neg_polar, pfaffianLinear_eq_neg_polar]
  simp only [assemblyPfaffian, pf4Polar, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem independent_shear (M A D : AssemblyMatrix) (r : ℂ)
    (hli : LinearIndependent ℂ ![1, M, A, D]) :
    LinearIndependent ℂ ![1, M, A - r • D, D] := by
  have hh := (linearIndependent_add_smul_iff
    (v := ![1, M, A, D]) (c := ![0, 0, -r, 0]) (i := 3) (by simp)).mpr hli
  convert hh using 1
  funext i
  fin_cases i <;> simp [sub_eq_add_neg, neg_smul]

/-- A constant ratio of the quadratic coefficients gives the fixed root,
with the prescribed nonzero transverse Pfaffian and a genuine basis change. -/
theorem fixed_of_ratio {T : Tensor3 ℂ 4 4 4} {c : AssemblyVector} {ω : AssemblyMatrix}
    (a d : AssemblyVector) (r : ℂ)
    (hli : LinearIndependent ℂ ![1, assemblyCombination T c,
      assemblyCombination T a, assemblyCombination T d])
    (hD : assemblyPfaffian (assemblySkewFor ω (assemblyCombination T d)) ≠ 0)
    (hr : ∀ ρ, AssemblyCyclicData T c ρ →
      assemblyPfaffian (assemblySkewFor ρ (assemblyCombination T a)) =
        r ^ 2 * assemblyPfaffian (assemblySkewFor ρ (assemblyCombination T d)) ∧
      assemblyPfaffianLinear (assemblySkewFor ρ (assemblyCombination T a))
        (assemblySkewFor ρ (assemblyCombination T d)) =
          -2 * r * assemblyPfaffian (assemblySkewFor ρ (assemblyCombination T d))) :
    FixedDoubleRoot T c ω := by
  refine ⟨a - r • d, d, ?_, hD, ?_⟩
  · rw [combination_sub_smul]
    exact independent_shear _ _ _ r hli
  · intro ρ hρ
    obtain ⟨h₁, h₂⟩ := hr ρ hρ
    rw [combination_sub_smul, skewFor_sub_smul, pfaffian_shear, pfaffianLinear_shear,
      h₁, h₂]
    constructor <;> ring

theorem pfaffian_combination (ρ A D : AssemblyMatrix) (s t : ℂ) :
    assemblyPfaffian (assemblySkewFor ρ (s • A + t • D)) =
      assemblyPfaffian (assemblySkewFor ρ A) * s ^ 2 -
        assemblyPfaffianLinear (assemblySkewFor ρ A) (assemblySkewFor ρ D) * s * t +
          assemblyPfaffian (assemblySkewFor ρ D) * t ^ 2 := by
  change q ρ A D s t = pf4 (Ω ρ A) * s ^ 2 -
    assemblyPfaffianLinear (Ω ρ A) (Ω ρ D) * s * t + pf4 (Ω ρ D) * t ^ 2
  rw [q_expansion, pfaffianLinear_eq_neg_polar]
  ring

/-- Pointwise fixed-or-moving classification. No standing exclusion or
genericity assumption is needed for this algebraic part. -/
theorem repeated_dichotomy {T : Tensor3 ℂ 4 4 4} {c : AssemblyVector} {ω : AssemblyMatrix}
    (hc : AssemblyCyclicData T c ω) (hr : RepeatedPfaffian T c ω) :
    MovingDoubleRoot T c ω ∨ FixedDoubleRoot T c ω := by
  obtain ⟨a, d, hli, hD, hdisc⟩ := hr
  let S := step3SymmetrizerSpace (assemblyCombination T c)
  have hm {ρ : AssemblyMatrix} (hρ : AssemblyCyclicData T c ρ) : ρ ∈ S :=
    ⟨hρ.2.1, hρ.2.2.2⟩
  rcases subspace_quadratic_dichotomy S (assemblyCombination T a)
      (assemblyCombination T d) ω (hm hc) hc.2.2.1 hD
      (fun ρ hρ hdet ↦ hdisc ρ ⟨hc.1, hρ.1, hdet, hρ.2⟩) with hf | hs
  · right
    obtain ⟨r, hr⟩ := hf
    exact fixed_of_ratio a d r hli hD (fun ρ hρ ↦ hr ρ (hm hρ))
  obtain ⟨l₁, l₂, hs⟩ := hs
  have hl₂ : l₂ ω ≠ 0 := by
    intro hz
    apply hD
    rw [(hs ω (hm hc)).2.2, hz, zero_pow two_ne_zero]
  by_cases hsep : ∃ ρ τ : AssemblyMatrix,
      AssemblyCyclicData T c ρ ∧ AssemblyCyclicData T c τ ∧
        l₁ ρ * l₂ τ - l₁ τ * l₂ ρ ≠ 0
  · left
    refine ⟨a, d, l₁, l₂, hli, Or.inr hl₂, hsep, ?_⟩
    intro ρ hρ s t
    obtain ⟨h₁, h₂, h₃⟩ := hs ρ (hm hρ)
    rw [pfaffian_combination, h₁, h₂, h₃]
    ring
  · right
    let r := l₁ ω / l₂ ω
    apply fixed_of_ratio a d r hli hD
    intro ρ hρ
    have hminor : l₁ ω * l₂ ρ - l₁ ρ * l₂ ω = 0 := by
      by_contra hz
      exact hsep ⟨ω, ρ, hc, hρ, hz⟩
    have hratio : l₁ ρ = r * l₂ ρ := by
      dsimp only [r]
      field_simp
      linear_combination -hminor
    obtain ⟨h₁, h₂, h₃⟩ := hs ρ (hm hρ)
    rw [h₁, h₂, h₃, hratio]
    constructor <;> ring

namespace Selection

open Step3Closure.MovingSelection Step3Closure.MovingProjection
open Topology

/-- A scalar function with a polynomial certificate. -/
def PolynomialFunction {σ : Type*} (f : (σ → ℂ) → ℂ) : Prop :=
  ∃ p : MvPolynomial σ ℂ, ∀ x, MvPolynomial.eval x p = f x

theorem PolynomialFunction.const {σ : Type*} (a : ℂ) :
    PolynomialFunction (fun _ : σ → ℂ ↦ a) := ⟨C a, fun _ ↦ eval_C a⟩

theorem PolynomialFunction.coord {σ : Type*} (i : σ) :
    PolynomialFunction (fun x : σ → ℂ ↦ x i) := ⟨X i, fun _ ↦ eval_X i⟩

theorem PolynomialFunction.add {σ : Type*} {f g : (σ → ℂ) → ℂ}
    (hf : PolynomialFunction f) (hg : PolynomialFunction g) :
    PolynomialFunction (fun x ↦ f x + g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun x ↦ by simp only [map_add, hp, hq]⟩

theorem PolynomialFunction.sub {σ : Type*} {f g : (σ → ℂ) → ℂ}
    (hf : PolynomialFunction f) (hg : PolynomialFunction g) :
    PolynomialFunction (fun x ↦ f x - g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p - q, fun x ↦ by simp only [map_sub, hp, hq]⟩

theorem PolynomialFunction.mul {σ : Type*} {f g : (σ → ℂ) → ℂ}
    (hf : PolynomialFunction f) (hg : PolynomialFunction g) :
    PolynomialFunction (fun x ↦ f x * g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun x ↦ by simp only [map_mul, hp, hq]⟩

theorem PolynomialFunction.sum {σ ι : Type*} (s : Finset ι)
    {f : ι → (σ → ℂ) → ℂ} (hf : ∀ i ∈ s, PolynomialFunction (f i)) :
    PolynomialFunction (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  choose p hp using fun i : s ↦ hf i i.property
  refine ⟨∑ i : s, p i, fun x ↦ ?_⟩
  simp only [map_sum, hp]
  exact Finset.sum_attach s (fun i ↦ f i x)

theorem PolynomialFunction.prod {σ ι : Type*} (s : Finset ι)
    {f : ι → (σ → ℂ) → ℂ} (hf : ∀ i ∈ s, PolynomialFunction (f i)) :
    PolynomialFunction (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  choose p hp using fun i : s ↦ hf i i.property
  refine ⟨∏ i : s, p i, fun x ↦ ?_⟩
  simp only [map_prod, hp]
  exact Finset.prod_attach s (fun i ↦ f i x)

theorem PolynomialFunction.det {σ : Type*} {A : (σ → ℂ) → AssemblyMatrix}
    (hA : ∀ i j, PolynomialFunction (fun x ↦ A x i j)) :
    PolynomialFunction (fun x ↦ (A x).det) := by
  simp only [Matrix.det_apply']
  exact PolynomialFunction.sum _ fun p _ ↦ (PolynomialFunction.const _).mul
    (PolynomialFunction.prod _ fun i _ ↦ hA _ _)

theorem PolynomialFunction.matrixMul {σ : Type*} {A B : (σ → ℂ) → AssemblyMatrix}
    (hA : ∀ i j, PolynomialFunction (fun x ↦ A x i j))
    (hB : ∀ i j, PolynomialFunction (fun x ↦ B x i j)) (i j : Fin 4) :
    PolynomialFunction (fun x ↦ (A x * B x) i j) := by
  simpa only [Matrix.mul_apply] using
    (PolynomialFunction.sum Finset.univ fun k _ ↦ (hA i k).mul (hB k j))

theorem PolynomialFunction.transpose {σ : Type*} {A : (σ → ℂ) → AssemblyMatrix}
    (hA : ∀ i j, PolynomialFunction (fun x ↦ A x i j)) (i j : Fin 4) :
    PolynomialFunction (fun x ↦ (A x).transpose i j) := hA j i

theorem PolynomialFunction.combination {σ : Type*} (T : Tensor3 ℂ 4 4 4)
    {a : (σ → ℂ) → AssemblyVector} (ha : ∀ k, PolynomialFunction (fun x ↦ a x k))
    (i j : Fin 4) : PolynomialFunction (fun x ↦ assemblyCombination T (a x) i j) := by
  simpa only [assemblyCombination, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
    (PolynomialFunction.sum Finset.univ fun k _ ↦ (ha k).mul
      (PolynomialFunction.const (T k i j)))

theorem PolynomialFunction.skew {σ : Type*} {ρ A : (σ → ℂ) → AssemblyMatrix}
    (hρ : ∀ i j, PolynomialFunction (fun x ↦ ρ x i j))
    (hA : ∀ i j, PolynomialFunction (fun x ↦ A x i j)) (i j : Fin 4) :
    PolynomialFunction (fun x ↦ assemblySkewFor (ρ x) (A x) i j) :=
  (PolynomialFunction.matrixMul hρ hA i j).sub
    (PolynomialFunction.matrixMul (fun i j ↦ hA j i) hρ i j)

theorem PolynomialFunction.pfaffian {σ : Type*} {A : (σ → ℂ) → AssemblyMatrix}
    (hA : ∀ i j, PolynomialFunction (fun x ↦ A x i j)) :
    PolynomialFunction (fun x ↦ assemblyPfaffian (A x)) :=
  (((hA 0 1).mul (hA 2 3)).sub ((hA 0 2).mul (hA 1 3))).add
    ((hA 0 3).mul (hA 1 2))

theorem PolynomialFunction.pfaffianLinear {σ : Type*} {A D : (σ → ℂ) → AssemblyMatrix}
    (hA : ∀ i j, PolynomialFunction (fun x ↦ A x i j))
    (hD : ∀ i j, PolynomialFunction (fun x ↦ D x i j)) :
    PolynomialFunction (fun x ↦ assemblyPfaffianLinear (A x) (D x)) :=
  ((PolynomialFunction.pfaffian (fun i j ↦ (hA i j).sub (hD i j))).sub
    (PolynomialFunction.pfaffian hA)).sub (PolynomialFunction.pfaffian hD)

/-- Complex points of a constructible spectral set. -/
def Definable (σ : Type*) (P : (σ → ℂ) → Prop) : Prop :=
  ∃ s : Set (PrimeSpectrum (MvPolynomial σ ℂ)), IsConstructible s ∧
    ∀ x, MvPolynomial.pointToPoint (k := ℂ) x ∈ s ↔ P x

theorem Definable.congr {σ : Type*} {P Q : (σ → ℂ) → Prop}
    (h : Definable σ P) (hPQ : ∀ x, P x ↔ Q x) : Definable σ Q := by
  obtain ⟨s, hs, hP⟩ := h
  exact ⟨s, hs, fun x ↦ (hP x).trans (hPQ x)⟩

theorem Definable.eq {σ : Type*} {f g : (σ → ℂ) → ℂ}
    (hf : PolynomialFunction f) (hg : PolynomialFunction g) :
    Definable σ (fun x ↦ f x = g x) := by
  obtain ⟨p, hp⟩ := hf.sub hg
  let B : PrimeSpectrum.BasicConstructibleSetData (MvPolynomial σ ℂ) :=
    { f := 1, n := 1, g := fun _ ↦ p }
  have hB : IsConstructible B.toSet := by
    simpa [PrimeSpectrum.ConstructibleSetData.toSet] using
      (show PrimeSpectrum.ConstructibleSetData (MvPolynomial σ ℂ) from {B}).isConstructible_toSet
  refine ⟨B.toSet, hB, fun x ↦ ?_⟩
  simpa [B, hp, sub_eq_zero] using mem_basic_iff B x

theorem Definable.neg {σ : Type*} {P : (σ → ℂ) → Prop}
    (h : Definable σ P) : Definable σ (fun x ↦ ¬ P x) := by
  obtain ⟨s, hs, hP⟩ := h
  exact ⟨sᶜ, hs.compl, fun x ↦ by simp only [Set.mem_compl_iff, hP]⟩

theorem Definable.and {σ : Type*} {P Q : (σ → ℂ) → Prop}
    (hP : Definable σ P) (hQ : Definable σ Q) :
    Definable σ (fun x ↦ P x ∧ Q x) := by
  obtain ⟨s, hs, hP⟩ := hP
  obtain ⟨t, ht, hQ⟩ := hQ
  exact ⟨s ∩ t, hs.inter ht, fun x ↦ by simp only [Set.mem_inter_iff, hP, hQ]⟩

theorem Definable.or {σ : Type*} {P Q : (σ → ℂ) → Prop}
    (hP : Definable σ P) (hQ : Definable σ Q) :
    Definable σ (fun x ↦ P x ∨ Q x) := by
  obtain ⟨s, hs, hP⟩ := hP
  obtain ⟨t, ht, hQ⟩ := hQ
  exact ⟨s ∪ t, hs.union ht, fun x ↦ by simp only [Set.mem_union, hP, hQ]⟩

theorem Definable.imp {σ : Type*} {P Q : (σ → ℂ) → Prop}
    (hP : Definable σ P) (hQ : Definable σ Q) :
    Definable σ (fun x ↦ P x → Q x) :=
  (hP.neg.or hQ).congr fun _ ↦ by tauto

theorem Definable.all {σ ι : Type*} [Finite ι] {P : ι → (σ → ℂ) → Prop}
    (hP : ∀ i, Definable σ (P i)) : Definable σ (fun x ↦ ∀ i, P i x) := by
  choose s hs hP using hP
  exact ⟨⋂ i, s i, IsConstructible.iInter hs, fun x ↦ by simp only [Set.mem_iInter, hP]⟩

theorem Definable.ex {σ τ : Type*} [Finite σ] [Finite τ]
    {P : (σ → ℂ) → (τ → ℂ) → Prop}
    (hP : Definable (σ ⊕ τ) (fun x ↦ P (x ∘ Sum.inl) (x ∘ Sum.inr))) :
    Definable σ (fun x ↦ ∃ y, P x y) := by
  obtain ⟨s, hs, hP⟩ := hP
  obtain ⟨t, ht, h⟩ := exists_projection_constructible s hs
  exact ⟨t, ht, fun x ↦ by simp only [h, hP, Function.comp_def,
    Sum.elim_inl, Sum.elim_inr]⟩

theorem Definable.forall {σ τ : Type*} [Finite σ] [Finite τ]
    {P : (σ → ℂ) → (τ → ℂ) → Prop}
    (hP : Definable (σ ⊕ τ) (fun x ↦ P (x ∘ Sum.inl) (x ∘ Sum.inr))) :
    Definable σ (fun x ↦ ∀ y, P x y) := by
  obtain ⟨s, hs, hP⟩ := hP
  obtain ⟨t, ht, h⟩ := forall_projection_constructible s hs
  exact ⟨t, ht, fun x ↦ by simp only [h, hP, Function.comp_def,
    Sum.elim_inl, Sum.elim_inr]⟩

theorem Definable.forallMatrix {σ : Type*} [Finite σ]
    {P : (σ → ℂ) → AssemblyMatrix → Prop}
    (hP : Definable (σ ⊕ (Fin 4 × Fin 4))
      (fun x ↦ P (x ∘ Sum.inl) (fun i j ↦ x (Sum.inr (i, j))))) :
    Definable σ (fun x ↦ ∀ ρ, P x ρ) := by
  apply (Definable.forall (τ := Fin 4 × Fin 4)
    (P := fun x y ↦ P x (fun i j ↦ y (i, j))) hP).congr
  intro x
  exact ⟨fun h ρ ↦ h (fun ij ↦ ρ ij.1 ij.2), fun h y ↦ h (fun i j ↦ y (i, j))⟩

theorem Definable.eqMatrix {σ : Type*} {f g : (σ → ℂ) → AssemblyMatrix}
    (hf : ∀ i j, PolynomialFunction (fun x ↦ f x i j))
    (hg : ∀ i j, PolynomialFunction (fun x ↦ g x i j)) :
    Definable σ (fun x ↦ f x = g x) := by
  apply (Definable.all fun i ↦ Definable.all fun j ↦ Definable.eq (hf i j) (hg i j)).congr
  intro x
  exact ⟨fun h ↦ funext fun i ↦ funext (h i), fun h i j ↦ congrFun (congrFun h i) j⟩

theorem PolynomialFunction.matrixVec4 {σ : Type*}
    {f g h k : (σ → ℂ) → AssemblyMatrix}
    (hf : ∀ i j, PolynomialFunction (fun x ↦ f x i j))
    (hg : ∀ i j, PolynomialFunction (fun x ↦ g x i j))
    (hh : ∀ i j, PolynomialFunction (fun x ↦ h x i j))
    (hk : ∀ i j, PolynomialFunction (fun x ↦ k x i j)) (a i j : Fin 4) :
    PolynomialFunction (fun x ↦ ![f x, g x, h x, k x] a i j) := by
  fin_cases a
  · exact hf i j
  · exact hg i j
  · exact hh i j
  · exact hk i j

/- The following tactics only combine the proved closure lemmas. Each
scalar leaf has an explicit polynomial certificate; each quantifier is
eliminated using the complex-point projection bridge in MovingProjection. -/
elab "repeated_pfaffian_det_guard" : tactic => do
  let target ← Lean.Elab.Tactic.getMainTarget
  let f := target.getAppArgs.back!
  unless f.isLambda && f.bindingBody!.getAppFn.isConstOf ``Matrix.det do
    Lean.throwError "not a determinant"

elab "repeated_pfaffian_const_guard" : tactic => do
  let target ← Lean.Elab.Tactic.getMainTarget
  let f := target.getAppArgs.back!
  unless f.isLambda && !f.bindingBody!.hasLooseBVars do
    Lean.throwError "not constant"

elab "repeated_pfaffian_coord_guard" : tactic => do
  let target ← Lean.Elab.Tactic.getMainTarget
  let f := target.getAppArgs.back!
  unless f.isLambda && f.bindingBody!.getAppFn == Lean.Expr.bvar 0 do
    Lean.throwError "not a coordinate"

elab "repeated_pfaffian_head_guard " n:ident : tactic => do
  let target ← Lean.Elab.Tactic.getMainTarget
  let f := target.getAppArgs.back!
  let name ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo n
  unless f.isLambda && f.bindingBody!.getAppFn.isConstOf name do
    Lean.throwError m!"different polynomial operation: {f}"

elab "repeated_pfaffian_matrix_mul_guard" : tactic => do
  let target ← Lean.Elab.Tactic.getMainTarget
  let f := target.getAppArgs.back!
  unless f.isLambda && f.bindingBody!.getAppFn.isConstOf ``HMul.hMul &&
      f.bindingBody!.getAppArgs.size == 8 do
    Lean.throwError "not a matrix product entry"

syntax "repeated_pfaffian_poly" : tactic
macro_rules
| `(tactic| repeated_pfaffian_poly) => `(tactic| (
  first
  | repeated_pfaffian_head_guard Maxrank444.assemblyPfaffianLinear
    apply PolynomialFunction.pfaffianLinear <;> intro _ _ <;> repeated_pfaffian_poly
  | repeated_pfaffian_head_guard Maxrank444.assemblyPfaffian
    apply PolynomialFunction.pfaffian <;> intro _ _ <;> repeated_pfaffian_poly
  | repeated_pfaffian_head_guard Maxrank444.assemblySkewFor
    apply PolynomialFunction.skew <;> intro _ _ <;> repeated_pfaffian_poly
  | repeated_pfaffian_head_guard Maxrank444.assemblyCombination
    apply PolynomialFunction.combination <;> intro _ <;> repeated_pfaffian_poly
  | repeated_pfaffian_matrix_mul_guard
    apply PolynomialFunction.matrixMul <;> intro _ _ <;> repeated_pfaffian_poly
  | repeated_pfaffian_head_guard Matrix.transpose
    apply PolynomialFunction.transpose <;> intro _ _ <;> repeated_pfaffian_poly
  | (
  simp (config := { failIfUnchanged := false }) only
    [Function.comp_def,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
    Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Matrix.sum_apply,
    Finset.sum_apply]
  first
  | repeated_pfaffian_coord_guard; exact PolynomialFunction.coord _
  | repeated_pfaffian_const_guard; exact PolynomialFunction.const _
  | repeated_pfaffian_det_guard; apply PolynomialFunction.det <;> intro _ _
  | repeated_pfaffian_head_guard Finset.sum; apply PolynomialFunction.sum; intro _ _
  | repeated_pfaffian_head_guard HAdd.hAdd; apply PolynomialFunction.add
  | repeated_pfaffian_head_guard HSub.hSub; apply PolynomialFunction.sub
  | repeated_pfaffian_head_guard HMul.hMul; apply PolynomialFunction.mul
  | repeated_pfaffian_head_guard Matrix.vecCons
    apply PolynomialFunction.matrixVec4 <;> intro _ _
  all_goals repeated_pfaffian_poly)))

syntax "repeated_pfaffian_def" : tactic
syntax "repeated_pfaffian_dispatch" : tactic
macro_rules
| `(tactic| repeated_pfaffian_def) => `(tactic| (
  first
  | apply Definable.and
  | apply Definable.neg
  | apply Definable.imp
  | apply Definable.ex
  | apply Definable.forallMatrix
  | apply Definable.forall
  | apply Definable.all; intro _
  | apply Definable.eqMatrix <;> intro _ _
  | apply Definable.eq
  all_goals repeated_pfaffian_dispatch))

elab_rules : tactic
| `(tactic| repeated_pfaffian_dispatch) => do
  let target ← Lean.Elab.Tactic.getMainTarget
  if target.getAppFn.isConstOf ``PolynomialFunction then
    Lean.Elab.Tactic.evalTactic (← `(tactic| repeated_pfaffian_poly))
  else
    Lean.Elab.Tactic.evalTactic (← `(tactic| repeated_pfaffian_def))

/-- The fixed-root incidence with its finite coordinate quantifiers exposed.
The cyclicity of the specified member is supplied by the relative domain. -/
def fixedAlgebraic (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector) (ω : AssemblyMatrix) : Prop :=
  ∃ a d : AssemblyVector,
    LinearIndependent ℂ ![1, assemblyCombination T c,
      assemblyCombination T a, assemblyCombination T d] ∧
    assemblyPfaffian (assemblySkewFor ω (assemblyCombination T d)) ≠ 0 ∧
    ∀ ρ : AssemblyMatrix,
      (ρ.transpose = ρ ∧ ρ.det ≠ 0 ∧
        ρ * assemblyCombination T c = (assemblyCombination T c).transpose * ρ) →
      assemblyPfaffian (assemblySkewFor ρ (assemblyCombination T a)) = 0 ∧
      assemblyPfaffianLinear (assemblySkewFor ρ (assemblyCombination T a))
        (assemblySkewFor ρ (assemblyCombination T d)) = 0

theorem fixedAlgebraic_iff {T : Tensor3 ℂ 4 4 4} {c : AssemblyVector} {ω : AssemblyMatrix}
    (hc : AssemblyCyclic (assemblyCombination T c)) :
    fixedAlgebraic T c ω ↔ FixedDoubleRoot T c ω := by
  constructor
  · rintro ⟨a, d, hli, hD, h⟩
    exact ⟨a, d, hli, hD, fun ρ hρ ↦ h ρ hρ.2⟩
  · rintro ⟨a, d, hli, hD, h⟩
    exact ⟨a, d, hli, hD, fun ρ hρ ↦ h ρ ⟨hc, hρ⟩⟩

/-- Constructibility includes both the complementary-frame existential
quantifiers and the universal symmetrizer test. -/
theorem fixed_definable (T : Tensor3 ℂ 4 4 4) :
    Definable Variables (fun x ↦ fixedAlgebraic T
      (x ∘ Sum.inl) (fun i j ↦ x (Sum.inr (i, j)))) := by
  unfold fixedAlgebraic
  simp only [Fintype.linearIndependent_iff]
  repeated_pfaffian_def

/-- A finite Boolean polynomial description of fixedness on the actual
cyclic/symmetrizer domain. -/
theorem fixed_description (T : Tensor3 ℂ 4 4 4) :
    ∃ F : PolynomialFormula, ∀ c ω, AssemblyCyclicData T c ω →
      (FixedDoubleRoot T c ω ↔ F.holds c ω) := by
  obtain ⟨s, hs, hp⟩ := fixed_definable T
  obtain ⟨F, hF⟩ := constructible_description s hs
  refine ⟨F, fun c ω hc ↦ ?_⟩
  exact (fixedAlgebraic_iff hc.1).symm.trans
    ((hp (coordinates c ω)).symm.trans (hF c ω))

end Selection

/-- Refine the given nonempty principal open until fixedness is constant.
The nonfixed alternative is moving by the pointwise classification. -/
theorem general_dichotomy {T : Tensor3 ℂ 4 4 4}
    (h : AssemblyGeneral T (RepeatedPfaffian T)) :
    AssemblyGeneral T (MovingDoubleRoot T) ∨ AssemblyGeneral T (FixedDoubleRoot T) := by
  obtain ⟨q, hq, hrep⟩ := h
  obtain ⟨F, hF⟩ := Selection.fixed_description T
  obtain ⟨r, hr, hsub, hcase⟩ := F.refine T q hq
  rcases hcase with hfixed | hnonfixed
  · right
    refine ⟨r, hr, fun c ω hc hn ↦ ?_⟩
    exact (hF c ω hc).mpr (hfixed c ω ⟨hc, hn⟩)
  · left
    refine ⟨r, hr, fun c ω hc hn ↦ ?_⟩
    have hq' := (hsub c ω ⟨hc, hn⟩).2
    apply (repeated_dichotomy hc (hrep c ω hc hq')).resolve_right
    intro hf
    exact hnonfixed c ω ⟨hc, hn⟩ ((hF c ω hc).mp hf)

end Maxrank444.Step1Closure.RepeatedPfaffianFactorization

namespace Maxrank444.Step1Closure

/-- The repeated Pfaffian factorization gap is closed without any other gap
as a hypothesis. In fact the standing exclusions are not needed. -/
theorem gap_repeatedPfaffianFactorization : Gap_RepeatedPfaffianFactorization := by
  intro T _hstanding _hcyclic hrepeated
  exact RepeatedPfaffianFactorization.general_dichotomy hrepeated

end Maxrank444.Step1Closure
