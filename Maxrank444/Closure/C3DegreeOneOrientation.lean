module

public import Maxrank444.Closure.C3RigidityInvertibility
public import Maxrank444.Closure.C3RigidityTranspose

/-!
# The two degree-one orientations in §7.3

The support and moment hypotheses give an identity in the ordinary polynomial
ring, before choosing which rank-one factor has a linear representative.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3DegreeOneOrientation

open Polynomial UpperBound.Step2Cyclic
open Step2Closure
open scoped BigOperators

section PolynomialBridge

variable {K : Type*} [Field K]
variable (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)

include hd

/-- Orthogonality removes the cubic coefficient of a canonical representative. -/
theorem orthogonal_representative_quadratic (v : D m) (hv : φ m hm v = 0) :
    (representative m hm v).natDegree ≤ 2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  exact fun N hN ↦ if h : N = 3 then h ▸ hv else
    coeff_eq_zero_of_natDegree_lt (by have := representative_natDegree m hm hd v; omega)

/-- Below degree three, the first root moment reads coefficient two. -/
theorem root_moment_coefficient (v : D m)
    (hv : (representative m hm v).natDegree ≤ 2) :
    φ m hm (Lz m v) = (representative m hm v).coeff 2 := by
  change (representative m hm (AdjoinRoot.root m * v)).coeff 3 = _
  rw [C3RigidityInvertibility.representative_root_mul m hm hd v hv]
  exact coeff_X_mul _ 2

omit m hm hd in
/-- Vanishing of the quadratic coefficient lowers the degree by one. -/
theorem quadratic_degree_drop (p : K[X]) (hp : p.natDegree ≤ 2)
    (hc : p.coeff 2 = 0) : p.natDegree ≤ 1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro N hN
  by_cases h : N = 2
  · exact h ▸ hc
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- The exact §7.3 product certificate and both possible degree orientations.
The support condition is on `g = xad`; it allows multiple roots of `m` at zero. -/
theorem product_certificate_and_degrees (x : (D m)ˣ) (a d : D m)
    (e : K[X]) (he : m = X * e)
    (hg : x.val * a * d ≠ 0) (hzg : Lz m (x.val * a * d) = 0)
    (hxa : pairing m hm x.val a = 0) (hdx : pairing m hm d x.val = 0)
    (hαδ : φ m hm (Lz m (x.val * a)) * φ m hm (Lz m (x.val * d)) = 0) :
    ∃ k : K, k ≠ 0 ∧
      representative m hm (x.val * a) * representative m hm (x.val * d) = e * C k ∧
      (((representative m hm (x.val * a)).natDegree = 1 ∧
          (representative m hm (x.val * d)).natDegree = 2) ∨
        ((representative m hm (x.val * a)).natDegree = 2 ∧
          (representative m hm (x.val * d)).natDegree = 1)) := by
  let p := representative m hm (x.val * a)
  let q := representative m hm (x.val * d)
  have hp : p.natDegree ≤ 2 := orthogonal_representative_quadratic m hm hd _ hxa
  have hq : q.natDegree ≤ 2 := orthogonal_representative_quadratic m hm hd _
    (by simpa only [pairing, mul_comm] using hdx)
  have hc : p.coeff 2 * q.coeff 2 = 0 := by
    simpa only [root_moment_coefficient m hm hd _ hp,
      root_moment_coefficient m hm hd _ hq] using hαδ
  have hlinear : p.natDegree ≤ 1 ∨ q.natDegree ≤ 1 :=
    (mul_eq_zero.mp hc).imp (quadratic_degree_drop p hp) (quadratic_degree_drop q hq)
  have hpq : (p * q).natDegree ≤ 3 := by
    have hmul := natDegree_mul_le (p := p) (q := q)
    rcases hlinear with h | h <;> omega
  have hquot : AdjoinRoot.mk m (p * q) = x.val * (x.val * a * d) := by
    simp only [map_mul, p, q, mk_representative]
    ring
  have hpq₀ : p * q ≠ 0 := by
    intro h
    apply hg
    apply x.mul_right_eq_zero.mp
    rw [← hquot, h, map_zero]
  have hmk : AdjoinRoot.mk m (X * (p * q)) = 0 := by
    rw [map_mul, AdjoinRoot.mk_X, hquot]
    calc
      AdjoinRoot.root m * (x.val * (x.val * a * d)) =
          x.val * Lz m (x.val * a * d) := by dsimp [Lz]; ring
      _ = 0 := by rw [hzg, mul_zero]
  have hdiv : e ∣ p * q := by
    apply (mul_dvd_mul_iff_left (X_ne_zero : (X : K[X]) ≠ 0)).mp
    rw [← he]
    exact AdjoinRoot.mk_eq_zero.mp hmk
  obtain ⟨heM, hed⟩ := C3RigidityInvertibility.support_polynomial_data m hm hd e he
  have hprod : p * q = e * C (p * q).leadingCoeff :=
    eq_mul_leadingCoeff_of_monic_of_dvd_of_natDegree_le heM hdiv (by omega)
  have hk : (p * q).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hpq₀
  have hsum : p.natDegree + q.natDegree = 3 := by
    have h := congrArg natDegree hprod
    rw [natDegree_mul (left_ne_zero_of_mul hpq₀) (right_ne_zero_of_mul hpq₀),
      natDegree_mul heM.ne_zero (C_ne_zero.mpr hk), natDegree_C, hed, add_zero] at h
    exact h
  refine ⟨(p * q).leadingCoeff, hk, hprod, ?_⟩
  change (p.natDegree = 1 ∧ q.natDegree = 2) ∨ (p.natDegree = 2 ∧ q.natDegree = 1)
  omega

/-- Select either the original factors or their interchange, with exactly the
certificate and orthogonality premises of the terminal degree-one theorem. -/
theorem oriented_factors (x : (D m)ˣ) (a d : D m) (e : K[X]) (he : m = X * e)
    (hg : x.val * a * d ≠ 0) (hzg : Lz m (x.val * a * d) = 0)
    (hxa : pairing m hm x.val a = 0) (hdx : pairing m hm d x.val = 0)
    (hαδ : φ m hm (Lz m (x.val * a)) * φ m hm (Lz m (x.val * d)) = 0) :
    ∃ (a' d' : D m) (k : K),
      ((a' = a ∧ d' = d) ∨ (a' = d ∧ d' = a)) ∧ k ≠ 0 ∧
      (representative m hm (x.val * a')).natDegree = 1 ∧
      (representative m hm (x.val * d')).natDegree = 2 ∧
      representative m hm (x.val * a') * representative m hm (x.val * d') = e * C k ∧
      pairing m hm x.val a' = 0 ∧ pairing m hm d' x.val = 0 := by
  obtain ⟨k, hk, hp, horient⟩ :=
    product_certificate_and_degrees m hm hd x a d e he hg hzg hxa hdx hαδ
  rcases horient with ⟨ha, hd⟩ | ⟨ha, hd⟩
  · exact ⟨a, d, k, Or.inl ⟨rfl, rfl⟩, hk, ha, hd, hp, hxa, hdx⟩
  · exact ⟨d, a, k, Or.inr ⟨rfl, rfl⟩, hk, hd, ha,
      (mul_comm _ _).trans hp,
      (pairing_symm m hm x.val d).trans hdx,
      (pairing_symm m hm a x.val).trans hxa⟩

end PolynomialBridge

section ActualOrientation

/-- A realization of the perfect Frobenius pairing already forces the Gram
matrix to be invertible; no additional determinant assumption is needed. -/
theorem gram_det_ne_zero (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (E : D m ≃ₗ[ℂ] AssemblyVector) (ω : AssemblyMatrix)
    (hpair : ∀ v w, (ω.mulVec (E v)) ⬝ᵥ E w = pairing m hm v w) :
    ω.det ≠ 0 := by
  have hker (U : AssemblyVector) (hU : ω.mulVec U = 0) : U = 0 := by
    have hv : E.symm U = 0 := pairing_nondegenerate m hm hd _ (fun w ↦ by
      rw [← hpair, E.apply_symm_apply, hU, zero_dotProduct])
    simpa only [E.apply_symm_apply, map_zero] using congrArg E hv
  have hinj : Function.Injective ω.mulVec := by
    intro U V hUV
    exact sub_eq_zero.mp (hker (U - V) (by rw [Matrix.mulVec_sub, hUV, sub_self]))
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det ω).mp
    (Matrix.mulVec_injective_iff_isUnit.mp hinj))

/-- The supporting rank-one base is self-adjoint for the bilinear form. -/
theorem support_base_selfAdjoint (ω : AssemblyMatrix) (ε : AssemblyVector) (γ : ℂ)
    (hω : ω.transpose = ω) :
    ω * (γ • Matrix.vecMulVec ε (ω.mulVec ε)) =
      (γ • Matrix.vecMulVec ε (ω.mulVec ε)).transpose * ω := by
  simp only [Matrix.mul_smul, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.transpose_vecMulVec, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    ← Matrix.mulVec_transpose, hω]

/-- Interchanging the factors preserves persistent collision for the actual
supporting base. Orthogonality supplies the skew-kernel premise. -/
theorem support_rank_one_swap_persistentCollision_iff
    (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (E : D m ≃ₗ[ℂ] AssemblyVector) (M ω : AssemblyMatrix)
    (hω : ω.transpose = ω) (hself : ω * M = M.transpose * ω)
    (hpair : ∀ v w, (ω.mulVec (E v)) ⬝ᵥ E w = pairing m hm v w)
    (x a d : D m) (e : ℂ[X]) (γ : ℂ)
    (hxa : pairing m hm x a = 0) (hdx : pairing m hm d x = 0) :
    let ε := E (AdjoinRoot.mk m e)
    let L := γ • Matrix.vecMulVec ε (ω.mulVec ε)
    PersistentCollision M ω (L + Matrix.vecMulVec (E d) (ω.mulVec (E a))) (E x) ↔
      PersistentCollision M ω (L + Matrix.vecMulVec (E a) (ω.mulVec (E d))) (E x) := by
  let ε := E (AdjoinRoot.mk m e)
  have hL := support_base_selfAdjoint ω ε γ hω
  apply C3RigidityTranspose.rank_one_swap_persistentCollision_iff M ω _
    (E x) (E a) (E d) hω (gram_det_ne_zero m hm hd E ω hpair) hself hL
  apply C3RigidityTranspose.rank_one_skew_kernel ω _ (E x) (E a) (E d) hω hL
  · rw [hpair, pairing_symm m hm a x]
    exact hxa
  · rw [hpair]
    exact hdx

/-- The §7.3 terminal point exists in one of the two orientations, with the
same persistent-collision condition as the original operator. The orientation,
its exact degrees, and the point on the given admissible open are all produced
from the support and moment hypotheses. -/
theorem terminal_on_open_in_one_orientation
    (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (E : D m ≃ₗ[ℂ] AssemblyVector) (M ω : AssemblyMatrix)
    (hω : ω.transpose = ω) (hself : ω * M = M.transpose * ω)
    (hM : ∀ w, M.mulVec (E w) = E (Lz m w))
    (hpair : ∀ v w, (ω.mulVec (E v)) ⬝ᵥ E w = pairing m hm v w)
    (x : (D m)ˣ) (a d : D m) (e : ℂ[X]) (γ : ℂ)
    (he : m = X * e) (hγ : γ ≠ 0)
    (hg : x.val * a * d ≠ 0) (hzg : Lz m (x.val * a * d) = 0)
    (hxa : pairing m hm x.val a = 0) (hdx : pairing m hm d x.val = 0)
    (hαδ : φ m hm (Lz m (x.val * a)) * φ m hm (Lz m (x.val * d)) = 0)
    (P : AssemblyVector → Prop) (hP : PolynomialOpen P)
    (hadmissible : ∀ u, P (E u) → ∃ f, u * f + Q m hm u u = 1 ∧
      (krylov (secularMatrix M ω (E u)) (E u)).det ≠ 0 ∧ pairing m hm u x.val ≠ 0) :
    let ε := E (AdjoinRoot.mk m e)
    let L := γ • Matrix.vecMulVec ε (ω.mulVec ε)
    ∃ a' d' : D m,
      ((a' = a ∧ d' = d) ∨ (a' = d ∧ d' = a)) ∧
      (representative m hm (x.val * a')).natDegree = 1 ∧
      (representative m hm (x.val * d')).natDegree = 2 ∧
      (PersistentCollision M ω (L + Matrix.vecMulVec (E a') (ω.mulVec (E d'))) (E x.val) ↔
        PersistentCollision M ω (L + Matrix.vecMulVec (E a) (ω.mulVec (E d))) (E x.val)) ∧
      ∃ u : D m, P (E u) ∧ ∀ y : AssemblyVector,
        (ω.mulVec (E u)) ⬝ᵥ y = 0 →
        (quotientOperator M ω (L + Matrix.vecMulVec (E a') (ω.mulVec (E d')))
          (E u) (E x.val)).mulVec y = 0 → y = 0 := by
  obtain ⟨a', d', k, horient, hk, ha', hd', hp, hxa', hdx'⟩ :=
    oriented_factors m hm hd x a d e he hg hzg hxa hdx hαδ
  have hswap := support_rank_one_swap_persistentCollision_iff m hm hd E M ω hω hself
    hpair x.val a d e γ hxa hdx
  refine ⟨a', d', horient, ha', hd', ?_, ?_⟩
  · rcases horient with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Iff.rfl
    · exact hswap
  · exact C3RigidityInvertibility.degree_one_terminal_on_open m hm hd E M ω
      hω hself hM hpair x a' d' e k γ he hk hγ ha'.le hp hxa' hdx' P hP hadmissible

end ActualOrientation

end Maxrank444.C3DegreeOneOrientation
