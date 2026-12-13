module

public import Maxrank444.Closure.Step3Quadratic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Polynomial.Wronskian

/-!
# Separable perturbation of the quadratic-square pencil

The coprime quartic and derivative argument of §4.2 of
`docs/research/step3_final_closure.md`, checked in §4 of `step3_audit.md`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.QuadPencilPerturbation

open scoped BigOperators
open Polynomial

/-- Replacing a row by the update row removes every other rank-one update
from that cofactor, by elementary determinant-preserving row operations. -/
theorem det_updateRow_rankOne {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) (u v : ι → R) (k : ι) :
    ((A + Matrix.vecMulVec u v).updateRow k v).det = (A.updateRow k v).det := by
  apply Matrix.det_eq_of_forall_row_eq_smul_add_const
    (fun i ↦ if i = k then 0 else u i) k (by simp)
  intro i j
  by_cases hi : i = k
  · subst i
    simp
  · simp [Matrix.updateRow_apply, hi, Matrix.vecMulVec_apply]

/-- The matrix determinant lemma without an invertibility hypothesis, in row-cofactor form. -/
theorem det_add_rankOne_sum {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) (u v : ι → R) :
    (A + Matrix.vecMulVec u v).det = A.det + ∑ i, u i * (A.updateRow i v).det := by
  suffices ∀ s : Finset ι, ∀ u : ι → R, (∀ i, i ∉ s → u i = 0) →
      (A + Matrix.vecMulVec u v).det =
        A.det + ∑ i ∈ s, u i * (A.updateRow i v).det by
    exact this Finset.univ u (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro u hu
    have hz : u = 0 := funext (fun i ↦ hu i (by simp))
    simp [hz]
  | @insert i s hi ih =>
    intro u hu
    let u' := Function.update u i 0
    have hs : ∀ k, k ∉ s → u' k = 0 := by
      intro k hk
      by_cases hki : k = i
      · simp [u', hki]
      · simpa [u', hki] using hu k (by simp [hki, hk])
    have hstep : A + Matrix.vecMulVec u v =
        (A + Matrix.vecMulVec u' v).updateRow i (A i + u i • v) := by
      ext k j
      by_cases hki : k = i <;>
        simp [Matrix.updateRow_apply, u', hki, Matrix.vecMulVec_apply]
    have hbase : (A + Matrix.vecMulVec u' v).updateRow i (A i) =
        A + Matrix.vecMulVec u' v := by
      ext k j
      by_cases hki : k = i <;>
        simp [Matrix.updateRow_apply, u', hki, Matrix.vecMulVec_apply]
    have hsum : (∑ k ∈ s, u' k * (A.updateRow k v).det) =
        ∑ k ∈ s, u k * (A.updateRow k v).det := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [show u' k = u k from Function.update_of_ne (ne_of_mem_of_not_mem hk hi) _ _]
    rw [hstep, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
      det_updateRow_rankOne, hbase, ih u' hs, hsum, Finset.sum_insert hi]
    ring

/-- The row cofactor is the contraction with the corresponding adjugate column. -/
theorem det_updateRow {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) (v : ι → R) (i : ι) :
    (A.updateRow i v).det = ∑ j, v j * A.adjugate j i := by
  rw [← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec,
    ← Matrix.adjugate_transpose]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

/-- The exact determinant formula for a rank-one update, valid also at singular matrices. -/
theorem det_add_rankOne {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) (u r : ι → R) (ell : R) :
    (A + ell • Matrix.vecMulVec u r).det =
      A.det + ell * (r ⬝ᵥ A.adjugate.mulVec u) := by
  rw [← Matrix.smul_vecMulVec, det_add_rankOne_sum]
  simp only [det_updateRow, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Coprime polynomials with a nonconstant first member have nonzero Wronskian
in characteristic zero. This supplies the finite exceptional set for separability. -/
theorem wronskian_ne_zero (p q : ℂ[X]) (hp : 0 < p.natDegree)
    (hcop : IsCoprime p q) : p.derivative * q - p * q.derivative ≠ 0 := by
  intro hz
  have heq := sub_eq_zero.mp hz
  have hd : p ∣ p.derivative * q := by
    rw [heq]
    exact dvd_mul_right p q.derivative
  have hder := Polynomial.eq_zero_of_dvd_of_natDegree_lt
    (hcop.dvd_of_dvd_mul_right hd)
    (Polynomial.natDegree_derivative_lt (Nat.ne_of_gt hp))
  exact (Polynomial.derivative_ne_zero.mpr (Nat.ne_of_gt hp)) hder

/-- A coprime pencil of univariate polynomials has separable members avoiding
any prescribed finite zero set and any prescribed finite set of parameters. -/
theorem separable_combination (p q : ℂ[X]) (hp : 0 < p.natDegree)
    (hcop : IsCoprime p q) (s forbidden : Finset ℂ) :
    ∃ t : ℂ, t ∉ forbidden ∧ (p + Polynomial.C t * q).Separable ∧
      ∀ x ∈ s, (p + Polynomial.C t * q).eval x ≠ 0 := by
  classical
  let W := p.derivative * q - p * q.derivative
  have hW : W ≠ 0 := wronskian_ne_zero p q hp hcop
  let roots := W.roots.toFinset ∪ s
  let bad := roots.image (fun x ↦ -p.eval x / q.eval x)
  obtain ⟨t, ht⟩ := (bad ∪ forbidden).exists_notMem
  have htb : t ∉ bad := fun h ↦ ht (Finset.mem_union_left _ h)
  have htf : t ∉ forbidden := fun h ↦ ht (Finset.mem_union_right _ h)
  have hav (x : ℂ) (hx : x ∈ roots) : (p + Polynomial.C t * q).eval x ≠ 0 := by
    intro hz
    have heq : p.eval x + t * q.eval x = 0 := by simpa using hz
    have hq : q.eval x ≠ 0 := by
      intro hq
      have hpz : p.eval x = 0 := by simpa [hq] using heq
      have hc := (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ p q).mp hcop x
      simp [Polynomial.aeval_def, hpz, hq] at hc
    apply htb
    refine Finset.mem_image.mpr ⟨x, hx, ?_⟩
    apply (div_eq_iff hq).mpr
    linear_combination -heq
  refine ⟨t, htf, ?_, fun x hx ↦ hav x (Finset.mem_union_right _ hx)⟩
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
  intro x
  by_cases hx : (p + Polynomial.C t * q).eval x ≠ 0
  · exact Or.inl (by simpa [Polynomial.aeval_def] using hx)
  · right
    intro hd
    have heq : p.eval x + t * q.eval x = 0 := by
      simpa using (not_ne_iff.mp hx)
    have hder : p.derivative.eval x + t * q.derivative.eval x = 0 := by
      simpa [Polynomial.aeval_def] using hd
    have hw : W.eval x = 0 := by
      simp only [W, Polynomial.eval_sub, Polynomial.eval_mul]
      linear_combination q.eval x * hder - q.derivative.eval x * heq
    have hxr : x ∈ W.roots.toFinset := by
      simpa only [Multiset.mem_toFinset, Polynomial.mem_roots hW, Polynomial.IsRoot] using hw
    exact hav x (Finset.mem_union_left _ hxr) (not_ne_iff.mp hx)

/-- The affine matrix pencil, with polynomial entries. -/
def pencil (B D : AssemblyMatrix) : Matrix (Fin 4) (Fin 4) ℂ[X] :=
  fun i j ↦ C (B i j) + X * C (D i j)

theorem eval_pencil (B D : AssemblyMatrix) (x : ℂ) :
    (evalRingHom x).mapMatrix (pencil B D) = B + x • D := by
  ext i j
  change eval x (C (B i j) + X * C (D i j)) = B i j + x * D i j
  simp only [eval_add, eval_mul, eval_C, eval_X]

/-- Evaluation commutes with the adjugate contraction. -/
theorem eval_contraction (A : Matrix (Fin 4) (Fin 4) ℂ[X])
    (u v : AssemblyVector) (x : ℂ) :
    ((fun i ↦ C (v i)) ⬝ᵥ A.mulVec ((fun i ↦ C (u i)))).eval x =
      v ⬝ᵥ ((evalRingHom x).mapMatrix A).mulVec u := by
  simp [dotProduct, Matrix.mulVec, RingHom.mapMatrix_apply, eval_finsetSum]

/-- The coefficient of the perturbation parameter in the determinant quartic. -/
def numerator (B D : AssemblyMatrix) (u v : AssemblyVector) : ℂ[X] :=
  (1 + X) * ((fun i ↦ C (v i)) ⬝ᵥ (pencil B D).adjugate.mulVec ((fun i ↦ C (u i))))

theorem eval_numerator (B D : AssemblyMatrix) (u v : AssemblyVector) (x : ℂ) :
    (numerator B D u v).eval x =
      (1 + x) * (v ⬝ᵥ (B + x • D).adjugate.mulVec u) := by
  simp only [numerator, eval_mul, eval_add, eval_one, eval_X, eval_contraction,
    (evalRingHom x).map_adjugate, eval_pencil]

/-- On this chart the unperturbed binary quartic is `c₀ X²`; the
nonzero adjugate test at `B` excludes its only finite root. -/
theorem coprime_square (c₀ : ℂ) (hc₀ : c₀ ≠ 0) (q : ℂ[X]) (hq : q.eval 0 ≠ 0) :
    IsCoprime (C c₀ * X ^ 2) q := by
  apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
  intro x
  simp only [coe_aeval_eq_eval]
  by_cases hx : x = 0
  · exact Or.inr (by simpa only [hx] using hq)
  · left
    simpa only [eval_mul, eval_C, eval_pow, eval_X] using
      mul_ne_zero hc₀ (pow_ne_zero 2 hx)

/-- A nonzero parameter giving a separable member of the determinant pencil. -/
theorem exists_separable_parameter (c₀ : ℂ) (hc₀ : c₀ ≠ 0)
    (q : ℂ[X]) (hq : q.eval 0 ≠ 0) :
    ∃ ε : ℂ, ε ≠ 0 ∧ (C c₀ * X ^ 2 + C ε * q).Separable := by
  obtain ⟨ε, hε, hsep, _⟩ := separable_combination (C c₀ * X ^ 2) q
    (by rw [natDegree_C_mul_X_pow 2 c₀ hc₀]; decide)
    (coprime_square c₀ hc₀ q hq) ∅ {0}
  exact ⟨ε, by simpa only [Finset.mem_singleton] using hε, hsep⟩

/-- The matrix determinant lemma identifies the entire perturbed quartic,
including the mixed `ε(1+x)` term, with an explicit polynomial pencil. -/
theorem eval_perturbed (B D : AssemblyMatrix) (u v : AssemblyVector) (c₀ : ℂ)
    (hdet : ∀ s t : ℂ, (s • B + t • D).det = c₀ * s ^ 2 * t ^ 2)
    (ε x : ℂ) :
    (C c₀ * X ^ 2 + C ε * numerator B D u v).eval x =
      (B + ε • Matrix.vecMulVec u v + x • (D + ε • Matrix.vecMulVec u v)).det := by
  have hm : B + ε • Matrix.vecMulVec u v + x • (D + ε • Matrix.vecMulVec u v) =
      B + x • D + (ε * (1 + x)) • Matrix.vecMulVec u v := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hb : (B + x • D).det = c₀ * x ^ 2 := by simpa using hdet 1 x
  rw [hm, det_add_rankOne, hb]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_numerator]
  ring

/-- Determinants of a regular pencil evaluate its adjugate characteristic polynomial. -/
theorem adjugate_eval (D B : AssemblyMatrix) (x : ℂ) :
    D.det * (D.adjugate * B).charpoly.eval x = (x • D - D.det • B).det := by
  rw [Matrix.eval_charpoly, ← Matrix.det_mul]
  apply congrArg Matrix.det
  rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.mul_sub,
    Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc D D.adjugate B,
    Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul]

/-- A nonzero linear change of variable preserves separability. -/
theorem separable_comp_scale (f : ℂ[X]) (hf : f.Separable) (c : ℂ) (hc : c ≠ 0) :
    (f.comp (C c * X)).Separable := by
  change IsCoprime _ _
  rw [derivative_comp, derivative_C_mul_X]
  exact (isCoprime_mul_unit_left_right
    ((isUnit_iff_ne_zero.mpr hc).map C) _ _).mpr
      (IsCoprime.map hf (compRingHom (C c * X)))

/-- The exact scalar and variable change from the affine determinant to the
adjugate characteristic polynomial. The denominator is the nonzero determinant. -/
theorem charpoly_eq_scaled (B D : AssemblyMatrix) (hD : D.det ≠ 0)
    (F : ℂ[X]) (hF : ∀ x : ℂ, F.eval x = (B + x • D).det) :
    (D.adjugate * B).charpoly =
      C (D.det ^ 3) * F.comp (C (-D.det⁻¹) * X) := by
  have hm (x : ℂ) : x • D - D.det • B =
      (-D.det) • (B + (-D.det⁻¹ * x) • D) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    field_simp [hD]
    ring
  apply Polynomial.funext
  intro x
  apply mul_left_cancel₀ hD
  rw [adjugate_eval]
  simp only [eval_mul, eval_C, eval_comp, eval_X, hF]
  rw [hm, Matrix.det_smul, Fintype.card_fin]
  ring

/-- A separable affine determinant with invertible leading matrix gives exactly
the separability criterion consumed by the four-term pencil decomposition. -/
theorem separable_adjugate (B D : AssemblyMatrix) (hD : D.det ≠ 0)
    (F : ℂ[X]) (hF : ∀ x : ℂ, F.eval x = (B + x • D).det)
    (hsep : F.Separable) : (D.adjugate * B).charpoly.Separable := by
  rw [charpoly_eq_scaled B D hD F hF]
  exact Separable.unit_mul ((isUnit_iff_ne_zero.mpr (pow_ne_zero 3 hD)).map C)
    (separable_comp_scale F hsep (-D.det⁻¹) (neg_ne_zero.mpr (inv_ne_zero hD)))

end Maxrank444.QuadPencilPerturbation

namespace Maxrank444

open scoped BigOperators
open Polynomial QuadPencilPerturbation in
/-- The rank-one perturbation in §4.2 has a regular, separable pencil for
some exact complex parameter. Both adjugate tests are used: the first gives
coprimality on the affine chart, and the second excludes a root at infinity. -/
theorem gap_step3QuadraticPencilPerturbation : Gap_Step3QuadraticPencilPerturbation := by
  intro B D u v c₀ hc₀ hdet hB hD
  have hq : (numerator B D u v).eval 0 ≠ 0 := by
    simpa only [eval_numerator, zero_smul, add_zero, one_mul] using hB
  obtain ⟨ε, hε, hsep⟩ := exists_separable_parameter c₀ hc₀ (numerator B D u v) hq
  have hDzero : D.det = 0 := by simpa using hdet 0 1
  have hreg : (D + ε • Matrix.vecMulVec u v).det ≠ 0 := by
    rw [det_add_rankOne, hDzero, zero_add]
    exact mul_ne_zero hε hD
  refine ⟨ε, hreg, ?_⟩
  exact separable_adjugate (B + ε • Matrix.vecMulVec u v)
    (D + ε • Matrix.vecMulVec u v) hreg
    (C c₀ * X ^ 2 + C ε * numerator B D u v)
    (eval_perturbed B D u v c₀ hdet ε) hsep

/-- Only the ruling construction remains for the rank-four null-line case. -/
theorem gap_step3QuadraticNullFour_of_ruling
    (hruling : Gap_Step3QuadraticNullFourRulingReduction) : Gap_Step3QuadraticNullFour :=
  gap_step3QuadraticNullFour_of_subgaps hruling gap_step3QuadraticPencilPerturbation

end Maxrank444
