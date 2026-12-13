module

public import Maxrank444.Closure.Step1Pfaffian

/-!
# Moving double roots: skew rank and principal opens

The sign convention is that of §5 of `step1_omega_pfaffian.md` and
the rank-zero check in `step1_audit_partB.md`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step1Closure.MovingRootSkewRank

open scoped BigOperators Matrix
open UpperBound.Step1Pfaffian

@[elab_as_elim]
private lemma fin4_rec {motive : Fin 4 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2)
    (h3 : motive 3) : ∀ i, motive i := by
  rintro ⟨_ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, by omega]

private theorem pf4_swap01 {S : AssemblyMatrix} (h : ∀ a b, S b a = -S a b) (i j k l : Fin 4) :
    S j i * S k l - S j k * S i l + S j l * S i k =
      -(S i j * S k l - S i k * S j l + S i l * S j k) := by
  rw [h i j]; ring

private theorem pf4_swap12 {S : AssemblyMatrix} (h : ∀ a b, S b a = -S a b) (i j k l : Fin 4) :
    S i k * S j l - S i j * S k l + S i l * S k j =
      -(S i j * S k l - S i k * S j l + S i l * S j k) := by
  rw [h j k]; ring

private theorem pf4_swap23 {S : AssemblyMatrix} (h : ∀ a b, S b a = -S a b) (i j k l : Fin 4) :
    S i j * S l k - S i l * S j k + S i k * S j l =
      -(S i j * S k l - S i k * S j l + S i l * S j k) := by
  rw [h k l]; ring

private theorem pf4_zero_of_sorted {S : AssemblyMatrix} (_h : ∀ a b, S b a = -S a b)
    (hd : ∀ a, S a a = 0) (hp : assemblyPfaffian S = 0) {i j k l : Fin 4}
    (h01 : i ≤ j) (h12 : j ≤ k) (h23 : k ≤ l) :
    S i j * S k l - S i k * S j l + S i l * S j k = 0 := by
  by_cases e01 : i = j
  · subst e01; rw [hd]; ring
  by_cases e12 : j = k
  · subst e12; rw [hd]; ring
  by_cases e23 : k = l
  · subst e23; rw [hd]; ring
  have hi : i = 0 := by omega
  have hj : j = 1 := by omega
  have hk : k = 2 := by omega
  have hl : l = 3 := by omega
  subst hi; subst hj; subst hk; subst hl
  exact hp

/-- The four-index relation for a skew matrix with zero Pfaffian. -/
theorem plucker (S : AssemblyMatrix) (hS : S.transpose = -S)
    (hp : assemblyPfaffian S = 0) (i j k l : Fin 4) :
    S i j * S k l - S i k * S j l + S i l * S j k = 0 := by
  have h (a b : Fin 4) : S b a = -S a b := congrFun (congrFun hS a) b
  have hd (a : Fin 4) : S a a = 0 := CharZero.eq_neg_self_iff.mp (h a a)
  have sort2 (a b c d : Fin 4) (hbc : b ≤ c) (hcd : c ≤ d) :
      S a b * S c d - S a c * S b d + S a d * S b c = 0 := by
    by_cases hab : a ≤ b
    · exact pf4_zero_of_sorted h hd hp hab hbc hcd
    · rw [← neg_eq_zero, ← pf4_swap01 h]
      by_cases hac : a ≤ c
      · exact pf4_zero_of_sorted h hd hp (by omega) hac hcd
      · rw [← neg_eq_zero, ← pf4_swap12 h]
        by_cases had : a ≤ d
        · exact pf4_zero_of_sorted h hd hp hbc (by omega) had
        · rw [← neg_eq_zero, ← pf4_swap23 h]
          exact pf4_zero_of_sorted h hd hp hbc hcd (by omega)
  have sort3 (a b c d : Fin 4) (hcd : c ≤ d) :
      S a b * S c d - S a c * S b d + S a d * S b c = 0 := by
    by_cases hbc : b ≤ c
    · exact sort2 a b c d hbc hcd
    · rw [← neg_eq_zero, ← pf4_swap12 h]
      by_cases hbd : b ≤ d
      · exact sort2 a c b d (by omega) hbd
      · rw [← neg_eq_zero, ← pf4_swap23 h]
        exact sort2 a c d b hcd (by omega)
  by_cases hcd : k ≤ l
  · exact sort3 i j k l hcd
  · rw [← neg_eq_zero, ← pf4_swap23 h]
    exact sort3 i j l k (by omega)

/-- A nonzero pivot expresses a zero-Pfaffian skew matrix as two outer products. -/
theorem pivot_factorization (S : AssemblyMatrix) (hS : S.transpose = -S)
    (hp : assemblyPfaffian S = 0) (i j : Fin 4) (hij : S i j ≠ 0) :
    S = Matrix.vecMulVec (fun k ↦ S i k / S i j) (fun l ↦ S j l) -
      Matrix.vecMulVec (fun k ↦ S j k / S i j) (fun l ↦ S i l) := by
  ext k l
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply]
  field_simp
  linear_combination plucker S hS hp i j k l

/-- In dimension four, nonzero skew matrices on the Pfaffian quadric have rank two. -/
theorem rank_two (S : AssemblyMatrix) (hS : S.transpose = -S)
    (hp : assemblyPfaffian S = 0) (hne : S ≠ 0) : S.rank = 2 := by
  classical
  obtain ⟨i, j, hij⟩ : ∃ i j, S i j ≠ 0 := by
    contrapose! hne
    ext i j
    exact hne i j
  have h (a b : Fin 4) : S b a = -S a b := congrFun (congrFun hS a) b
  have hd (a : Fin 4) : S a a = 0 := CharZero.eq_neg_self_iff.mp (h a a)
  let P : Matrix (Fin 4) (Fin 2) ℂ := fun k ↦ ![S i k / S i j, -S j k / S i j]
  let Q : Matrix (Fin 2) (Fin 4) ℂ := fun k l ↦ ![S j l, S i l] k
  have he : S = P * Q := by
    rw [pivot_factorization S hS hp i j hij]
    ext k l
    change S i k / S i j * S j l - S j k / S i j * S i l =
      ∑ x : Fin 2, P k x * Q x l
    simp [P, Q, Fin.sum_univ_two, sub_eq_add_neg, neg_div]
  have hu : S.rank ≤ 2 := by
    rw [he]
    exact (Matrix.rank_mul_le_left P Q).trans (Matrix.rank_le_width P)
  let B := S.submatrix ![i, j] ![i, j]
  have hb : B.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    change S i i * S j j - S i j * S j i ≠ 0
    simpa [hd, h i j] using mul_ne_zero hij hij
  have hl : 2 ≤ S.rank := by
    have hh := Matrix.rank_submatrix_le S ![i, j] ![i, j]
    change B.rank ≤ S.rank at hh
    simpa only [Matrix.rank_of_det_ne_zero hb, Fintype.card_fin] using hh
  exact le_antisymm hu hl

/-- The root direction is nonzero modulo the transverse direction. -/
theorem root_coefficients (x y : ℂ) (hn : x ≠ 0 ∨ y ≠ 0) :
    (y, -x) ≠ (0, 0) := by
  intro h
  have hy : y = 0 := congrArg Prod.fst h
  have hx : x = 0 := neg_eq_zero.mp (congrArg Prod.snd h)
  exact hn.elim (fun h ↦ h hx) (fun h ↦ h hy)

/-- A rank-one symmetrizer produces a decomposable skew matrix. -/
theorem rank_one_skew (v : AssemblyVector) (A : AssemblyMatrix) :
    assemblySkewFor (Matrix.vecMulVec v v) A =
      Matrix.vecMulVec v (Matrix.vecMul v A) -
        Matrix.vecMulVec (Matrix.vecMul v A) v := by
  ext i j
  simp only [assemblySkewFor, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.vecMulVec_apply, Matrix.transpose_apply, Matrix.vecMul, dotProduct]
  rw [Finset.mul_sum, Finset.sum_mul]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro k _ <;> ring

/-- The singular rank-one symmetrizers always lie on the Pfaffian quadric. -/
theorem rank_one_pfaffian (v : AssemblyVector) (A : AssemblyMatrix) :
    assemblyPfaffian (assemblySkewFor (Matrix.vecMulVec v v) A) = 0 := by
  rw [rank_one_skew]
  simp only [assemblyPfaffian, Matrix.sub_apply, Matrix.vecMulVec_apply]
  ring

/-- A vanishing rank-one skew form says precisely that the covector is an eigenvector. -/
theorem left_eigenvector_of_rank_one_skew_zero (v : AssemblyVector) (hv : v ≠ 0)
    (A : AssemblyMatrix) (hA : assemblySkewFor (Matrix.vecMulVec v v) A = 0) :
    ∃ a : ℂ, Matrix.vecMul v A = a • v := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    contrapose! hv
    ext i
    exact hv i
  refine ⟨Matrix.vecMul v A i / v i, ?_⟩
  ext j
  have hh := congrFun (congrFun (rank_one_skew v A ▸ hA) i) j
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.zero_apply] at hh
  change Matrix.vecMul v A j = (Matrix.vecMul v A i / v i) * v j
  field_simp
  linear_combination hh

/-- Polynomial identities on nonsingular symmetrizers extend to singular ones.
The determinant along the line is nonzero at the specified initial form. -/
theorem polynomial_continuation_on_open (M ω₀ : AssemblyMatrix)
    (hs₀ : ω₀.transpose = ω₀) (hd₀ : ω₀.det ≠ 0)
    (hm₀ : ω₀ * M = M.transpose * ω₀)
    (p q : MvPolynomial (Fin 4 × Fin 4) ℂ)
    (hq₀ : MvPolynomial.eval (fun ij ↦ ω₀ ij.1 ij.2) q ≠ 0)
    (hp : ∀ ω : AssemblyMatrix, ω.transpose = ω → ω.det ≠ 0 →
      ω * M = M.transpose * ω → MvPolynomial.eval (fun ij ↦ ω ij.1 ij.2) q ≠ 0 →
        MvPolynomial.eval (fun ij ↦ ω ij.1 ij.2) p = 0)
    (ρ : AssemblyMatrix) (hsρ : ρ.transpose = ρ) (hmρ : ρ * M = M.transpose * ρ) :
    MvPolynomial.eval (fun ij ↦ ρ ij.1 ij.2) p = 0 := by
  classical
  let L : Matrix (Fin 4) (Fin 4) (Polynomial ℂ) := fun i j ↦
    Polynomial.C (ω₀ i j) + Polynomial.X * Polynomial.C (ρ i j - ω₀ i j)
  let e := MvPolynomial.eval₂Hom Polynomial.C (fun ij : Fin 4 × Fin 4 ↦ L ij.1 ij.2)
  let f : ℂ → AssemblyMatrix := fun t ↦ ω₀ + t • (ρ - ω₀)
  have he (t : ℂ) : (L.map (Polynomial.evalRingHom t)).det = (f t).det := by
    congr 1
    ext i j
    change Polynomial.eval t (L i j) = ω₀ i j + t * (ρ i j - ω₀ i j)
    simp [L]
  have hd (t : ℂ) : Polynomial.eval t L.det = (f t).det := by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    exact he t
  have hep (p : MvPolynomial (Fin 4 × Fin 4) ℂ) (t : ℂ) : Polynomial.eval t (e p) =
      MvPolynomial.eval (fun ij ↦ f t ij.1 ij.2) p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [e]
    | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
    | mul_X p ij hp =>
      rw [map_mul, Polynomial.eval_mul, hp, MvPolynomial.eval_mul, MvPolynomial.eval_X]
      congr 1
      simp only [e, MvPolynomial.eval₂Hom_X']
      change Polynomial.eval t (L ij.1 ij.2) = f t ij.1 ij.2
      simp [L, f]
  have hdne : L.det ≠ 0 := by
    intro hz
    apply hd₀
    have hh := hd 0
    simpa [hz, f] using hh.symm
  have hqne : e q ≠ 0 := by
    intro hz
    apply hq₀
    have hh := hep q 0
    simpa [hz, f] using hh.symm
  have hprod : (L.det * e q) * e p = 0 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_zero, hd, hep, hep]
    by_cases ht : (f t).det = 0
    · simp [ht]
    · by_cases hqt : MvPolynomial.eval (fun ij ↦ f t ij.1 ij.2) q = 0
      · simp [hqt]
      have hs : (f t).transpose = f t := by
        simp [f, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
          hs₀, hsρ]
      have hm : f t * M = M.transpose * f t := by
        simp only [f, Matrix.add_mul, Matrix.smul_mul, Matrix.sub_mul,
          Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub, hm₀, hmρ]
      rw [hp (f t) hs ht hm hqt, mul_zero]
  have hz : e p = 0 := (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hdne hqne)
  have hh := hep p 1
  simpa [hz, f] using hh.symm

theorem polynomial_continuation (M ω₀ : AssemblyMatrix)
    (hs₀ : ω₀.transpose = ω₀) (hd₀ : ω₀.det ≠ 0)
    (hm₀ : ω₀ * M = M.transpose * ω₀)
    (p : MvPolynomial (Fin 4 × Fin 4) ℂ)
    (hp : ∀ ω : AssemblyMatrix, ω.transpose = ω → ω.det ≠ 0 →
      ω * M = M.transpose * ω → MvPolynomial.eval (fun ij ↦ ω ij.1 ij.2) p = 0)
    (ρ : AssemblyMatrix) (hsρ : ρ.transpose = ρ) (hmρ : ρ * M = M.transpose * ρ) :
    MvPolynomial.eval (fun ij ↦ ρ ij.1 ij.2) p = 0 :=
  polynomial_continuation_on_open M ω₀ hs₀ hd₀ hm₀ p 1 (by simp)
    (fun ω hs hd hm _ ↦ hp ω hs hd hm) ρ hsρ hmρ

/-- A linear functional in the sixteen form entries. -/
def linearPolynomial (l : AssemblyMatrix →ₗ[ℂ] ℂ) :
    MvPolynomial (Fin 4 × Fin 4) ℂ :=
  ∑ ij : Fin 4 × Fin 4,
    MvPolynomial.C (l (fun i j ↦ if ij = (i, j) then 1 else 0)) * MvPolynomial.X ij

theorem linearPolynomial_eval (l : AssemblyMatrix →ₗ[ℂ] ℂ) (ω : AssemblyMatrix) :
    MvPolynomial.eval (fun ij ↦ ω ij.1 ij.2) (linearPolynomial l) = l ω := by
  let F : ((Fin 4 × Fin 4) → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ l (fun i j ↦ x (i, j))
      map_add' := fun x y ↦ l.map_add _ _
      map_smul' := fun a x ↦ l.map_smul a _ }
  have hh := LinearMap.pi_apply_eq_sum_univ F (fun ij ↦ ω ij.1 ij.2)
  change l ω = ∑ ij : Fin 4 × Fin 4,
    ω ij.1 ij.2 • l (fun i j ↦ if ij = (i, j) then 1 else 0) at hh
  simpa [linearPolynomial, mul_comm] using hh.symm

/-- Each entry of the skew form is linear in the symmetrizer. -/
def skewPolynomial (A : AssemblyMatrix) (i j : Fin 4) :
    MvPolynomial (Fin 4 × Fin 4) ℂ :=
  (∑ k, MvPolynomial.X (i, k) * MvPolynomial.C (A k j)) -
    ∑ k, MvPolynomial.C (A k i) * MvPolynomial.X (k, j)

theorem skewPolynomial_eval (A ω : AssemblyMatrix) (i j : Fin 4) :
    MvPolynomial.eval (fun ij ↦ ω ij.1 ij.2) (skewPolynomial A i j) =
      assemblySkewFor ω A i j := by
  simp [skewPolynomial, assemblySkewFor, Matrix.mul_apply, Matrix.transpose_apply]

def pfaffianPolynomial (A : AssemblyMatrix) : MvPolynomial (Fin 4 × Fin 4) ℂ :=
  pf4 (skewPolynomial A)

theorem pfaffianPolynomial_eval (A ω : AssemblyMatrix) :
    MvPolynomial.eval (fun ij ↦ ω ij.1 ij.2) (pfaffianPolynomial A) =
      assemblyPfaffian (assemblySkewFor ω A) := by
  simp only [pfaffianPolynomial, pf4, assemblyPfaffian, map_add, map_sub, map_mul,
    skewPolynomial_eval]

/-- The square identity includes the singular symmetrizers. -/
theorem square_continuation (M ω₀ A : AssemblyMatrix)
    (hs₀ : ω₀.transpose = ω₀) (hd₀ : ω₀.det ≠ 0)
    (hm₀ : ω₀ * M = M.transpose * ω₀) (l : AssemblyMatrix →ₗ[ℂ] ℂ)
    (h : ∀ ω : AssemblyMatrix, ω.transpose = ω → ω.det ≠ 0 →
      ω * M = M.transpose * ω → assemblyPfaffian (assemblySkewFor ω A) = l ω ^ 2)
    (ρ : AssemblyMatrix) (hsρ : ρ.transpose = ρ) (hmρ : ρ * M = M.transpose * ρ) :
    assemblyPfaffian (assemblySkewFor ρ A) = l ρ ^ 2 := by
  have hh := polynomial_continuation M ω₀ hs₀ hd₀ hm₀
    (pfaffianPolynomial A - linearPolynomial l ^ 2)
    (fun ω hs hd hm ↦ by
      simpa only [map_sub, map_pow, pfaffianPolynomial_eval, linearPolynomial_eval,
        sub_eq_zero] using h ω hs hd hm) ρ hsρ hmρ
  simpa only [map_sub, map_pow, pfaffianPolynomial_eval, linearPolynomial_eval,
    sub_eq_zero] using hh

/-- An identically zero moving-root skew also extends across singular forms. -/
theorem root_continuation (M ω₀ A D : AssemblyMatrix)
    (hs₀ : ω₀.transpose = ω₀) (hd₀ : ω₀.det ≠ 0)
    (hm₀ : ω₀ * M = M.transpose * ω₀) (l₁ l₂ : AssemblyMatrix →ₗ[ℂ] ℂ)
    (h : ∀ ω : AssemblyMatrix, ω.transpose = ω → ω.det ≠ 0 →
      ω * M = M.transpose * ω →
      l₂ ω • assemblySkewFor ω A - l₁ ω • assemblySkewFor ω D = 0)
    (ρ : AssemblyMatrix) (hsρ : ρ.transpose = ρ) (hmρ : ρ * M = M.transpose * ρ) :
    l₂ ρ • assemblySkewFor ρ A - l₁ ρ • assemblySkewFor ρ D = 0 := by
  ext i j
  have hh := polynomial_continuation M ω₀ hs₀ hd₀ hm₀
    (linearPolynomial l₂ * skewPolynomial A i j -
      linearPolynomial l₁ * skewPolynomial D i j)
    (fun ω hs hd hm ↦ by
      simpa only [map_sub, map_mul, linearPolynomial_eval, skewPolynomial_eval,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] using
        congrFun (congrFun (h ω hs hd hm) i) j) ρ hsρ hmρ
  simpa only [map_sub, map_mul, linearPolynomial_eval, skewPolynomial_eval,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] using hh

/-- Identically zero moving-root skews force each left eigenline of `M`
to be preserved by both complementary slices. -/
theorem rank_zero_forces_left_eigenvectors (M ω₀ A D : AssemblyMatrix)
    (hs₀ : ω₀.transpose = ω₀) (hd₀ : ω₀.det ≠ 0)
    (hm₀ : ω₀ * M = M.transpose * ω₀) (l₁ l₂ : AssemblyMatrix →ₗ[ℂ] ℂ)
    (hA : ∀ ω : AssemblyMatrix, ω.transpose = ω → ω.det ≠ 0 →
      ω * M = M.transpose * ω → assemblyPfaffian (assemblySkewFor ω A) = l₁ ω ^ 2)
    (hD : ∀ ω : AssemblyMatrix, ω.transpose = ω → ω.det ≠ 0 →
      ω * M = M.transpose * ω → assemblyPfaffian (assemblySkewFor ω D) = l₂ ω ^ 2)
    (hroot : ∀ ω : AssemblyMatrix, ω.transpose = ω → ω.det ≠ 0 →
      ω * M = M.transpose * ω →
      l₂ ω • assemblySkewFor ω A - l₁ ω • assemblySkewFor ω D = 0)
    (ρ τ : AssemblyMatrix) (hsρ : ρ.transpose = ρ) (hmρ : ρ * M = M.transpose * ρ)
    (hsτ : τ.transpose = τ) (hmτ : τ * M = M.transpose * τ)
    (hind : l₁ ρ * l₂ τ - l₁ τ * l₂ ρ ≠ 0)
    (v : AssemblyVector) (hv : v ≠ 0) (μ : ℂ) (hMv : Matrix.vecMul v M = μ • v) :
    (∃ α : ℂ, Matrix.vecMul v A = α • v) ∧
      ∃ β : ℂ, Matrix.vecMul v D = β • v := by
  let R := Matrix.vecMulVec v v
  have hsR : R.transpose = R := Matrix.transpose_vecMulVec v v
  have hmR : R * M = M.transpose * R := by
    apply sub_eq_zero.mp
    change assemblySkewFor R M = 0
    rw [rank_one_skew, hMv]
    ext i j
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.zero_apply]
    ring
  have hl₁ : l₁ R = 0 := by
    have hh := square_continuation M ω₀ A hs₀ hd₀ hm₀ l₁ hA R hsR hmR
    rw [rank_one_pfaffian] at hh
    exact sq_eq_zero_iff.mp hh.symm
  have hl₂ : l₂ R = 0 := by
    have hh := square_continuation M ω₀ D hs₀ hd₀ hm₀ l₂ hD R hsR hmR
    rw [rank_one_pfaffian] at hh
    exact sq_eq_zero_iff.mp hh.symm
  have hadd (X Y B : AssemblyMatrix) :
      assemblySkewFor (X + Y) B = assemblySkewFor X B + assemblySkewFor Y B := by
    simp only [assemblySkewFor, Matrix.add_mul, Matrix.mul_add]
    abel
  have hc (σ : AssemblyMatrix) (hsσ : σ.transpose = σ)
      (hmσ : σ * M = M.transpose * σ) (i j : Fin 4) :
      l₂ σ * assemblySkewFor R A i j - l₁ σ * assemblySkewFor R D i j = 0 := by
    have hb := root_continuation M ω₀ A D hs₀ hd₀ hm₀ l₁ l₂ hroot
      (σ + R) (by simp [Matrix.transpose_add, hsσ, hsR])
      (by simp only [Matrix.add_mul, Matrix.mul_add, hmσ, hmR])
    have hb₀ := root_continuation M ω₀ A D hs₀ hd₀ hm₀ l₁ l₂ hroot σ hsσ hmσ
    have hb' := congrFun (congrFun hb i) j
    have hb₀' := congrFun (congrFun hb₀ i) j
    simp only [map_add, hl₁, hl₂, add_zero, hadd, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hb' hb₀'
    linear_combination hb' - hb₀'
  have hzA : assemblySkewFor R A = 0 := by
    ext i j
    have hh : (l₁ ρ * l₂ τ - l₁ τ * l₂ ρ) * assemblySkewFor R A i j = 0 := by
      linear_combination l₁ ρ * hc τ hsτ hmτ i j - l₁ τ * hc ρ hsρ hmρ i j
    exact (mul_eq_zero.mp hh).resolve_left hind
  have hzD : assemblySkewFor R D = 0 := by
    ext i j
    have hh : (l₁ ρ * l₂ τ - l₁ τ * l₂ ρ) * assemblySkewFor R D i j = 0 := by
      linear_combination l₂ ρ * hc τ hsτ hmτ i j - l₂ τ * hc ρ hsρ hmρ i j
    exact (mul_eq_zero.mp hh).resolve_left hind
  exact ⟨left_eigenvector_of_rank_one_skew_zero v hv A hzA,
    left_eigenvector_of_rank_one_skew_zero v hv D hzD⟩

def combinationLinear (T : Tensor3 ℂ 4 4 4) : AssemblyVector →ₗ[ℂ] AssemblyMatrix where
  toFun := assemblyCombination T
  map_add' a b := by simp [assemblyCombination, add_smul, Finset.sum_add_distrib]
  map_smul' s a := by simp [assemblyCombination, mul_smul, Finset.smul_sum]

def skewLinear (ω : AssemblyMatrix) : AssemblyMatrix →ₗ[ℂ] AssemblyMatrix where
  toFun := assemblySkewFor ω
  map_add' := Ω_add ω
  map_smul' s A := Ω_smul ω A s

/-- An independent slice frame is already a basis of the coefficient space. -/
theorem coefficient_frame_independent (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (c a d : AssemblyVector)
    (hli : LinearIndependent ℂ ![1, assemblyCombination T c,
      assemblyCombination T a, assemblyCombination T d]) :
    LinearIndependent ℂ ![Pi.single 0 1, c, a, d] := by
  let G := combinationLinear T
  have he : G ∘ ![Pi.single 0 1, c, a, d] =
      ![1, assemblyCombination T c, assemblyCombination T a, assemblyCombination T d] := by
    funext i
    change assemblyCombination T (![Pi.single 0 1, c, a, d] i) =
      ![1, assemblyCombination T c, assemblyCombination T a, assemblyCombination T d] i
    cases i using fin4_rec <;> simp [assemblyCombination, hT]
  apply LinearIndependent.of_comp G
  rw [he]
  exact hli

/-- A common left eigenvector of an independent slice frame is common to every slice. -/
theorem smallSlice_of_left_frame (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (c a d : AssemblyVector)
    (hli : LinearIndependent ℂ ![1, assemblyCombination T c,
      assemblyCombination T a, assemblyCombination T d])
    (v : AssemblyVector) (hv : v ≠ 0) (μ α β : ℂ)
    (hM : Matrix.vecMul v (assemblyCombination T c) = μ • v)
    (hA : Matrix.vecMul v (assemblyCombination T a) = α • v)
    (hD : Matrix.vecMul v (assemblyCombination T d) = β • v) : AssemblySmallSlice T := by
  classical
  let R := Matrix.vecMulVec v v
  let G := combinationLinear T
  let S := skewLinear R
  let b := basisOfPiSpaceOfLinearIndependent (coefficient_frame_independent T hT c a d hli)
  have hz (A : AssemblyMatrix) (s : ℂ) (h : Matrix.vecMul v A = s • v) : S A = 0 := by
    change assemblySkewFor R A = 0
    rw [rank_one_skew, h]
    ext i j
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.zero_apply]
    ring
  have hzero : S.comp G = 0 := by
    apply b.ext
    intro i
    change S (G (b i)) = 0
    have hb : b i = ![Pi.single 0 1, c, a, d] i := by
      simp only [b, coe_basisOfPiSpaceOfLinearIndependent]
    rw [hb]
    cases i using fin4_rec
    · change S (assemblyCombination T (Pi.single 0 1)) = 0
      simpa [assemblyCombination, hT] using hz 1 1 (by simp)
    · exact hz _ μ hM
    · exact hz _ α hA
    · exact hz _ β hD
  have hk (k : Fin 4) : ∃ s : ℂ, Matrix.vecMul v (T k) = s • v := by
    apply left_eigenvector_of_rank_one_skew_zero v hv
    change S (T k) = 0
    have hh := LinearMap.congr_fun hzero (Pi.single k 1)
    change S (assemblyCombination T (Pi.single k 1)) = 0 at hh
    simpa only [assemblyCombination, Pi.single_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hh
  choose s hs using hk
  exact smallSlice_of_left_eigenvector T v hv s hs

/-- The moving-root skew cannot vanish identically on the nonsingular fibre. -/
theorem exists_nonzero_moving_skew (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (c : AssemblyVector) (ω₀ : AssemblyMatrix) (hc : AssemblyCyclicData T c ω₀)
    (a d : AssemblyVector) (l₁ l₂ : AssemblyMatrix →ₗ[ℂ] ℂ)
    (hli : LinearIndependent ℂ ![1, assemblyCombination T c,
      assemblyCombination T a, assemblyCombination T d])
    (hind : ∃ ρ τ : AssemblyMatrix, AssemblyCyclicData T c ρ ∧
      AssemblyCyclicData T c τ ∧ l₁ ρ * l₂ τ - l₁ τ * l₂ ρ ≠ 0)
    (hq : ∀ ρ : AssemblyMatrix, AssemblyCyclicData T c ρ → ∀ s t : ℂ,
      assemblyPfaffian (assemblySkewFor ρ
        (s • assemblyCombination T a + t • assemblyCombination T d)) =
          (s * l₁ ρ + t * l₂ ρ) ^ 2) :
    ∃ ρ : AssemblyMatrix, AssemblyCyclicData T c ρ ∧
      l₂ ρ • assemblySkewFor ρ (assemblyCombination T a) -
        l₁ ρ • assemblySkewFor ρ (assemblyCombination T d) ≠ 0 := by
  classical
  by_contra! hzero
  obtain ⟨ρ, τ, hρ, hτ, hind⟩ := hind
  obtain ⟨μ, hμroot⟩ := IsAlgClosed.exists_root (assemblyCombination T c).transpose.charpoly
    (by simp)
  have hμ : Module.End.HasEigenvalue (assemblyCombination T c).transpose.toLin' μ := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    exact hμroot
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv0 : v ≠ 0 := hv.2
  have hMv : Matrix.vecMul v (assemblyCombination T c) = μ • v := by
    simpa only [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
      using hv.apply_eq_smul
  have hd (σ : AssemblyMatrix) (hs : σ.transpose = σ) (hn : σ.det ≠ 0)
      (hm : σ * assemblyCombination T c = (assemblyCombination T c).transpose * σ) :
      AssemblyCyclicData T c σ := ⟨hc.1, hs, hn, hm⟩
  obtain ⟨⟨α, hα⟩, ⟨β, hβ⟩⟩ := rank_zero_forces_left_eigenvectors
    (assemblyCombination T c) ω₀ (assemblyCombination T a) (assemblyCombination T d)
    hc.2.1 hc.2.2.1 hc.2.2.2 l₁ l₂
    (fun σ hs hn hm ↦ by simpa using hq σ (hd σ hs hn hm) 1 0)
    (fun σ hs hn hm ↦ by simpa using hq σ (hd σ hs hn hm) 0 1)
    (fun σ hs hn hm ↦ hzero σ (hd σ hs hn hm))
    ρ τ hρ.2.1 hρ.2.2.2 hτ.2.1 hτ.2.2.2 hind v hv0 μ hMv
  exact hT.2.1 (smallSlice_of_left_frame T hT.1 c a d hli v hv0 μ α β hMv hα hβ)

/-- An invertible change of the two complementary directions preserves the frame. -/
theorem change_last_two {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Fin 4 → V) (hb : LinearIndependent ℂ b) (α β γ δ : ℂ)
    (hdet : α * δ - β * γ ≠ 0) :
    LinearIndependent ℂ ![b 0, b 1, α • b 2 + β • b 3, γ • b 2 + δ • b 3] := by
  rw [Fintype.linearIndependent_iff]
  intro z hz i
  let w : Fin 4 → ℂ := ![z 0, z 1, z 2 * α + z 3 * γ, z 2 * β + z 3 * δ]
  have hw : ∑ j, w j • b j = 0 := by
    calc
      _ = ∑ j, z j • ![b 0, b 1, α • b 2 + β • b 3, γ • b 2 + δ • b 3] j := by
        simp [w, Fin.sum_univ_succ]
        module
      _ = 0 := hz
  have hc := Fintype.linearIndependent_iff.mp hb w hw
  have hc₂ : z 2 * α + z 3 * γ = 0 := hc 2
  have hc₃ : z 2 * β + z 3 * δ = 0 := hc 3
  have hz₂ : z 2 = 0 := by
    have hh : z 2 * (α * δ - β * γ) = 0 := by
      linear_combination δ * hc₂ - γ * hc₃
    exact (mul_eq_zero.mp hh).resolve_right hdet
  have hz₃ : z 3 = 0 := by
    have hh : z 3 * (α * δ - β * γ) = 0 := by
      linear_combination α * hc₃ - β * hc₂
    exact (mul_eq_zero.mp hh).resolve_right hdet
  cases i using fin4_rec
  · exact hc 0
  · exact hc 1
  · exact hz₂
  · exact hz₃

theorem combination_add_smul (T : Tensor3 ℂ 4 4 4) (a d : AssemblyVector) (s t : ℂ) :
    assemblyCombination T (s • a + t • d) =
      s • assemblyCombination T a + t • assemblyCombination T d := by
  exact (combinationLinear T).map_add (s • a) (t • d) |>.trans
    (congrArg₂ (· + ·) ((combinationLinear T).map_smul s a)
      ((combinationLinear T).map_smul t d))

/-- The explicit moving-root direction gives a double root of rank two
whenever its skew is nonzero and the chosen transverse coefficient is nonzero. -/
theorem rankTwoDoubleRoot_of_square (T : Tensor3 ℂ 4 4 4)
    (c : AssemblyVector) (ω : AssemblyMatrix) (hs : ω.transpose = ω)
    (a d : AssemblyVector) (x y γ δ : ℂ)
    (hli : LinearIndependent ℂ ![1, assemblyCombination T c,
      assemblyCombination T a, assemblyCombination T d])
    (hq : ∀ s t : ℂ, assemblyPfaffian (assemblySkewFor ω
      (s • assemblyCombination T a + t • assemblyCombination T d)) = (s * x + t * y) ^ 2)
    (ht : γ * x + δ * y ≠ 0)
    (hne : y • assemblySkewFor ω (assemblyCombination T a) -
      x • assemblySkewFor ω (assemblyCombination T d) ≠ 0) :
    RankTwoDoubleRoot T c ω := by
  let a' := y • a + (-x) • d
  let d' := γ • a + δ • d
  have hlin (s t : ℂ) : assemblySkewFor ω
      (s • assemblyCombination T a + t • assemblyCombination T d) =
      s • assemblySkewFor ω (assemblyCombination T a) +
        t • assemblySkewFor ω (assemblyCombination T d) := by
    exact (Ω_add ω _ _).trans (congrArg₂ (· + ·) (Ω_smul ω _ s) (Ω_smul ω _ t))
  have ha' : assemblyCombination T a' =
      y • assemblyCombination T a + (-x) • assemblyCombination T d :=
    combination_add_smul T a d y (-x)
  have hd' : assemblyCombination T d' =
      γ • assemblyCombination T a + δ • assemblyCombination T d :=
    combination_add_smul T a d γ δ
  have hp : assemblyPfaffian (assemblySkewFor ω (assemblyCombination T a')) = 0 := by
    rw [ha', hq]
    ring
  refine ⟨a', d', ?_, ?_, hp, ?_, ?_⟩
  · rw [ha', hd']
    apply change_last_two _ hli y (-x) γ δ
    convert ht using 1; ring
  · apply rank_two _ (Ω_transpose ω _ hs) hp
    change assemblySkewFor ω (assemblyCombination T a') ≠ 0
    rw [ha', hlin]
    simpa only [neg_smul, sub_eq_add_neg] using hne
  · rw [hd', hq]
    exact pow_ne_zero 2 ht
  · have he : assemblySkewFor ω (assemblyCombination T a') -
        assemblySkewFor ω (assemblyCombination T d') =
        assemblySkewFor ω ((y - γ) • assemblyCombination T a +
          (-x - δ) • assemblyCombination T d) := by
      rw [ha', hd', hlin, hlin, hlin]
      module
    rw [assemblyPfaffianLinear, he, hp, hd', hq, hq]
    ring

/-- Every nonempty principal open in a moving symmetrizer fibre contains
an actual rank-two double root. No density assertion replaces nonemptiness. -/
theorem exists_rankTwoDoubleRoot_on_open (T : Tensor3 ℂ 4 4 4)
    (hT : AssemblyStanding T) (c : AssemblyVector) (ω₀ : AssemblyMatrix)
    (hc : AssemblyCyclicData T c ω₀) (hmoving : MovingDoubleRoot T c ω₀)
    (q : MvPolynomial (Fin 4 × Fin 4) ℂ)
    (hq₀ : MvPolynomial.eval (fun ij ↦ ω₀ ij.1 ij.2) q ≠ 0) :
    ∃ ρ : AssemblyMatrix, AssemblyCyclicData T c ρ ∧
      MvPolynomial.eval (fun ij ↦ ρ ij.1 ij.2) q ≠ 0 ∧
        MovingDoubleRoot T c ρ ∧ RankTwoDoubleRoot T c ρ := by
  classical
  obtain ⟨a, d, l₁, l₂, hli, _hn₀, hind, hsq⟩ := hmoving
  have hex : ∃ ρ : AssemblyMatrix, AssemblyCyclicData T c ρ ∧
      MvPolynomial.eval (fun ij ↦ ρ ij.1 ij.2) q ≠ 0 ∧
      l₂ ρ • assemblySkewFor ρ (assemblyCombination T a) -
        l₁ ρ • assemblySkewFor ρ (assemblyCombination T d) ≠ 0 := by
    by_contra! hzero
    obtain ⟨ρ, hρ, hnρ⟩ := exists_nonzero_moving_skew T hT c ω₀ hc a d l₁ l₂ hli hind hsq
    apply hnρ
    ext i j
    have hh := polynomial_continuation_on_open (assemblyCombination T c) ω₀
      hc.2.1 hc.2.2.1 hc.2.2.2
      (linearPolynomial l₂ * skewPolynomial (assemblyCombination T a) i j -
        linearPolynomial l₁ * skewPolynomial (assemblyCombination T d) i j) q hq₀
      (fun σ hs hd hm hqσ ↦ by
        have hz := congrFun (congrFun (hzero σ ⟨hc.1, hs, hd, hm⟩ hqσ) i) j
        simpa only [map_sub, map_mul, linearPolynomial_eval, skewPolynomial_eval,
          Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] using hz)
      ρ hρ.2.1 hρ.2.2.2
    simpa only [map_sub, map_mul, linearPolynomial_eval, skewPolynomial_eval,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] using hh
  obtain ⟨ρ, hρ, hqρ, hnρ⟩ := hex
  have hn : l₁ ρ ≠ 0 ∨ l₂ ρ ≠ 0 := by
    by_contra! hz
    simp [hz.1, hz.2] at hnρ
  refine ⟨ρ, hρ, hqρ, ⟨a, d, l₁, l₂, hli, hn, hind, hsq⟩, ?_⟩
  by_cases hx : l₁ ρ ≠ 0
  · exact rankTwoDoubleRoot_of_square T c ρ hρ.2.1 a d (l₁ ρ) (l₂ ρ) 1 0
      hli (hsq ρ hρ) (by simpa using hx) hnρ
  · have hy : l₂ ρ ≠ 0 := hn.resolve_left hx
    exact rankTwoDoubleRoot_of_square T c ρ hρ.2.1 a d (l₁ ρ) (l₂ ρ) 0 1
      hli (hsq ρ hρ) (by simpa using hy) hnρ

/-- The moving-square identity is independent of the chosen complementary frame. -/
theorem square_on_coefficients (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (c : AssemblyVector) (ω : AssemblyMatrix) (hc : AssemblyCyclicData T c ω)
    (hmoving : MovingDoubleRoot T c ω) :
    ∃ L : AssemblyVector →ₗ[ℂ] ℂ, ∀ u : AssemblyVector,
      assemblyPfaffian (assemblySkewFor ω (assemblyCombination T u)) = L u ^ 2 := by
  classical
  obtain ⟨a, d, l₁, l₂, hli, _hn, _hind, hsq⟩ := hmoving
  let b := basisOfPiSpaceOfLinearIndependent (coefficient_frame_independent T hT c a d hli)
  let F := (skewLinear ω).comp (combinationLinear T)
  let L : AssemblyVector →ₗ[ℂ] ℂ := (l₁ ω) • b.coord 2 + (l₂ ω) • b.coord 3
  have hFi (i : Fin 4) : F (b i) =
      ![0, 0, assemblySkewFor ω (assemblyCombination T a),
        assemblySkewFor ω (assemblyCombination T d)] i := by
    have hb : b i = ![Pi.single 0 1, c, a, d] i := by
      simp only [b, coe_basisOfPiSpaceOfLinearIndependent]
    rw [hb]
    change assemblySkewFor ω (assemblyCombination T (![Pi.single 0 1, c, a, d] i)) = _
    cases i using fin4_rec
    · simp [assemblyCombination, hT, assemblySkewFor]
    · exact sub_eq_zero.mpr hc.2.2.2
    · rfl
    · rfl
  refine ⟨L, fun u ↦ ?_⟩
  have he := congrArg F (b.sum_repr u)
  simp only [map_sum, map_smul, hFi] at he
  have hs : F u = (b.repr u) 2 • assemblySkewFor ω (assemblyCombination T a) +
      (b.repr u) 3 • assemblySkewFor ω (assemblyCombination T d) := by
    simpa [Fin.sum_univ_succ] using he.symm
  change assemblyPfaffian (F u) = L u ^ 2
  rw [hs]
  have hh := hsq ω hc ((b.repr u) 2) ((b.repr u) 3)
  change assemblyPfaffian (Ω ω _) = _ at hh
  rw [Ω_add, Ω_smul, Ω_smul] at hh
  exact hh.trans (by
    change ((b.repr u) 2 * l₁ ω + (b.repr u) 3 * l₂ ω) ^ 2 =
      (l₁ ω * (b.repr u) 2 + l₂ ω * (b.repr u) 3) ^ 2
    ring)

/-- The standing small-slice exclusion makes slice coefficients faithful. -/
theorem combination_injective (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T) :
    Function.Injective (combinationLinear T) := by
  apply LinearMap.ker_eq_bot.mp
  refine le_antisymm ?_ bot_le
  intro a ha
  change a = 0
  by_contra hn
  have hz : assemblyCombination T a = 0 := ha
  apply hT.2.1
  refine ⟨0, a, hn, ?_⟩
  simp [assemblyView, hz]

abbrev Parameters := Fin 4 ⊕ (Fin 4 × Fin 4)
abbrev Coefficient := MvPolynomial Parameters ℂ

def evaluate (p : Coefficient) (c : AssemblyVector) (ω : AssemblyMatrix) : ℂ :=
  MvPolynomial.eval (Sum.elim c (fun ij ↦ ω ij.1 ij.2)) p

/-- Restrict the twenty parameter polynomial to one symmetrizer fibre. -/
def restrictPolynomial (c : AssemblyVector) (p : Coefficient) :
    MvPolynomial (Fin 4 × Fin 4) ℂ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (Sum.elim (fun i ↦ MvPolynomial.C (c i)) MvPolynomial.X) p

theorem restrictPolynomial_eval (c : AssemblyVector) (ω : AssemblyMatrix) (p : Coefficient) :
    MvPolynomial.eval (fun ij ↦ ω ij.1 ij.2) (restrictPolynomial c p) = evaluate p c ω := by
  let E : Coefficient →+* MvPolynomial (Fin 4 × Fin 4) ℂ :=
    MvPolynomial.eval₂Hom MvPolynomial.C
    (Sum.elim (fun i ↦ MvPolynomial.C (c i)) MvPolynomial.X)
  change MvPolynomial.eval _ (E p) = MvPolynomial.eval _ p
  have he : (MvPolynomial.eval (fun ij ↦ ω ij.1 ij.2)).comp E =
      MvPolynomial.eval (Sum.elim c (fun ij ↦ ω ij.1 ij.2)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [E]
    · intro i
      cases i <;> simp [E]
  exact RingHom.congr_fun he p

theorem rename_form_eval (p : MvPolynomial (Fin 4 × Fin 4) ℂ)
    (c : AssemblyVector) (ω : AssemblyMatrix) :
    evaluate (MvPolynomial.rename Sum.inr p) c ω =
      MvPolynomial.eval (fun ij ↦ ω ij.1 ij.2) p := by
  exact MvPolynomial.eval_rename Sum.inr _ p

def coefficientFrame (c a d : AssemblyVector) : AssemblyMatrix :=
  fun i j ↦ ![Pi.single 0 1, c, a, d] j i

/-- The pivot determinant depends polynomially on the cyclic-member coefficients. -/
def framePolynomial (a d : AssemblyVector) : Coefficient :=
  Matrix.det (fun i j : Fin 4 ↦
    ![MvPolynomial.C ((Pi.single 0 1 : AssemblyVector) i),
      MvPolynomial.X (Sum.inl i), MvPolynomial.C (a i), MvPolynomial.C (d i)] j)

theorem framePolynomial_eval (c a d : AssemblyVector) (ω : AssemblyMatrix) :
    evaluate (framePolynomial a d) c ω = (coefficientFrame c a d).det := by
  let e : Coefficient →+* ℂ :=
    MvPolynomial.eval (Sum.elim c (fun ij : Fin 4 × Fin 4 ↦ ω ij.1 ij.2))
  let B : Matrix (Fin 4) (Fin 4) Coefficient := fun i j : Fin 4 ↦
    ![MvPolynomial.C ((Pi.single 0 1 : AssemblyVector) i),
      MvPolynomial.X (Sum.inl i), MvPolynomial.C (a i), MvPolynomial.C (d i)] j
  change e B.det = _
  calc
    e B.det = (e.mapMatrix B).det := e.map_det B
    _ = (coefficientFrame c a d).det := ?_
  congr 1
  ext i j
  change e
    (![MvPolynomial.C ((Pi.single 0 1 : AssemblyVector) i),
      MvPolynomial.X (Sum.inl i), MvPolynomial.C (a i), MvPolynomial.C (d i)] j) = _
  cases j using fin4_rec <;> simp [coefficientFrame, e]

def mixedPolynomial (A D : AssemblyMatrix) : MvPolynomial (Fin 4 × Fin 4) ℂ :=
  pf4 (skewPolynomial A - skewPolynomial D) - pfaffianPolynomial A - pfaffianPolynomial D

theorem mixedPolynomial_eval (A D ω : AssemblyMatrix) :
    MvPolynomial.eval (fun ij ↦ ω ij.1 ij.2) (mixedPolynomial A D) =
      assemblyPfaffianLinear (assemblySkewFor ω A) (assemblySkewFor ω D) := by
  simp only [mixedPolynomial, pf4, assemblyPfaffianLinear, assemblyPfaffian,
    map_sub, map_add, map_mul, Matrix.sub_apply, Pi.sub_apply,
    skewPolynomial_eval, pfaffianPolynomial_eval]

/-- A denominator-free polynomial detects the skew at the double root. -/
def rootEntryPolynomial (A D : AssemblyMatrix) (i j : Fin 4) :
    MvPolynomial (Fin 4 × Fin 4) ℂ :=
  2 * pfaffianPolynomial D * skewPolynomial A i j +
    mixedPolynomial A D * skewPolynomial D i j

theorem rootEntryPolynomial_eval (A D ω : AssemblyMatrix) (i j : Fin 4) :
    MvPolynomial.eval (fun ij ↦ ω ij.1 ij.2) (rootEntryPolynomial A D i j) =
      2 * assemblyPfaffian (assemblySkewFor ω D) * assemblySkewFor ω A i j +
        assemblyPfaffianLinear (assemblySkewFor ω A) (assemblySkewFor ω D) *
          assemblySkewFor ω D i j := by
  simp only [rootEntryPolynomial, map_add, map_mul, map_ofNat,
    pfaffianPolynomial_eval, skewPolynomial_eval, mixedPolynomial_eval]

/-- The polynomial root test yields the required exact witnesses. -/
theorem rankTwoDoubleRoot_of_rootEntry (T : Tensor3 ℂ 4 4 4)
    (c : AssemblyVector) (ω : AssemblyMatrix) (hs : ω.transpose = ω)
    (a d : AssemblyVector) (x y : ℂ)
    (hli : LinearIndependent ℂ ![1, assemblyCombination T c,
      assemblyCombination T a, assemblyCombination T d])
    (hq : ∀ s t : ℂ, assemblyPfaffian (assemblySkewFor ω
      (s • assemblyCombination T a + t • assemblyCombination T d)) = (s * x + t * y) ^ 2)
    (hD : assemblyPfaffian (assemblySkewFor ω (assemblyCombination T d)) ≠ 0)
    (i j : Fin 4)
    (hne : MvPolynomial.eval (fun ij ↦ ω ij.1 ij.2)
      (rootEntryPolynomial (assemblyCombination T a) (assemblyCombination T d) i j) ≠ 0) :
    RankTwoDoubleRoot T c ω := by
  have hx : assemblyPfaffian (assemblySkewFor ω (assemblyCombination T a)) = x ^ 2 := by
    simpa using hq 1 0
  have hy : assemblyPfaffian (assemblySkewFor ω (assemblyCombination T d)) = y ^ 2 := by
    simpa using hq 0 1
  have hmixed : assemblyPfaffianLinear (assemblySkewFor ω (assemblyCombination T a))
      (assemblySkewFor ω (assemblyCombination T d)) = -2 * x * y := by
    have he : assemblySkewFor ω (assemblyCombination T a) -
        assemblySkewFor ω (assemblyCombination T d) =
        assemblySkewFor ω ((1 : ℂ) • assemblyCombination T a + (-1 : ℂ) • assemblyCombination T d) := by
      change Ω ω _ - Ω ω _ = Ω ω _
      rw [Ω_add, Ω_smul, Ω_smul]
      simp [sub_eq_add_neg]
    rw [assemblyPfaffianLinear, he, hq, hx, hy]
    ring
  have hyne : y ≠ 0 := by
    intro hz
    apply hD
    simp [hy, hz]
  apply rankTwoDoubleRoot_of_square T c ω hs a d x y 0 1 hli hq (by simpa using hyne)
  intro hz
  have hh := congrFun (congrFun hz i) j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hh
  apply hne
  rw [rootEntryPolynomial_eval, hy, hmixed]
  linear_combination 2 * y * hh

/-- A nonzero coefficient-frame determinant gives an independent matrix frame. -/
theorem matrix_frame_of_det (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (c a d : AssemblyVector) (hdet : (coefficientFrame c a d).det ≠ 0) :
    LinearIndependent ℂ ![1, assemblyCombination T c,
      assemblyCombination T a, assemblyCombination T d] := by
  have hb : LinearIndependent ℂ ![Pi.single 0 1, c, a, d] := by
    change LinearIndependent ℂ (coefficientFrame c a d).col
    apply Matrix.linearIndependent_col_iff_isUnit.mpr
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  let G := combinationLinear T
  have hh := hb.map' G (LinearMap.ker_eq_bot.mpr (combination_injective T hT))
  have he : G ∘ ![Pi.single 0 1, c, a, d] =
      ![1, assemblyCombination T c, assemblyCombination T a, assemblyCombination T d] := by
    funext i
    change assemblyCombination T (![Pi.single 0 1, c, a, d] i) = _
    cases i using fin4_rec <;> simp [assemblyCombination, hT.1]
  rw [he] at hh
  exact hh

end Maxrank444.Step1Closure.MovingRootSkewRank

namespace Maxrank444.Step1Closure

open MovingRootSkewRank

/-- The moving-root skew has rank two on an explicit nonempty principal open. -/
theorem gap_movingRootSkewRank : Gap_MovingRootSkewRank := by
  classical
  intro T hT _hcyclic hmoving
  obtain ⟨q, ⟨c₀, ω₀, hc₀, hq₀⟩, hq⟩ := hmoving
  have hqrestrict : MvPolynomial.eval (fun ij ↦ ω₀ ij.1 ij.2)
      (restrictPolynomial c₀ q) ≠ 0 := by
    rw [restrictPolynomial_eval]
    exact hq₀
  obtain ⟨ρ, hρ, hqρ, _hmρ, hrρ⟩ := exists_rankTwoDoubleRoot_on_open T hT c₀ ω₀ hc₀
    (hq c₀ ω₀ hc₀ hq₀) (restrictPolynomial c₀ q) hqrestrict
  rw [restrictPolynomial_eval] at hqρ
  obtain ⟨a, d, hli, hrank, _hpf, hD, hmixed⟩ := hrρ
  have hS : assemblySkewFor ρ (assemblyCombination T a) ≠ 0 := by
    intro hz
    rw [hz, Matrix.rank_zero] at hrank
    norm_num at hrank
  obtain ⟨i, j, hij⟩ : ∃ i j, assemblySkewFor ρ (assemblyCombination T a) i j ≠ 0 := by
    contrapose! hS
    ext i j
    exact hS i j
  let p := pfaffianPolynomial (assemblyCombination T d) *
    rootEntryPolynomial (assemblyCombination T a) (assemblyCombination T d) i j
  have hp₀ : MvPolynomial.eval (fun ij ↦ ρ ij.1 ij.2) p ≠ 0 := by
    dsimp only [p]
    rw [map_mul]
    apply mul_ne_zero
    · rwa [pfaffianPolynomial_eval]
    · rw [rootEntryPolynomial_eval, hmixed, zero_mul, add_zero]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hD) hij
  have hframe₀ : evaluate (framePolynomial a d) c₀ ρ ≠ 0 := by
    rw [framePolynomial_eval]
    have hb := coefficient_frame_independent T hT.1 c₀ a d hli
    change LinearIndependent ℂ (coefficientFrame c₀ a d).col at hb
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_col_iff_isUnit.mp hb)).ne_zero
  let r : Coefficient := q * framePolynomial a d * MvPolynomial.rename Sum.inr p
  refine ⟨r, ⟨c₀, ρ, hρ, ?_⟩, fun c ω hc hr ↦ ?_⟩
  · have hp' : evaluate (MvPolynomial.rename Sum.inr p) c₀ ρ ≠ 0 := by
      rwa [rename_form_eval]
    change evaluate r c₀ ρ ≠ 0
    simpa only [r, evaluate, map_mul, mul_ne_zero_iff] using
      And.intro (And.intro hqρ hframe₀) hp'
  · change evaluate r c ω ≠ 0 at hr
    simp only [r, evaluate, map_mul, mul_ne_zero_iff] at hr
    obtain ⟨⟨hqω, hfω⟩, hpω⟩ := hr
    have hmω := hq c ω hc hqω
    refine ⟨hmω, ?_⟩
    have hf : (coefficientFrame c a d).det ≠ 0 := by
      rw [← framePolynomial_eval c a d ω]
      exact hfω
    have hliω := matrix_frame_of_det T hT c a d hf
    obtain ⟨L, hL⟩ := square_on_coefficients T hT.1 c ω hc hmω
    have hsq (s t : ℂ) : assemblyPfaffian (assemblySkewFor ω
        (s • assemblyCombination T a + t • assemblyCombination T d)) =
        (s * L a + t * L d) ^ 2 := by
      rw [← combination_add_smul]
      simpa only [map_add, map_smul, smul_eq_mul] using hL (s • a + t • d)
    change evaluate (MvPolynomial.rename Sum.inr p) c ω ≠ 0 at hpω
    rw [rename_form_eval] at hpω
    dsimp only [p] at hpω
    rw [map_mul, mul_ne_zero_iff] at hpω
    obtain ⟨hDω, hrootω⟩ := hpω
    rw [pfaffianPolynomial_eval] at hDω
    exact rankTwoDoubleRoot_of_rootEntry T c ω hc.2.1 a d (L a) (L d)
      hliω hsq hDω i j hrootω

end Maxrank444.Step1Closure
