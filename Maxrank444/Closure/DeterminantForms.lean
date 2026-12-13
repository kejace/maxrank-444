module

public import Maxrank444.Closure.DeterminantFactors

/-!
# Forms in the repeated determinant factor cases

Exact form extraction for §2 of `docs/research/step3_final_closure.md`.
All helper declarations live in a separate namespace.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.DeterminantForms

open scoped BigOperators
open MvPolynomial
open DeterminantFactors

/-- Restriction of a coefficient polynomial to the line through `c`. -/
def radial (c : AssemblyVector) : Coefficients →+* Polynomial ℂ :=
  eval₂Hom Polynomial.C (fun i ↦ Polynomial.C (c i) * Polynomial.X)

theorem radial_monomial (c : AssemblyVector) (d : Fin 4 →₀ ℕ) (a : ℂ) :
    radial c (monomial d a) =
      Polynomial.C (eval c (monomial d a)) * Polynomial.X ^ d.degree := by
  simp only [radial, eval₂Hom_monomial, eval_monomial, mul_pow,
    Finsupp.prod_mul, ← map_pow, ← map_finsuppProd]
  simp only [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  rw [map_mul, mul_assoc]

theorem radial_degree (c : AssemblyVector) (p : Coefficients) :
    (radial c p).natDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  simp only [map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  rw [radial_monomial]
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (le_totalDegree hd)

theorem radial_homogeneous (c : AssemblyVector) (p : Coefficients) (n : ℕ)
    (hp : p.IsHomogeneous n) :
    radial c p = Polynomial.C (eval c p) * Polynomial.X ^ n := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq => simp only [map_add, hp, hq, add_mul]
  | monomial d a hd =>
    rw [radial_monomial]
    congr 1
    congr 1
    simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using hd

theorem radial_coeff (c : AssemblyVector) (p : Coefficients) (n : ℕ) :
    (radial c p).coeff n = eval c (homogeneousComponent n p) := by
  classical
  conv_lhs => rw [p.as_sum]
  simp only [map_sum, Polynomial.finsetSum_coeff, radial_monomial,
    Polynomial.coeff_C_mul_X_pow, homogeneousComponent_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : d.degree = n
  · simp [hd]
  · simp [hd, Ne.symm hd]

theorem homogeneous_linear (p : Coefficients) (hp : p.IsHomogeneous 1) :
    ∃ ell : AssemblyVector →ₗ[ℂ] ℂ, ∀ c, eval c p = ell c := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add p q _ _ hp hq =>
    obtain ⟨ell, hell⟩ := hp
    obtain ⟨m, hm⟩ := hq
    exact ⟨ell + m, by simp [hell, hm]⟩
  | monomial d a hd =>
    obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff d).mp
      (by simpa [Finsupp.weight_apply] using hd)
    exact ⟨a • LinearMap.proj i, by simp [eval_monomial]⟩

theorem degree_two_monomial (d : Fin 4 →₀ ℕ) (hd : d.degree = 2) :
    ∃ i j, d = Finsupp.single i 1 + Finsupp.single j 1 := by
  have hn : d ≠ 0 := by intro hz; simp [hz] at hd
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hn
  obtain ⟨e, he⟩ := exists_add_of_le
    (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
  have hde : e.degree = 1 := by
    rw [he, map_add, Finsupp.degree_single] at hd
    omega
  obtain ⟨j, hj⟩ := (Finsupp.sum_eq_one_iff e).mp hde
  exact ⟨i, j, by rw [he, hj]⟩

theorem homogeneous_quadratic (p : Coefficients) (hp : p.IsHomogeneous 2) :
    ∃ Q : AssemblyMatrix, ∀ c, eval c p = c ⬝ᵥ Q.mulVec c := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add p q _ _ hp hq =>
    obtain ⟨P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := hq
    exact ⟨P + Q, by simp [hP, hQ, Matrix.add_mulVec, dotProduct_add]⟩
  | monomial d a hd =>
    obtain ⟨i, j, rfl⟩ := degree_two_monomial d
      (by simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using hd)
    refine ⟨Matrix.single i j a, ?_⟩
    intro c
    rw [monomial_add_single, map_mul]
    simp [eval_monomial, Matrix.single_mulVec_eq,
      dotProduct_single, mul_comm, mul_left_comm]

theorem top_product (p q : Coefficients) (n m : ℕ)
    (hp : p.totalDegree ≤ n) (hq : q.totalDegree ≤ m) (c : AssemblyVector) :
    eval c (homogeneousComponent (n + m) (p * q)) =
      eval c (homogeneousComponent n p) * eval c (homogeneousComponent m q) := by
  rw [← radial_coeff, map_mul,
    Polynomial.coeff_mul_add_eq_of_natDegree_le
      ((radial_degree c p).trans hp) ((radial_degree c q).trans hq),
    radial_coeff, radial_coeff]

theorem top_square (p : Coefficients) (n : ℕ) (hp : p.totalDegree ≤ n)
    (c : AssemblyVector) :
    eval c (homogeneousComponent (n + n) (p ^ 2)) =
      eval c (homogeneousComponent n p) ^ 2 := by
  simpa only [pow_two] using top_product p p n n hp hp c

theorem symmetric_homogeneous_quadratic (p : Coefficients) (hp : p.IsHomogeneous 2) :
    ∃ Q : AssemblyMatrix, Q.transpose = Q ∧ ∀ c, eval c p = c ⬝ᵥ Q.mulVec c := by
  obtain ⟨P, hP⟩ := homogeneous_quadratic p hp
  obtain ⟨Q, hQ, he⟩ := symmetric_quadratic P
  exact ⟨Q, hQ, fun c ↦ (hP c).trans (he c).symm⟩

theorem repeated_linear_forms (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (G H : Coefficients) (hG : G.totalDegree = 1) (hH : H.totalDegree ≤ 2)
    (hF : step3DeterminantPolynomial T = G ^ 2 * H) :
    ∃ ell, Step3RepeatedFactor T ell := by
  obtain ⟨ell, hell⟩ := homogeneous_linear (homogeneousComponent 1 G)
    (homogeneousComponent_isHomogeneous 1 G)
  obtain ⟨Q, hQ⟩ := homogeneous_quadratic (homogeneousComponent 2 H)
    (homogeneousComponent_isHomogeneous 2 H)
  apply linear_normalized_case T hT ell Q
  intro c
  have he := congrArg (fun p ↦ eval c (homogeneousComponent 4 p)) hF
  simp only [homogeneousComponent_of_mem (determinant_homogeneous T), ite_true,
    step3_determinant_polynomial_eval] at he
  have hp : (G ^ 2).totalDegree ≤ 2 := by
    simpa only [hG] using totalDegree_pow G 2
  rw [top_product (G ^ 2) H 2 2 hp hH c,
    top_square G 1 hG.le c, hell, hQ] at he
  exact he

theorem quadratic_square_forms (T : Tensor3 ℂ 4 4 4)
    (G : Coefficients) (a : ℂ) (hG : G.totalDegree = 2)
    (hF : step3DeterminantPolynomial T = C a * G ^ 2) :
    ∃ Q : AssemblyMatrix, Q.transpose = Q ∧
      ∀ c, (assemblyCombination T c).det = a * (c ⬝ᵥ Q.mulVec c) ^ 2 := by
  obtain ⟨Q, hQ, hval⟩ := symmetric_homogeneous_quadratic (homogeneousComponent 2 G)
    (homogeneousComponent_isHomogeneous 2 G)
  refine ⟨Q, hQ, ?_⟩
  intro c
  have he := congrArg (fun p ↦ eval c (homogeneousComponent 4 p)) hF
  simp only [homogeneousComponent_of_mem (determinant_homogeneous T), ite_true,
    step3_determinant_polynomial_eval] at he
  have hp : (G ^ 2).totalDegree ≤ 4 := by
    simpa only [hG] using totalDegree_pow G 2
  rw [top_product (C a) (G ^ 2) 0 4 (by simp) hp c,
    top_square G 2 hG.le c, hval] at he
  simpa using he

/-- The degree split gives actual forms, before the rank of the quadric is used. -/
theorem repeated_factor_forms (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (G : Coefficients) (hG : Irreducible G)
    (hsq : G ^ 2 ∣ step3DeterminantPolynomial T) :
    (∃ ell, Step3RepeatedFactor T ell) ∨
      ∃ (a : ℂ) (Q : AssemblyMatrix), a ≠ 0 ∧ Q.transpose = Q ∧
        ∀ c, (assemblyCombination T c).det = a * (c ⬝ᵥ Q.mulVec c) ^ 2 := by
  rcases repeated_factor_degree_cases T hT G hG hsq with hlin | ⟨a, ha, hquad, hF⟩
  · obtain ⟨H, hH⟩ := hsq
    have hHn : H ≠ 0 := by
      intro hz
      exact determinant_ne_zero T hT (by rw [hH, hz, mul_zero])
    have hd := determinant_total_degree T hT
    rw [hH, totalDegree_mul_of_isDomain (pow_ne_zero 2 hG.ne_zero) hHn,
      pow_two, totalDegree_mul_of_isDomain hG.ne_zero hG.ne_zero, hlin] at hd
    exact Or.inl (repeated_linear_forms T hT G H hlin (by omega) hH)
  · obtain ⟨Q, hQ, he⟩ := quadratic_square_forms T G a hquad hF
    exact Or.inr ⟨a, Q, ha, hQ, he⟩

/-- The Schur remainder at the identity coordinate, without division. -/
def schur (Q : AssemblyMatrix) : AssemblyMatrix :=
  fun i j ↦ Q 0 0 * Q i j - Q 0 i * Q 0 j

theorem schur_symmetric (Q : AssemblyMatrix) (hQ : Q.transpose = Q) :
    (schur Q).transpose = schur Q := by
  ext i j
  have hs : Q j i = Q i j := congrArg (fun A : AssemblyMatrix ↦ A i j) hQ
  simp only [Matrix.transpose_apply, schur, hs]
  ring

theorem schur_minor_relation (Q : AssemblyMatrix) (hQ : Q.transpose = Q)
    (hr : Q.rank ≤ 2) (k i j : Fin 4) :
    schur Q k k * schur Q i j = schur Q i k * schur Q k j := by
  let r : Fin 3 → Fin 4 := ![0, k, i]
  let s : Fin 3 → Fin 4 := ![0, k, j]
  have hz : (Q.submatrix r s).det = 0 := by
    by_contra hn
    have he := Matrix.rank_of_det_ne_zero hn
    have hb := (Matrix.rank_submatrix_le Q r s).trans hr
    rw [he] at hb
    norm_num at hb
  have hs (p q : Fin 4) : Q p q = Q q p :=
    congrArg (fun A : AssemblyMatrix ↦ A q p) hQ
  rw [Matrix.det_fin_three] at hz
  simp [r, s, hs k 0, hs i 0] at hz
  dsimp only [schur]
  linear_combination Q 0 0 * hz

theorem symmetric_outer_of_minor_relations (S : AssemblyMatrix) (hS : S.transpose = S)
    (hminor : ∀ k i j, S k k * S i j = S i k * S k j) :
    ∃ w : AssemblyVector, S = Matrix.vecMulVec w w := by
  have hs (i j : Fin 4) : S j i = S i j :=
    congrArg (fun A : AssemblyMatrix ↦ A i j) hS
  by_cases hz : ∀ i, S i i = 0
  · refine ⟨0, ?_⟩
    ext i j
    have he := hminor i j j
    rw [hz i, zero_mul, hs i j] at he
    have hij := mul_self_eq_zero.mp he.symm
    simpa using hij
  · obtain ⟨k, hk⟩ := not_forall.mp hz
    obtain ⟨s, hsquare⟩ := IsAlgClosed.exists_pow_nat_eq (S k k) zero_lt_two
    have hsn : s ≠ 0 := by intro h; exact hk (by rw [← hsquare, h, zero_pow (by decide)])
    refine ⟨fun i ↦ S k i / s, ?_⟩
    ext i j
    change S i j = S k i / s * (S k j / s)
    have he := hminor k i j
    rw [hs k i] at he
    calc
      S i j = (S k i * S k j) / s ^ 2 := by
        apply (eq_div_iff (pow_ne_zero 2 hsn)).mpr
        rw [hsquare, mul_comm]
        exact he
      _ = S k i / s * (S k j / s) := by ring

theorem outer_value (v w c : AssemblyVector) :
    c ⬝ᵥ (Matrix.vecMulVec v w).mulVec c = (v ⬝ᵥ c) * (w ⬝ᵥ c) := by
  rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
    dotProduct_comm c v, mul_comm]

/-- A quadric of rank at most two, nonzero at the identity, splits over `ℂ`.
The proof uses its `3 × 3` minors, including all degenerate ranks. -/
theorem low_rank_quadratic_factors (Q : AssemblyMatrix) (hQ : Q.transpose = Q)
    (hr : Q.rank ≤ 2) (ha : Q 0 0 ≠ 0) :
    ∃ x y : AssemblyVector, ∀ c,
      c ⬝ᵥ Q.mulVec c = (x ⬝ᵥ c) * (y ⬝ᵥ c) := by
  let q : AssemblyVector := Q 0
  obtain ⟨w, hw⟩ := symmetric_outer_of_minor_relations (schur Q)
    (schur_symmetric Q hQ) (schur_minor_relation Q hQ hr)
  refine ⟨(Q 0 0)⁻¹ • (q + Complex.I • w), q - Complex.I • w, ?_⟩
  intro c
  have hm : schur Q = Q 0 0 • Q - Matrix.vecMulVec q q := by ext i j; rfl
  have he := congrArg (fun M : AssemblyMatrix ↦ c ⬝ᵥ M.mulVec c) hw
  rw [hm, Matrix.sub_mulVec, dotProduct_sub, quadratic_smul,
    outer_value, outer_value] at he
  simp only [smul_dotProduct, add_dotProduct, sub_dotProduct, smul_eq_mul]
  calc
    c ⬝ᵥ Q.mulVec c = (Q 0 0)⁻¹ * ((q ⬝ᵥ c) ^ 2 + (w ⬝ᵥ c) ^ 2) := by
      apply mul_left_cancel₀ ha
      rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
      linear_combination he
    _ = (Q 0 0)⁻¹ * (q ⬝ᵥ c + Complex.I * (w ⬝ᵥ c)) *
        (q ⬝ᵥ c - Complex.I * (w ⬝ᵥ c)) := by
      rw [mul_assoc]
      congr 1
      calc
        (q ⬝ᵥ c) ^ 2 + (w ⬝ᵥ c) ^ 2 =
            (q ⬝ᵥ c) ^ 2 - Complex.I ^ 2 * (w ⬝ᵥ c) ^ 2 := by
          rw [Complex.I_sq]
          ring
        _ = _ := by ring

/-- A squared symmetric quadric either has rank three or four, or its linear
factorization gives a normalized repeated-linear case. -/
theorem quadratic_square_cases (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (a : ℂ) (Q : AssemblyMatrix) (hQ : Q.transpose = Q)
    (hF : ∀ c, (assemblyCombination T c).det = a * (c ⬝ᵥ Q.mulVec c) ^ 2) :
    Step3DeterminantCases T := by
  by_cases hr : Q.rank ≤ 2
  · obtain ⟨x, y, hxy⟩ := low_rank_quadratic_factors Q hQ hr
      (quadratic_value_ne_zero T hT a Q hF)
    apply Or.inl
    apply linear_normalized_case T hT (dotProductBilin ℂ ℂ x)
      (a • Matrix.vecMulVec y y)
    intro c
    change (assemblyCombination T c).det =
      (x ⬝ᵥ c) ^ 2 * (c ⬝ᵥ (a • Matrix.vecMulVec y y).mulVec c)
    rw [hF, hxy, quadratic_smul, outer_value]
    ring
  · have hbound : Q.rank ≤ 4 := by simpa using Matrix.rank_le_card_width Q
    have hlarge : Q.rank = 3 ∨ Q.rank = 4 := by omega
    obtain ⟨Q', hQ', _⟩ := quadratic_normalized_case T hT a Q hQ hlarge hF
    exact Or.inr ⟨Q', hQ'⟩

/-- The form-theoretic part of `Gap_Step3DeterminantFactors`: a repeated
irreducible determinant factor gives precisely the two normalized alternatives.
No generic-cyclicity or standing hypotheses are needed for this implication. -/
theorem determinant_cases_of_repeated_factor (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (hrepeated : ∃ G : Coefficients,
      Irreducible G ∧ G ^ 2 ∣ step3DeterminantPolynomial T) :
    Step3DeterminantCases T := by
  obtain ⟨G, hG, hsq⟩ := hrepeated
  rcases repeated_factor_forms T hT G hG hsq with hlin | ⟨a, Q, _, hQ, hF⟩
  · exact Or.inl hlin
  · exact quadratic_square_cases T hT a Q hQ hF

end Maxrank444.DeterminantForms
