module

public import Maxrank444.Closure.QuadBlock

/-!
# The normalized determinants of the two diagonal blocks

The coefficient argument along the identity in §4.1 of
`docs/research/step3_final_closure.md` avoids a polynomial factorization API.
All pairings in this file are bilinear.
-/

@[expose] public section

noncomputable section

namespace Maxrank444

namespace QuadDeterminants

theorem det_line (A : Step3Matrix2) (t : ℂ) :
    (1 + t • A).det = 1 + A.trace * t + A.det * t ^ 2 := by
  simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  norm_num
  ring

theorem quadratic_line (Q : AssemblyMatrix) (hQ : Q.transpose = Q)
    (e c : AssemblyVector) (t : ℂ) :
    (e + t • c) ⬝ᵥ Q.mulVec (e + t • c) =
      e ⬝ᵥ Q.mulVec e + 2 * (c ⬝ᵥ Q.mulVec e) * t +
        (c ⬝ᵥ Q.mulVec c) * t ^ 2 := by
  have hc : e ⬝ᵥ Q.mulVec c = c ⬝ᵥ Q.mulVec e := by
    simpa only [hQ] using Matrix.dotProduct_transpose_mulVec Q e c
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct,
    dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [hc]
  ring

theorem quartic_coefficients (a b d k l m : ℂ)
    (h : ∀ t : ℂ, (1 + a * t + b * t ^ 2) * (1 + d * t + k * t ^ 2) =
      (1 + l * t + m * t ^ 2) ^ 2) :
    a + d = 2 * l ∧ b + k + a * d = l ^ 2 + 2 * m ∧
      a * k + b * d = 2 * l * m ∧ b * k = m ^ 2 := by
  have h1 := h 1
  have hn1 := h (-1)
  have h2 := h 2
  have hn2 := h (-2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (2 / 3 : ℂ) * h1 - (2 / 3 : ℂ) * hn1 - h2 / 12 + hn2 / 12
  · linear_combination (2 / 3 : ℂ) * h1 + (2 / 3 : ℂ) * hn1 - h2 / 24 - hn2 / 24
  · linear_combination -h1 / 6 + hn1 / 6 + h2 / 12 - hn2 / 12
  · linear_combination -h1 / 6 - hn1 / 6 + h2 / 24 + hn2 / 24

theorem unequal_linear_coefficients (a b d k l m : ℂ)
    (h1 : a + d = 2 * l) (h2 : b + k + a * d = l ^ 2 + 2 * m)
    (h3 : a * k + b * d = 2 * l * m) (h4 : b * k = m ^ 2)
    (hne : a ≠ d) : 4 * m = a * d := by
  have hl : l = (a + d) / 2 := by linear_combination -h1 / 2
  subst l
  have hm : m = (b + k + a * d - ((a + d) / 2) ^ 2) / 2 := by
    linear_combination -h2 / 2
  subst m
  have hrel : (a - d) * (4 * (b - k) - (a ^ 2 - d ^ 2)) = 0 := by
    linear_combination -8 * h3
  have hrel' := (mul_eq_zero.mp hrel).resolve_left (sub_ne_zero.mpr hne)
  have hk : k = b - (a ^ 2 - d ^ 2) / 4 := by linear_combination -hrel' / 4
  subst k
  have hdis : (a - d) ^ 2 * (4 * b - a ^ 2) = 0 := by
    linear_combination 16 * h4
  have hb := (mul_eq_zero.mp hdis).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr hne))
  linear_combination hb

theorem equal_linear_coefficients (a b d k l m : ℂ)
    (h1 : a + d = 2 * l) (h2 : b + k + a * d = l ^ 2 + 2 * m)
    (h4 : b * k = m ^ 2) (heq : a = d) : b = m ∧ k = m := by
  subst d
  have hl : l = a := by linear_combination -h1 / 2
  subst l
  have hk : k = 2 * m - b := by linear_combination h2
  subst k
  have hb : (b - m) ^ 2 = 0 := by linear_combination -h4
  have hb' : b = m := sub_eq_zero.mp (sq_eq_zero_iff.mp hb)
  exact ⟨hb', by rw [hb']; ring⟩

/-- A quadratic identity known off one linear hyperplane holds everywhere.
The parallelogram identity suffices, so no density theorem is needed. -/
theorem extend_factorization (Q : AssemblyMatrix)
    (f g : AssemblyVector →ₗ[ℂ] ℂ)
    (h : ∀ c, f c ≠ g c → 4 * (c ⬝ᵥ Q.mulVec c) = f c * g c)
    (v : AssemblyVector) (hv : f v ≠ g v) :
    ∀ c, 4 * (c ⬝ᵥ Q.mulVec c) = f c * g c := by
  intro c
  by_cases hc : f c = g c
  · have hplus := h (c + v) (by simpa only [map_add, hc, ne_eq, add_right_inj,
        add_left_inj] using hv)
    have hminus := h (c - v) (by simpa only [map_sub, hc, ne_eq, sub_right_inj,
        sub_left_inj] using hv)
    have hpar : (c + v) ⬝ᵥ Q.mulVec (c + v) + (c - v) ⬝ᵥ Q.mulVec (c - v) =
        2 * (c ⬝ᵥ Q.mulVec c) + 2 * (v ⬝ᵥ Q.mulVec v) := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_sub, add_dotProduct,
        sub_dotProduct, dotProduct_add, dotProduct_sub]
      ring
    simp only [map_add] at hplus
    simp only [map_sub] at hminus
    linear_combination hplus / 2 + hminus / 2 - h v hv - 2 * hpar
  · exact h c hc

/-- A product of two linear forms has symmetric matrix rank at most two.
The proof constructs a factorization through a two-dimensional space. -/
theorem factorization_rank_le_two (Q : AssemblyMatrix) (hQ : Q.transpose = Q)
    (f g : AssemblyVector →ₗ[ℂ] ℂ)
    (h : ∀ c, 4 * (c ⬝ᵥ Q.mulVec c) = f c * g c) : Q.rank ≤ 2 := by
  have hpolar (c d : AssemblyVector) :
      8 * (d ⬝ᵥ Q.mulVec c) = f c * g d + f d * g c := by
    have hcd := h (c + d)
    simp only [map_add] at hcd
    linear_combination hcd - h c - h d - 4 * quadBlock_quadratic_polar Q hQ c d
  let A : Matrix (Fin 4) (Fin 2) ℂ := fun i k ↦
    if k = 0 then f (Pi.single i 1) / 8 else g (Pi.single i 1) / 8
  let B : Matrix (Fin 2) (Fin 4) ℂ := fun k j ↦
    if k = 0 then g (Pi.single j 1) else f (Pi.single j 1)
  have hfactor : Q = A * B := by
    ext i j
    have he := hpolar (Pi.single j 1) (Pi.single i 1)
    simp only [single_dotProduct, one_mul, Matrix.mulVec_single_one,
      Matrix.col_apply] at he
    change Q i j = ∑ k : Fin 2, A i k * B k j
    simp only [Fin.sum_univ_two, A, B]
    norm_num
    linear_combination he / 8
  rw [hfactor]
  exact (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_width A)

theorem block_coefficients (P Z : AssemblyVector →ₗ[ℂ] Step3Matrix2)
    (Q : AssemblyMatrix) (hQ : Q.transpose = Q) (e : AssemblyVector)
    (hPe : P e = 1) (hZe : Z e = 1) (hnorm : e ⬝ᵥ Q.mulVec e = 1)
    (hprod : ∀ c, (P c).det * (Z c).det = (c ⬝ᵥ Q.mulVec c) ^ 2)
    (c : AssemblyVector) :
    (P c).trace + (Z c).trace = 2 * (2 * (c ⬝ᵥ Q.mulVec e)) ∧
      (P c).det + (Z c).det + (P c).trace * (Z c).trace =
        (2 * (c ⬝ᵥ Q.mulVec e)) ^ 2 + 2 * (c ⬝ᵥ Q.mulVec c) ∧
      (P c).trace * (Z c).det + (P c).det * (Z c).trace =
        2 * (2 * (c ⬝ᵥ Q.mulVec e)) * (c ⬝ᵥ Q.mulVec c) ∧
      (P c).det * (Z c).det = (c ⬝ᵥ Q.mulVec c) ^ 2 := by
  apply quartic_coefficients
  intro t
  have ht := hprod (e + t • c)
  simpa only [map_add, map_smul, hPe, hZe, det_line,
    quadratic_line Q hQ, hnorm] using ht

/-- The rank-three case excludes the alternative in which both determinant
forms have a repeated linear factor. -/
theorem normalized (P Z : AssemblyVector →ₗ[ℂ] Step3Matrix2)
    (Q : AssemblyMatrix) (hQ : Q.transpose = Q) (hrank : Q.rank = 3)
    (e : AssemblyVector) (hPe : P e = 1) (hZe : Z e = 1)
    (hnorm : e ⬝ᵥ Q.mulVec e = 1)
    (hprod : ∀ c, (P c).det * (Z c).det = (c ⬝ᵥ Q.mulVec c) ^ 2) :
    ∀ c, (P c).det = c ⬝ᵥ Q.mulVec c ∧ (Z c).det = c ⬝ᵥ Q.mulVec c := by
  have hcoeff := block_coefficients P Z Q hQ e hPe hZe hnorm hprod
  have htrace (v : AssemblyVector) : (P v).trace = (Z v).trace := by
    by_contra hv
    let f : AssemblyVector →ₗ[ℂ] ℂ := (Matrix.traceLinearMap (Fin 2) ℂ ℂ).comp P
    let g : AssemblyVector →ₗ[ℂ] ℂ := (Matrix.traceLinearMap (Fin 2) ℂ ℂ).comp Z
    have hlocal : ∀ c, f c ≠ g c → 4 * (c ⬝ᵥ Q.mulVec c) = f c * g c := by
      intro c hc
      obtain ⟨h1, h2, h3, h4⟩ := hcoeff c
      exact unequal_linear_coefficients _ _ _ _ _ _ h1 h2 h3 h4 hc
    have hr := factorization_rank_le_two Q hQ f g (extend_factorization Q f g hlocal v hv)
    rw [hrank] at hr
    omega
  intro c
  obtain ⟨h1, h2, _, h4⟩ := hcoeff c
  exact equal_linear_coefficients _ _ _ _ _ _ h1 h2 h4 (htrace c)

theorem mul_eq_div (s a : ℂ) (hs : s ^ 2 = 1) (hs0 : s ≠ 0) :
    s * a = a / s := by
  apply (eq_div_iff hs0).2
  linear_combination a * hs

end QuadDeterminants

/-- The two diagonal-block determinants are the rank-three quadratic,
normalized at the coefficient vector representing the identity. The product
identity itself proves that the normalizing denominator is nonzero. -/
theorem quadDeterminants_normalized (P Z : AssemblyVector →ₗ[ℂ] Step3Matrix2)
    (Q : AssemblyMatrix) (hQ : Q.transpose = Q) (hrank : Q.rank = 3)
    (e : AssemblyVector) (hPe : P e = 1) (hZe : Z e = 1)
    (hprod : ∀ c, (P c).det * (Z c).det = (c ⬝ᵥ Q.mulVec c) ^ 2) :
    ∀ c, (P c).det = (c ⬝ᵥ Q.mulVec c) / (e ⬝ᵥ Q.mulVec e) ∧
      (Z c).det = (c ⬝ᵥ Q.mulVec c) / (e ⬝ᵥ Q.mulVec e) := by
  let s : ℂ := e ⬝ᵥ Q.mulVec e
  have hs : s ^ 2 = 1 := by
    simpa only [s, hPe, hZe, Matrix.det_one, one_mul] using (hprod e).symm
  have hs0 : s ≠ 0 := by
    intro hz
    simp [hz] at hs
  let R : AssemblyMatrix := s • Q
  have hRQ : R.transpose = R := by
    simp only [R, Matrix.transpose_smul, hQ]
  have hRrank : R.rank = 3 := by
    change (s • Q).rank = 3
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors Q (mem_nonZeroDivisors_of_ne_zero hs0)]
    exact hrank
  have hRe : e ⬝ᵥ R.mulVec e = 1 := by
    change e ⬝ᵥ (s • Q).mulVec e = 1
    rw [Matrix.smul_mulVec, dotProduct_smul]
    change s * s = 1
    simpa only [pow_two] using hs
  have hprodR : ∀ c, (P c).det * (Z c).det = (c ⬝ᵥ R.mulVec c) ^ 2 := by
    intro c
    rw [hprod]
    change (c ⬝ᵥ Q.mulVec c) ^ 2 = (c ⬝ᵥ (s • Q).mulVec c) ^ 2
    rw [Matrix.smul_mulVec, dotProduct_smul]
    change (c ⬝ᵥ Q.mulVec c) ^ 2 = (s * (c ⬝ᵥ Q.mulVec c)) ^ 2
    rw [mul_pow, hs, one_mul]
  have hn := QuadDeterminants.normalized P Z R hRQ hRrank e hPe hZe hRe hprodR
  intro c
  have hscale : c ⬝ᵥ R.mulVec c = (c ⬝ᵥ Q.mulVec c) / (e ⬝ᵥ Q.mulVec e) := by
    change c ⬝ᵥ (s • Q).mulVec c = (c ⬝ᵥ Q.mulVec c) / s
    rw [Matrix.smul_mulVec, dotProduct_smul]
    exact QuadDeterminants.mul_eq_div s (c ⬝ᵥ Q.mulVec c) hs hs0
  exact ⟨(hn c).1.trans hscale, (hn c).2.trans hscale⟩

end Maxrank444
