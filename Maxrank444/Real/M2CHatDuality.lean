module

public import Maxrank444.Real.M2CDivisionRank8
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Sqrt

/-!
# Hat duality in the ordered Hamilton basis

The complex coordinates are interleaved. The change to Hamilton coordinates is
`C₀`, so hat coordinates of a complex matrix always mean `hat (Xquaternion X)`.
All spanning bounds below refer to real tensor rank.
-/

@[expose] public section

namespace Maxrank444.Real

open Matrix

/-- Synthesis in the sixteen left/right Hamilton multiplication matrices. -/
noncomputable def unhat (H : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ∑ h, ∑ k, H h k • (L (e h) * R (e k))

/-- Frobenius analysis, with the squared basis length four. -/
noncomputable def hat (X : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun h k => (∑ i, ∑ j, X i j * (L (e h) * R (e k)) i j) / 4

set_option maxHeartbeats 2000000 in
/-- Analysis after synthesis is the identity. -/
theorem hat_unhat (H : Matrix (Fin 4) (Fin 4) ℝ) : hat (unhat H) = H := by
  ext h k
  fin_cases h <;> fin_cases k <;>
    simp [hat, unhat, L, R, e, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

set_option maxHeartbeats 2000000 in
/-- Synthesis after analysis is the identity. -/
theorem unhat_hat (X : Matrix (Fin 4) (Fin 4) ℝ) : unhat (hat X) = X := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hat, unhat, L, R, e, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- The Hamilton multiplication matrices have Frobenius Gram matrix `4 I`. -/
theorem hat_basis_gram (h k a b : Fin 4) :
    (∑ i, ∑ j, (L (e h) * R (e k)) i j * (L (e a) * R (e b)) i j) =
      if h = a ∧ k = b then 4 else 0 := by
  have hb : unhat (fun i j => if i = h ∧ j = k then 1 else 0) =
      L (e h) * R (e k) := by simp [unhat, ite_and, ite_smul]
  have ht := congrArg (fun M => M a b)
    (hat_unhat (fun i j => if i = h ∧ j = k then 1 else 0))
  rw [hb] at ht
  change (∑ i, ∑ j, _) / 4 = _ at ht
  by_cases hh : h = a ∧ k = b
  · rcases hh with ⟨rfl, rfl⟩
    simp at ht ⊢
    linarith
  · have hh' : ¬ (a = h ∧ b = k) := fun hx => hh ⟨hx.1.symm, hx.2.symm⟩
    simp [hh, hh'] at ht ⊢
    linarith

/-- The linear equivalence between matrices and their hat coordinates. -/
noncomputable def hatEquiv :
    Matrix (Fin 4) (Fin 4) ℝ ≃ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℝ where
  toFun := hat
  invFun := unhat
  left_inv := unhat_hat
  right_inv := hat_unhat
  map_add' X Y := by
    ext h k
    simp [hat, add_mul, Finset.sum_add_distrib, add_div]
  map_smul' c X := by
    ext h k
    simp [hat, mul_assoc, ← Finset.mul_sum, mul_div_assoc]

/-- Interleaved realification of a complex two by two matrix. -/
def realify₂ (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(X 0 0).re, -(X 0 0).im, (X 0 1).re, -(X 0 1).im;
     (X 0 0).im, (X 0 0).re, (X 0 1).im, (X 0 1).re;
     (X 1 0).re, -(X 1 0).im, (X 1 1).re, -(X 1 1).im;
     (X 1 0).im, (X 1 0).re, (X 1 1).im, (X 1 1).re]

/-- Conversion from `(1,i,j,-k)` to the Hamilton basis. -/
def C₀ : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1, 1, 1, -1]

/-- The four complex quaternion coefficients, without implicit sign choices. -/
noncomputable def quaternionCoeffs (X : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℂ :=
  ![(X 0 0 + X 1 1) / 2, (X 0 0 - X 1 1) / (2 * Complex.I),
    (X 1 0 - X 0 1) / 2, Complex.I * (X 0 1 + X 1 0) / 2]

/-- The complex quaternion basis, expressed as complex matrices. -/
def sigma (h : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; 0, 1], !![Complex.I, 0; 0, -Complex.I],
    !![0, -1; 1, 0], !![0, -Complex.I; -Complex.I, 0]] h

/-- A complex matrix acting on Hamilton coordinates. -/
noncomputable def Xquaternion (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  unhat (fun h => ![(quaternionCoeffs X h).re, (quaternionCoeffs X h).im, 0, 0])

/-- Exact complex basis expansion. -/
theorem quaternionCoeffs_expansion (X : Matrix (Fin 2) (Fin 2) ℂ) :
    X = ∑ h, quaternionCoeffs X h • sigma h := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [quaternionCoeffs, sigma, Fin.sum_univ_four, Complex.div_re, Complex.div_im] <;> ring

set_option maxHeartbeats 2000000 in
/-- Ordinary realification and the Hamilton action differ by `C₀`. -/
theorem Xquaternion_eq_realify₂ (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Xquaternion X = C₀ * realify₂ X * C₀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Xquaternion, quaternionCoeffs, unhat, realify₂, C₀, L, R, e,
      Matrix.mul_apply, Fin.sum_univ_four, Complex.div_re, Complex.div_im] <;> ring

/-- The four exact hat rows of a complex matrix in Hamilton coordinates. -/
theorem hat_Xquaternion (X : Matrix (Fin 2) (Fin 2) ℂ) :
    hat (Xquaternion X) =
      fun h => ![(quaternionCoeffs X h).re, (quaternionCoeffs X h).im, 0, 0] :=
  hat_unhat _

/-- Hamilton conjugation, whose determinant fixes the sign in hat duality. -/
def hatReflection : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1, -1, -1, -1]

private theorem reflection_properties :
    hatReflectionᵀ = hatReflection ∧ hatReflection * hatReflection = 1 ∧
      hatReflection.det = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [hatReflection]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [hatReflection, Matrix.mul_apply, Fin.sum_univ_four]
  · norm_num [hatReflection, Matrix.det_diagonal, Fin.prod_univ_succ]

set_option maxHeartbeats 2000000 in
private theorem hat_outer (u v : Fin 4 → ℝ) :
    hat (vecMulVec u v) = (1 / 4 : ℝ) •
      (hatReflection * (L (hatReflection *ᵥ v) * R u)ᵀ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hat, vecMulVec, L, R, e, hatReflection, Matrix.mul_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

private theorem action_gram (a b : Fin 4 → ℝ) :
    (L a * R b) * (L a * R b)ᵀ = ((∑ i, a i ^ 2) * (∑ i, b i ^ 2)) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [L, R, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private theorem action_det (a b : Fin 4 → ℝ) :
    (L a * R b).det = ((∑ i, a i ^ 2) * (∑ i, b i ^ 2)) ^ 2 := by
  have dl : (L a).det = (∑ i, a i ^ 2) ^ 2 := by
    rw [Matrix.det_succ_row_zero]
    norm_num [L, Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]
    ring
  have dr : (R b).det = (∑ i, b i ^ 2) ^ 2 := by
    rw [Matrix.det_succ_row_zero]
    norm_num [R, Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]
    ring
  rw [Matrix.det_mul, dl, dr, mul_pow]

private theorem sum_sq_pos (a : Fin 4 → ℝ) (ha : a ≠ 0) : 0 < ∑ i, a i ^ 2 := by
  apply lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => sq_nonneg (a i)))
  intro hz
  apply ha
  ext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (a j))).mp hz.symm i
    (Finset.mem_univ i)
  simpa using hi

private theorem negOrthogonal_rank_one (O : Matrix (Fin 4) (Fin 4) ℝ)
    (ho : Oᵀ * O = 1) (hd : O.det = -1) :
    ∃ u v : Fin 4 → ℝ, unhat O = vecMulVec u v := by
  obtain ⟨hf, hff, hfd⟩ := reflection_properties
  have hoo : O * Oᵀ = 1 := mul_eq_one_comm.mp ho
  have hg : (Oᵀ * hatReflection)ᵀ * (Oᵀ * hatReflection) = 1 := by
    simp only [transpose_mul, transpose_transpose, hf, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc O Oᵀ, hoo, one_mul, hff]
  have hgd : (Oᵀ * hatReflection).det = 1 := by
    rw [Matrix.det_mul, Matrix.det_transpose, hd, hfd]
    norm_num
  obtain ⟨a, b, _, _, hab⟩ := so_four_quaternion_factorization _ hg hgd
  have he : hatReflection * (L a * R b)ᵀ = O := by
    rw [hab, transpose_mul, transpose_transpose, hf, ← Matrix.mul_assoc, hff, one_mul]
  refine ⟨(4 : ℝ) • b, hatReflection *ᵥ a, ?_⟩
  apply hatEquiv.injective
  change hat (unhat O) = hat (vecMulVec ((4 : ℝ) • b) (hatReflection *ᵥ a))
  rw [hat_unhat, Matrix.smul_vecMulVec]
  change O = hatEquiv ((4 : ℝ) • vecMulVec b (hatReflection *ᵥ a))
  rw [map_smul]
  change O = (4 : ℝ) • hat (vecMulVec b (hatReflection *ᵥ a))
  rw [hat_outer, mulVec_mulVec, hff, one_mulVec, he, smul_smul]
  norm_num

private theorem outer_hat_negOrthogonal (u v : Fin 4 → ℝ) (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ lam : ℝ, ∃ O : Matrix (Fin 4) (Fin 4) ℝ,
      lam ≠ 0 ∧ Oᵀ * O = 1 ∧ O.det = -1 ∧ hat (vecMulVec u v) = lam • O := by
  obtain ⟨hf, hff, hfd⟩ := reflection_properties
  let a := hatReflection *ᵥ v
  have ha : a ≠ 0 := by
    intro hz
    apply hv
    have he := congrArg (fun x => hatReflection *ᵥ x) hz
    simpa [a, mulVec_mulVec, hff] using he
  let q := (∑ i, a i ^ 2) * (∑ i, u i ^ 2)
  have hq : 0 < q := mul_pos (sum_sq_pos a ha) (sum_sq_pos u hu)
  let n := Real.sqrt q
  have hn : n ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq)
  have hnq : n ^ 2 = q := Real.sq_sqrt hq.le
  let A := hatReflection * (L a * R u)ᵀ
  have hA : Aᵀ * A = q • 1 := by
    simp only [A, transpose_mul, transpose_transpose, hf, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc hatReflection hatReflection, hff, one_mul]
    simpa only [q, transpose_mul, Matrix.mul_assoc] using action_gram a u
  have hAd : A.det = -q ^ 2 := by
    change (hatReflection * (L a * R u)ᵀ).det = _
    rw [Matrix.det_mul, hfd, Matrix.det_transpose, action_det]
    ring
  refine ⟨n / 4, n⁻¹ • A, div_ne_zero hn (by norm_num), ?_, ?_, ?_⟩
  · simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hA, smul_smul]
    have hc : n⁻¹ * (n⁻¹ * q) = 1 := by rw [← hnq]; field_simp [hn]
    rw [hc, one_smul]
  · rw [Matrix.det_smul, Fintype.card_fin, hAd, ← hnq]
    field_simp [hn]
  · rw [hat_outer]
    change (1 / 4 : ℝ) • A = (n / 4) • (n⁻¹ • A)
    rw [smul_smul]
    congr 1
    field_simp [hn]

/-- Hat Duality: nonzero real rank one is the cone over `O⁻(4)`. -/
theorem hat_rankOne_iff_negOrthogonal (X : Matrix (Fin 4) (Fin 4) ℝ) :
    (∃ u v : Fin 4 → ℝ, u ≠ 0 ∧ v ≠ 0 ∧
      X = Matrix.of (fun i j => u i * v j)) ↔
    ∃ (lam : ℝ) (O : Matrix (Fin 4) (Fin 4) ℝ),
      lam ≠ 0 ∧ Oᵀ * O = 1 ∧ O.det = -1 ∧ hat X = lam • O := by
  constructor
  · rintro ⟨u, v, hu, hv, rfl⟩
    exact outer_hat_negOrthogonal u v hu hv
  · rintro ⟨lam, O, hl, ho, hd, hx⟩
    obtain ⟨u, v, huv⟩ := negOrthogonal_rank_one O ho hd
    have he : X = vecMulVec (lam • u) v := by
      apply hatEquiv.injective
      change hat X = hat (vecMulVec (lam • u) v)
      rw [Matrix.smul_vecMulVec, ← huv]
      change hat X = hatEquiv (lam • unhat O)
      rw [map_smul]
      exact hx.trans (congrArg (lam • ·) (hat_unhat O)).symm
    have hn : X ≠ 0 := by
      intro hz
      have hz' : hat X = 0 := by
        change hatEquiv X = 0
        rw [hz, map_zero]
      have hh : lam • O = 0 := hx.symm.trans hz' 
      have hoz : O = 0 := by
        ext i j
        have hij := congrArg (fun M => M i j) hh
        change lam * O i j = 0 at hij
        exact (mul_eq_zero.mp hij).resolve_left hl
      have := congrArg Matrix.det hoz
      simp [hd] at this
    refine ⟨lam • u, v, ?_, ?_, he⟩
    · intro hz; apply hn; simp [he, hz]
    · intro hz; apply hn; simp [he, hz]

/-- A span of negatively oriented orthogonal hats yields a real decomposition. -/
theorem hasRankLe_of_hat_span_negOrthogonal {r : ℕ}
    (T : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (O : Fin r → Matrix (Fin 4) (Fin 4) ℝ)
    (ho : ∀ m, (O m)ᵀ * O m = 1) (hd : ∀ m, (O m).det = -1)
    (ht : ∀ k, hat (T k) ∈ Submodule.span ℝ (Set.range O)) : HasRankLe T r := by
  choose u v huv using fun m => negOrthogonal_rank_one (O m) (ho m) (hd m)
  choose c hc using fun k => (Submodule.mem_span_range_iff_exists_fun ℝ).mp (ht k)
  refine ⟨u, v, fun m k => c k m, ?_⟩
  intro k i j
  have he : T k = ∑ m, c k m • vecMulVec (u m) (v m) := by
    apply hatEquiv.injective
    change hatEquiv (T k) = hatEquiv (∑ m, c k m • vecMulVec (u m) (v m))
    simp only [map_sum, map_smul, ← huv]
    change hat (T k) = ∑ m, c k m • hat (unhat (O m))
    simpa only [hat_unhat] using (hc k).symm
  rw [he]
  simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro m _
  ring

private theorem rank_map (f : Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ]
    Matrix (Fin 4) (Fin 4) ℝ)
    (hf : ∀ u v, ∃ a b : Fin 4 → ℝ, f (vecMulVec u v) = vecMulVec a b)
    {T : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ} {r : ℕ} (ht : HasRankLe T r) :
    HasRankLe (fun k => f (T k)) r := by
  obtain ⟨u, v, w, hw⟩ := ht
  choose a b hab using fun m => hf (u m) (v m)
  refine ⟨a, b, w, ?_⟩
  intro k i j
  have he : T k = ∑ m, w m k • vecMulVec (u m) (v m) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    rw [hw k i j]
    apply Finset.sum_congr rfl
    intro m _
    ring
  change (f (T k)) i j = _
  rw [he, map_sum]
  simp only [map_smul, hab, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro m _
  ring

/-- Left and right operations on hat coordinates as a linear map. -/
noncomputable def hatTransform (P Q : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℝ where
  toFun X := unhat (P * hat X * Q)
  map_add' X Y := by
    change hatEquiv.symm (P * hatEquiv (X + Y) * Q) = _
    rw [map_add, Matrix.mul_add, Matrix.add_mul, map_add]
    rfl
  map_smul' c X := by
    change hatEquiv.symm (P * hatEquiv (c • X) * Q) = _
    rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, map_smul]
    rfl

private theorem orthogonal_product (P Q O : Matrix (Fin 4) (Fin 4) ℝ)
    (hp : Pᵀ * P = 1) (hq : Qᵀ * Q = 1) (ho : Oᵀ * O = 1)
    (hd : P.det * Q.det = 1) (hod : O.det = -1) :
    (P * O * Q)ᵀ * (P * O * Q) = 1 ∧ (P * O * Q).det = -1 := by
  constructor
  · simp only [transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Pᵀ P, hp, one_mul, ← Matrix.mul_assoc Oᵀ O, ho, one_mul, hq]
  · simp only [Matrix.det_mul]
    rw [hod]
    nlinarith [hd]

private theorem rank_transform (P Q : Matrix (Fin 4) (Fin 4) ℝ)
    (hp : Pᵀ * P = 1) (hq : Qᵀ * Q = 1) (hd : P.det * Q.det = 1)
    {T : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ} {r : ℕ} (ht : HasRankLe T r) :
    HasRankLe (fun k => hatTransform P Q (T k)) r := by
  apply rank_map (hatTransform P Q) ?_ ht
  intro u v
  by_cases hu : u = 0
  · exact ⟨0, 0, by simp [hu]⟩
  by_cases hv : v = 0
  · exact ⟨0, 0, by simp [hv]⟩
  obtain ⟨lam, O, hl, ho, hod, he⟩ := outer_hat_negOrthogonal u v hu hv
  obtain ⟨hpo, hpd⟩ := orthogonal_product P Q O hp hq ho hd hod
  obtain ⟨a, b, _, _, hab⟩ := (hat_rankOne_iff_negOrthogonal (unhat (P * hat (vecMulVec u v) * Q))).mpr
    ⟨lam, P * O * Q, hl, hpo, hpd, by
      rw [hat_unhat, he, Matrix.mul_smul, Matrix.smul_mul]⟩
  exact ⟨a, b, hab⟩

/-- Orthogonal left/right hat changes of total positive orientation preserve rank. -/
theorem hat_left_right_orth_preserves_rank (P Q : Matrix (Fin 4) (Fin 4) ℝ)
    (hp : Pᵀ * P = 1) (hq : Qᵀ * Q = 1) (hd : P.det * Q.det = 1)
    (T : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (r : ℕ) :
    HasRankLe (fun k => hatTransform P Q (T k)) r ↔ HasRankLe T r := by
  constructor
  · intro ht
    have hpp : P * Pᵀ = 1 := mul_eq_one_comm.mp hp
    have hqq : Q * Qᵀ = 1 := mul_eq_one_comm.mp hq
    have hr := rank_transform Pᵀ Qᵀ (by simpa using hpp) (by simpa using hqq)
      (by simpa only [Matrix.det_transpose] using hd) ht
    have he : (fun k => hatTransform Pᵀ Qᵀ (hatTransform P Q (T k))) = T := by
      funext k
      change unhat (Pᵀ * hat (unhat (P * hat (T k) * Q)) * Qᵀ) = T k
      rw [hat_unhat]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Pᵀ P, hp, one_mul, hqq,
        Matrix.mul_one, unhat_hat]
    rwa [he] at hr
  · exact rank_transform P Q hp hq hd

/-- The orientation preserving sign change separating the two row blocks. -/
def Γ : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1, 1, -1, -1]

/-- The upper two rows of a hat matrix. -/
def topRows (H : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 2) (Fin 4) ℝ :=
  fun i j => H (i.castAdd 2) j

/-- The lower two rows of a hat matrix. -/
def bottomRows (H : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 2) (Fin 4) ℝ :=
  fun i j => H (i.natAdd 2) j

private theorem gamma_properties : Γᵀ * Γ = 1 ∧ Γ.det = 1 := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Γ, Matrix.mul_apply, Fin.sum_univ_four]
  · norm_num [Γ, Matrix.det_diagonal, Fin.prod_univ_succ]

/-- Independent spans of the upper and lower blocks give eight rank-one terms. -/
theorem hasRankLe_eight_of_hat_doubling
    (T : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (O : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (ho : ∀ m, (O m)ᵀ * O m = 1) (hd : ∀ m, (O m).det = -1)
    (ht : ∀ k, topRows (hat (T k)) ∈
      Submodule.span ℝ (Set.range (fun m => topRows (O m))))
    (hb : ∀ k, bottomRows (hat (T k)) ∈
      Submodule.span ℝ (Set.range (fun m => bottomRows (O m)))) : HasRankLe T 8 := by
  choose a ha using fun k => (Submodule.mem_span_range_iff_exists_fun ℝ).mp (ht k)
  choose b hb' using fun k => (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hb k)
  have hg : ∀ m, (Γ * O m)ᵀ * (Γ * O m) = 1 ∧ (Γ * O m).det = -1 := by
    intro m
    simpa using orthogonal_product Γ 1 (O m) gamma_properties.1 (by simp)
      (ho m) (by simpa using gamma_properties.2) (hd m)
  apply hasRankLe_of_hat_span_negOrthogonal T (Fin.addCases O (fun m => Γ * O m))
  · intro m
    refine Fin.addCases (fun m => ?_) (fun m => ?_) m
    · simpa only [Fin.addCases_left] using ho m
    · simpa only [Fin.addCases_right] using (hg m).1
  · intro m
    refine Fin.addCases (fun m => ?_) (fun m => ?_) m
    · simpa only [Fin.addCases_left] using hd m
    · simpa only [Fin.addCases_right] using (hg m).2
  · intro k
    apply (Submodule.mem_span_range_iff_exists_fun ℝ).mpr
    refine ⟨Fin.addCases (fun m => (a k m + b k m) / 2)
      (fun m => (a k m - b k m) / 2), ?_⟩
    ext i j
    simp only [Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    fin_cases i
    · have he := congrArg (fun M => M 0 j) (ha k)
      simp [topRows, Fin.sum_univ_four] at he
      simp [Γ, Matrix.mul_apply, Fin.sum_univ_four]
      linarith
    · have he := congrArg (fun M => M 1 j) (ha k)
      simp [topRows, Fin.sum_univ_four] at he
      simp [Γ, Matrix.mul_apply, Fin.sum_univ_four]
      linarith
    · have he := congrArg (fun M => M 0 j) (hb' k)
      simp [bottomRows, Fin.sum_univ_four] at he
      simp [Γ, Matrix.mul_apply, Fin.sum_univ_four]
      linarith
    · have he := congrArg (fun M => M 1 j) (hb' k)
      simp [bottomRows, Fin.sum_univ_four] at he
      simp [Γ, Matrix.mul_apply, Fin.sum_univ_four]
      linarith

/-- Product-positive Hadamard signs. -/
def hatHPlus : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, 1, 1; 1, -1, 1, -1; 1, 1, -1, -1; 1, -1, -1, 1]

/-- Product-negative signs, `ones - 2 I`. -/
def hatHMinus : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-1, 1, 1, 1; 1, -1, 1, 1; 1, 1, -1, 1; 1, 1, 1, -1]

private theorem sign_properties (b : Bool) :
    let S := if b then hatHPlus else hatHMinus
    Sᵀ * S = (4 : ℝ) • 1 ∧
      ∀ m, (diagonal (S m))ᵀ * diagonal (S m) = 1 ∧
        (diagonal (S m)).det = if b then 1 else -1 := by
  cases b <;> dsimp <;> constructor
  all_goals first
    | (ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [hatHPlus, hatHMinus, Matrix.mul_apply, Fin.sum_univ_four])
    | (intro m; constructor
       · fin_cases m <;> ext i j <;> fin_cases i <;> fin_cases j <;>
           norm_num [hatHPlus, hatHMinus, Matrix.mul_apply, Fin.sum_univ_four]
       · fin_cases m <;> norm_num [hatHPlus, hatHMinus, Matrix.det_diagonal, Fin.prod_univ_succ])

private theorem frame_sign_cover (F : Matrix (Fin 4) (Fin 4) ℝ) (hf : Fᵀ * F = 1) :
    ∃ O : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ,
      (∀ m, (O m)ᵀ * O m = 1) ∧ (∀ m, (O m).det = -1) ∧
      ∀ d : Fin 4 → ℝ, diagonal d * F ∈ Submodule.span ℝ (Set.range O) := by
  have hd : F.det = -1 ∨ F.det = 1 := by
    have he := congrArg Matrix.det hf
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at he
    rcases mul_self_eq_one_iff.mp he with h | h
    · exact Or.inr h
    · exact Or.inl h
  let b := decide (F.det = -1)
  let S := if b then hatHPlus else hatHMinus
  have hs := sign_properties b
  refine ⟨fun m => diagonal (S m) * F, ?_, ?_, ?_⟩
  · intro m
    simp only [transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _ (diagonal (S m)), (hs.2 m).1, one_mul, hf]
  · intro m
    rw [Matrix.det_mul, (hs.2 m).2]
    rcases hd with hd | hd <;> simp [b, hd]
  · intro d
    apply (Submodule.mem_span_range_iff_exists_fun ℝ).mpr
    refine ⟨fun m => (∑ h, S m h * d h) / 4, ?_⟩
    have he : Sᵀ *ᵥ (S *ᵥ d) = (4 : ℝ) • d := by
      rw [mulVec_mulVec, hs.1, smul_mulVec, one_mulVec]
    ext i j
    have hei := congrFun he i
    change (∑ m, S m i * ∑ h, S m h * d h) = 4 * d i at hei
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul]
    simp only [← mul_assoc]
    rw [← Finset.sum_mul]
    have hc : ∑ m, (∑ h, S m h * d h) / 4 * S m i = d i := by
      calc
        _ = (∑ m, S m i * ∑ h, S m h * d h) / 4 := by
          simp only [Fin.sum_univ_four]
          ring
        _ = d i := by rw [hei]; ring
    rw [hc]

/-- Two arbitrary orthogonal row frames cover at most eight real rank-one terms. -/
theorem hasRankLe_eight_of_two_frames
    (T : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (F G : Matrix (Fin 4) (Fin 4) ℝ) (hf : Fᵀ * F = 1) (hg : Gᵀ * G = 1)
    (ht : ∀ k, ∃ d d' : Fin 4 → ℝ,
      hat (T k) = diagonal d * F + diagonal d' * G) : HasRankLe T 8 := by
  obtain ⟨O, ho, hod, hO⟩ := frame_sign_cover F hf
  obtain ⟨N, hn, hnd, hN⟩ := frame_sign_cover G hg
  apply hasRankLe_of_hat_span_negOrthogonal T (Fin.addCases O N)
  · intro m
    refine Fin.addCases (fun m => ?_) (fun m => ?_) m
    · simpa only [Fin.addCases_left] using ho m
    · simpa only [Fin.addCases_right] using hn m
  · intro m
    refine Fin.addCases (fun m => ?_) (fun m => ?_) m
    · simpa only [Fin.addCases_left] using hod m
    · simpa only [Fin.addCases_right] using hnd m
  · intro k
    obtain ⟨d, d', he⟩ := ht k
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hO d)
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hN d')
    apply (Submodule.mem_span_range_iff_exists_fun ℝ).mpr
    refine ⟨Fin.addCases a b, ?_⟩
    simpa only [Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, ha, hb] using he.symm

end Maxrank444.Real
