module

public import Maxrank444.Foundations.TensorRank
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

/-!
# The exterior-algebra tensor has rank eight

The integer certificate is Suite 1 of `references/OMR2026/verify.py`. The lower-bound
argument follows Lemmas 4.1 and 4.2 of `references/OMR2026/PROOF.md`, with no
restriction on the characteristic of the field.
-/

@[expose] public section

namespace Maxrank444

open scoped Matrix

def exteriorTensorZ : Tensor3 ℤ 4 4 4 :=
  ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1],
    !![0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0],
    !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
    !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1; 0, 0, 0, 0]]

/-- The tensor with slices `I₄`, `E₀₂ + E₁₃`, `E₀₃`, and `E₀₁ - E₂₃`. -/
def exteriorTensor (K : Type*) [Ring K] : Tensor3 K 4 4 4 :=
  fun k i j ↦ (exteriorTensorZ k i j : K)

private def exteriorU : Fin 8 → Fin 4 → ℤ :=
  ![![0, 1, -1, 0], ![1, -1, 1, 0], ![-1, 1, 0, 0], ![1, 0, 0, 0],
    ![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1], ![1, 0, 0, 0]]

private def exteriorV : Fin 8 → Fin 4 → ℤ :=
  ![![0, 0, 1, 1], ![0, 0, 1, 0], ![0, 1, 1, 0], ![0, 1, 0, 0],
    ![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 1]]

private def exteriorW : Fin 8 → Fin 4 → ℤ :=
  ![![0, 1, 0, 0], ![1, 1, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 1],
    ![0, 1, 0, -1], ![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0]]

private theorem exterior_certificate : ∀ k i j,
    exteriorTensorZ k i j = ∑ l : Fin 8, exteriorU l i * exteriorV l j * exteriorW l k := by
  -- Supply the nested finite decision procedures explicitly; `rfl` checks the integer certificate.
  let inner (k i : Fin 4) : Decidable (∀ j,
      exteriorTensorZ k i j = ∑ l : Fin 8, exteriorU l i * exteriorV l j * exteriorW l k) :=
    inferInstance
  let middle (k : Fin 4) : Decidable (∀ i j,
      exteriorTensorZ k i j = ∑ l : Fin 8, exteriorU l i * exteriorV l j * exteriorW l k) :=
    inferInstance
  exact of_decide_eq_true rfl

/-- The eight signed integer simple tensors give an exact decomposition over every field. -/
theorem exteriorTensor_hasRankLe_eight {K : Type*} [Field K] :
    HasRankLe (exteriorTensor K) 8 := by
  refine ⟨fun l i ↦ (exteriorU l i : K), fun l j ↦ (exteriorV l j : K),
    fun l k ↦ (exteriorW l k : K), ?_⟩
  intro k i j
  simpa only [exteriorTensor, Int.cast_sum, Int.cast_mul] using
    congrArg (fun z : ℤ ↦ (z : K)) (exterior_certificate k i j)

private theorem substitute_last_slice {K : Type*} [Field K] {m n p r : ℕ}
    {T : Tensor3 K m n (p + 1)} (hne : T (Fin.last p) ≠ 0)
    (h : HasRankLe T (r + 1)) :
    ∃ a : Fin p → K,
      HasRankLe (fun k ↦ T k.castSucc + a k • T (Fin.last p)) r := by
  classical
  obtain ⟨u, v, w, hT⟩ := h
  have hw : ∃ l, w l (Fin.last p) ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hne
    ext i j
    simp [hT, hn]
  obtain ⟨l, hl⟩ := hw
  let a : Fin p → K := fun k ↦ -w l k.castSucc / w l (Fin.last p)
  have ha (k : Fin p) : w l k.castSucc + a k * w l (Fin.last p) = 0 := by
    dsimp [a]
    field_simp
    ring
  refine ⟨a, fun t ↦ u (l.succAbove t), fun t ↦ v (l.succAbove t),
    fun t k ↦ w (l.succAbove t) k.castSucc + a k * w (l.succAbove t) (Fin.last p), ?_⟩
  intro k i j
  change T k.castSucc i j + a k * T (Fin.last p) i j = _
  rw [hT, hT, Finset.mul_sum, ← Finset.sum_add_distrib]
  have heq : ∀ t, u t i * v t j * w t k.castSucc +
      a k * (u t i * v t j * w t (Fin.last p)) =
      u t i * v t j * (w t k.castSucc + a k * w t (Fin.last p)) := by
    intro t
    ring
  simp_rw [heq]
  rw [Fin.sum_univ_succAbove _ l, ha, mul_zero, zero_add]

private theorem two_slice_substitution {K : Type*} [Field K] {m n r : ℕ}
    {T : Tensor3 K m n 4} (h3 : T 3 ≠ 0)
    (h23 : ∀ a : K, T 2 + a • T 3 ≠ 0) (h : HasRankLe T (r + 2)) :
    ∃ a₁ a₂ b₁ b₂ : K,
      HasRankLe ![T 0 + a₁ • T 2 + b₁ • T 3, T 1 + a₂ • T 2 + b₂ • T 3] r := by
  obtain ⟨a, ha⟩ := substitute_last_slice (r := r + 1) h3 h
  obtain ⟨b, hb⟩ := substitute_last_slice (r := r) (h23 (a 2)) ha
  refine ⟨b 0, b 1, a 0 + b 0 * a 2, a 1 + b 1 * a 2, ?_⟩
  convert hb using 1
  ext k i j
  fin_cases k <;> simp [smul_add, add_smul, mul_smul] <;> ring

/-- Lemma 4.1: two independent slices can be eliminated at the cost of two simple tensors. -/
theorem hasRankLe_two_slice_substitution {K : Type*} [Field K] {m n r : ℕ}
    {T : Tensor3 K m n 4} (hi : LinearIndependent K ![T 2, T 3]) (h : HasRankLe T r) :
    ∃ a₁ a₂ b₁ b₂ : K,
      HasRankLe ![T 0 + a₁ • T 2 + b₁ • T 3, T 1 + a₂ • T 2 + b₂ • T 3] (r - 2) := by
  obtain ⟨h3, hi⟩ := linearIndependent_fin2.mp hi
  change T 3 ≠ 0 at h3
  have h23 (a : K) : T 2 + a • T 3 ≠ 0 := by
    intro he
    apply hi (-a)
    change (-a) • T 3 = T 2
    simpa only [neg_smul] using (eq_neg_of_add_eq_zero_left he).symm
  cases r with
  | zero =>
    obtain ⟨u, v, w, ht⟩ := h
    exact (h3 (by ext i j; simpa using ht 3 i j)).elim
  | succ r =>
    cases r with
    | zero =>
      obtain ⟨a, u, v, w, ht⟩ := substitute_last_slice (r := 0) h3 h
      exact (h23 (a 2) (by ext i j; simpa using ht 2 i j)).elim
    | succ r =>
      simpa using two_slice_substitution (r := r) h3 h23 h

private theorem exists_basis_omit {K : Type*} [Field K] {n : ℕ}
    (v : Fin (n + 1) → Fin n → K)
    (hspan : ⊤ ≤ Submodule.span K (Set.range v)) :
    ∃ q : Fin (n + 1), ∃ b : Module.Basis (Fin n) K (Fin n → K),
      ∀ i, b i = v (q.succAbove i) := by
  classical
  obtain ⟨ι, f, hf, hsp, hli⟩ := exists_linearIndependent' K v
  let : Fintype ι := Fintype.ofInjective f hf
  let b := Module.Basis.mk hli (hsp ▸ hspan)
  have hc : Fintype.card ι = n := by
    simpa using (Module.finrank_eq_card_basis b).symm
  have hn : ¬ Function.Surjective f := by
    intro hs
    have := Fintype.card_le_of_surjective f hs
    simp only [Fintype.card_fin, hc] at this
    omega
  obtain ⟨q, hq⟩ : ∃ q, ∀ i, f i ≠ q := by
    simpa only [Function.Surjective, not_forall, not_exists] using hn
  have hs : ⊤ ≤ Submodule.span K (Set.range (fun i ↦ v (q.succAbove i))) := by
    apply le_trans (hsp ▸ hspan)
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (hq i)
    exact ⟨j, congrArg v hj⟩
  refine ⟨q, basisOfTopLeSpanOfCardEqFinrank _ hs (by simp), ?_⟩
  intro i
  simp

private theorem rankOne_of_ker {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (F : V →ₗ[K] V) (φ : V →ₗ[K] K) (h : ∀ z, φ z = 0 → F z = 0) :
    ∃ v : V, ∃ ψ : V → K, ∀ z, F z = ψ z • v := by
  classical
  by_cases hφ : ∀ z, φ z = 0
  · exact ⟨0, fun _ ↦ 0, fun z ↦ by simp [h z (hφ z)]⟩
  · obtain ⟨t, ht⟩ : ∃ t, φ t ≠ 0 := by simpa only [not_forall] using hφ
    refine ⟨F t, fun z ↦ φ z / φ t, fun z ↦ ?_⟩
    have hz : φ (z - (φ z / φ t) • t) = 0 := by simp [ht]
    have hh := h _ hz
    simpa only [map_sub, map_smul, sub_eq_zero] using hh

private theorem squareZero_perturbation_rankOne {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (F G : V →ₗ[K] V) (φ : V →ₗ[K] K) (u : V)
    (hF : ∀ z, F (F z) = 0) (hG : ∀ z, G (G z) = 0 → G z = 0)
    (hFG : ∀ z, F z = G z + φ z • u) :
    ∃ v : V, ∃ ψ : V → K, ∀ z, F z = ψ z • v := by
  classical
  -- A vector annihilated by both φ and φ ∘ F would otherwise give a Jordan chain for G.
  have kill (z : V) (hz : φ z = 0) (hfz : φ (F z) = 0) : F z = 0 := by
    have hg : G z = F z := by simpa [hz] using (hFG z).symm
    have hgf : G (F z) = 0 := by simpa [hfz, hF] using (hFG (F z)).symm
    rw [← hg]
    exact hG z (by rw [hg]; exact hgf)
  by_cases hφ : ∀ z, φ (F z) = 0
  · exact rankOne_of_ker F φ (fun z hz ↦ kill z hz (hφ z))
  · obtain ⟨t, ht⟩ : ∃ t, φ (F t) ≠ 0 := by simpa only [not_forall] using hφ
    refine ⟨F t, fun z ↦ φ (F z) / φ (F t), fun z ↦ ?_⟩
    let a := φ (F z) / φ (F t)
    let c := (φ z - a * φ t) / φ (F t)
    have hz : φ (z - a • t - c • F t) = 0 := by
      simp only [map_sub, map_smul, smul_eq_mul]
      dsimp [c]
      field_simp
      ring
    have hfz : φ (F (z - a • t - c • F t)) = 0 := by
      simp only [map_sub, map_smul, hF, map_zero, smul_eq_mul, mul_zero, sub_zero]
      dsimp [a]
      field_simp
      ring
    have hh := kill _ hz hfz
    simpa only [map_sub, map_smul, hF, smul_zero, sub_zero, sub_eq_zero] using hh

private theorem identity_decomposition_perturbation {K : Type*} [Field K] {n : ℕ}
    (u : Fin (n + 1) → Fin n → K) (v : Fin (n + 1) → (Fin n → K) →ₗ[K] K)
    (c d : Fin (n + 1) → K) (F : (Fin n → K) →ₗ[K] (Fin n → K))
    (hI : ∀ z, z = ∑ l, (c l * v l z) • u l)
    (hF : ∀ z, F z = ∑ l, (d l * v l z) • u l) :
    ∃ G : (Fin n → K) →ₗ[K] (Fin n → K),
      ∃ φ : (Fin n → K) →ₗ[K] K, ∃ t : Fin n → K,
        (∀ z, G (G z) = 0 → G z = 0) ∧ (∀ z, F z = G z + φ z • t) := by
  classical
  have hs : ⊤ ≤ Submodule.span K (Set.range (fun l ↦ c l • u l)) := by
    intro z _
    rw [hI z]
    apply Submodule.sum_mem
    intro l _
    simpa only [smul_smul, mul_comm] using
      Submodule.smul_mem (Submodule.span K (Set.range (fun l ↦ c l • u l))) (v l z)
        (Submodule.subset_span (Set.mem_range_self l))
  obtain ⟨q, b, hb⟩ := exists_basis_omit (fun l ↦ c l • u l) hs
  have hc (i : Fin n) : c (q.succAbove i) ≠ 0 := by
    intro he
    have := b.ne_zero i
    rw [hb i, he, zero_smul] at this
    exact this rfl
  -- Diagonalize on a basis selected from the identity slice; the omitted term is rank one.
  let μ : Fin n → K := fun i ↦ d (q.succAbove i) / c (q.succAbove i)
  let D : (Fin n → K) →ₗ[K] (Fin n → K) :=
    LinearMap.pi (fun i ↦ μ i • LinearMap.proj i)
  let G : (Fin n → K) →ₗ[K] (Fin n → K) :=
    b.equivFun.symm.toLinearMap.comp (D.comp b.equivFun.toLinearMap)
  have hcoord (z : Fin n → K) (i : Fin n) :
      b.equivFun (G z) i = μ i * b.equivFun z i := by
    change b.equivFun (b.equivFun.symm (D (b.equivFun z))) i = _
    rw [b.equivFun.apply_symm_apply]
    rfl
  have hGb (i : Fin n) : G (b i) = μ i • b i := by
    apply b.equivFun.injective
    ext j
    by_cases hij : i = j <;> simp [hcoord, Module.Basis.equivFun_self, hij]
  have hGker (z : Fin n → K) (hz : G (G z) = 0) : G z = 0 := by
    apply b.equivFun.injective
    ext i
    have hi := congrArg (fun x ↦ b.equivFun x i) hz
    simp only [hcoord, map_zero, Pi.zero_apply] at hi ⊢
    by_cases hm : μ i = 0
    · simp [hm]
    · exact (mul_eq_zero.mp hi).resolve_left hm
  have hid (z : Fin n → K) :
      z = (∑ i, v (q.succAbove i) z • b i) + (c q * v q z) • u q := by
    calc
      z = ∑ l, (c l * v l z) • u l := hI z
      _ = _ := by
        rw [Fin.sum_univ_succAbove _ q, add_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [hb i, smul_smul, mul_comm]
  have hFd (z : Fin n → K) :
      F z = (∑ i, v (q.succAbove i) z • (μ i • b i)) +
        (d q * v q z) • u q := by
    rw [hF z, Fin.sum_univ_succAbove _ q, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hb i, smul_smul, smul_smul]
    congr 1
    dsimp [μ]
    field_simp [hc]
  refine ⟨G, v q, d q • u q - c q • G (u q), hGker, fun z ↦ ?_⟩
  have hg : G z = (∑ i, v (q.succAbove i) z • (μ i • b i)) +
      (c q * v q z) • G (u q) := by
    conv_lhs => rw [hid z]
    simp only [map_add, map_sum, map_smul, hGb]
  rw [hFd, hg, smul_sub, smul_smul, smul_smul]
  simp only [mul_comm (v q z)]
  abel

/-- A square-zero matrix with a nonzero two-by-two minor gives a pencil of rank at least six.
This is Lemma 4.2, stated using the minor rather than a separate matrix-rank convention. -/
theorem squareZero_pencil_not_hasRankLe_five {K : Type*} [Field K]
    (N : Matrix (Fin 4) (Fin 4) K) (hN : N * N = 0)
    (hminor : ∃ i j k l, N i k * N j l - N i l * N j k ≠ 0) :
    ¬ HasRankLe ![(1 : Matrix (Fin 4) (Fin 4) K), N] 5 := by
  classical
  rintro ⟨u, v, w, hT⟩
  let φ : Fin 5 → (Fin 4 → K) →ₗ[K] K :=
    fun l ↦ ∑ j, v l j • LinearMap.proj j
  have hφ (l : Fin 5) (z : Fin 4 → K) : φ l z = ∑ j, v l j * z j := by
    simp [φ]
  have hact (k : Fin 2) (z : Fin 4 → K) :
      (![1, N] k) *ᵥ z = ∑ l : Fin 5, (w l k * φ l z) • u l := by
    ext i
    simp only [Matrix.mulVec, dotProduct, hT, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, hφ, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro j _
    ring
  obtain ⟨G, ψ, t, hG, hFG⟩ := identity_decomposition_perturbation u φ
    (fun l ↦ w l 0) (fun l ↦ w l 1) N.mulVecLin
    (fun z ↦ by simpa using hact 0 z) (fun z ↦ by simpa using hact 1 z)
  have hsquare (z : Fin 4 → K) : N.mulVecLin (N.mulVecLin z) = 0 := by
    change N *ᵥ (N *ᵥ z) = 0
    rw [Matrix.mulVec_mulVec, hN, Matrix.zero_mulVec]
  obtain ⟨a, b, hab⟩ := squareZero_perturbation_rankOne N.mulVecLin G ψ t hsquare hG hFG
  obtain ⟨i, j, k, l, hm⟩ := hminor
  have hcol (s : Fin 4) (t : Fin 4) :
      N s t = b (Pi.single t 1) * a s := by
    have he := congrFun (hab (Pi.single t 1)) s
    simpa [Matrix.mulVec_single] using he
  apply hm
  rw [hcol i k, hcol j l, hcol i l, hcol j k]
  ring

private def exteriorNormalizer {K : Type*} [Ring K] (a b : K) :
    Matrix (Fin 4) (Fin 4) K :=
  !![1, -b, 0, -a; 0, 1, 0, 0; 0, 0, 1, b; 0, 0, 0, 1]

private def exteriorNilpotent {K : Type*} [Ring K] (a b : K) :
    Matrix (Fin 4) (Fin 4) K :=
  !![0, b, 1, a; 0, 0, 0, 1; 0, 0, 0, -b; 0, 0, 0, 0]

private theorem exterior_normalization {K : Type*} [CommRing K] (a₁ a₂ b₁ b₂ : K) :
    (fun k ↦ exteriorNormalizer a₁ b₁ *
      ![exteriorTensor K 0 + a₁ • exteriorTensor K 2 + b₁ • exteriorTensor K 3,
        exteriorTensor K 1 + a₂ • exteriorTensor K 2 + b₂ • exteriorTensor K 3] k) =
      ![(1 : Matrix (Fin 4) (Fin 4) K), exteriorNilpotent (a₂ - b₁) b₂] := by
  simp only [funext_iff, ← Matrix.ext_iff, Fin.forall_fin_succ, Fin.forall_fin_zero]
  simp [exteriorTensor, exteriorTensorZ,
    exteriorNormalizer, exteriorNilpotent, Matrix.mul_apply, Fin.sum_univ_succ]
  ring

private theorem exteriorNilpotent_square {K : Type*} [Ring K] (a b : K) :
    exteriorNilpotent a b * exteriorNilpotent a b = 0 := by
  simp only [← Matrix.ext_iff, Fin.forall_fin_succ, Fin.forall_fin_zero]
  simp [exteriorNilpotent, Matrix.mul_apply,
    Fin.sum_univ_succ]

/-- Two substitutions reduce a putative seven-term decomposition to a forbidden pencil. -/
theorem exteriorTensor_not_hasRankLe_seven {K : Type*} [Field K] :
    ¬ HasRankLe (exteriorTensor K) 7 := by
  intro h
  have h3 : exteriorTensor K 3 ≠ 0 := by
    intro he
    have he' := congrArg (fun A ↦ A 0 1) he
    simp [exteriorTensor, exteriorTensorZ] at he'
  have h23 (a : K) : exteriorTensor K 2 + a • exteriorTensor K 3 ≠ 0 := by
    intro he
    have he' := congrArg (fun A ↦ A 0 3) he
    simp [exteriorTensor, exteriorTensorZ] at he'
  obtain ⟨a₁, a₂, b₁, b₂, hab⟩ := two_slice_substitution (r := 5) h3 h23 h
  have hn := hasRankLe_mul_left (exteriorNormalizer a₁ b₁) hab
  rw [exterior_normalization] at hn
  apply squareZero_pencil_not_hasRankLe_five _ (exteriorNilpotent_square _ _) ?_ hn
  exact ⟨0, 1, 2, 3, by simp [exteriorNilpotent]⟩

/-- An explicit complex tensor whose rank is greater than seven. -/
theorem exists_tensor_not_rank_le_seven_complex :
    ∃ T : Tensor3 ℂ 4 4 4, ¬ HasRankLe T 7 :=
  ⟨exteriorTensor ℂ, exteriorTensor_not_hasRankLe_seven⟩

end Maxrank444
