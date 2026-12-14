module

public import Maxrank444.Real.RealInvariantPlaneNonprop
public import Maxrank444.Real.RealPencilRank5Complete
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Basis.Prod

namespace Maxrank444.Real

open Matrix

private abbrev V := Fin 4 → ℝ
private abbrev V₂ := Fin 2 → ℝ
private abbrev R₂ := Matrix (Fin 2) (Fin 2) ℝ
private abbrev R₄ := Matrix (Fin 4) (Fin 4) ℝ

private theorem square_zero_shift_eigen (C : R₄) (μ ν : ℝ) (x : V)
    (hx : x ≠ 0) (hμ : (C - μ • 1) * (C - μ • 1) = 0)
    (hν : (C - ν • 1) *ᵥ x = 0) : ν = μ := by
  have he : (C - μ • 1) *ᵥ x = (ν - μ) • x := by
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      sub_eq_zero] at hν
    simp [Matrix.sub_mulVec, Matrix.smul_mulVec, hν, sub_smul]
  have hz : (ν - μ) ^ 2 • x = 0 := by
    calc
      (ν - μ) ^ 2 • x = (C - μ • 1) *ᵥ ((C - μ • 1) *ᵥ x) := by
        rw [he, Matrix.mulVec_smul, he, smul_smul, pow_two]
      _ = 0 := by rw [Matrix.mulVec_mulVec, hμ, Matrix.zero_mulVec]
  exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp (smul_eq_zero.mp hz |>.resolve_right hx))

private def top : V₂ →ₗ[ℝ] V where
  toFun x := ![x 0, x 1, 0, 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' r x := by ext i; fin_cases i <;> simp

private theorem top_injective : Function.Injective top := by
  intro x y h
  ext i
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 1

private theorem top_finrank : Module.finrank ℝ (LinearMap.range top) = 2 := by
  simpa using (LinearEquiv.ofInjective top top_injective).finrank_eq.symm

private theorem exceptional_family_obstruction
    (a : Fin 3 → V₂) (f : Fin 3 → V) (G C : R₄) (hG : IsUnit G.det)
    (hspan : ∀ v : V₂, ∃ d : Fin 3 → ℝ,
      (∀ j, f j = 0 → d j = 0) ∧ top v = ∑ j, d j • top (a j))
    (hC : IsExceptionalMatrix C)
    (hall : ∀ (j : Fin 3) (τ : ℝ), IsExceptionalMatrix
      (C + τ • Matrix.of (fun i k ↦ (G⁻¹ *ᵥ top (a j)) i * f j k))) :
    ∃ μ : ℝ, ∀ x : V, ((G * (C - μ • 1)) *ᵥ x) 2 = 0 ∧
      ((G * (C - μ • 1)) *ᵥ x) 3 = 0 := by
  have hex : ∃ j, a j ≠ 0 ∧ f j ≠ 0 := by
    by_contra! hn
    obtain ⟨d, hd, he⟩ := hspan ![1, 0]
    have hz : ∑ j, d j • top (a j) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      by_cases ha : a j = 0
      · simp [ha]
      · simp [hd j (hn j ha)]
    have := congrFun (he.trans hz) 0
    norm_num [top] at this
  have hnonzero (j) (ha : a j ≠ 0) : G⁻¹ *ᵥ top (a j) ≠ 0 := by
    intro hz
    have ht := congrArg (fun x ↦ G *ᵥ x) hz
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hG, Matrix.one_mulVec,
      Matrix.mulVec_zero] at ht
    exact ha (top_injective (by simpa using ht))
  obtain ⟨j₀, ha₀, hf₀⟩ := hex
  obtain ⟨μ, hμ, hn, _⟩ := exceptional_rankOne_perturbation_eigen C _ _
    (hnonzero j₀ ha₀) hf₀ hC (hall j₀)
  let D := C - μ • (1 : R₄)
  have hker (j) (ha : a j ≠ 0) (hf : f j ≠ 0) :
      D *ᵥ (G⁻¹ *ᵥ top (a j)) = 0 := by
    obtain ⟨ν, _, _, hν⟩ := exceptional_rankOne_perturbation_eigen C _ _
      (hnonzero j ha) hf hC (hall j)
    have he := square_zero_shift_eigen C μ ν _ (hnonzero j ha) hμ hν
    simpa [he] using hν
  let E := (LinearMap.range top).map G⁻¹.toLin'
  have hle : E ≤ LinearMap.ker D.toLin' := by
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    obtain ⟨d, hd, he⟩ := hspan v
    change D *ᵥ (G⁻¹ *ᵥ top v) = 0
    rw [he, Matrix.mulVec_sum, Matrix.mulVec_sum]
    apply Finset.sum_eq_zero
    intro j _
    by_cases ha : a j = 0
    · simp [ha]
    by_cases hf : f j = 0
    · simp [hd j hf]
    · rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hker j ha hf, smul_zero]
  have hdim : Module.finrank ℝ E = 2 := by
    exact ((LinearEquiv.ofInjectiveEndo G⁻¹.toLin'
      (Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_nonsing_inv_det G hG)))).finrank_map_eq
      (LinearMap.range top)).trans top_finrank
  obtain ⟨hrk, _, hk⟩ := square_zero_not_rankOne_range_eq_ker D hμ hn
  have heq : E = LinearMap.ker D.toLin' :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  refine ⟨μ, fun x ↦ ?_⟩
  have hm : D *ᵥ x ∈ E := heq.symm ▸ hrk ▸ LinearMap.mem_range_self D.toLin' x
  obtain ⟨_, ⟨v, rfl⟩, hv⟩ := hm
  have hv' := congrArg (fun w ↦ G *ᵥ w) hv
  simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv G hG, Matrix.one_mulVec] at hv'
  change ((G * D) *ᵥ x) 2 = 0 ∧ ((G * D) *ᵥ x) 3 = 0
  rw [← hv']
  exact ⟨rfl, rfl⟩

private theorem functional_entries (φ : R₂ →ₗ[ℝ] ℝ) (X : R₂) :
    φ X = ∑ i, ∑ j, X i j * φ (Matrix.single i j 1) := by
  have he : X = ∑ i, ∑ j, X i j • Matrix.single i j 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.single, Matrix.sum_apply]
  conv_lhs => rw [he]
  simp only [map_sum, map_smul, smul_eq_mul]

private theorem kernel_three_of_pivot (φ : R₂ →ₗ[ℝ] ℝ)
    (ha : φ (Matrix.single 0 0 1) ≠ 0) :
    ∃ a b : Fin 3 → V₂, ∀ X : R₂, φ X = 0 →
      ∃ d : Fin 3 → ℝ, X = ∑ j, d j • vecMulVec (a j) (b j) := by
  let A := φ (Matrix.single 0 0 1)
  let B := φ (Matrix.single 0 1 1)
  let C := φ (Matrix.single 1 0 1)
  let D := φ (Matrix.single 1 1 1)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, A * r + B ≠ 0 := by
    by_cases hb : B = 0
    · exact ⟨1, by simpa [hb, A] using ha⟩
    · exact ⟨0, by simpa using hb⟩
  let q := -(C * r + D) / (A * r + B)
  refine ⟨![![-C / A, 1], ![1, 0], ![q, 1]],
    ![![1, 0], ![-B / A, 1], ![r, 1]], fun X hX ↦ ?_⟩
  have hh : A * X 0 0 + B * X 0 1 + C * X 1 0 + D * X 1 1 = 0 := by
    rw [functional_entries] at hX
    simpa [Fin.sum_univ_two, A, B, C, D, mul_comm, add_assoc] using hX
  refine ⟨![X 1 0 - r * X 1 1, X 0 1 - q * X 1 1, X 1 1], ?_⟩
  have hq : (A * r + B) * q = -(C * r + D) := by
    dsimp [q]
    exact mul_div_cancel₀ _ hr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, vecMulVec]
  · field_simp [show A ≠ 0 from ha]
    linear_combination hh - X 1 1 * hq
  · ring
  · ring

private def permute (p q : Fin 2 ≃ Fin 2) : R₂ →ₗ[ℝ] R₂ where
  toFun X := X.submatrix p q
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] private theorem permute_apply (p q : Fin 2 ≃ Fin 2) (X : R₂) :
    permute p q X = X.submatrix p q := rfl

private theorem kernel_three (φ : R₂ →ₗ[ℝ] ℝ) (hφ : φ ≠ 0) :
    ∃ a b : Fin 3 → V₂, ∀ X : R₂, φ X = 0 →
      ∃ d : Fin 3 → ℝ, X = ∑ j, d j • vecMulVec (a j) (b j) := by
  classical
  obtain ⟨i, j, hij⟩ : ∃ i j, φ (Matrix.single i j 1) ≠ 0 := by
    by_contra! hn
    apply hφ
    ext X
    simp [functional_entries, hn]
  let p := Equiv.swap (0 : Fin 2) i
  let q := Equiv.swap (0 : Fin 2) j
  let ψ := φ.comp (permute p q)
  have hp : permute p q (Matrix.single 0 0 1) = Matrix.single i j 1 := by
    fin_cases i <;> fin_cases j <;> ext r c <;> fin_cases r <;> fin_cases c <;>
      norm_num [permute, Matrix.single, p, q, Equiv.swap_apply_def]
  obtain ⟨a, b, hab⟩ := kernel_three_of_pivot ψ (by
    change φ (permute p q _) ≠ 0
    rwa [hp])
  refine ⟨fun l ↦ a l ∘ p, fun l ↦ b l ∘ q, fun X hX ↦ ?_⟩
  have hinv (X : R₂) : permute p q (permute p q X) = X := by
    ext r c
    simp [permute_apply, p, q, Matrix.submatrix_apply]
  have hz : ψ (permute p q X) = 0 := by
    change φ (permute p q (permute p q X)) = 0
    rwa [hinv]
  obtain ⟨d, hd⟩ := hab (permute p q X) hz
  refine ⟨d, ?_⟩
  have he := congrArg (permute p q) hd
  rw [hinv, map_sum] at he
  rw [he]
  congr 1

private theorem exists_three_rankOne_span_of_finrank_le_three
    (W : Submodule ℝ R₂) (hW : Module.finrank ℝ W ≤ 3) :
    ∃ a b : Fin 3 → V₂, ∀ X ∈ W,
      ∃ d : Fin 3 → ℝ, X = ∑ j, d j • vecMulVec (a j) (b j) := by
  have hn : W < ⊤ := lt_top_iff_ne_top.mpr (by
    intro he
    rw [he, finrank_top] at hW
    norm_num [Module.finrank_matrix] at hW)
  obtain ⟨φ, hφ, hker⟩ := W.exists_le_ker_of_lt_top hn
  obtain ⟨a, b, hab⟩ := kernel_three φ hφ
  exact ⟨a, b, fun X hX ↦ hab X (hker hX)⟩

private def residual (B : Tensor3 ℝ 4 4 2) (a : Fin 3 → V₂) (f : Fin 3 → V)
    (ℓ : Fin 3 → V₂) : Tensor3 ℝ 4 4 2 :=
  fun m ↦ B m - ∑ j, ℓ j m • vecMulVec (top (a j)) (f j)

private theorem pencil_unmix (B : Tensor3 ℝ 4 4 2) (s t s' t' : ℝ)
    (hΔ : s * t' - t * s' ≠ 0)
    (h : HasRankLe (![s • B 0 + t • B 1, s' • B 0 + t' • B 1] :
      Tensor3 ℝ 4 4 2) 5) : HasRankLe B 5 := by
  have hr := hasRankLe_slice_map
    (!![t' / (s * t' - t * s'), -t / (s * t' - t * s');
      -s' / (s * t' - t * s'), s / (s * t' - t * s')]) h
  convert hr using 1
  ext k i j
  rw [Fin.sum_univ_two]
  fin_cases k
  · change B 0 i j = (t' / (s * t' - t * s')) * (s * B 0 i j + t * B 1 i j) +
      (-t / (s * t' - t * s')) * (s' * B 0 i j + t' * B 1 i j)
    calc
      B 0 i j = (s * t' - t * s') * (s * t' - t * s')⁻¹ * B 0 i j := by
        rw [mul_inv_cancel₀ hΔ, one_mul]
      _ = _ := by ring
  · change B 1 i j = (-s' / (s * t' - t * s')) * (s * B 0 i j + t * B 1 i j) +
      (s / (s * t' - t * s')) * (s' * B 0 i j + t' * B 1 i j)
    calc
      B 1 i j = (s * t' - t * s') * (s * t' - t * s')⁻¹ * B 1 i j := by
        rw [mul_inv_cancel₀ hΔ, one_mul]
      _ = _ := by ring

private theorem residual_rank_five
    (B : Tensor3 ℝ 4 4 2) (a : Fin 3 → V₂) (f : Fin 3 → V) (e : V)
    (hspan : ∀ v : V₂, ∃ d : Fin 3 → ℝ,
      (∀ j, f j = 0 → d j = 0) ∧ top v = ∑ j, d j • top (a j))
    (hb : ∀ m : Fin 2, (B m *ᵥ e) 2 = (if m = 0 then 1 else 0) ∧
      (B m *ᵥ e) 3 = (if m = 1 then 1 else 0)) :
    ∃ ℓ : Fin 3 → V₂, HasRankLe (residual B a f ℓ) 5 := by
  classical
  by_contra! hn
  have hbad : ¬ (∀ s t s' t' : ℝ,
      IsUnit (s • B 0 + t • B 1).det → s * t' - t * s' ≠ 0 →
      ¬ IsExceptionalMatrix ((s • B 0 + t • B 1)⁻¹ * (s' • B 0 + t' • B 1))) := by
    intro h
    apply hn 0
    convert real_pencil_rank_le_five (B 0) (B 1) h using 1
    ext m i k
    fin_cases m <;> simp [residual]
  push Not at hbad
  obtain ⟨s, t, s', t', hG, hΔ, hC⟩ := hbad
  let G := s • B 0 + t • B 1
  let H := s' • B 0 + t' • B 1
  let C := G⁻¹ * H
  have hall (j : Fin 3) (τ : ℝ) : IsExceptionalMatrix
      (C + τ • Matrix.of (fun i k ↦ (G⁻¹ *ᵥ top (a j)) i * f j k)) := by
    by_contra hnon
    let Δ := s * t' - t * s'
    let ℓ : Fin 3 → V₂ := Pi.single j ![τ * t * Δ⁻¹, -τ * s * Δ⁻¹]
    let R := vecMulVec (top (a j)) (f j)
    have hr (m : Fin 2) : residual B a f ℓ m = B m - ℓ j m • R := by
      simp [residual, ℓ, R, Pi.single_apply, ite_apply, ite_smul]
    have hzero : s * ℓ j 0 + t * ℓ j 1 = 0 := by simp [ℓ]; ring
    have hone : s' * ℓ j 0 + t' * ℓ j 1 = -τ := by
      calc
        s' * ℓ j 0 + t' * ℓ j 1 = -τ * (Δ * Δ⁻¹) := by simp [ℓ, Δ]; ring
        _ = -τ := by rw [mul_inv_cancel₀ hΔ, mul_one]
    have hcomb (v w : ℝ) : v • residual B a f ℓ 0 + w • residual B a f ℓ 1 =
        v • B 0 + w • B 1 - (v * ℓ j 0 + w * ℓ j 1) • R := by
      rw [hr, hr]
      module
    have hg : s • residual B a f ℓ 0 + t • residual B a f ℓ 1 = G := by
      rw [hcomb, hzero, zero_smul, sub_zero]
    have hh : s' • residual B a f ℓ 0 + t' • residual B a f ℓ 1 = H + τ • R := by
      rw [hcomb, hone, neg_smul, sub_neg_eq_add]
    have hc : ¬ IsExceptionalMatrix (G⁻¹ * (H + τ • R)) := by
      rw [Matrix.mul_add, Matrix.mul_smul, show R = vecMulVec (top (a j)) (f j) from rfl,
        Matrix.mul_vecMulVec]
      exact hnon
    apply hn ℓ
    apply pencil_unmix _ s t s' t' hΔ
    rw [hg, hh]
    exact real_pencil_rank_le_five_of_unit G (H + τ • R) hG hc
  obtain ⟨μ, hμ⟩ := exceptional_family_obstruction a f G C hG hspan hC hall
  have he : G * (C - μ • 1) = H - μ • G := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
    change G * (G⁻¹ * H) - μ • G = H - μ • G
    rw [Matrix.mul_nonsing_inv_cancel_left G H hG]
  obtain ⟨h₂, h₃⟩ := hμ e
  rw [he] at h₂ h₃
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, G, H,
    (hb 0).1, (hb 0).2, (hb 1).1, (hb 1).2] at h₂ h₃
  norm_num at h₂ h₃
  apply hΔ
  rw [show s' = μ * s by linarith, show t' = μ * t by linarith]
  ring

private def rightPencil (Y Z : V →ₗ[ℝ] R₂) : Tensor3 ℝ 4 4 2 :=
  fun m i k ↦ ![Y (Pi.single k 1) 0 m, Y (Pi.single k 1) 1 m,
    Z (Pi.single k 1) 0 m, Z (Pi.single k 1) 1 m] i

private theorem residual_lift
    (P Y Z : V →ₗ[ℝ] R₂) (a b : Fin 3 → V₂) (f : Fin 3 → V)
    (hf : ∀ k, P (Pi.single k 1) = ∑ j, f j k • vecMulVec (a j) (b j))
    (ℓ : Fin 3 → V₂) (hr : HasRankLe (residual (rightPencil Y Z) a f ℓ) 5) :
    HasRankLe (fun k ↦ doubletBlocks (P (Pi.single k 1))
      (Y (Pi.single k 1)) 0 (Z (Pi.single k 1))) 8 := by
  obtain ⟨u, v, w, hr⟩ := hr
  have hp (k : Fin 4) (i j : Fin 2) : P (Pi.single k 1) i j =
      ∑ l, a l i * b l j * f l k := by
    simpa [Matrix.sum_apply, Matrix.smul_apply, vecMulVec, mul_comm, mul_left_comm] using
      congrArg (fun M : R₂ ↦ M i j) (hf k)
  have ht (k : Fin 4) (i : Fin 4) (m : Fin 2) :
      rightPencil Y Z m i k = (∑ l, top (a l) i * ℓ l m * f l k) +
        ∑ l, u l i * w l m * v l k := by
    have h := hr m i k
    simp only [residual, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
      vecMulVec, Matrix.of_apply, smul_eq_mul] at h
    rw [sub_eq_iff_eq_add] at h
    simpa [mul_comm, mul_left_comm, add_comm] using h
  refine ⟨(fun l ↦ Fin.addCases (fun j : Fin 3 ↦ top (a j)) u l),
    (fun l ↦ Fin.addCases (fun j : Fin 3 ↦ ![b j 0, b j 1, ℓ j 0, ℓ j 1])
      (fun j : Fin 5 ↦ ![0, 0, w j 0, w j 1]) l),
    (fun l ↦ Fin.addCases f v l), ?_⟩
  intro k i j
  change _ = ∑ l : Fin (3 + 5), _
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]
  fin_cases i <;> fin_cases j <;>
    simp only [doubletBlocks, top, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.zero_apply,
      zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  all_goals first
    | rfl
    | exact hp k _ _
    | simpa [rightPencil, top] using ht k 0 0
    | simpa [rightPencil, top] using ht k 0 1
    | simpa [rightPencil, top] using ht k 1 0
    | simpa [rightPencil, top] using ht k 1 1
    | simpa [rightPencil, top] using ht k 2 0
    | simpa [rightPencil, top] using ht k 2 1
    | simpa [rightPencil, top] using ht k 3 0
    | simpa [rightPencil, top] using ht k 3 1

private theorem coordinate_sum (L : V →ₗ[ℝ] R₂) (x : V) :
    L x = ∑ k, x k • L (Pi.single k 1) := by
  have he : x = ∑ k, x k • Pi.single k 1 := by
    ext i
    simp [Pi.single_apply]
  conv_lhs => rw [he]
  simp only [map_sum, map_smul]

/-- Case E.1: an upper-left block with image dimension at most three. -/
public theorem real_low_dim_top_block_rank_le_eight
    (P Y Z : (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (e : Fin 4 → ℝ) (hP : P e = 1) (hZ : Z e = 1)
    (hdim : Module.finrank ℝ (LinearMap.range P) ≤ 3) :
    HasRankLe (fun k ↦ doubletBlocks (P (Pi.single k 1))
      (Y (Pi.single k 1)) 0 (Z (Pi.single k 1))) 8 := by
  classical
  obtain ⟨a, b, hab⟩ := exists_three_rankOne_span_of_finrank_le_three (LinearMap.range P) hdim
  choose d hd using fun k : Fin 4 ↦ hab (P (Pi.single k 1)) ⟨Pi.single k 1, rfl⟩
  let f : Fin 3 → V := fun j k ↦ d k j
  have hspan (v : V₂) : ∃ c : Fin 3 → ℝ,
      (∀ j, f j = 0 → c j = 0) ∧ top v = ∑ j, c j • top (a j) := by
    refine ⟨fun j ↦ ∑ k, e k * (f j k * (b j ⬝ᵥ v)), ?_, ?_⟩
    · intro j hj
      simp [hj]
    · have hv : v = P e *ᵥ v := by rw [hP, Matrix.one_mulVec]
      rw [coordinate_sum P e] at hv
      simp only [hd, Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
        op_smul_eq_smul, Finset.smul_sum, smul_smul] at hv
      rw [Finset.sum_comm] at hv
      have ht := congrArg top hv
      simpa only [map_sum, map_smul, Finset.sum_smul, mul_assoc, f] using ht
  have hb (m : Fin 2) : (rightPencil Y Z m *ᵥ e) 2 = (if m = 0 then 1 else 0) ∧
      (rightPencil Y Z m *ᵥ e) 3 = (if m = 1 then 1 else 0) := by
    have he := coordinate_sum Z e
    rw [hZ] at he
    have h0 := congrArg (fun M : R₂ ↦ M 0 m) he
    have h1 := congrArg (fun M : R₂ ↦ M 1 m) he
    fin_cases m <;> constructor <;> first
      | simpa [rightPencil, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply,
          mul_comm] using h0.symm
      | simpa [rightPencil, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply,
          mul_comm] using h1.symm
  obtain ⟨ℓ, hℓ⟩ := residual_rank_five (rightPencil Y Z) a f e hspan hb
  exact residual_lift P Y Z a b f hd ℓ hℓ

private theorem full_block_bijective (L : V →ₗ[ℝ] R₂)
    (hL : Module.finrank ℝ (LinearMap.range L) = 4) : Function.Bijective L := by
  have hs : Function.Surjective L := LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_matrix] using hL))
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by norm_num [Module.finrank_pi, Module.finrank_matrix])).mpr hs, hs⟩

private theorem normalized_blocks_rank (P Y Z : V →ₗ[ℝ] R₂)
    (e : V) (hP : P e = 1) (hZ : Z e = 1) :
    HasRankLe (fun k ↦ doubletBlocks (P (Pi.single k 1))
      (Y (Pi.single k 1)) 0 (Z (Pi.single k 1))) 8 := by
  have hd (L : V →ₗ[ℝ] R₂) : Module.finrank ℝ (LinearMap.range L) ≤ 4 := by
    simpa [Module.finrank_matrix] using Submodule.finrank_le (LinearMap.range L)
  by_cases hp : Module.finrank ℝ (LinearMap.range P) = 4
  · by_cases hz : Module.finrank ℝ (LinearMap.range Z) = 4
    · exact real_both_blocks_iso_rank_le_eight
        (LinearEquiv.ofBijective P (full_block_bijective P hp))
        (LinearEquiv.ofBijective Z (full_block_bijective Z hz)) Y e hP hZ
    · let t := Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ
      have hzt : Module.finrank ℝ (LinearMap.range (t.toLinearMap.comp Z)) ≤ 3 := by
        rw [LinearMap.range_comp, t.finrank_map_eq]
        exact Nat.le_of_lt_succ (lt_of_le_of_ne (hd Z) hz)
      have hr := real_low_dim_top_block_rank_le_eight (t.toLinearMap.comp Z)
        (t.toLinearMap.comp Y) (t.toLinearMap.comp P) e
        (by change (Z e)ᵀ = 1; rw [hZ, Matrix.transpose_one])
        (by change (P e)ᵀ = 1; rw [hP, Matrix.transpose_one]) hzt
      let J : R₄ := doubletBlocks 0 1 1 0
      have hh := hasRankLe_mul_right J (hasRankLe_mul_left J (hasRankLe_transpose hr))
      convert hh using 1
      ext k i j
      fin_cases i <;> fin_cases j <;>
        simp [J, doubletBlocks, t, Matrix.mul_apply, Fin.sum_univ_four,
          Matrix.transpose_apply, Function.swap_def]
      all_goals rfl
  · apply real_low_dim_top_block_rank_le_eight P Y Z e hP hZ
    exact Nat.le_of_lt_succ (lt_of_le_of_ne (hd P) hp)

private theorem plane_basis (P : Submodule ℝ V) (hP : Module.finrank ℝ P = 2) :
    ∃ b : Module.Basis (Fin 4) ℝ V,
      (∀ j : Fin 2, b (Fin.castAdd 2 j) ∈ P) ∧
      ∀ v ∈ P, ∀ i : Fin 2, b.repr v (Fin.natAdd 2 i) = 0 := by
  classical
  obtain ⟨Q, hQ⟩ := P.exists_isCompl
  have hdim : Module.finrank ℝ Q = 2 := by
    have he := Submodule.finrank_add_eq_of_isCompl hQ
    simp only [hP, Module.finrank_pi, Fintype.card_fin] at he
    omega
  let bp := Module.finBasisOfFinrankEq ℝ P hP
  let bq := Module.finBasisOfFinrankEq ℝ Q hdim
  let E := P.prodEquivOfIsCompl Q hQ
  let b := ((bp.prod bq).map E).reindex (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)
  refine ⟨b, ?_, ?_⟩
  · intro j
    have he : b (Fin.castAdd 2 j) = (bp j).val := by
      dsimp only [b]
      rw [Module.Basis.reindex_apply, finSumFinEquiv_symm_apply_castAdd,
        Module.Basis.map_apply, Module.Basis.prod_apply]
      simp [E, Submodule.coe_prodEquivOfIsCompl']
    rw [he]
    exact (bp j).property
  · intro v hv i
    change (bp.prod bq).repr (E.symm v) (finSumFinEquiv.symm (Fin.natAdd 2 i)) = 0
    rw [finSumFinEquiv_symm_apply_natAdd, Module.Basis.prod_repr_inr]
    have he : (E.symm v).2 = 0 :=
      (Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero P Q hQ).mpr hv
    rw [he, map_zero, Finsupp.zero_apply]

private def corner (r c : Fin 2 → Fin 4) : R₄ →ₗ[ℝ] R₂ where
  toFun M := M.submatrix r c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] private theorem corner_apply (r c : Fin 2 → Fin 4) (M : R₄) :
    corner r c M = M.submatrix r c := rfl

private def sliceSum (A : Fin 4 → R₄) : V →ₗ[ℝ] R₄ where
  toFun x := ∑ k, x k • A k
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.smul_sum, smul_smul]

@[simp] private theorem sliceSum_apply (A : Fin 4 → R₄) (x : V) :
    sliceSum A x = ∑ k, x k • A k := rfl

@[simp] private theorem sliceSum_single (A : Fin 4 → R₄) (k : Fin 4) :
    sliceSum A (Pi.single k 1) = A k := by
  simp [sliceSum, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, ite_smul]

private theorem corner_blocks (M : R₄)
    (h : ∀ i j : Fin 2, M (Fin.natAdd 2 i) (Fin.castAdd 2 j) = 0) :
    doubletBlocks (M.submatrix (Fin.castAdd 2) (Fin.castAdd 2))
      (M.submatrix (Fin.castAdd 2) (Fin.natAdd 2)) 0
      (M.submatrix (Fin.natAdd 2) (Fin.natAdd 2)) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [doubletBlocks, Matrix.submatrix_apply, Matrix.zero_apply]
  all_goals first | rfl | exact (h 0 0).symm | exact (h 0 1).symm |
    exact (h 1 0).symm | exact (h 1 1).symm

private theorem triangular_slices_rank (A : Fin 4 → R₄) (c : V)
    (hA : ∑ k, c k • A k = 1)
    (hlow : ∀ k (i j : Fin 2), A k (Fin.natAdd 2 i) (Fin.castAdd 2 j) = 0) :
    HasRankLe A 8 := by
  let L := sliceSum A
  let P := (corner (Fin.castAdd 2) (Fin.castAdd 2)).comp L
  let Y := (corner (Fin.castAdd 2) (Fin.natAdd 2)).comp L
  let Z := (corner (Fin.natAdd 2) (Fin.natAdd 2)).comp L
  have hp : P c = 1 := by
    simp only [P, LinearMap.comp_apply, L, sliceSum_apply, hA, corner_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hz : Z c = 1 := by
    simp only [Z, LinearMap.comp_apply, L, sliceSum_apply, hA, corner_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hblock (k : Fin 4) : doubletBlocks (P (Pi.single k 1)) (Y (Pi.single k 1))
      0 (Z (Pi.single k 1)) = A k := by
    simp only [P, Y, Z, LinearMap.comp_apply, L, sliceSum_single]
    exact corner_blocks (A k) (hlow k)
  have hh := normalized_blocks_rank P Y Z c hp hz
  simpa only [hblock] using hh

/-- Astra I §E: the complete real invariant-plane bound. -/
public theorem real_invariant_plane_rank_le_eight : RealInvariantPlaneBound := by
  classical
  intro U hinv hplane
  obtain ⟨c, W, hG, hW, hnorm, hstable⟩ := real_invariant_plane_normalization U hinv hplane
  let G := ∑ k, c k • U k
  have hGdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  obtain ⟨b, hbt, hbr⟩ := plane_basis W hW
  let F : R₄ ≃ₗ[ℝ] R₄ := Matrix.toLin'.trans (LinearMap.toMatrix b b)
  let A : Fin 4 → R₄ := fun k ↦ F (G⁻¹ * U k)
  have hlow (k : Fin 4) (i j : Fin 2) : A k (Fin.natAdd 2 i) (Fin.castAdd 2 j) = 0 := by
    change LinearMap.toMatrix b b (G⁻¹ * U k).toLin' _ _ = 0
    rw [LinearMap.toMatrix_apply]
    exact hbr _ (hstable k _ (hbt j)) i
  have hA : ∑ k, c k • A k = 1 := by
    calc
      ∑ k, c k • A k = F (∑ k, c k • (G⁻¹ * U k)) := by
        simp only [map_sum, map_smul, A]
      _ = 1 := by rw [hnorm]; simp [F, Matrix.toLin'_one]
  have hr := triangular_slices_rank A c hA hlow
  let b₀ := Pi.basisFun ℝ (Fin 4)
  have hrec (k : Fin 4) : b₀.toMatrix b * A k * b.toMatrix b₀ = G⁻¹ * U k := by
    change b₀.toMatrix b * LinearMap.toMatrix b b (G⁻¹ * U k).toLin' * b.toMatrix b₀ = _
    rw [basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
    exact LinearMap.toMatrix'_toLin' _
  have ht := hasRankLe_mul_left G
    (hasRankLe_mul_right (b.toMatrix b₀) (hasRankLe_mul_left (b₀.toMatrix b) hr))
  convert ht using 1
  funext k
  rw [hrec, Matrix.mul_nonsing_inv_cancel_left G (U k) hGdet]

/-- The unconditional universal real tensor-rank bound for four complex 2×2 slices. -/
public theorem m2c_universal_rank_le_eight
    (T : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :
    HasRankLe (fun k ↦ realify₂ (T k)) 8 :=
  m2c_universal_rank_le_eight_of_invPlane real_invariant_plane_rank_le_eight T

end Maxrank444.Real
