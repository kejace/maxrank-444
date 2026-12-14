module

public import Maxrank444.Real.RealInvariantPlaneEqual
import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Full invariant-plane blocks over the reals

Case E.3 is proved by an eight-term lift certificate. Equally spaced nodes
with a variable shift have constant barycentric weights; the shift avoids
the finitely many forbidden roots. An IVT argument supplies the lift
weights. A reciprocal determinant identity establishes invertibility of
both moment matrices.

Independent block frames then cover equal determinant forms and the
normalized proportional branch. Preparatory lemmas for E.2a establish
the resultant identity and hyperplane degeneracy.
-/

namespace Maxrank444.Real

open Matrix Filter Set
open scoped Topology

private abbrev R2 := Matrix (Fin 2) (Fin 2) ℝ

private def rulingVector (z : ℝ) : Fin 2 → ℝ := ![1, z]

private def moment (z w : Fin 4 → ℝ) : R2 :=
  ∑ i, w i • vecMulVec (rulingVector (z i)) (rulingVector (z i))

private theorem moment_apply (z w : Fin 4 → ℝ) (u : Fin 2 → ℝ) (j : Fin 2) :
    (moment z w *ᵥ u) j =
      ∑ i, w i * (rulingVector (z i) ⬝ᵥ u) * rulingVector (z i) j := by
  simp only [moment, Matrix.mulVec, dotProduct, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem moment_isSymm (z w : Fin 4 → ℝ) : (moment z w).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [moment, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    vecMulVec_apply]
  congr 1
  funext k
  ring

private theorem lift_moment (z p q r : Fin 4 → ℝ) (u v : Fin 2 → ℝ)
    (j : Fin 2) :
    (∑ i, (p i * (rulingVector (z i) ⬝ᵥ u) +
      q i * (rulingVector (z i) ⬝ᵥ v)) * r i * rulingVector (z i) j) =
      (moment z (fun i ↦ p i * r i) *ᵥ u) j +
      (moment z (fun i ↦ q i * r i) *ᵥ v) j := by
  rw [moment_apply, moment_apply, ← Finset.sum_add_distrib]
  congr 1
  funext i
  ring

private theorem blocks_frame (A B C D X Y Z : R2) :
    doubletBlocks A 0 0 C * doubletBlocks X Y 0 Z * doubletBlocks B 0 0 D =
      doubletBlocks (A * X * B) (A * Y * D) 0 (C * Z * D) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [doubletBlocks, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]

private theorem lift_assembly
    (X : Fin 4 → R2) (Y : R2 →ₗ[ℝ] R2) (A C : R2)
    (z h α β : Fin 4 → ℝ) (c : R2 → Fin 4 → ℝ)
    (h₀ : ∀ M j, ∑ i, c M i * h i * rulingVector (z i) j = M 0 j)
    (h₁ : ∀ M j, ∑ i, c M i * rulingVector (z i) j = M 1 j)
    (hα : ∀ M j, (A *ᵥ M 0) j +
      ∑ i, c M i * α i * rulingVector (z i) j = Y M 0 j)
    (hβ : ∀ M j, (C *ᵥ M 1) j +
      ∑ i, c M i * β i * rulingVector (z i) j = Y M 1 j) :
    HasRankLe (fun k ↦ doubletBlocks (X k) (Y (X k)) 0 (X k)) 8 := by
  refine ⟨(fun l ↦ Fin.addCases
      (fun m : Fin 4 ↦ Fin.addCases
        (fun _ : Fin 2 ↦ ![1, 0, 0, 0])
        (fun _ : Fin 2 ↦ ![0, 1, 0, 0]) m)
      (fun i : Fin 4 ↦ ![α i, β i, h i, 1]) l),
    (fun l ↦ Fin.addCases
      (fun m : Fin 4 ↦ Fin.addCases
        (fun j : Fin 2 ↦ ![if j = 0 then 1 else 0, if j = 1 then 1 else 0, A 0 j, A 1 j])
        (fun j : Fin 2 ↦ ![if j = 0 then 1 else 0, if j = 1 then 1 else 0, C 0 j, C 1 j]) m)
      (fun i : Fin 4 ↦ ![0, 0, 1, z i]) l),
    (fun l ↦ Fin.addCases
      (fun m : Fin 4 ↦ Fin.addCases
        (fun j : Fin 2 ↦ fun k ↦ X k 0 j)
        (fun j : Fin 2 ↦ fun k ↦ X k 1 j) m)
      (fun i : Fin 4 ↦ fun k ↦ c (X k) i) l), ?_⟩
  intro k i j
  change _ = ∑ l : Fin (4 + 4), _
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]
  rw [show (∑ m : Fin 4, _) = ∑ m : Fin (2 + 2), _ from rfl,
    Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]
  fin_cases i <;> fin_cases j <;>
    simp [doubletBlocks, Fin.sum_univ_two]
  all_goals first
    | simpa [rulingVector, mul_comm, mul_left_comm, mul_assoc] using (h₀ (X k) 0).symm
    | simpa [rulingVector, mul_comm, mul_left_comm, mul_assoc] using (h₀ (X k) 1).symm
    | simpa [rulingVector, mul_comm, mul_left_comm, mul_assoc] using (h₁ (X k) 0).symm
    | simpa [rulingVector, mul_comm, mul_left_comm, mul_assoc] using (h₁ (X k) 1).symm
    | simpa [rulingVector, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Finset.mul_sum, Finset.sum_mul, mul_comm, mul_left_comm, mul_assoc,
        add_comm, add_left_comm, add_assoc] using (hα (X k) 0).symm
    | simpa [rulingVector, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Finset.mul_sum, Finset.sum_mul, mul_comm, mul_left_comm, mul_assoc,
        add_comm, add_left_comm, add_assoc] using (hα (X k) 1).symm
    | simpa [rulingVector, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Finset.mul_sum, Finset.sum_mul, mul_comm, mul_left_comm, mul_assoc,
        add_comm, add_left_comm, add_assoc] using (hβ (X k) 0).symm
    | simpa [rulingVector, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Finset.mul_sum, Finset.sum_mul, mul_comm, mul_left_comm, mul_assoc,
        add_comm, add_left_comm, add_assoc] using (hβ (X k) 1).symm

private theorem resultant_eq_zero_of_common_root
    (a₀ a₁ a₂ b₀ b₁ b₂ r : ℝ)
    (ha : a₀ + 2 * a₁ * r + a₂ * r ^ 2 = 0)
    (hb : b₀ + 2 * b₁ * r + b₂ * r ^ 2 = 0) :
    (a₀ * b₂ - a₂ * b₀) ^ 2 -
      4 * (a₀ * b₁ - a₁ * b₀) * (a₁ * b₂ - a₂ * b₁) = 0 := by
  have ha' : a₀ = -(2 * a₁ * r + a₂ * r ^ 2) := by linarith
  have hb' : b₀ = -(2 * b₁ * r + b₂ * r ^ 2) := by linarith
  rw [ha', hb']
  ring

private def nodes (s : ℝ) : Fin 4 → ℝ := ![s, s + 1, s + 2, s + 3]

private noncomputable def barycentric : Fin 4 → ℝ := ![-1 / 6, 1 / 2, -1 / 2, 1 / 6]

private theorem nodes_injective (s : ℝ) : Function.Injective (nodes s) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [nodes] at hij ⊢

private theorem barycentric_ne_zero (i : Fin 4) : barycentric i ≠ 0 := by
  fin_cases i <;> norm_num [barycentric]

private theorem barycentric_formula (s : ℝ) (i : Fin 4) :
    barycentric i = 1 / ∏ j ∈ Finset.univ.erase i, (nodes s i - nodes s j) := by
  have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  fin_cases i <;> norm_num [barycentric, nodes, huniv, Finset.erase_insert,
    Finset.erase_insert_of_ne, Finset.erase_singleton]

private theorem barycentric_moment_zero (s : ℝ) : moment (nodes s) barycentric = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [moment, nodes, barycentric, rulingVector, Fin.sum_univ_four,
      vecMulVec] <;> ring

private theorem reciprocal_moment_det (s : ℝ) (h : Fin 4 → ℝ)
    (hh : ∀ i, h i ≠ 0) :
    (moment (nodes s) (fun i ↦ barycentric i / h i)).det * (∏ i, h i) =
      (moment (nodes s) (fun i ↦ barycentric i * h i)).det := by
  simp [moment, nodes, barycentric, rulingVector, Fin.sum_univ_four,
    Fin.prod_univ_four, Matrix.det_fin_two, vecMulVec]
  field_simp [hh 0, hh 1, hh 2, hh 3]
  ring

private theorem moment_surjective (s : ℝ) (W : R2) (hW : W.IsSymm) :
    ∃ w : Fin 4 → ℝ, moment (nodes s) w = W := by
  refine ⟨![
    (W 1 1 - (2 * s + 3) * W 0 1 + (s + 1) * (s + 2) * W 0 0) / 2,
    -W 1 1 + (2 * s + 2) * W 0 1 - s * (s + 2) * W 0 0,
    (W 1 1 - (2 * s + 1) * W 0 1 + s * (s + 1) * W 0 0) / 2, 0], ?_⟩
  have hsym : W 1 0 = W 0 1 := hW.apply 0 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [moment, nodes, rulingVector, Fin.sum_univ_four, vecMulVec, hsym] <;> ring

private theorem rank_of_moments
    (X : Fin 4 → R2) (Y : R2 →ₗ[ℝ] R2) (A T S C : R2)
    (hY₀ : ∀ M, Y M 0 = A *ᵥ M 0 + T *ᵥ M 1)
    (hY₁ : ∀ M, Y M 1 = S *ᵥ M 0 + C *ᵥ M 1)
    (z t h α β : Fin 4 → ℝ) (hh : ∀ i, h i ≠ 0)
    (hz : moment z t = 0)
    (hB : IsUnit (moment z (fun i ↦ t i * h i)).det)
    (hD : IsUnit (moment z (fun i ↦ t i / h i)).det)
    (hα : moment z (fun i ↦ t i / h i * α i) =
      T * moment z (fun i ↦ t i / h i))
    (hβ : moment z (fun i ↦ t i * β i) =
      S * moment z (fun i ↦ t i * h i)) :
    HasRankLe (fun k ↦ doubletBlocks (X k) (Y (X k)) 0 (X k)) 8 := by
  let B := moment z (fun i ↦ t i * h i)
  let D := moment z (fun i ↦ t i / h i)
  let K := moment z (fun i ↦ t i * α i)
  let L := moment z (fun i ↦ t i / h i * β i)
  let c (M : R2) (i : Fin 4) :=
    t i * (rulingVector (z i) ⬝ᵥ (B⁻¹ *ᵥ M 0)) +
      t i / h i * (rulingVector (z i) ⬝ᵥ (D⁻¹ *ᵥ M 1))
  have hc (M : R2) (r : Fin 4 → ℝ) (j : Fin 2) :
      (∑ i, c M i * r i * rulingVector (z i) j) =
        (moment z (fun i ↦ t i * r i) *ᵥ (B⁻¹ *ᵥ M 0)) j +
        (moment z (fun i ↦ t i / h i * r i) *ᵥ (D⁻¹ *ᵥ M 1)) j :=
    lift_moment z t (fun i ↦ t i / h i) r _ _ j
  have hcancel (i : Fin 4) : t i / h i * h i = t i := div_mul_cancel₀ _ (hh i)
  apply lift_assembly X Y (A - K * B⁻¹) (C - L * D⁻¹) z h α β c
  · intro M j
    rw [hc]
    simp only [hcancel, hz, Matrix.zero_mulVec, Pi.zero_apply, add_zero]
    change (B *ᵥ (B⁻¹ *ᵥ M 0)) j = _
    rw [Matrix.mulVec_mulVec, B.mul_nonsing_inv hB, Matrix.one_mulVec]
  · intro M j
    have he := hc M (fun _ ↦ 1) j
    simp only [mul_one, hz, Matrix.zero_mulVec, Pi.zero_apply, zero_add] at he
    change (∑ i, c M i * rulingVector (z i) j) =
      (D *ᵥ (D⁻¹ *ᵥ M 1)) j at he
    simpa only [Matrix.mulVec_mulVec, D.mul_nonsing_inv hD,
      Matrix.one_mulVec] using he
  · intro M j
    rw [hc, hα]
    change ((A - K * B⁻¹) *ᵥ M 0) j +
      ((K *ᵥ (B⁻¹ *ᵥ M 0)) j + ((T * D) *ᵥ (D⁻¹ *ᵥ M 1)) j) = _
    rw [Matrix.mulVec_mulVec (M 1) (T * D), Matrix.mul_assoc,
      D.mul_nonsing_inv hD, Matrix.mul_one, hY₀]
    simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Pi.sub_apply, Pi.add_apply]
    ring

  · intro M j
    rw [hc, hβ]
    change ((C - L * D⁻¹) *ᵥ M 1) j +
      (((S * B) *ᵥ (B⁻¹ *ᵥ M 0)) j + (L *ᵥ (D⁻¹ *ᵥ M 1)) j) = _
    rw [Matrix.mulVec_mulVec (M 0) (S * B), Matrix.mul_assoc,
      B.mul_nonsing_inv hB, Matrix.mul_one, hY₁]
    simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Pi.sub_apply, Pi.add_apply]
    ring


private theorem eventually_injective_affine (v w : Fin 4 → ℝ)
    (hinj : Function.Injective (fun i ↦ (v i, w i))) :
    ∀ᶠ ε : ℝ in 𝓝 0, ε ≠ 0 → Function.Injective (fun i ↦ v i + ε * w i) := by
  have hp : ∀ᶠ ε : ℝ in 𝓝 0, ∀ i j,
      ε ≠ 0 → v i + ε * w i = v j + ε * w j → i = j := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    by_cases hv : v i = v j
    · filter_upwards [] with ε hε he
      apply hinj
      apply Prod.ext hv
      apply (mul_left_cancel₀ hε)
      linarith
    · have hc : Continuous (fun ε : ℝ ↦
          (v i + ε * w i) - (v j + ε * w j)) := by fun_prop
      have he : ∀ᶠ ε : ℝ in 𝓝 0,
          (v i + ε * w i) - (v j + ε * w j) ≠ 0 :=
        hc.continuousAt.eventually_ne (by simpa using sub_ne_zero.mpr hv)
      filter_upwards [he] with ε hε _ hij
      exact False.elim (hε (sub_eq_zero.mpr hij))
  filter_upwards [hp] with ε hε hn i j hij
  exact hε i j hn hij

private theorem simple_root_persistence
    (F : ℝ → ℝ → ℝ) (K L : ℝ) (hK : K ≠ 0)
    (hbase : ∀ d, F 0 d = d * (K + L * d))
    (hε : ∀ d, Continuous (fun ε ↦ F ε d))
    (hd : ∀ ε, Continuous (F ε)) :
    ∀ᶠ ε : ℝ in 𝓝 0, ∃ d, F ε d = 0 := by
  have hc : Continuous (fun d : ℝ ↦ (K + L * d) * K) := by fun_prop
  have hnear : ∀ᶠ d : ℝ in 𝓝 0, 0 < (K + L * d) * K :=
    hc.continuousAt.eventually (isOpen_Ioi.mem_nhds (by simpa using mul_self_pos.mpr hK))
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.mp hnear
  let δ := η / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hp : 0 < (K + L * δ) * K := hη' (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ]; dsimp [δ]; linarith)
  have hn : 0 < (K + L * -δ) * K := hη' (by
    rw [Real.dist_eq, sub_zero, abs_of_neg (neg_neg_of_pos hδ)]
    dsimp [δ]; linarith)
  have hprod : 0 < (K + L * -δ) * (K + L * δ) := by
    rcases lt_or_gt_of_ne hK with hk | hk
    · exact mul_pos_of_neg_of_neg (by nlinarith) (by nlinarith)
    · exact mul_pos (by nlinarith) (by nlinarith)
  have hsign : F 0 (-δ) * F 0 δ < 0 := by
    rw [hbase, hbase]
    nlinarith [mul_pos (sq_pos_of_pos hδ) hprod]
  have hs : ∀ᶠ ε : ℝ in 𝓝 0, F ε (-δ) * F ε δ < 0 :=
    ((hε (-δ)).mul (hε δ)).continuousAt.eventually (isOpen_Iio.mem_nhds hsign)
  filter_upwards [hs] with ε he
  have hle : -δ ≤ δ := by linarith
  rcases mul_neg_iff.mp he with h | h
  · obtain ⟨d, _, hd⟩ := intermediate_value_Icc' hle (hd ε).continuousOn ⟨h.2.le, h.1.le⟩
    exact ⟨d, hd⟩
  · obtain ⟨d, _, hd⟩ := intermediate_value_Icc hle (hd ε).continuousOn ⟨h.1.le, h.2.le⟩
    exact ⟨d, hd⟩

private theorem numerator_root (b r : Fin 4 → ℝ) (d : ℝ)
    (hb : ∀ i, b i ≠ 0) (hr : Function.Injective r)
    (hroot : (∑ i, b i * ∏ j ∈ Finset.univ.erase i, (d + r j)) = 0) :
    (∀ i, d + r i ≠ 0) ∧ (∑ i, b i / (d + r i)) = 0 := by
  have hh (i : Fin 4) : d + r i ≠ 0 := by
    intro hi
    have hother (j : Fin 4) (hji : j ≠ i) : d + r j ≠ 0 := by
      intro hj
      exact hji (hr (by linarith))
    have hn : b i * ∏ j ∈ Finset.univ.erase i, (d + r j) ≠ 0 :=
      mul_ne_zero (hb i) (Finset.prod_ne_zero_iff.mpr
        (fun j hj ↦ hother j (Finset.mem_erase.mp hj).1))
    apply hn
    rw [Finset.sum_eq_single i] at hroot
    · exact hroot
    · intro j _ hji
      have hz : (∏ k ∈ Finset.univ.erase j, (d + r k)) = 0 :=
        Finset.prod_eq_zero (by simp [Ne.symm hji]) hi
      rw [hz, mul_zero]
    · simp
  refine ⟨hh, ?_⟩
  have hprod : (∏ i, (d + r i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hh i)
  apply (mul_eq_zero.mp (show (∑ i, b i / (d + r i)) * (∏ i, (d + r i)) = 0 from ?_)).resolve_right hprod
  rw [Finset.sum_mul]
  convert hroot using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ d + r j) (Finset.mem_univ i)]
  field_simp [hh i]

private theorem moment_shift (z t r : Fin 4 → ℝ) (d : ℝ) (ht : moment z t = 0) :
    moment z (fun i ↦ t i * (d + r i)) = moment z (fun i ↦ t i * r i) := by
  have he : moment z (fun i ↦ t i * (d + r i)) =
      d • moment z t + moment z (fun i ↦ t i * r i) := by
    simp only [moment, mul_add, add_smul, Finset.sum_add_distrib, Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [smul_smul]
    rw [mul_comm]
  simpa only [ht, smul_zero, zero_add] using he

private theorem weights_from_offsets (s : ℝ) (a b : Fin 4 → ℝ) (r k : ℝ)
    (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0)
    (hb' : ∀ i, b i ≠ 0) (hb₀₁ : b 0 + b 1 ≠ 0)
    (hr : r ≠ 0) (hk : r = 1 → k ≠ 0)
    (har : ∀ ε : ℝ, ∑ i, a i *
      ((![0, 0, 1, r] : Fin 4 → ℝ) i + ε * (![0, 1, 0, k] : Fin 4 → ℝ) i) = 0) :
    ∃ h : Fin 4 → ℝ, (∀ i, h i ≠ 0) ∧
      (∑ i, a i * h i) = 0 ∧ (∑ i, b i / h i) = 0 ∧
      IsUnit (moment (nodes s) (fun i ↦ barycentric i * h i)).det := by
  let v : Fin 4 → ℝ := ![0, 0, 1, r]
  let w : Fin 4 → ℝ := ![0, 1, 0, k]
  let R (ε : ℝ) (i : Fin 4) := v i + ε * w i
  let F (ε d : ℝ) := ∑ i, b i * ∏ j ∈ Finset.univ.erase i, (d + R ε j)
  have hinj : Function.Injective (fun i ↦ (v i, w i)) := by
    intro i j he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    fin_cases i <;> fin_cases j <;> simp_all [v, w]
  have hbase (d : ℝ) : F 0 d = d * ((b 0 + b 1) * r +
      ((b 0 + b 1) * (1 + r) + b 2 * r + b 3) * d) := by
    have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
    simp only [Fin.sum_univ_four] at hb
    simp [F, R, v, w, huniv,
      Finset.erase_insert_of_ne, Finset.erase_singleton]
    linear_combination d ^ 3 * hb
  have hroot : ∀ᶠ ε : ℝ in 𝓝 0, ∃ d, F ε d = 0 :=
    simple_root_persistence F _ _ (mul_ne_zero hb₀₁ hr) hbase
      (by intro d; dsimp [F, R]; fun_prop)
      (by intro ε; dsimp [F, R]; fun_prop)
  have hc : Continuous (fun ε : ℝ ↦
      (moment (nodes s) (fun i ↦ barycentric i * R ε i)).det) := by
    dsimp [moment, R]
    fun_prop
  have hB₀ : (moment (nodes s) (fun i ↦ barycentric i * R 0 i)).det = -r / 12 := by
    simp [moment, nodes, barycentric, rulingVector, R, v, w,
      Fin.sum_univ_four, Matrix.det_fin_two, vecMulVec]
    ring
  have hB : ∀ᶠ ε : ℝ in 𝓝 0,
      (moment (nodes s) (fun i ↦ barycentric i * R ε i)).det ≠ 0 :=
    hc.continuousAt.eventually_ne (by rw [hB₀]; exact div_ne_zero (neg_ne_zero.mpr hr) (by norm_num))
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.mp
    (hroot.and (hB.and (eventually_injective_affine v w hinj)))
  let ε := η / 2
  have hε : ε ≠ 0 := by dsimp [ε]; positivity
  have heps : dist ε 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by dsimp [ε]; positivity)]
    dsimp [ε]; linarith
  obtain ⟨⟨d, hd⟩, hdet, hi⟩ := hη' heps
  obtain ⟨hh, hsum⟩ := numerator_root b (R ε) d hb' (hi hε) hd
  refine ⟨fun i ↦ d + R ε i, hh, ?_, hsum, ?_⟩
  · simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ha, zero_mul,
      zero_add]
    exact har ε
  · rw [moment_shift _ _ _ _ (barycentric_moment_zero s)]
    exact isUnit_iff_ne_zero.mpr hdet

private def rulingQuadratic (U : R2) (z : ℝ) : ℝ :=
  U 1 0 + (U 1 1 - U 0 0) * z - U 0 1 * z ^ 2

private noncomputable def rulingPolynomial (U : R2) : Polynomial ℝ :=
  Polynomial.C (U 1 0) + Polynomial.C (U 1 1 - U 0 0) * Polynomial.X -
    Polynomial.C (U 0 1) * Polynomial.X ^ 2

private theorem rulingPolynomial_eval (U : R2) (z : ℝ) :
    (rulingPolynomial U).eval z = rulingQuadratic U z := by
  simp [rulingPolynomial, rulingQuadratic]

private theorem rulingPolynomial_ne_zero (U : R2)
    (hU : ¬ ∃ c : ℝ, U = c • (1 : R2)) : rulingPolynomial U ≠ 0 := by
  intro he
  have h₀ := congrArg (Polynomial.eval 0) he
  have h₁ := congrArg (Polynomial.eval 1) he
  have h₂ := congrArg (Polynomial.eval (-1)) he
  norm_num [rulingPolynomial] at h₀ h₁ h₂
  apply hU
  refine ⟨U 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

private theorem nodes_eq (s : ℝ) (i : Fin 4) : nodes s i = s + (i.val : ℝ) := by
  fin_cases i <;> simp [nodes]

private theorem ruling_nodes_ne_zero (U : R2)
    (hU : ¬ ∃ c : ℝ, U = c • (1 : R2)) :
    ∀ᶠ s : ℝ in Filter.cofinite, ∀ i, rulingQuadratic U (nodes s i) ≠ 0 := by
  rw [Filter.eventually_all]
  intro i
  have hp : (rulingPolynomial U).comp
      (Polynomial.X + Polynomial.C (i.val : ℝ)) ≠ 0 :=
    Polynomial.comp_X_add_C_ne_zero_iff.mpr (rulingPolynomial_ne_zero U hU)
  have he := Polynomial.eventually_eval_ne_zero_cofinite hp
  simpa only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, rulingPolynomial_eval, nodes_eq] using he

private theorem good_shift (S T : R2)
    (hT : ¬ ∃ c : ℝ, T = c • (1 : R2)) :
    ∃ s : ℝ, (∀ i, rulingQuadratic T (nodes s i) ≠ 0) ∧
      ((∃ c : ℝ, S = c • (1 : R2)) ∨
        ∀ i, rulingQuadratic S (nodes s i) ≠ 0) ∧
      barycentric 0 * rulingQuadratic T (nodes s 0) +
        barycentric 1 * rulingQuadratic T (nodes s 1) ≠ 0 := by
  let g := -rulingPolynomial T + Polynomial.C (3 : ℝ) *
    (rulingPolynomial T).comp (Polynomial.X + Polynomial.C 1)
  have hg : g ≠ 0 := by
    intro he
    have h₀ := congrArg (Polynomial.eval 0) he
    have h₁ := congrArg (Polynomial.eval 1) he
    have h₂ := congrArg (Polynomial.eval 2) he
    norm_num [g, rulingPolynomial, Polynomial.eval_comp] at h₀ h₁ h₂
    apply hT
    refine ⟨T 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  have hS : ∀ᶠ s : ℝ in Filter.cofinite,
      (∃ c : ℝ, S = c • (1 : R2)) ∨ ∀ i, rulingQuadratic S (nodes s i) ≠ 0 := by
    by_cases hs : ∃ c : ℝ, S = c • (1 : R2)
    · exact Filter.Eventually.of_forall (fun _ ↦ Or.inl hs)
    · filter_upwards [ruling_nodes_ne_zero S hs] with s hs'
      exact Or.inr hs'
  obtain ⟨s, hsT, hsS, hsg⟩ :=
    ((ruling_nodes_ne_zero T hT).and (hS.and
      (Polynomial.eventually_eval_ne_zero_cofinite hg))).exists
  refine ⟨s, hsT, hsS, ?_⟩
  have hid : g.eval s = 6 * (barycentric 0 * rulingQuadratic T (nodes s 0) +
      barycentric 1 * rulingQuadratic T (nodes s 1)) := by
    simp [g, Polynomial.eval_comp, rulingPolynomial_eval, nodes, barycentric,
      rulingQuadratic]
    ring
  intro hz
  exact hsg (by rw [hid, hz, mul_zero])

private theorem ruling_sum (U : R2) (s : ℝ) :
    (∑ i, barycentric i * rulingQuadratic U (nodes s i)) = 0 := by
  simp [Fin.sum_univ_four, barycentric, nodes, rulingQuadratic]
  ring

private theorem ruling_symm (U : R2) (z w : Fin 4 → ℝ)
    (h : (∑ i, w i * rulingQuadratic U (z i)) = 0) :
    (U * moment z w).IsSymm := by
  have he : (U * moment z w) 1 0 - (U * moment z w) 0 1 =
      ∑ i, w i * rulingQuadratic U (z i) := by
    simp only [moment, Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [Matrix.mul_apply, Fin.sum_univ_two, rulingVector, vecMulVec, rulingQuadratic]
    ring
  have he' := sub_eq_zero.mp (he.trans h)
  apply Matrix.IsSymm.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [he']

private theorem weights_nonscalar (S T : R2)
    (hT : ¬ ∃ c : ℝ, T = c • (1 : R2)) :
    ∃ s : ℝ, ∃ h : Fin 4 → ℝ, (∀ i, h i ≠ 0) ∧
      IsUnit (moment (nodes s) (fun i ↦ barycentric i * h i)).det ∧
      IsUnit (moment (nodes s) (fun i ↦ barycentric i / h i)).det ∧
      (S * moment (nodes s) (fun i ↦ barycentric i * h i)).IsSymm ∧
      (T * moment (nodes s) (fun i ↦ barycentric i / h i)).IsSymm := by
  obtain ⟨s, hsT, hsS, hs₀₁⟩ := good_shift S T hT
  let a (i : Fin 4) := barycentric i * rulingQuadratic S (nodes s i)
  let b (i : Fin 4) := barycentric i * rulingQuadratic T (nodes s i)
  have ha : ∑ i, a i = 0 := ruling_sum S s
  have hb : ∑ i, b i = 0 := ruling_sum T s
  have hb' (i : Fin 4) : b i ≠ 0 := mul_ne_zero (barycentric_ne_zero i) (hsT i)
  have hw : ∃ h : Fin 4 → ℝ, (∀ i, h i ≠ 0) ∧
      (∑ i, a i * h i) = 0 ∧ (∑ i, b i / h i) = 0 ∧
      IsUnit (moment (nodes s) (fun i ↦ barycentric i * h i)).det := by
    rcases hsS with ⟨c, hc⟩ | hsS
    · have haz (i : Fin 4) : a i = 0 := by simp [a, hc, rulingQuadratic]
      apply weights_from_offsets s a b 2 0 ha hb hb' hs₀₁ (by norm_num) (by norm_num)
      intro ε
      simp only [haz, zero_mul, Finset.sum_const_zero]
    · have ha' (i : Fin 4) : a i ≠ 0 := mul_ne_zero (barycentric_ne_zero i) (hsS i)
      apply weights_from_offsets s a b (-a 2 / a 3) (-a 1 / a 3)
        ha hb hb' hs₀₁ (div_ne_zero (neg_ne_zero.mpr (ha' 2)) (ha' 3))
        (fun _ ↦ div_ne_zero (neg_ne_zero.mpr (ha' 1)) (ha' 3))
      intro ε
      simp [Fin.sum_univ_four]
      field_simp [ha' 3]
      ring
  obtain ⟨h, hh, hah, hbh, hB⟩ := hw
  have hD : IsUnit (moment (nodes s) (fun i ↦ barycentric i / h i)).det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have he := reciprocal_moment_det s h hh
    rw [hz, zero_mul] at he
    exact (isUnit_iff_ne_zero.mp hB) he.symm
  refine ⟨s, h, hh, hB, hD, ruling_symm S _ _ ?_, ruling_symm T _ _ ?_⟩
  · convert hah using 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp [a]
    ring
  · convert hbh using 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp [b]
    ring

private theorem weights_exist (S T : R2) :
    ∃ s : ℝ, ∃ h : Fin 4 → ℝ, (∀ i, h i ≠ 0) ∧
      IsUnit (moment (nodes s) (fun i ↦ barycentric i * h i)).det ∧
      IsUnit (moment (nodes s) (fun i ↦ barycentric i / h i)).det ∧
      (S * moment (nodes s) (fun i ↦ barycentric i * h i)).IsSymm ∧
      (T * moment (nodes s) (fun i ↦ barycentric i / h i)).IsSymm := by
  by_cases hT : ∃ c : ℝ, T = c • (1 : R2)
  · by_cases hS : ∃ c : ℝ, S = c • (1 : R2)
    · obtain ⟨cS, rfl⟩ := hS
      obtain ⟨cT, rfl⟩ := hT
      have he := real_four_point_interpolation_certificate
      dsimp only at he
      obtain ⟨_, _, hh, _, hB, hD⟩ := he
      refine ⟨0, ![1, 1, 2, 2], hh, ?_, ?_, ?_, ?_⟩
      · simpa [moment, nodes, barycentric, rulingVector] using hB
      · simpa [moment, nodes, barycentric, rulingVector] using hD
      · simpa only [Matrix.smul_mul, Matrix.one_mul] using
          (moment_isSymm (nodes 0) (fun i ↦ barycentric i *
            (![1, 1, 2, 2] : Fin 4 → ℝ) i)).smul cS
      · simpa only [Matrix.smul_mul, Matrix.one_mul] using
          (moment_isSymm (nodes 0) (fun i ↦ barycentric i /
            (![1, 1, 2, 2] : Fin 4 → ℝ) i)).smul cT
    · obtain ⟨s, h, hh, hB, hD, hT', hS'⟩ := weights_nonscalar T S hS
      refine ⟨s, fun i ↦ (h i)⁻¹, fun i ↦ inv_ne_zero (hh i), ?_, ?_, ?_, ?_⟩
      · simpa only [div_eq_mul_inv] using hD
      · simpa only [div_eq_mul_inv, inv_inv] using hB
      · simpa only [div_eq_mul_inv] using hS'
      · simpa only [div_eq_mul_inv, inv_inv] using hT'
  · exact weights_nonscalar S T hT

private theorem weighted_moment_surjective (s : ℝ) (p : Fin 4 → ℝ)
    (hp : ∀ i, p i ≠ 0) (W : R2) (hW : W.IsSymm) :
    ∃ α : Fin 4 → ℝ, moment (nodes s) (fun i ↦ p i * α i) = W := by
  obtain ⟨w, hw⟩ := moment_surjective s W hW
  refine ⟨fun i ↦ w i / p i, ?_⟩
  convert hw using 1
  congr 1
  funext i
  field_simp [hp i]

/-- Four real interpolation nodes have nonzero reciprocal weights satisfying
both symmetry constraints, with both moment matrices invertible. -/
public theorem real_e3_weights_exist
    (S T : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ z t h : Fin 4 → ℝ,
      Function.Injective z ∧
      (∀ i, t i = 1 / ∏ j ∈ Finset.univ.erase i, (z i - z j)) ∧
      (∀ i, h i ≠ 0) ∧
      let V : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ :=
        fun i ↦ vecMulVec (![1, z i]) (![1, z i])
      (∑ i, t i • V i) = 0 ∧
      IsUnit (∑ i, (t i * h i) • V i).det ∧
      IsUnit (∑ i, (t i / h i) • V i).det ∧
      (S * ∑ i, (t i * h i) • V i).IsSymm ∧
      (T * ∑ i, (t i / h i) • V i).IsSymm := by
  obtain ⟨s, h, hh, hB, hD, hS, hT⟩ := weights_exist S T
  exact ⟨nodes s, barycentric, h, nodes_injective s, barycentric_formula s,
    hh, barycentric_moment_zero s, hB, hD, hS, hT⟩

/-- Astra I §E.3: identical full blocks and an arbitrary linear upper-right
block have real tensor rank at most eight, including deficient slice spans. -/
public theorem real_identical_blocks_rank_le_eight
    (X : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ)
    (Y : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) :
    HasRankLe (fun k ↦ doubletBlocks (X k) (Y (X k)) 0 (X k)) 8 := by
  let A : R2 := fun i j ↦ Y (Matrix.single 0 j 1) 0 i
  let T : R2 := fun i j ↦ Y (Matrix.single 1 j 1) 0 i
  let S : R2 := fun i j ↦ Y (Matrix.single 0 j 1) 1 i
  let C : R2 := fun i j ↦ Y (Matrix.single 1 j 1) 1 i
  have hrep (M : R2) : M = M 0 0 • Matrix.single 0 0 1 +
      M 0 1 • Matrix.single 0 1 1 + M 1 0 • Matrix.single 1 0 1 +
      M 1 1 • Matrix.single 1 1 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.single]
  have hY (M : R2) : Y M = M 0 0 • Y (Matrix.single 0 0 1) +
      M 0 1 • Y (Matrix.single 0 1 1) + M 1 0 • Y (Matrix.single 1 0 1) +
      M 1 1 • Y (Matrix.single 1 1 1) := by
    conv_lhs => rw [hrep M]
    simp only [map_add, map_smul]
  have hY₀ (M : R2) : Y M 0 = A *ᵥ M 0 + T *ᵥ M 1 := by
    rw [hY]
    ext j
    simp [A, T, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hY₁ (M : R2) : Y M 1 = S *ᵥ M 0 + C *ᵥ M 1 := by
    rw [hY]
    ext j
    simp [S, C, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  obtain ⟨s, h, hh, hB, hD, hS, hT⟩ := weights_exist S T
  obtain ⟨α, hα⟩ := weighted_moment_surjective s
    (fun i ↦ barycentric i / h i)
    (fun i ↦ div_ne_zero (barycentric_ne_zero i) (hh i)) _ hT
  obtain ⟨β, hβ⟩ := weighted_moment_surjective s barycentric barycentric_ne_zero _ hS
  exact rank_of_moments X Y A T S C hY₀ hY₁ (nodes s) barycentric h α β hh
    (barycentric_moment_zero s) hB hD hα hβ

/-- Equal determinant forms are covered by the transpose construction or by
the identical-block construction after independent block frame changes. -/
public theorem real_equal_det_full_blocks_rank_le_eight
    (P Z : (Fin 4 → ℝ) ≃ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (Y : (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : ∀ x, (Z x).det = (P x).det) :
    HasRankLe (fun k ↦ doubletBlocks (P (Pi.single k 1))
      (Y (Pi.single k 1)) 0 (Z (Pi.single k 1))) 8 := by
  rcases real_equal_det_blocks_reduction P Z Y hdet with ⟨A, B, hAB, hZ⟩ | h
  · have hB : IsUnit B.det :=
      IsUnit.of_mul_eq_one A.det (by simpa only [mul_comm] using hAB)
    let Y' : R2 →ₗ[ℝ] R2 :=
      (LinearMap.mulRight ℝ B⁻¹).comp (Y.comp P.symm.toLinearMap)
    have hY (x : Fin 4 → ℝ) : Y' (P x) * B = Y x := by
      change (Y (P.symm (P x)) * B⁻¹) * B = Y x
      rw [P.symm_apply_apply, Matrix.nonsing_inv_mul_cancel_right B _ hB]
    have h := hasRankLe_mul_right (doubletBlocks 1 0 0 B)
      (hasRankLe_mul_left (doubletBlocks 1 0 0 A)
        (real_identical_blocks_rank_le_eight (fun k ↦ P (Pi.single k 1)) Y'))
    simpa only [blocks_frame, Matrix.one_mul, Matrix.mul_one, hY, hZ] using h
  · exact h

/-- Normalization at a common identity member gives the full-block bound
whenever the two determinant forms are proportional. -/
public theorem real_proportional_full_blocks_rank_le_eight
    (P Z : (Fin 4 → ℝ) ≃ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (Y : (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (e : Fin 4 → ℝ) (hP : P e = 1) (hZ : Z e = 1)
    (hprop : ∃ c : ℝ, ∀ x, (Z x).det = c * (P x).det) :
    HasRankLe (fun k ↦ doubletBlocks (P (Pi.single k 1))
      (Y (Pi.single k 1)) 0 (Z (Pi.single k 1))) 8 := by
  exact real_equal_det_full_blocks_rank_le_eight P Z Y
    (real_proportional_full_blocks_det_eq P.toLinearMap Z.toLinearMap e hP hZ hprop)

/-- A quadratic form vanishing on a hyperplane in real dimension four is
degenerate. Polarization makes the hyperplane totally isotropic. -/
public theorem det_eq_zero_of_quad_zero_on_ker
    (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : M.IsSymm)
    (ℓ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ)
    (hq : ∀ w, ℓ w = 0 → w ⬝ᵥ (M *ᵥ w) = 0) : M.det = 0 := by
  by_contra hd
  let B := M.toBilin'
  let H := LinearMap.ker ℓ
  have hs : B.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr hM
  have hself (w : Fin 4 → ℝ) (hw : w ∈ H) : B w w = 0 := by
    simpa only [B, Matrix.toBilin'_apply'] using hq w hw
  have hH : H ≤ B.orthogonal H := by
    intro v hv
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro w hw
    rw [hs.polarization, hself _ (H.add_mem hw hv), hself w hw, hself v hv]
    norm_num
  have hr : Module.finrank ℝ (LinearMap.range ℓ) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range ℓ)
  have hn := ℓ.finrank_range_add_finrank_ker
  have ho := LinearMap.BilinForm.finrank_orthogonal
    (LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' M hd) H
  have hle := Submodule.finrank_mono hH
  change Module.finrank ℝ (B.orthogonal H) =
    Module.finrank ℝ (Fin 4 → ℝ) - Module.finrank ℝ H at ho
  norm_num at hn ho
  change Module.finrank ℝ (LinearMap.range ℓ) + Module.finrank ℝ H = 4 at hn
  omega

end Maxrank444.Real
