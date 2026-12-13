module

public import Maxrank444.Closure.Step1Pfaffian

/-!
# The central member in the persistent commuting case

The commutator calculation is the coordinate form of the map on
`∧²(W/⟨I⟩)` in §6.1 of `docs/research/step1_omega_pfaffian.md`.
All auxiliary declarations live in `CommutingCentralReduction`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step1Closure.CommutingCentralReduction

open scoped BigOperators Matrix Topology

/-- The columns of the cyclic frame, without choosing a basis nonconstructively. -/
def frame (M : AssemblyMatrix) (x : AssemblyVector) : AssemblyMatrix :=
  fun i j ↦ ((M ^ j.val).mulVec x) i

theorem frame_col (M : AssemblyMatrix) (x : AssemblyVector) (j : Fin 4) :
    (frame M x).col j = (M ^ j.val).mulVec x := rfl

/-- Two Krylov frames have a Hankel pairing. The optional extra power is useful
for proving self-adjointness as well as symmetry of the continued form. -/
theorem frame_pairing (M : AssemblyMatrix) (x y : AssemblyVector) (n : ℕ)
    (i j : Fin 4) :
    ((frame M x).transpose * (M.transpose ^ n * frame M.transpose y)) i j =
      x ⬝ᵥ (M.transpose ^ (i.val + n + j.val)).mulVec y := by
  change ((M ^ i.val).mulVec x) ⬝ᵥ
    (M.transpose ^ n).mulVec ((M.transpose ^ j.val).mulVec y) = _
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_pow, dotProduct_comm, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, ← pow_add, ← pow_add]

theorem frame_pairing_symmetric (M : AssemblyMatrix) (x y : AssemblyVector) (n : ℕ) :
    ((frame M x).transpose * (M.transpose ^ n * frame M.transpose y)).transpose =
      (frame M x).transpose * (M.transpose ^ n * frame M.transpose y) := by
  ext i j
  simp only [Matrix.transpose_apply, frame_pairing]
  rw [show j.val + n + i.val = i.val + n + j.val by omega]

/-- A rational symmetrizer on a cyclic-frame chart. -/
def form (M : AssemblyMatrix) (x y : AssemblyVector) : AssemblyMatrix :=
  frame M.transpose y * (frame M x)⁻¹

theorem form_symmetric_and_selfadjoint (M : AssemblyMatrix) (x y : AssemblyVector)
    (hV : IsUnit (frame M x)) :
    (form M x y).transpose = form M x y ∧
      form M x y * M = M.transpose * form M x y := by
  let V := frame M x
  let U := frame M.transpose y
  let ω := form M x y
  have hd : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det _).mp hV
  have he : ω * V = U := Matrix.nonsing_inv_mul_cancel_right _ _ hd
  have hs₀ : (V.transpose * U).transpose = V.transpose * U := by
    simpa [V, U] using frame_pairing_symmetric M x y 0
  have hs₁ : (V.transpose * M.transpose * U).transpose =
      V.transpose * M.transpose * U := by
    simpa [V, U, Matrix.mul_assoc] using frame_pairing_symmetric M x y 1
  have hs : ω.transpose = ω := by
    apply ((Matrix.isUnit_transpose _).mpr hV).mul_left_cancel
    apply hV.mul_right_cancel
    simpa [Matrix.transpose_mul, ← he, Matrix.mul_assoc] using hs₀
  refine ⟨hs, ?_⟩
  apply ((Matrix.isUnit_transpose _).mpr hV).mul_left_cancel
  apply hV.mul_right_cancel
  simpa [Matrix.transpose_mul, ← he, hs, Matrix.mul_assoc] using hs₁

theorem frame_isUnit (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) : IsUnit (frame M x) :=
  Matrix.linearIndependent_col_iff_isUnit.mp hx

/-- The chart passes through any specified symmetrizer, not just a specially
chosen Frobenius form. This preserves the polynomial witness in `AssemblyGeneral`. -/
theorem form_at (M ω : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) (hM : ω * M = M.transpose * ω) :
    form M x (ω.mulVec x) = ω := by
  have hp (n : ℕ) : ω * M ^ n = M.transpose ^ n * ω := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hM,
        ← Matrix.mul_assoc, ← pow_succ]
  have he : frame M.transpose (ω.mulVec x) = ω * frame M x := by
    ext i j
    change (M.transpose ^ j.val).mulVec (ω.mulVec x) i =
      ω.mulVec ((M ^ j.val).mulVec x) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hp]
  rw [form, he]
  exact Matrix.mul_nonsing_inv_cancel_right _ _
    ((Matrix.isUnit_iff_isUnit_det _).mp (frame_isUnit M x hx))

theorem continuous_frame (x : AssemblyVector) : Continuous (fun M ↦ frame M x) := by
  unfold frame
  fun_prop

theorem continuousAt_form (M : AssemblyMatrix) (x y : AssemblyVector)
    (hV : IsUnit (frame M x)) : ContinuousAt (fun N ↦ form N x y) M := by
  have h₁ := (continuous_frame y).comp continuous_id.matrix_transpose
  have h₂ := continuous_frame x
  have hd := ((Matrix.isUnit_iff_isUnit_det _).mp hV).ne_zero
  have hi := h₂.matrix_det.continuousAt.inv₀ hd
  have ha := h₂.matrix_adjugate
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  simp only [form, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mul_apply,
    Matrix.smul_apply, smul_eq_mul]
  apply tendsto_finsetSum
  intro k hk
  exact (h₁.matrix_elem i k).continuousAt.mul
    (hi.mul (ha.matrix_elem k j).continuousAt)

def combination (T : Tensor3 ℂ 4 4 4) : AssemblyVector →ₗ[ℂ] AssemblyMatrix where
  toFun := assemblyCombination T
  map_add' c d := by simp [assemblyCombination, add_smul, Finset.sum_add_distrib]
  map_smul' a c := by simp [assemblyCombination, mul_smul, Finset.smul_sum]

theorem continuous_combination (T : Tensor3 ℂ 4 4 4) :
    Continuous (assemblyCombination T) := by
  unfold assemblyCombination
  fun_prop

theorem continuous_polynomial {σ : Type*} (p : MvPolynomial σ ℂ) :
    Continuous (fun z : σ → ℂ ↦ MvPolynomial.eval z p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using (continuous_const (y := a))
  | add p q hp hq => simpa only [map_add, Pi.add_def] using hp.add hq
  | mul_X p i hp =>
    simpa only [map_mul, MvPolynomial.eval_X, Pi.mul_def] using hp.mul (continuous_apply i)

/-- The projection of the nonempty basic open in cyclic/symmetrizer data
contains a nonempty open of slice coefficients. The rational chart above ensures
that this assertion applies to the *given* polynomial witness. -/
theorem general_contains_open (T : Tensor3 ℂ 4 4 4)
    (h : AssemblyGeneral T (CommutingMember T)) :
    ∃ U : Set AssemblyVector, IsOpen U ∧ U.Nonempty ∧
      ∀ c ∈ U, CommutingMember T c 0 := by
  obtain ⟨q, ⟨c₀, ω₀, hc₀, hq₀⟩, hq⟩ := h
  obtain ⟨x, hx⟩ := hc₀.1
  let f := fun c ↦ form (assemblyCombination T c) x (ω₀.mulVec x)
  have hf₀ : f c₀ = ω₀ := form_at _ _ _ hx hc₀.2.2.2
  have hV := frame_isUnit _ _ hx
  have hf : ContinuousAt f c₀ :=
    (continuousAt_form _ _ _ hV).comp (continuous_combination T).continuousAt
  have hcoords : ContinuousAt
      (fun c ↦ Sum.elim c (fun ij : Fin 4 × Fin 4 ↦ f c ij.1 ij.2)) c₀ := by
    apply continuousAt_pi.mpr
    intro i
    cases i with
    | inl j => exact (continuous_apply j).continuousAt
    | inr ij =>
      exact (continuous_apply ij.2).continuousAt.comp
        ((continuous_apply ij.1).continuousAt.comp hf)
  have heval := continuous_polynomial q
  have hvcont := ((continuous_frame x).comp (continuous_combination T)).matrix_det
  have hfdet := continuous_id.matrix_det.continuousAt.comp hf
  have hqcont := heval.continuousAt.comp hcoords
  have ev : ∀ᶠ c in 𝓝 c₀,
      (frame (assemblyCombination T c) x).det ≠ 0 ∧ (f c).det ≠ 0 ∧
        MvPolynomial.eval (Sum.elim c (fun ij ↦ f c ij.1 ij.2)) q ≠ 0 :=
    (hvcont.continuousAt.eventually_ne
      ((Matrix.isUnit_iff_isUnit_det _).mp hV).ne_zero).and
        ((hfdet.eventually_ne (by simpa [hf₀] using hc₀.2.2.1)).and
          (hqcont.eventually_ne (by simpa [hf₀] using hq₀)))
  obtain ⟨U, hU, ho, hcU⟩ := mem_nhds_iff.mp ev
  refine ⟨U, ho, ⟨c₀, hcU⟩, fun c hc ↦ ?_⟩
  obtain ⟨hv, hd, hqc⟩ := hU hc
  have hu : IsUnit (frame (assemblyCombination T c) x) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hv)
  have hs := form_symmetric_and_selfadjoint (assemblyCombination T c) x
    (ω₀.mulVec x) hu
  have hcyc : AssemblyCyclic (assemblyCombination T c) :=
    ⟨x, Matrix.linearIndependent_col_iff_isUnit.mpr hu⟩
  exact hq c (f c) ⟨hcyc, hs.1, hd, hs.2⟩ hqc

/-- Polynomial continuation of a linear equation from any nonempty open.
The restriction to an affine line is a degree-at-most-one polynomial; its
infinitely many zeros force its value at the other endpoint to vanish. -/
theorem linear_polynomial_continuation (U : Set AssemblyVector) (ho : IsOpen U)
    (hne : U.Nonempty) (ℓ : AssemblyVector →ₗ[ℂ] ℂ)
    (hzero : ∀ c ∈ U, ℓ c = 0) : ℓ = 0 := by
  obtain ⟨c₀, hc₀⟩ := hne
  apply LinearMap.ext
  intro c
  let p : Polynomial ℂ := Polynomial.C (ℓ c₀) +
    Polynomial.X * Polynomial.C (ℓ (c - c₀))
  have hline : Continuous (fun t : ℂ ↦ c₀ + t • (c - c₀)) := by fun_prop
  have hS : {t : ℂ | c₀ + t • (c - c₀) ∈ U} ∈ 𝓝 0 :=
    hline.continuousAt.preimage_mem_nhds (ho.mem_nhds (by simpa using hc₀))
  have hp : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p
    ((infinite_of_mem_nhds (0 : ℂ) hS).mono (by
      intro t ht
      change p.eval t = 0
      simpa only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, map_add, map_smul, smul_eq_mul] using hzero _ ht))
  have he := congrArg (Polynomial.eval (1 : ℂ)) hp
  simpa [p, map_sub] using he

theorem submodule_continuation (U : Set AssemblyVector) (ho : IsOpen U)
    (hne : U.Nonempty) (E : Submodule ℂ AssemblyVector) (hU : U ⊆ E) : E = ⊤ := by
  apply top_unique
  intro c _
  by_contra hc
  obtain ⟨ℓ, hℓ, hker⟩ := Submodule.exists_le_ker_of_notMem hc
  have hz := linear_polynomial_continuation U ho hne ℓ (fun u hu ↦ hker (hU hu))
  exact hℓ (by simp [hz])

theorem combination_single (T : Tensor3 ℂ 4 4 4) (k : Fin 4) :
    combination T (Pi.single k 1) = T k := by
  change assemblyCombination T (Pi.single k 1) = T k
  simp [assemblyCombination, Pi.single_apply]

/-- Centrality is a linear condition, so it suffices to check a spanning family. -/
theorem commutes_of_span (T : Tensor3 ℂ 4 4 4) (H : AssemblyMatrix)
    (v : Fin 4 → AssemblyVector)
    (hspan : Submodule.span ℂ (Set.range v) = ⊤)
    (h : ∀ i, Commute H (combination T (v i))) :
    ∀ k, H * T k = T k * H := by
  have hall (c : AssemblyVector) : Commute H (combination T c) := by
    have hc : c ∈ Submodule.span ℂ (Set.range v) := by rw [hspan]; trivial
    obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hc
    rw [← hr, map_sum]
    simp only [map_smul]
    exact Commute.sum_right _ _ _ (fun i _ ↦ (h i).smul_right (r i))
  intro k
  simpa only [combination_single] using (hall (Pi.single k 1)).eq

/-- Coordinate version of intersecting the supporting planes of two
independent commuting bivectors. The resulting common factor commutes with
all four spanning directions. -/
theorem central_of_two_pairs (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (c a d b : AssemblyVector)
    (hspan : Submodule.span ℂ (Set.range ![Pi.single 0 1, c, a, d]) = ⊤)
    (hca : assemblyCombination T c * assemblyCombination T a =
      assemblyCombination T a * assemblyCombination T c)
    (hli : LinearIndependent ℂ ![1, assemblyCombination T d, assemblyCombination T b])
    (hdb : assemblyCombination T d * assemblyCombination T b =
      assemblyCombination T b * assemblyCombination T d) : CentralMember T := by
  let M := combination T c
  let A := combination T a
  let N := combination T d
  let B := combination T b
  have hb : b ∈ Submodule.span ℂ (Set.range ![Pi.single 0 1, c, a, d]) := by
    rw [hspan]
    trivial
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hb
  let H := r 1 • M + r 2 • A
  have he₀ : combination T (Pi.single 0 1) = 1 := by rw [combination_single, hT]
  have hB : B = r 0 • 1 + H + r 3 • N := by
    simpa [B, H, M, A, N, map_sum, map_smul, Fin.sum_univ_succ, he₀, add_assoc]
      using (congrArg (combination T) hr).symm
  have hHN : Commute H N := by
    have hh : N * B = B * N := hdb
    rw [hB] at hh
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul] at hh
    exact (add_left_cancel (add_right_cancel hh)).symm
  have hMA : Commute M A := hca
  have hHM : Commute H M :=
    Commute.add_left ((Commute.refl M).smul_left (r 1)) (hMA.symm.smul_left (r 2))
  have hHA : Commute H A :=
    Commute.add_left (hMA.smul_left (r 1)) ((Commute.refl A).smul_left (r 2))
  have heH : combination T (r 1 • c + r 2 • a) = H := by
    simp only [map_add, map_smul, H, M, A]
  refine ⟨r 1 • c + r 2 • a, ?_, ?_⟩
  · intro μ hμ
    change combination T (r 1 • c + r 2 • a) = μ • 1 at hμ
    rw [heH] at hμ
    have hrel : ∑ i : Fin 3, ![-(r 0 + μ), -r 3, 1] i • ![1, N, B] i = 0 := by
      simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Fin.sum_univ_zero, add_zero, one_smul, neg_smul]
      rw [hB, hμ]
      simp only [add_smul]
      abel
    have hz := Fintype.linearIndependent_iff.mp hli _ hrel (2 : Fin 3)
    norm_num at hz
  · rw [show assemblyCombination T (r 1 • c + r 2 • a) = H from heH]
    apply commutes_of_span T H _ hspan
    intro i
    fin_cases i
    · change Commute H (combination T (Pi.single 0 1))
      rw [he₀]
      exact Commute.one_right H
    · exact hHM
    · exact hHA
    · exact hHN

theorem central_of_open (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (U : Set AssemblyVector) (ho : IsOpen U) (hne : U.Nonempty)
    (hU : ∀ c ∈ U, CommutingMember T c 0) : CentralMember T := by
  classical
  obtain ⟨c, hc⟩ := hne
  obtain ⟨a, hli, hca⟩ := hU c hc
  have he : (combination T) ∘ ![Pi.single 0 1, c, a] =
      ![1, assemblyCombination T c, assemblyCombination T a] := by
    funext i
    fin_cases i
    · exact (combination_single T 0).trans hT
    · rfl
    · rfl
  have hi : LinearIndependent ℂ ![Pi.single 0 1, c, a] := by
    apply LinearIndependent.of_comp (combination T)
    rw [he]
    exact hli
  let E := Submodule.span ℂ (Set.range ![Pi.single 0 1, c, a])
  have hE : E ≠ ⊤ := by
    intro ht
    have hd : Module.finrank ℂ E = 3 := by simpa [E] using finrank_span_eq_card hi
    rw [ht, finrank_top] at hd
    norm_num [AssemblyVector] at hd
  obtain ⟨d, hdU, hd⟩ : ∃ d ∈ U, d ∉ E := by
    by_contra! h
    exact hE (submodule_continuation U ho ⟨c, hc⟩ E h)
  obtain ⟨b, hlib, hdb⟩ := hU d hdU
  have he₄ : Fin.snoc ![Pi.single 0 1, c, a] d = ![Pi.single 0 1, c, a, d] := by
    funext i
    fin_cases i <;> rfl
  have hi₄ := hi.finSnoc hd
  rw [he₄] at hi₄
  have hspan : Submodule.span ℂ (Set.range ![Pi.single 0 1, c, a, d]) = ⊤ :=
    hi₄.span_eq_top_of_card_eq_finrank (by norm_num [AssemblyVector])
  exact central_of_two_pairs T hT c a d b hspan hca hlib hdb

end Maxrank444.Step1Closure.CommutingCentralReduction

namespace Maxrank444.Step1Closure

/-- The commuting-root persistence reduction of §6.1, with no gap hypotheses. -/
theorem gap_commutingCentralReduction : Gap_CommutingCentralReduction := by
  intro T hT _hcyclic hgeneral
  obtain ⟨U, ho, hne, hU⟩ := CommutingCentralReduction.general_contains_open T hgeneral
  exact CommutingCentralReduction.central_of_open T hT.1 U ho hne hU

end Maxrank444.Step1Closure
