module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Complex.Basic

/-!
# Foundations: 3-Way Tensor Rank (`Tensor3` and `HasRankLe`)

Shared vocabulary for the formalization of `MaxR_ℂ(4, 4, 4) = 8` (`BM-1-MaxRank444`).
Uses leaf Mathlib imports only, pure kernel proofs, zero `sorry`, zero `native_decide`.
-/

@[expose] public section

namespace Maxrank444

/-- A 3-way tensor in `K^m ⊗ K^n ⊗ K^p`, represented as a `p`-tuple of `m × n` frontal slices. -/
abbrev Tensor3 (K : Type*) (m n p : ℕ) := Fin p → Matrix (Fin m) (Fin n) K

/-- A rank-at-most-1 tensor `u ⊗ v ⊗ w` in slice form: `(rankOne u v w k) i j = u i * v j * w k`. -/
def rankOne {K : Type*} [Mul K] {m n p : ℕ}
    (u : Fin m → K) (v : Fin n → K) (w : Fin p → K) : Tensor3 K m n p :=
  fun k => Matrix.of fun i j => u i * v j * w k

/-- `HasRankLe T r` asserts that `T` is a sum of `r` rank-at-most-1 tensors over `K`. -/
def HasRankLe {K : Type*} [CommSemiring K] {m n p : ℕ}
    (T : Tensor3 K m n p) (r : ℕ) : Prop :=
  ∃ (u : Fin r → Fin m → K) (v : Fin r → Fin n → K) (w : Fin r → Fin p → K),
    ∀ (k : Fin p) (i : Fin m) (j : Fin n),
      T k i j = ∑ l : Fin r, u l i * v l j * w l k

/-- Maximal tensor rank over `K` in format `(m, n, p)` is at most `r`. -/
def MaxRankLe (K : Type*) [CommSemiring K] (m n p r : ℕ) : Prop :=
  ∀ T : Tensor3 K m n p, HasRankLe T r

/-- Exact maximal tensor rank over `K` in format `(m, n, p)` equals `r` (for `r ≥ 1`). -/
def ExactMaxRank (K : Type*) [CommSemiring K] (m n p r : ℕ) : Prop :=
  MaxRankLe K m n p r ∧ ∃ T : Tensor3 K m n p, ¬ HasRankLe T (r - 1)

theorem hasRankLe_zero {K : Type*} [CommSemiring K] {m n p : ℕ} :
    HasRankLe (0 : Tensor3 K m n p) 0 := by
  refine ⟨fun l => Fin.elim0 l, fun l => Fin.elim0 l, fun l => Fin.elim0 l, ?_⟩
  intro k i j
  simp

theorem hasRankLe_rankOne {K : Type*} [CommSemiring K] {m n p : ℕ}
    (u : Fin m → K) (v : Fin n → K) (w : Fin p → K) :
    HasRankLe (rankOne u v w) 1 := by
  refine ⟨fun _ => u, fun _ => v, fun _ => w, ?_⟩
  intro k i j
  simp [rankOne]

theorem hasRankLe_mono {K : Type*} [CommSemiring K] {m n p r₁ r₂ : ℕ}
    {T : Tensor3 K m n p} (h : HasRankLe T r₁) (hle : r₁ ≤ r₂) :
    HasRankLe T r₂ := by
  rcases h with ⟨u, v, w, hT⟩
  refine ⟨fun l => if hl : l.1 < r₁ then u ⟨l.1, hl⟩ else 0,
          fun l => if hl : l.1 < r₁ then v ⟨l.1, hl⟩ else 0,
          fun l => if hl : l.1 < r₁ then w ⟨l.1, hl⟩ else 0, ?_⟩
  intro k i j
  rw [hT k i j]
  symm
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun l : Fin r₂ => l.1 < r₁))
        (Finset.subset_univ _)]
  · refine Finset.sum_bij (fun l hl => ⟨l.1, (Finset.mem_filter.mp hl).2⟩) ?_ ?_ ?_ ?_
    · intro l _; exact Finset.mem_univ _
    · intro l₁ _ l₂ _ heq
      exact Fin.ext (by simpa using congrArg Fin.val heq)
    · intro l _
      refine ⟨⟨l.1, lt_of_lt_of_le l.2 hle⟩, ?_, by simp⟩
      simp [l.2]
    · intro l hl
      have hlt : l.1 < r₁ := (Finset.mem_filter.mp hl).2
      simp [hlt]
  · intro l _ hl
    have hge : ¬ l.1 < r₁ := by simpa using hl
    simp [hge]

theorem hasRankLe_add {K : Type*} [CommSemiring K] {m n p r₁ r₂ : ℕ}
    {T₁ T₂ : Tensor3 K m n p} (h₁ : HasRankLe T₁ r₁) (h₂ : HasRankLe T₂ r₂) :
    HasRankLe (T₁ + T₂) (r₁ + r₂) := by
  rcases h₁ with ⟨u₁, v₁, w₁, hT₁⟩
  rcases h₂ with ⟨u₂, v₂, w₂, hT₂⟩
  refine ⟨Fin.addCases u₁ u₂, Fin.addCases v₁ v₂, Fin.addCases w₁ w₂, ?_⟩
  intro k i j
  change T₁ k i j + T₂ k i j = _
  rw [hT₁ k i j, hT₂ k i j, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun l _ => ?_
    simp [Fin.addCases_left]
  · refine Finset.sum_congr rfl fun l _ => ?_
    simp [Fin.addCases_right]

/-- Left multiplication of all frontal slices by a matrix `P` does not increase tensor rank. -/
theorem hasRankLe_mul_left {K : Type*} [CommSemiring K] {m m' n p r : ℕ}
    (P : Matrix (Fin m') (Fin m) K) {T : Tensor3 K m n p} (h : HasRankLe T r) :
    HasRankLe (fun k => P * T k) r := by
  rcases h with ⟨u, v, w, hT⟩
  refine ⟨fun l i' => ∑ i : Fin m, P i' i * u l i, v, w, ?_⟩
  intro k i' j
  simp only [Matrix.mul_apply, hT, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Right multiplication of all frontal slices by a matrix `Q` does not increase tensor rank. -/
theorem hasRankLe_mul_right {K : Type*} [CommSemiring K] {m n n' p r : ℕ}
    (Q : Matrix (Fin n) (Fin n') K) {T : Tensor3 K m n p} (h : HasRankLe T r) :
    HasRankLe (fun k => T k * Q) r := by
  rcases h with ⟨u, v, w, hT⟩
  refine ⟨u, fun l j' => ∑ j : Fin n, v l j * Q j j', w, ?_⟩
  intro k i j'
  simp only [Matrix.mul_apply, hT, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Linear combination of frontal slices via a matrix `R` does not increase tensor rank. -/
theorem hasRankLe_slice_map {K : Type*} [CommSemiring K] {m n p p' r : ℕ}
    (R : Matrix (Fin p') (Fin p) K) {T : Tensor3 K m n p} (h : HasRankLe T r) :
    HasRankLe (fun k' => ∑ k : Fin p, R k' k • T k) r := by
  rcases h with ⟨u, v, w, hT⟩
  refine ⟨u, v, fun l k' => ∑ k : Fin p, R k' k * w l k, ?_⟩
  intro k' i j
  dsimp only
  have hsum : ∀ s : Finset (Fin p),
      (∑ k ∈ s, R k' k • T k) i j = ∑ k ∈ s, R k' k * T k i j := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum]
  simp only [hT, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Transposing every frontal slice preserves `HasRankLe`. -/
theorem hasRankLe_transpose {K : Type*} [CommSemiring K] {m n p r : ℕ}
    {T : Tensor3 K m n p} (h : HasRankLe T r) :
    HasRankLe (fun k => Matrix.transpose (T k)) r := by
  rcases h with ⟨u, v, w, hT⟩
  refine ⟨v, u, w, ?_⟩
  intro k j i
  simp only [Matrix.transpose_apply, hT]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- Mode-1 (row) slice view of `T`: `(modeA T i) j k = T k i j`. -/
def modeA {K : Type*} {m n p : ℕ} (T : Tensor3 K m n p) : Tensor3 K n p m :=
  fun i => Matrix.of fun j k => T k i j

/-- Mode-2 (column) slice view of `T`: `(modeB T j) i k = T k i j`. -/
def modeB {K : Type*} {m n p : ℕ} (T : Tensor3 K m n p) : Tensor3 K m p n :=
  fun j => Matrix.of fun i k => T k i j

theorem hasRankLe_modeA {K : Type*} [CommSemiring K] {m n p r : ℕ}
    {T : Tensor3 K m n p} (h : HasRankLe T r) :
    HasRankLe (modeA T) r := by
  rcases h with ⟨u, v, w, hT⟩
  refine ⟨v, w, u, ?_⟩
  intro i j k
  simp only [modeA, Matrix.of_apply, hT]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem hasRankLe_modeB {K : Type*} [CommSemiring K] {m n p r : ℕ}
    {T : Tensor3 K m n p} (h : HasRankLe T r) :
    HasRankLe (modeB T) r := by
  rcases h with ⟨u, v, w, hT⟩
  refine ⟨u, w, v, ?_⟩
  intro j i k
  simp only [modeB, Matrix.of_apply, hT]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- A tensor whose frontal slices are all diagonal `m × m` matrices has rank at most `m`. -/
theorem hasRankLe_of_diag {K : Type*} [CommRing K] {m p : ℕ}
    (d : Fin p → Fin m → K) :
    HasRankLe (fun k => Matrix.diagonal (d k)) m := by
  refine ⟨fun l i => if i = l then 1 else 0,
          fun l j => if j = l then 1 else 0,
          fun l k => d k l, ?_⟩
  intro k i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- Sanity check for `BM-1-MaxRank444`: the zero `4×4×4` tensor has rank ≤ 8, and `ExactMaxRank`
    is well-typed over `ℂ`. -/
theorem bm1_sanity_zero_rank_le_8 :
    HasRankLe (0 : Tensor3 ℂ 4 4 4) 8 :=
  hasRankLe_mono hasRankLe_zero (Nat.zero_le 8)

end Maxrank444
