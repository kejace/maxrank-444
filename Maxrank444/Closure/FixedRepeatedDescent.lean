module

public import Maxrank444.Closure.FixedRepeated

/-!
# Generic descent of the fixed-member eigenline alternative

The pointwise input is the right/left alternative of §2.2 of
`docs/research/step3_final_closure.md` (see also §2 of `step3_audit.md`).
Adjugate minors make each alternative closed on the rank-three locus.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.FixedRepeatedDescent

open scoped BigOperators

abbrev Coeff := MvPolynomial (Fin 4) ℂ

/-- Transposition of the frontal slices. -/
def transposeTensor (T : Tensor3 ℂ 4 4 4) : Tensor3 ℂ 4 4 4 :=
  fun k ↦ (T k).transpose

theorem transpose_combination (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector) :
    assemblyCombination (transposeTensor T) c = (assemblyCombination T c).transpose := by
  simp [assemblyCombination, transposeTensor, Matrix.transpose_sum]

/-- The matrix of evaluation on a vector, with slice coefficients as columns. -/
def orbitMatrix (T : Tensor3 ℂ 4 4 4) (e : AssemblyVector) : AssemblyMatrix :=
  fun i k ↦ (T k).mulVec e i

theorem orbitMatrix_mulVec (T : Tensor3 ℂ 4 4 4) (e c : AssemblyVector) :
    (orbitMatrix T e).mulVec c = (assemblyCombination T c).mulVec e := by
  ext i
  change (∑ k, (T k).mulVec e i * c k) = _
  simp only [assemblyCombination, Matrix.sum_mulVec, Matrix.smul_mulVec,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl (fun k _ ↦ mul_comm _ _)

theorem orbitMatrix_rank (T : Tensor3 ℂ 4 4 4) (e : AssemblyVector) :
    (orbitMatrix T e).rank = Module.finrank ℂ (step3Orbit T e) := by
  have hr : LinearMap.range (orbitMatrix T e).mulVecLin = step3Orbit T e := by
    rw [step3Orbit, ← Submodule.span_eq (LinearMap.range (orbitMatrix T e).mulVecLin)]
    congr 1
    ext x
    change (∃ c, (orbitMatrix T e).mulVec c = x) ↔
      ∃ c, (assemblyCombination T c).mulVec e = x
    simp only [orbitMatrix_mulVec]
  change Module.finrank ℂ (LinearMap.range (orbitMatrix T e).mulVecLin) = _
  rw [hr]

theorem orbit_smul_le_two (T : Tensor3 ℂ 4 4 4) (e : AssemblyVector)
    (he : Module.finrank ℂ (step3Orbit T e) ≤ 2) (a : ℂ) :
    Module.finrank ℂ (step3Orbit T (a • e)) ≤ 2 := by
  apply le_trans (Submodule.finrank_mono ?_) he
  apply Submodule.span_le.mpr
  rintro _ ⟨c, rfl⟩
  change (assemblyCombination T c).mulVec (a • e) ∈ _
  rw [Matrix.mulVec_smul]
  exact Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_range_self c))

theorem kernel_span (A : AssemblyMatrix) (hA : A.rank = 3)
    (e : AssemblyVector) (he : e ≠ 0) (hAe : A.mulVec e = 0) :
    LinearMap.ker A.mulVecLin = Submodule.span ℂ {e} := by
  have hd := A.mulVecLin.finrank_range_add_finrank_ker
  change A.rank + Module.finrank ℂ (LinearMap.ker A.mulVecLin) =
    Module.finrank ℂ AssemblyVector at hd
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hA] at hd
  exact eq_span_singleton_of_mem_of_finrank_eq_one (by omega) hAe he

theorem adjugate_zero_of_rank_le_two (A : AssemblyMatrix) (hA : A.rank ≤ 2) :
    A.adjugate = 0 := by
  have hminor (r s : Fin 3 → Fin 4) : (A.submatrix r s).det = 0 := by
    by_contra h
    have hr := Matrix.rank_submatrix_le A r s
    have hd := Matrix.rank_of_det_ne_zero h
    simp only [Fintype.card_fin] at hd
    omega
  ext i j
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, hminor, mul_zero]
  rfl

private theorem block_adjugate_ne_zero (r : ℕ) (hr : 3 ≤ r) (hr4 : r ≤ 4) :
    (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℂ)
      (0 : Matrix (Fin r) (Fin (4 - r)) ℂ) 0 0).adjugate ≠ 0 := by
  have hcases : r = 3 ∨ r = 4 := by omega
  rcases hcases with rfl | rfl
  · intro h
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_zero, Matrix.fromBlocks_diagonal,
      Matrix.adjugate_diagonal] at h
    have he := congrFun (congrFun h (Sum.inr 0)) (Sum.inr 0)
    simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply] at he
    have ho : (∏ j ∈ Finset.univ.erase (Sum.inr (0 : Fin (4 - 3))),
        (Sum.elim (fun _ : Fin 3 ↦ (1 : ℂ)) (fun _ : Fin (4 - 3) ↦ 0)) j) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      cases j with
      | inl j => rfl
      | inr j => fin_cases j; simp at hj
    rw [ho] at he
    exact one_ne_zero he
  · intro h
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_zero, Matrix.fromBlocks_diagonal,
      Matrix.adjugate_diagonal] at h
    have he := congrFun (congrFun h (Sum.inl 0)) (Sum.inl 0)
    simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply] at he
    have ho : (∏ j ∈ Finset.univ.erase (Sum.inl (0 : Fin 4)),
        (Sum.elim (fun _ : Fin 4 ↦ (1 : ℂ)) (fun _ : Fin (4 - 4) ↦ 0)) j) = 1 := by
      apply Finset.prod_eq_one
      intro j _
      cases j with
      | inl j => rfl
      | inr j => exact Fin.elim0 j
    rw [ho] at he
    exact one_ne_zero he

theorem rank_le_two_of_adjugate_zero (A : AssemblyMatrix) (hA : A.adjugate = 0) :
    A.rank ≤ 2 := by
  by_contra hr
  obtain ⟨V, U, e, _, _, hnormal⟩ := Matrix.exists_rank_normal_form A
  have hadj : (V * A * U).adjugate = 0 := by
    rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, hA,
      Matrix.zero_mul, Matrix.mul_zero]
  rw [hnormal, Matrix.adjugate_submatrix_equiv_self] at hadj
  apply block_adjugate_ne_zero A.rank (by omega)
    (by simpa using Matrix.rank_le_width A)
  exact Matrix.submatrix_injective e.surjective e.surjective hadj

/-- A rank-three kernel has a small orbit exactly when every adjugate column
has a small orbit. Zero columns cause no exceptional chart. -/
theorem eigenline_iff_adjugate_orbits (T : Tensor3 ℂ 4 4 4) (A : AssemblyMatrix)
    (hA : A.rank = 3) (hdet : A.det = 0) :
    (∃ e : AssemblyVector, e ≠ 0 ∧ A.mulVec e = 0 ∧
      Module.finrank ℂ (step3Orbit T e) ≤ 2) ↔
    ∀ j : Fin 4, (orbitMatrix T (fun i ↦ A.adjugate i j)).adjugate = 0 := by
  have hcol (j : Fin 4) : A.mulVec (fun i ↦ A.adjugate i j) = 0 := by
    have hh := Matrix.mul_adjugate A
    rw [hdet, zero_smul] at hh
    ext i
    exact congrFun (congrFun hh i) j
  constructor
  · rintro ⟨e, he, hAe, horbit⟩ j
    have hm : (fun i ↦ A.adjugate i j) ∈ Submodule.span ℂ {e} := by
      rw [← kernel_span A hA e he hAe]
      exact hcol j
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm
    apply adjugate_zero_of_rank_le_two
    rw [orbitMatrix_rank, ← ha]
    exact orbit_smul_le_two T e horbit a
  · intro h
    have hn : A.adjugate ≠ 0 := by
      intro hz
      have := rank_le_two_of_adjugate_zero A hz
      omega
    obtain ⟨i, j, hij⟩ : ∃ i j, A.adjugate i j ≠ 0 := by
      by_contra! hz
      exact hn (by ext i j; exact hz i j)
    refine ⟨fun i ↦ A.adjugate i j, ?_, hcol j, ?_⟩
    · intro hz
      exact hij (congrFun hz i)
    · rw [← orbitMatrix_rank]
      exact rank_le_two_of_adjugate_zero _ (h j)

/-- Polynomial matrix of the centered slice. -/
def centeredMatrix (T : Tensor3 ℂ 4 4 4) (ell : AssemblyVector →ₗ[ℂ] ℂ) :
    Matrix (Fin 4) (Fin 4) Coeff :=
  fun i j ↦ (∑ k, MvPolynomial.C (T k i j) * MvPolynomial.X k) -
    if i = j then step3LinearPolynomial ell else 0

theorem centeredMatrix_eval (T : Tensor3 ℂ 4 4 4)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (c : AssemblyVector) :
    (MvPolynomial.eval c).mapMatrix (centeredMatrix T ell) =
      assemblyCombination T c - ell c • 1 := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, centeredMatrix,
    map_sub, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    assemblyCombination,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  split_ifs <;> simp only [map_zero, step3_linear_polynomial_eval, mul_one, mul_zero]
    <;> congr 1 <;> exact Finset.sum_congr rfl (fun k _ ↦ mul_comm _ _)

/-- Cubic orbit minors of an adjugate column, encoded without choosing a pivot. -/
def orbitMinors (T : Tensor3 ℂ 4 4 4) (A : Matrix (Fin 4) (Fin 4) Coeff)
    (j : Fin 4) : Matrix (Fin 4) (Fin 4) Coeff :=
  Matrix.adjugate (fun i k ↦ ∑ n, MvPolynomial.C (T k i n) * A.adjugate n j)

theorem orbitMinors_eval (T : Tensor3 ℂ 4 4 4)
    (A : Matrix (Fin 4) (Fin 4) Coeff) (c : AssemblyVector) (j : Fin 4) :
    (MvPolynomial.eval c).mapMatrix (orbitMinors T A j) =
      (orbitMatrix T (fun i ↦ ((MvPolynomial.eval c).mapMatrix A).adjugate i j)).adjugate := by
  unfold orbitMinors
  refine ((MvPolynomial.eval c).map_adjugate _).trans ?_
  apply congrArg Matrix.adjugate
  ext i k
  change MvPolynomial.eval c (∑ n, MvPolynomial.C (T k i n) * A.adjugate n j) =
    ∑ n, T k i n * ((MvPolynomial.eval c).mapMatrix A).adjugate n j
  simp only [map_sum, map_mul, MvPolynomial.eval_C]
  apply Finset.sum_congr rfl
  intro n _
  congr 1
  exact congrFun (congrFun ((MvPolynomial.eval c).map_adjugate A) n) j

/-- A finite conjunction of polynomial equations cannot switch sides on a
nonempty affine open. -/
theorem general_closed_alternative {ι κ : Type*}
    (p : ι → Coeff) (r : κ → Coeff) (P : AssemblyVector → Prop)
    (h : Step3GeneralOn Set.univ (fun c ↦ P c ∧
      ((∀ i, MvPolynomial.eval c (p i) = 0) ∨
        ∀ j, MvPolynomial.eval c (r j) = 0))) :
    Step3GeneralOn Set.univ (fun c ↦ P c ∧ ∀ i, MvPolynomial.eval c (p i) = 0) ∨
      Step3GeneralOn Set.univ (fun c ↦ P c ∧ ∀ j, MvPolynomial.eval c (r j) = 0) := by
  classical
  obtain ⟨q, hq, h⟩ := h
  by_cases hp : ∀ c, MvPolynomial.eval c q ≠ 0 → ∀ i, MvPolynomial.eval c (p i) = 0
  · exact Or.inl ⟨q, hq, fun c hc hn ↦ ⟨(h c hc hn).1, hp c hn⟩⟩
  · push Not at hp
    obtain ⟨c₀, hq₀, i, hi⟩ := hp
    refine Or.inr ⟨q * p i, ⟨c₀, Set.mem_univ _, ?_⟩, ?_⟩
    · simpa only [map_mul] using mul_ne_zero hq₀ hi
    · intro c hc hn
      have hs := mul_ne_zero_iff.mp (by simpa only [map_mul] using hn)
      obtain ⟨hP, hpr⟩ := h c hc hs.1
      exact ⟨hP, hpr.resolve_left (fun hp ↦ hs.2 (hp i))⟩

/-- Frontal transposition is one of the six recorded mode permutations. -/
theorem transpose_permute (T : Tensor3 ℂ 4 4 4) (m : Fin 6) :
    transposeTensor (assemblyPermute m T) =
      assemblyPermute (![5, 4, 3, 2, 1, 0] m) T := by
  fin_cases m <;> rfl

theorem transpose_involutive (T : Tensor3 ℂ 4 4 4) :
    transposeTensor (transposeTensor T) = T := rfl

theorem reduces_transpose_left {T U : Tensor3 ℂ 4 4 4}
    (h : AssemblyReducesTo T U) : AssemblyReducesTo (transposeTensor T) U := by
  obtain ⟨P, Q, R, m, hm⟩ := h
  refine ⟨P, Q, R, ![5, 4, 3, 2, 1, 0] m, ?_⟩
  rw [hm, transpose_permute]

theorem reduces_refl (T : Tensor3 ℂ 4 4 4) : AssemblyReducesTo T T := by
  refine ⟨1, 1, 1, 0, ?_⟩
  simp [assemblyPermute, Matrix.one_apply]

theorem reduces_to_transpose (T : Tensor3 ℂ 4 4 4) :
    AssemblyReducesTo T (transposeTensor T) := by
  simpa only [transpose_involutive] using reduces_transpose_left (reduces_refl (transposeTensor T))

theorem smallSlice_of_transpose {T : Tensor3 ℂ 4 4 4}
    (h : AssemblySmallSlice (transposeTensor T)) : AssemblySmallSlice T := by
  obtain ⟨m, c, hc, hr⟩ := h
  fin_cases m
  · refine ⟨0, c, hc, ?_⟩
    change (assemblyCombination T c).rank ≤ 1
    change (assemblyCombination (transposeTensor T) c).rank ≤ 1 at hr
    simpa only [transpose_combination, Matrix.rank_transpose] using hr
  · exact ⟨2, c, hc, hr⟩
  · exact ⟨1, c, hc, hr⟩

theorem standing_transpose (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T) :
    AssemblyStanding (transposeTensor T) := by
  refine ⟨?_, fun h ↦ hT.2.1 (smallSlice_of_transpose h), ?_⟩
  · change (T 0).transpose = 1
    rw [hT.1, Matrix.transpose_one]
  · rintro ⟨U, hred, hU⟩
    apply hT.2.2
    exact ⟨U, by simpa only [transpose_involutive] using reduces_transpose_left hred, hU⟩

theorem repeatedFactor_transpose (T : Tensor3 ℂ 4 4 4)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell) :
    Step3RepeatedFactor (transposeTensor T) ell := by
  obtain ⟨hell, Q, hQ⟩ := hf
  exact ⟨hell, Q, fun c ↦ by rw [transpose_combination, Matrix.det_transpose, hQ]⟩

/-- An affine section through the open's witness descends it to `ker ell`.
An open in the full coefficient space need not itself meet that hyperplane. -/
theorem general_center_descent (ell : AssemblyVector →ₗ[ℂ] ℂ)
    (hell : ell (Pi.single 0 1) = 1) (P : AssemblyVector → Prop)
    (h : Step3GeneralOn Set.univ (fun c ↦ P (c - ell c • Pi.single 0 1))) :
    Step3GeneralOn (ell.ker : Set AssemblyVector) P := by
  obtain ⟨q, ⟨c₀, _, hq₀⟩, hq⟩ := h
  let a : AssemblyVector := ell c₀ • Pi.single 0 1
  let q' := MvPolynomial.eval₂ MvPolynomial.C
    (fun i ↦ MvPolynomial.X i + MvPolynomial.C (a i)) q
  have heval (b : AssemblyVector) : MvPolynomial.eval b q' =
      MvPolynomial.eval (b + a) q := by
    dsimp only [q']
    rw [← MvPolynomial.eval_assoc]
    apply congrArg (fun z ↦ MvPolynomial.eval z q)
    ext i
    simp
  have ha : ell a = ell c₀ := by simp [a, hell]
  have hb₀ : ell (c₀ - a) = 0 := by rw [map_sub, ha, sub_self]
  refine ⟨q', ⟨c₀ - a, hb₀, ?_⟩, ?_⟩
  · simpa only [heval, sub_add_cancel] using hq₀
  · intro b hb hqb
    have hb' : ell b = 0 := hb
    have hqba : MvPolynomial.eval (b + a) q ≠ 0 := by rwa [← heval]
    have hp := hq (b + a) (Set.mem_univ _) hqba
    have he : b + a - ell (b + a) • Pi.single 0 1 = b := by
      rw [map_add, hb', zero_add, ha]
      exact add_sub_cancel_right b a
    simpa only [he] using hp

/-- The right eigenline alternative, with the orbit measured in the full slice space. -/
def rightAlternative (T : Tensor3 ℂ 4 4 4) (ell : AssemblyVector →ₗ[ℂ] ℂ)
    (c : AssemblyVector) : Prop :=
  ∃ e : AssemblyVector, e ≠ 0 ∧
    (assemblyCombination T c).mulVec e = ell c • e ∧
      Module.finrank ℂ (step3Orbit T e) ≤ 2

theorem centered_det_zero (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (c : AssemblyVector) : (assemblyCombination T c - ell c • 1).det = 0 := by
  rw [← FixedRepeated.centered_combination T hT]
  obtain ⟨hell, Q, hQ⟩ := hf
  rw [hQ, FixedRepeated.centered_mem ell hell]
  simp

theorem rightAlternative_iff_minors (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (c : AssemblyVector) (hr : (assemblyCombination T c - ell c • 1).rank = 3) :
    rightAlternative T ell c ↔ ∀ j i k,
      MvPolynomial.eval c (orbitMinors T (centeredMatrix T ell) j i k) = 0 := by
  rw [rightAlternative]
  have he := eigenline_iff_adjugate_orbits T _ hr (centered_det_zero T hT ell hf c)
  have hv (j i k : Fin 4) :
      MvPolynomial.eval c (orbitMinors T (centeredMatrix T ell) j i k) =
      (orbitMatrix T (fun n ↦
        (assemblyCombination T c - ell c • 1).adjugate n j)).adjugate i k := by
    have hh := orbitMinors_eval T (centeredMatrix T ell) c j
    rw [centeredMatrix_eval] at hh
    exact congrFun (congrFun hh i) k
  simp only [hv]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    sub_eq_zero] at he
  constructor
  · intro h j i k
    exact congrFun (congrFun (he.mp h j) i) k
  · intro h
    apply he.mpr
    intro j
    ext i k
    exact h j i k

/-- A uniformly selected right alternative descends to the repeated plane. -/
theorem orbitKernelInput_of_general_right (T : Tensor3 ℂ 4 4 4)
    (hT : T 0 = 1) (ell : AssemblyVector →ₗ[ℂ] ℂ)
    (hf : Step3RepeatedFactor T ell)
    (h : Step3GeneralOn Set.univ (fun c ↦
      (assemblyCombination T c - ell c • 1).rank = 3 ∧ rightAlternative T ell c)) :
    Step3OrbitKernelInput T ell := by
  apply general_center_descent ell hf.1
  obtain ⟨q, hq, h⟩ := h
  refine ⟨q, hq, ?_⟩
  intro c hc hn
  obtain ⟨hr, e, he, hMe, ho⟩ := h c hc hn
  rw [FixedRepeated.centered_combination T hT]
  exact ⟨hr, e, he, by simp only [Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, hMe, sub_self], ho⟩

/-- Generic descent of the pointwise right/left alternative. The left orbit
is, by definition, the right orbit for the transposed tensor. -/
theorem planeInput_of_general_rank_three_alternative (T : Tensor3 ℂ 4 4 4)
    (hT : AssemblyStanding T) (ell : AssemblyVector →ₗ[ℂ] ℂ)
    (hf : Step3RepeatedFactor T ell)
    (h : Step3GeneralOn Set.univ (fun c ↦
      (assemblyCombination T c - ell c • 1).rank = 3 ∧
        (rightAlternative T ell c ∨ rightAlternative (transposeTensor T) ell c))) :
    Step3PlaneInput T := by
  let p : Fin 4 × Fin 4 × Fin 4 → Coeff := fun a ↦
    orbitMinors T (centeredMatrix T ell) a.1 a.2.1 a.2.2
  let r : Fin 4 × Fin 4 × Fin 4 → Coeff := fun a ↦
    orbitMinors (transposeTensor T) (centeredMatrix (transposeTensor T) ell)
      a.1 a.2.1 a.2.2
  have hrank (c : AssemblyVector) :
      (assemblyCombination (transposeTensor T) c - ell c • 1).rank =
        (assemblyCombination T c - ell c • 1).rank := by
    have he : assemblyCombination (transposeTensor T) c - ell c • 1 =
        (assemblyCombination T c - ell c • 1).transpose := by
      simp only [transpose_combination, Matrix.transpose_sub, Matrix.transpose_smul,
        Matrix.transpose_one]
    rw [he, Matrix.rank_transpose]
  have hclosed : Step3GeneralOn Set.univ (fun c ↦
      (assemblyCombination T c - ell c • 1).rank = 3 ∧
        ((∀ i, MvPolynomial.eval c (p i) = 0) ∨
          ∀ i, MvPolynomial.eval c (r i) = 0)) := by
    obtain ⟨q, hq, h⟩ := h
    refine ⟨q, hq, ?_⟩
    intro c hc hn
    obtain ⟨hr, ha | ha⟩ := h c hc hn
    · exact ⟨hr, Or.inl (fun a ↦
        (rightAlternative_iff_minors T hT.1 ell hf c hr).mp ha a.1 a.2.1 a.2.2)⟩
    · exact ⟨hr, Or.inr (fun a ↦
        (rightAlternative_iff_minors (transposeTensor T) (standing_transpose T hT).1
          ell (repeatedFactor_transpose T ell hf) c ((hrank c).trans hr)).mp ha
            a.1 a.2.1 a.2.2)⟩
  rcases general_closed_alternative p r _ hclosed with hR | hL
  · refine ⟨T, reduces_refl T, hT, ell, hf, ?_⟩
    apply orbitKernelInput_of_general_right T hT.1 ell hf
    obtain ⟨q, hq, hqR⟩ := hR
    refine ⟨q, hq, ?_⟩
    intro c hc hn
    obtain ⟨hr, hp⟩ := hqR c hc hn
    exact ⟨hr, (rightAlternative_iff_minors T hT.1 ell hf c hr).mpr
      (fun j i k ↦ hp (j, i, k))⟩
  · have hTT := standing_transpose T hT
    have hfT := repeatedFactor_transpose T ell hf
    refine ⟨transposeTensor T, reduces_to_transpose T, hTT, ell, hfT, ?_⟩
    apply orbitKernelInput_of_general_right (transposeTensor T) hTT.1 ell hfT
    obtain ⟨q, hq, hqL⟩ := hL
    refine ⟨q, hq, ?_⟩
    intro c hc hn
    obtain ⟨hr, hp⟩ := hqL c hc hn
    have hrT := (hrank c).trans hr
    exact ⟨hrT, (rightAlternative_iff_minors (transposeTensor T) hTT.1 ell hfT c hrT).mpr
      (fun j i k ↦ hp (j, i, k))⟩

/-- A scalar shift of a cyclic matrix has corank at most one. -/
theorem cyclic_shift_rank_ge_three (M : AssemblyMatrix) (hM : AssemblyCyclic M)
    (μ : ℂ) : 3 ≤ (M - μ • 1).rank := by
  obtain ⟨x, hx⟩ := hM
  let E := LinearMap.range (M - μ • 1).mulVecLin ⊔ Submodule.span ℂ {x}
  have hstable (y : AssemblyVector) (hy : y ∈ E) : M.mulVec y ∈ E := by
    have hr : (M - μ • 1).mulVec y ∈ E :=
      (le_sup_left : LinearMap.range (M - μ • 1).mulVecLin ≤ E) ⟨y, rfl⟩
    have hs : μ • y ∈ E := E.smul_mem μ hy
    simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      sub_add_cancel] using E.add_mem hr hs
  have hpowers (k : ℕ) : (M ^ k).mulVec x ∈ E := by
    induction k with
    | zero =>
      simpa only [pow_zero, Matrix.one_mulVec] using
        ((le_sup_right : Submodule.span ℂ {x} ≤ E) (Submodule.mem_span_singleton_self x))
    | succ k ih =>
      simpa only [Matrix.mulVec_mulVec, ← pow_succ'] using hstable _ ih
  have hspan : Submodule.span ℂ (Set.range (fun i : Fin 4 ↦ (M ^ i.val).mulVec x)) = ⊤ :=
    LinearIndependent.span_eq_top_of_card_eq_finrank' hx (by simp)
  have htop : E = ⊤ := by
    apply top_unique
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hpowers i.val
  have hx₀ : x ≠ 0 := by
    simpa only [Fin.val_zero, pow_zero, Matrix.one_mulVec] using
      (LinearIndependent.ne_zero (0 : Fin 4) hx)
  have hd := Submodule.finrank_add_le_finrank_add_finrank
    (LinearMap.range (M - μ • 1).mulVecLin) (Submodule.span ℂ {x})
  change Module.finrank ℂ E ≤ (M - μ • 1).rank +
    Module.finrank ℂ (Submodule.span ℂ {x}) at hd
  rw [htop, finrank_top, finrank_span_singleton hx₀] at hd
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
  omega

theorem cyclic_centered_rank_three (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (c : AssemblyVector) (hcyc : AssemblyCyclic (assemblyCombination T c)) :
    (assemblyCombination T c - ell c • 1).rank = 3 := by
  let A := assemblyCombination T c - ell c • (1 : AssemblyMatrix)
  have hl : 3 ≤ A.rank := cyclic_shift_rank_ge_three _ hcyc _
  obtain ⟨e, he, hAe⟩ :=
    Matrix.exists_mulVec_eq_zero_iff.mpr (centered_det_zero T hT ell hf c)
  have hs : Submodule.span ℂ {e} ≤ LinearMap.ker A.mulVecLin := by
    apply Submodule.span_le.mpr
    rintro _ (rfl : _ = e)
    exact hAe
  have hk : 1 ≤ Module.finrank ℂ (LinearMap.ker A.mulVecLin) := by
    simpa only [finrank_span_singleton he] using Submodule.finrank_mono hs
  have hd := A.mulVecLin.finrank_range_add_finrank_ker
  change A.rank + Module.finrank ℂ (LinearMap.ker A.mulVecLin) =
    Module.finrank ℂ AssemblyVector at hd
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
  change A.rank = 3
  omega

/-- The only remaining mathematical input is the pointwise alternative on a
nonempty coefficient open of cyclic slices, supplied by the Jordan tests. -/
theorem planeInput_of_general_cyclic_alternative (T : Tensor3 ℂ 4 4 4)
    (hT : AssemblyStanding T) (ell : AssemblyVector →ₗ[ℂ] ℂ)
    (hf : Step3RepeatedFactor T ell)
    (h : Step3GeneralOn Set.univ (fun c ↦
      AssemblyCyclic (assemblyCombination T c) ∧
        (rightAlternative T ell c ∨ rightAlternative (transposeTensor T) ell c))) :
    Step3PlaneInput T := by
  apply planeInput_of_general_rank_three_alternative T hT ell hf
  obtain ⟨q, hq, h⟩ := h
  exact ⟨q, hq, fun c hc hn ↦
    ⟨cyclic_centered_rank_three T hT.1 ell hf c (h c hc hn).1, (h c hc hn).2⟩⟩

/-- The transposed right alternative is precisely the left eigenrow
alternative, with the orbit under all transposed slices. -/
theorem left_alternative_iff (T : Tensor3 ℂ 4 4 4)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (c : AssemblyVector) :
    rightAlternative (transposeTensor T) ell c ↔
      ∃ e : AssemblyVector, e ≠ 0 ∧
        Matrix.vecMul e (assemblyCombination T c) = ell c • e ∧
          Module.finrank ℂ (step3Orbit (transposeTensor T) e) ≤ 2 := by
  simp only [rightAlternative, transpose_combination, Matrix.mulVec_transpose]

/-- Freeze the auxiliary symmetrizer parameters at one chart witness.
This interface applies directly to a polynomial open obtained from a rational
cyclic/symmetrizer chart, without importing that chart's implementation. -/
theorem coefficient_general_of_chart (P : AssemblyVector → Prop)
    (q : MvPolynomial (Fin 4 ⊕ Fin 4) ℂ)
    (hne : ∃ c s : AssemblyVector, MvPolynomial.eval (Sum.elim c s) q ≠ 0)
    (h : ∀ c s : AssemblyVector, MvPolynomial.eval (Sum.elim c s) q ≠ 0 → P c) :
    Step3GeneralOn Set.univ P := by
  obtain ⟨c₀, s₀, h₀⟩ := hne
  let p : Coeff := MvPolynomial.eval₂ MvPolynomial.C
    (Sum.elim MvPolynomial.X (fun i ↦ MvPolynomial.C (s₀ i))) q
  have heval (c : AssemblyVector) :
      MvPolynomial.eval c p = MvPolynomial.eval (Sum.elim c s₀) q := by
    dsimp only [p]
    rw [← MvPolynomial.eval_assoc]
    apply congrArg (fun z ↦ MvPolynomial.eval z q)
    ext i
    cases i <;> simp
  refine ⟨p, ⟨c₀, Set.mem_univ _, ?_⟩, ?_⟩
  · rwa [heval]
  · intro c _ hc
    exact h c s₀ (by rwa [← heval])

/-- Chart form of the descent theorem, for use after `general_chart` has
pulled back the original `AssemblyGeneral` witness. -/
theorem planeInput_of_cyclic_chart_alternative (T : Tensor3 ℂ 4 4 4)
    (hT : AssemblyStanding T) (ell : AssemblyVector →ₗ[ℂ] ℂ)
    (hf : Step3RepeatedFactor T ell)
    (q : MvPolynomial (Fin 4 ⊕ Fin 4) ℂ)
    (hne : ∃ c s : AssemblyVector, MvPolynomial.eval (Sum.elim c s) q ≠ 0)
    (h : ∀ c s : AssemblyVector, MvPolynomial.eval (Sum.elim c s) q ≠ 0 →
      AssemblyCyclic (assemblyCombination T c) ∧
        (rightAlternative T ell c ∨ rightAlternative (transposeTensor T) ell c)) :
    Step3PlaneInput T :=
  planeInput_of_general_cyclic_alternative T hT ell hf
    (coefficient_general_of_chart _ q hne h)

end Maxrank444.FixedRepeatedDescent
