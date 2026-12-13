module

public import Maxrank444.Closure.Step1Pfaffian

/-!
# Algebra for the zero-Pfaffian component cover

The decomposable-form and cyclic-eigenline arguments of §2.2 of
`docs/research/step1_omega_pfaffian.md` (audited in `step1_audit_partA.md`).
All auxiliary declarations are scoped to `ZeroComponentCover`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step1Closure.ZeroComponentCover

open scoped BigOperators Matrix
open UpperBound.Step1Pfaffian

/-- The alternating product of two covectors, in matrix coordinates. -/
def wedge (u v : AssemblyVector) : AssemblyMatrix :=
  fun i j ↦ u i * v j - u j * v i

theorem wedge_transpose (u v : AssemblyVector) :
    (wedge u v).transpose = -wedge u v := by
  ext i j
  change u j * v i - u i * v j = -(u i * v j - u j * v i)
  ring

theorem pfaffian_wedge (u v : AssemblyVector) :
    assemblyPfaffian (wedge u v) = 0 := by
  unfold assemblyPfaffian wedge
  ring

/-- Contraction of a decomposable skew form. -/
theorem wedge_mulVec (u v x : AssemblyVector) :
    (wedge u v).mulVec x = (v ⬝ᵥ x) • u - (u ⬝ᵥ x) • v := by
  ext i
  simp only [wedge, Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> ring

/-- The common-factor branch of the decomposable-family classification gives
exactly the hyperplane incidence condition used by the component cover. -/
theorem hyperplaneComponent_of_common_factor (M A : AssemblyMatrix)
    (u : AssemblyVector) (hu : u ≠ 0)
    (h : ∀ ω : AssemblyMatrix, ω.transpose = ω → ω * M = M.transpose * ω →
      ∃ v : AssemblyVector, assemblySkewFor ω A = wedge u v) :
    HyperplaneComponent M A := by
  let f := dotProductEquiv ℂ (Fin 4) u
  have hf : f ≠ 0 := by simpa [f] using hu
  refine ⟨LinearMap.ker f, ?_, ?_⟩
  · have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hf
    norm_num [Module.finrank_pi] at hd
    omega
  · intro ω hω hM x hx y hy
    obtain ⟨v, hv⟩ := h ω hω hM
    have hx' : u ⬝ᵥ x = 0 := hx
    have hy' : u ⬝ᵥ y = 0 := hy
    rw [hv, wedge_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      dotProduct_comm x u, hx', hy']
    simp

/-- The Plücker equation on the chart where entry `(0,1)` is nonzero. -/
theorem plucker_zero_one (S : AssemblyMatrix) (hS : S.transpose = -S)
    (hpf : assemblyPfaffian S = 0) (i j : Fin 4) :
    S 0 1 * S i j = S 0 i * S 1 j - S 0 j * S 1 i := by
  have hs (a b : Fin 4) : S b a = -S a b := congrFun (congrFun hS a) b
  have hd (a : Fin 4) : S a a = 0 := CharZero.eq_neg_self_iff.mp (hs a a)
  change S 0 1 * S 2 3 - S 0 2 * S 1 3 + S 0 3 * S 1 2 = 0 at hpf
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.reduceFinMk, hd, hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3] <;>
    first | ring1 | linear_combination hpf | linear_combination -hpf

/-- An explicit exact decomposition of a zero-Pfaffian form on this chart. -/
theorem eq_wedge_of_entry_ne_zero (S : AssemblyMatrix) (hS : S.transpose = -S)
    (hpf : assemblyPfaffian S = 0) (h01 : S 0 1 ≠ 0) :
    S = wedge (fun i ↦ S 0 i) (fun i ↦ S 1 i / S 0 1) := by
  ext i j
  change S i j = S 0 i * (S 1 j / S 0 1) - S 0 j * (S 1 i / S 0 1)
  apply (mul_left_cancel₀ h01)
  calc
    S 0 1 * S i j = S 0 i * S 1 j - S 0 j * S 1 i :=
      plucker_zero_one S hS hpf i j
    _ = S 0 1 * (S 0 i * (S 1 j / S 0 1) - S 0 j * (S 1 i / S 0 1)) := by
      field_simp

/-- A simultaneous permutation of the two indices preserves zero Pfaffian. -/
theorem pfaffian_zero_submatrix (S : AssemblyMatrix) (hS : S.transpose = -S)
    (hpf : assemblyPfaffian S = 0) (e : Fin 4 ≃ Fin 4) :
    assemblyPfaffian (S.submatrix e e) = 0 := by
  have hs : (S.submatrix e e).transpose = -S.submatrix e e := by
    ext i j
    exact congrFun (congrFun hS (e i)) (e j)
  have hd : (S.submatrix e e).det = 0 := by
    rw [Matrix.det_submatrix_equiv_self, det_eq_pf4_sq S hS]
    change assemblyPfaffian S ^ 2 = 0
    rw [hpf, zero_pow two_ne_zero]
  have he := det_eq_pf4_sq (S.submatrix e e) hs
  change (S.submatrix e e).det = assemblyPfaffian (S.submatrix e e) ^ 2 at he
  exact eq_zero_of_pow_eq_zero (he.symm.trans hd)

/-- Every skew form of zero Pfaffian is decomposable, including the zero form.
The nonzero-entry chart is reached by a permutation, so there is no genericity
assumption on the form. -/
theorem exists_wedge (S : AssemblyMatrix) (hS : S.transpose = -S)
    (hpf : assemblyPfaffian S = 0) : ∃ u v : AssemblyVector, S = wedge u v := by
  classical
  by_cases hz : S = 0
  · refine ⟨0, 0, ?_⟩
    rw [hz]
    ext i j
    simp [wedge]
  obtain ⟨p, q, hpq⟩ : ∃ p q, S p q ≠ 0 := by
    by_contra! h
    exact hz (by ext i j; exact h i j)
  have hne : p ≠ q := by
    intro he
    subst q
    exact hpq (CharZero.eq_neg_self_iff.mp (congrFun (congrFun hS p) p))
  let e₀ := Equiv.swap (0 : Fin 4) p
  let r := e₀.symm q
  have hr : r ≠ 0 := by
    intro he
    have hq : q = p := by
      calc
        q = e₀ r := (e₀.apply_symm_apply q).symm
        _ = e₀ 0 := congrArg e₀ he
        _ = p := Equiv.swap_apply_left 0 p
    exact hne hq.symm
  let e := (Equiv.swap (1 : Fin 4) r).trans e₀
  have he₀ : e 0 = p := by
    change e₀ (Equiv.swap 1 r 0) = p
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hr)]
    exact Equiv.swap_apply_left 0 p
  have he₁ : e 1 = q := by
    change e₀ (Equiv.swap 1 r 1) = q
    rw [Equiv.swap_apply_left]
    exact e₀.apply_symm_apply q
  let R := S.submatrix e e
  have hR : R.transpose = -R := by
    ext i j
    exact congrFun (congrFun hS (e i)) (e j)
  have hR01 : R 0 1 ≠ 0 := by simpa only [R, Matrix.submatrix_apply, he₀, he₁] using hpq
  have hw := eq_wedge_of_entry_ne_zero R hR (pfaffian_zero_submatrix S hS hpf e) hR01
  refine ⟨fun i ↦ R 0 (e.symm i), fun i ↦ R 1 (e.symm i) / R 0 1, ?_⟩
  ext i j
  have he := congrFun (congrFun hw (e.symm i)) (e.symm j)
  simpa only [R, Matrix.submatrix_apply, Equiv.apply_symm_apply, wedge] using he

/-- The pointwise equivalence used before classifying linear skew families. -/
theorem pfaffian_zero_iff_decomposable (S : AssemblyMatrix) (hS : S.transpose = -S) :
    assemblyPfaffian S = 0 ↔ ∃ u v : AssemblyVector, S = wedge u v :=
  ⟨exists_wedge S hS, fun ⟨u, v, he⟩ ↦ he ▸ pfaffian_wedge u v⟩

/-- Polarization gives the pairwise incidence equation for a linear family. -/
theorem polar_eq_zero (S T : AssemblyMatrix)
    (hS : assemblyPfaffian S = 0) (hT : assemblyPfaffian T = 0)
    (hST : assemblyPfaffian (S + T) = 0) : pf4Polar S T = 0 := by
  have h := pf4_linear_combination S T (1 : ℂ) 1
  change assemblyPfaffian ((1 : ℂ) • S + (1 : ℂ) • T) =
    assemblyPfaffian S * 1 ^ 2 + pf4Polar S T * 1 * 1 +
      assemblyPfaffian T * 1 ^ 2 at h
  simpa [hS, hT, hST] using h.symm

/-- Vanishing on nonsingular symmetrizers extends to every symmetrizer.
Only a single nonsingular symmetrizer is needed, and the proof uses polynomial
identities over `ℂ`, without a limiting rank argument. -/
theorem pfaffian_zero_of_nonsingular (M A ω₀ : AssemblyMatrix)
    (hω₀ : ω₀.transpose = ω₀) (hdet₀ : ω₀.det ≠ 0)
    (hM₀ : ω₀ * M = M.transpose * ω₀)
    (h : ∀ ω : AssemblyMatrix, ω.transpose = ω → ω.det ≠ 0 →
      ω * M = M.transpose * ω → assemblyPfaffian (assemblySkewFor ω A) = 0)
    (ω : AssemblyMatrix) (hω : ω.transpose = ω) (hM : ω * M = M.transpose * ω) :
    assemblyPfaffian (assemblySkewFor ω A) = 0 := by
  let W : Matrix (Fin 4) (Fin 4) (Polynomial ℂ) :=
    fun i j ↦ Polynomial.C (ω₀ i j) + Polynomial.X * Polynomial.C (ω i j)
  let q := W.det
  have hq (t : ℂ) : q.eval t = (ω₀ + t • ω).det := by
    change (Polynomial.evalRingHom t) W.det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    change (Polynomial.C (ω₀ i j) + Polynomial.X * Polynomial.C (ω i j)).eval t =
      ω₀ i j + t * ω i j
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hqn : q ≠ 0 := by
    intro hz
    exact hdet₀ (by simpa [hz] using (hq 0).symm)
  let S₀ := assemblySkewFor ω₀ A
  let S := assemblySkewFor ω A
  let p : Polynomial ℂ := Polynomial.C (assemblyPfaffian S₀) +
    Polynomial.C (pf4Polar S₀ S) * Polynomial.X +
      Polynomial.C (assemblyPfaffian S) * Polynomial.X ^ 2
  have hp (t : ℂ) : p.eval t = assemblyPfaffian (assemblySkewFor (ω₀ + t • ω) A) := by
    have he : assemblySkewFor (ω₀ + t • ω) A = (1 : ℂ) • S₀ + t • S := by
      simp only [assemblySkewFor, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
        Matrix.mul_smul, S₀, S, smul_sub, one_smul]
      abel
    rw [he]
    simpa [p, pf4, assemblyPfaffian] using (pf4_linear_combination S₀ S (1 : ℂ) t).symm
  have hpz : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Polynomial.finite_setOfPred_isRoot hqn).infinite_compl.mono
    intro t ht
    change p.eval t = 0
    rw [hp]
    apply h
    · simp [Matrix.transpose_add, Matrix.transpose_smul, hω₀, hω]
    · rw [← hq]
      exact ht
    · simp [Matrix.add_mul, Matrix.mul_add, hM₀, hM]
  have hc := congrArg (fun f : Polynomial ℂ ↦ f.coeff 2) hpz
  simpa [p] using hc

/-- A left eigenrow which vanishes at a cyclic generator is zero. -/
theorem eigenrow_eq_zero (M : AssemblyMatrix) (x ρ : AssemblyVector) (μ : ℂ)
    (hx : AssemblyCyclicVector M x) (hρ : Matrix.vecMul ρ M = μ • ρ)
    (hz : ρ ⬝ᵥ x = 0) : ρ = 0 := by
  have hp (n : ℕ) : Matrix.vecMul ρ (M ^ n) = μ ^ n • ρ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Matrix.vecMul_vecMul, ih, Matrix.smul_vecMul, hρ,
        smul_smul, pow_succ]
  let V : AssemblyMatrix := fun i j ↦ ((M ^ j.val).mulVec x) i
  have hV : IsUnit V := Matrix.linearIndependent_col_iff_isUnit.mp hx
  apply (Matrix.vecMul_injective_iff_isUnit.mpr hV)
  ext j
  change ρ ⬝ᵥ ((M ^ j.val).mulVec x) = _
  rw [Matrix.dotProduct_mulVec, hp, smul_dotProduct, hz, smul_zero]
  simp

/-- Cyclicity bounds every left eigenspace by one dimension. -/
theorem eigenrow_finrank_le_one (M : AssemblyMatrix) (hM : AssemblyCyclic M) (μ : ℂ) :
    Module.finrank ℂ (LinearMap.ker (M - μ • 1).transpose.mulVecLin) ≤ 1 := by
  obtain ⟨x, hx⟩ := hM
  let E := LinearMap.ker (M - μ • 1).transpose.mulVecLin
  let f : E →ₗ[ℂ] ℂ := (dotProductEquiv ℂ (Fin 4) x).comp E.subtype
  have hf : Function.Injective f := by
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro ρ hρ
    apply Subtype.ext
    apply eigenrow_eq_zero M x ρ.val μ hx
    · have he := ρ.property
      change (M - μ • 1).transpose.mulVec ρ.val = 0 at he
      rw [Matrix.mulVec_transpose] at he
      simpa only [Matrix.vecMul_sub, Matrix.vecMul_smul,
        Matrix.vecMul_one, sub_eq_zero] using he
    · change x ⬝ᵥ ρ.val = 0 at hρ
      rwa [dotProduct_comm]
  simpa using f.finrank_le_finrank_of_injective hf

/-- Transposition and rank-nullity give the same bound for right eigenspaces. -/
theorem eigenvector_finrank_le_one (M : AssemblyMatrix) (hM : AssemblyCyclic M) (μ : ℂ) :
    Module.finrank ℂ (LinearMap.ker (M - μ • 1).mulVecLin) ≤ 1 := by
  have h₁ := (M - μ • 1).mulVecLin.finrank_range_add_finrank_ker
  have h₂ := (M - μ • 1).transpose.mulVecLin.finrank_range_add_finrank_ker
  have hr := Matrix.rank_transpose (M - μ • 1)
  have he := eigenrow_finrank_le_one M hM μ
  change (M - μ • 1).transpose.rank = (M - μ • 1).rank at hr
  change (M - μ • 1).rank + _ = _ at h₁
  change (M - μ • 1).transpose.rank + _ = _ at h₂
  omega

/-- Every right eigenvector of a cyclic matrix is a multiple of any nonzero
right eigenvector at the same eigenvalue. -/
theorem eigenvector_eq_smul (M : AssemblyMatrix) (hM : AssemblyCyclic M)
    (μ : ℂ) (v w : AssemblyVector) (hv : v ≠ 0)
    (hMv : M.mulVec v = μ • v) (hMw : M.mulVec w = μ • w) :
    ∃ c : ℂ, w = c • v := by
  let E := LinearMap.ker (M - μ • 1).mulVecLin
  have hvE : v ∈ E := by
    change (M - μ • 1).mulVec v = 0
    simp [Matrix.sub_mulVec, Matrix.smul_mulVec, hMv]
  have hwE : w ∈ E := by
    change (M - μ • 1).mulVec w = 0
    simp [Matrix.sub_mulVec, Matrix.smul_mulVec, hMw]
  have hvn : (⟨v, hvE⟩ : E) ≠ 0 := fun h ↦ hv (congrArg Subtype.val h)
  have hd : Module.finrank ℂ E = 1 := by
    have hp : 0 < Module.finrank ℂ E := Module.finrank_pos_iff.mpr
      ⟨⟨⟨v, hvE⟩, 0, hvn⟩⟩
    have hle := eigenvector_finrank_le_one M hM μ
    change Module.finrank ℂ E ≤ 1 at hle
    omega
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hd hvn (⟨w, hwE⟩ : E)
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-- An eigenvalue belongs to the finite root set used to index the cover. -/
theorem eigenvalue_mem_roots (M : AssemblyMatrix) (μ : ℂ) (v : AssemblyVector)
    (hv : v ≠ 0) (hMv : M.mulVec v = μ • v) :
    μ ∈ M.charpoly.roots.toFinset := by
  rw [Multiset.mem_toFinset, Polynomial.mem_roots M.charpoly_monic.ne_zero]
  change M.charpoly.eval μ = 0
  rw [Matrix.eval_charpoly]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v, hv, ?_⟩
  change (Matrix.diagonal (fun _ ↦ μ) - M).mulVec v = 0
  rw [← Matrix.smul_one_eq_diagonal]
  simp [Matrix.sub_mulVec, Matrix.smul_mulVec, hMv]

/-- The cyclic eigenlines admit at most four fixed representatives. The final
clause identifies every nonzero eigenvector with one of those representatives. -/
theorem exists_eigenline_representatives (M : AssemblyMatrix) (hM : AssemblyCyclic M) :
    ∃ (n : ℕ) (v : Fin n → AssemblyVector), n ≤ 4 ∧ (∀ i, v i ≠ 0) ∧
      (∀ i, ∃ μ : ℂ, M.mulVec (v i) = μ • v i) ∧
      ∀ (w : AssemblyVector) (μ : ℂ), w ≠ 0 → M.mulVec w = μ • w →
        ∃ (i : Fin n) (c : ℂ), c ≠ 0 ∧ w = c • v i := by
  classical
  let s := M.charpoly.roots.toFinset.filter
    (fun μ ↦ ∃ w : AssemblyVector, w ≠ 0 ∧ M.mulVec w = μ • w)
  have hs (μ : s) : ∃ w : AssemblyVector, w ≠ 0 ∧ M.mulVec w = μ.val • w :=
    (Finset.mem_filter.mp μ.property).2
  choose w hw hMw using hs
  let e := s.equivFin.symm
  refine ⟨s.card, fun i ↦ w (e i), ?_, fun i ↦ hw (e i),
    fun i ↦ ⟨(e i).val, hMw (e i)⟩, ?_⟩
  · calc
      s.card ≤ M.charpoly.roots.toFinset.card := Finset.card_filter_le _ _
      _ ≤ M.charpoly.roots.card := Multiset.toFinset_card_le _
      _ ≤ M.charpoly.natDegree := Polynomial.card_roots' _
      _ = 4 := by simp
  · intro z μ hz hMz
    have hμ : μ ∈ s := Finset.mem_filter.mpr
      ⟨eigenvalue_mem_roots M μ z hz hMz, z, hz, hMz⟩
    let j : s := ⟨μ, hμ⟩
    obtain ⟨c, hc⟩ := eigenvector_eq_smul M hM μ (w j) z (hw j) (hMw j) hMz
    refine ⟨s.equivFin j, c, ?_, ?_⟩
    · intro hcz
      exact hz (by simpa [hcz] using hc)
    · simpa only [e, Equiv.symm_apply_apply] using hc

/-- If a common skew-kernel vector is already an eigenvector of the cyclic
member, two symmetrizers force its image under `A` into the same eigenline. -/
theorem eigenline_of_common_skew_kernel (M A ω : AssemblyMatrix)
    (hM : AssemblyCyclic M) (hdet : ω.det ≠ 0)
    (k : AssemblyVector) (hk : k ≠ 0) (μ : ℂ)
    (hMk : M.mulVec k = μ • k)
    (h₀ : (assemblySkewFor ω A).mulVec k = 0)
    (h₁ : (assemblySkewFor (ω * M) A).mulVec k = 0) :
    ∃ a : ℂ, A.mulVec k = a • k := by
  have he₀ : ω.mulVec (A.mulVec k) = A.transpose.mulVec (ω.mulVec k) := by
    simpa only [assemblySkewFor, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
      sub_eq_zero] using h₀
  have he₁ : ω.mulVec (M.mulVec (A.mulVec k)) =
      μ • A.transpose.mulVec (ω.mulVec k) := by
    simpa only [assemblySkewFor, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
      sub_eq_zero, hMk, Matrix.mulVec_smul] using h₁
  have he : M.mulVec (A.mulVec k) = μ • A.mulVec k := by
    apply Matrix.mulVec_injective_of_det_ne_zero hdet
    rw [Matrix.mulVec_smul, he₁, he₀]
  exact eigenvector_eq_smul M hM μ k (A.mulVec k) hk hMk he

end Maxrank444.Step1Closure.ZeroComponentCover
