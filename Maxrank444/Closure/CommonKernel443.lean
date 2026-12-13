module

public import Maxrank444.UpperBound.MaxRank443

/-!
# Singular pencils with a constant kernel

Exact constructions for the constant-kernel case of Step 1 §1.1 of
`docs/research/step1_omega_pfaffian.md`, `docs/paper/maxrank444.tex`, and
§1 of `docs/research/step1_audit_partA.md`.
-/

@[expose] public section

namespace Maxrank444

open scoped BigOperators Polynomial

@[elab_as_elim]
private lemma fin2_rec {motive : Fin 2 → Prop} (h0 : motive 0) (h1 : motive 1) : ∀ i, motive i := by
  rintro ⟨_ | _ | n, hn⟩; exacts [h0, h1, by omega]

@[elab_as_elim]
private lemma fin3_rec {motive : Fin 3 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2) :
    ∀ i, motive i := by
  rintro ⟨_ | _ | _ | n, hn⟩; exacts [h0, h1, h2, by omega]

/-- The three-dimensional companion block. -/
def commonKernel443Companion (a : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, a 0; 1, 0, a 1; 0, 1, a 2]

/-- Prescribing roots `1,2,3` changes only one column and costs one term. -/
theorem commonKernel443_companion_four (a : Fin 3 → ℂ) :
    HasRankLe (fun k : Fin 2 ↦ if k = 0 then 1 else commonKernel443Companion a) 4 := by
  let a₀ : Fin 3 → ℂ := ![6, -11, 6]
  let U : Matrix (Fin 3) (Fin 3) ℂ :=
    !![3, -3, 1; -(5 / 2), 4, -(3 / 2); 1 / 2, -1, 1 / 2]
  let V : Matrix (Fin 3) (Fin 3) ℂ := !![1, 1, 1; 1, 2, 4; 1, 3, 9]
  have h₁ : (1 : Matrix (Fin 3) (Fin 3) ℂ) =
      U * Matrix.diagonal (fun _ ↦ 1) * V := by
    ext i j
    cases i using fin3_rec <;> cases j using fin3_rec <;>
      norm_num [U, V, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  have h₂ : commonKernel443Companion a₀ = U * Matrix.diagonal ![1, 2, 3] * V := by
    ext i j
    cases i using fin3_rec <;> cases j using fin3_rec <;>
      norm_num [commonKernel443Companion, a₀, U, V, Matrix.mul_apply,
        Fin.sum_univ_succ, Matrix.diagonal_apply, Matrix.vecMul, dotProduct]
  have hd : HasRankLe
      (fun k : Fin 2 ↦ if k = 0 then 1 else commonKernel443Companion a₀) 3 := by
    simpa only [h₁, h₂, apply_ite, ite_mul] using
      hasRankLe_diagonal_factors U V
        (fun k : Fin 2 ↦ if k = 0 then (fun _ ↦ 1) else ![1, 2, 3])
  have hr := hasRankLe_rankOne (fun i ↦ a i - a₀ i)
    (fun j : Fin 3 ↦ if j = 2 then 1 else 0) (fun k : Fin 2 ↦ if k = 0 then 0 else 1)
  convert hasRankLe_add hd hr using 1
  funext k i j
  cases k using fin2_rec <;> cases i using fin3_rec <;> cases j using fin3_rec <;>
    simp [commonKernel443Companion, a₀, rankOne]

/-- A full-degree minimal polynomial supplies a cyclic basis in dimension three. -/
theorem commonKernel443_cyclic_basis (M : Matrix (Fin 3) (Fin 3) ℂ)
    (hM : (minpoly ℂ M).natDegree = 3) :
    ∃ b : Module.Basis (Fin 3) ℂ (Fin 3 → ℂ),
      ∀ j : Fin 2, M.mulVec (b j.castSucc) = b j.succ := by
  classical
  let f := M.toLin'
  obtain ⟨v, hv⟩ := Module.exists_ker_toSpanSingleton_eq_annihilator
    (R := ℂ[X]) (M := Module.AEval' f)
  let w := (Module.AEval'.of f).symm v
  have hsep (p : ℂ[X]) (hp : (Polynomial.aeval f p) w = 0) :
      Polynomial.aeval f p = 0 := by
    have hpv : p ∈ LinearMap.ker (LinearMap.toSpanSingleton ℂ[X] _ v) := hp
    have hpall := Module.mem_annihilator.mp (hv ▸ hpv)
    apply LinearMap.ext
    intro z
    exact hpall ((Module.AEval'.of f) z)
  have hdeg : (minpoly ℂ f).natDegree = 3 := by simpa [f] using hM
  have hli : LinearIndependent ℂ (fun i : Fin 3 ↦ (f ^ i.val) w) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    let p : ℂ[X] := ∑ j : Fin 3, Polynomial.monomial j.val (c j)
    have hp : Polynomial.aeval f p = 0 := hsep p (by
      simpa [p, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one] using hc)
    have hpdeg : p.natDegree ≤ 2 :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j _ ↦
        (Polynomial.natDegree_monomial_le _).trans (by omega))
    have hpzero : p = 0 := Polynomial.eq_zero_of_dvd_of_natDegree_lt
      (minpoly.dvd ℂ f hp) (by rw [hdeg]; omega)
    have hi := congrArg (fun q : ℂ[X] ↦ q.coeff i.val) hpzero
    simpa [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
      Fin.val_inj] using hi
  refine ⟨basisOfPiSpaceOfLinearIndependent hli, ?_⟩
  intro j
  change f ((basisOfPiSpaceOfLinearIndependent hli) j.castSucc) =
    (basisOfPiSpaceOfLinearIndependent hli) j.succ
  simp only [coe_basisOfPiSpaceOfLinearIndependent, Fin.val_castSucc, Fin.val_succ, pow_succ']
  rfl

/-- Transport the companion construction through its cyclic basis. -/
theorem commonKernel443_cyclic_four (M : Matrix (Fin 3) (Fin 3) ℂ)
    (hM : (minpoly ℂ M).natDegree = 3) :
    HasRankLe (fun k : Fin 2 ↦ if k = 0 then 1 else M) 4 := by
  obtain ⟨b, hb⟩ := commonKernel443_cyclic_basis M hM
  let a := b.repr (M.mulVec (b 2))
  have hb₀ : M.toLin' (b 0) = b 1 := hb 0
  have hb₁ : M.toLin' (b 1) = b 2 := hb 1
  have hc : LinearMap.toMatrix b b M.toLin' = commonKernel443Companion a := by
    ext i j
    cases j using fin3_rec <;> cases i using fin3_rec <;>
      simp [LinearMap.toMatrix_apply, hb₀, hb₁, commonKernel443Companion, a,
        Matrix.toLin'_apply]
  let b₀ := Pi.basisFun ℂ (Fin 3)
  have hrec : M = b₀.toMatrix b * commonKernel443Companion a * b.toMatrix b₀ := by
    rw [← hc, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
    exact (LinearMap.toMatrix'_toLin' M).symm
  exact hasRankLe_identity_pencil_of_factors M _ _ _ (b₀.toMatrix_mul_toMatrix_flip b)
    hrec (commonKernel443_companion_four a)

/-- A scalar shift of rank at most one costs one term in addition to the identity. -/
theorem commonKernel443_shift_four (M : Matrix (Fin 3) (Fin 3) ℂ) (a : ℂ)
    (hr : (M - a • 1).rank ≤ 1) :
    HasRankLe (fun k : Fin 2 ↦ if k = 0 then 1 else M) 4 := by
  let N := M - a • 1
  have hp : HasRankLe (fun k : Fin 2 ↦ if k = 0 then 1 else N) 4 :=
    hasRankLe_mono (hasRankLe_pencil_le_sum_matrix_ranks 1 N)
      (by simpa only [Matrix.rank_one, Fintype.card_fin] using Nat.add_le_add_left hr 3)
  convert hasRankLe_of_pencil_span 1 N ![1, a] ![0, 1] hp using 1
  funext k i j
  cases k using fin2_rec <;> simp [N]

/-- Factoring a quadratic annihilator forces one of its scalar shifts to have rank at most one.
The two ranks sum to at most three because the product of the shifts vanishes. -/
theorem commonKernel443_quadratic_four (M : Matrix (Fin 3) (Fin 3) ℂ)
    (hd : (minpoly ℂ M).natDegree = 2) :
    HasRankLe (fun k : Fin 2 ↦ if k = 0 then 1 else M) 4 := by
  let p := minpoly ℂ M
  have hp : p.Monic := minpoly.monic (Matrix.isIntegral M)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p (by
    rw [Polynomial.degree_eq_natDegree hp.ne_zero, hd]
    decide)
  let q := p /ₘ (Polynomial.X - Polynomial.C a)
  have hfac : (Polynomial.X - Polynomial.C a) * q = p :=
    Polynomial.mul_divByMonic_eq_iff_isRoot.mpr ha
  have hq : q.Monic := (Polynomial.monic_X_sub_C a).of_mul_monic_left (hfac ▸ hp)
  have hqd : q.natDegree = 1 := by
    rw [Polynomial.natDegree_divByMonic p (Polynomial.monic_X_sub_C a), hd]
    simp
  have hpf : p = (Polynomial.X - Polynomial.C a) *
      (Polynomial.X - Polynomial.C (-q.coeff 0)) := by
    rw [← hfac, hq.eq_X_add_C hqd]
    simp
  have hprod : (M - a • 1) * (M - (-q.coeff 0) • 1) = 0 := by
    simpa only [hpf, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one] using (show Polynomial.aeval M p = 0 from
        minpoly.aeval ℂ M)
  have hr := Matrix.rank_add_rank_le_card_of_mul_eq_zero hprod
  simp only [Fintype.card_fin] at hr
  by_cases hsmall : (M - a • 1).rank ≤ 1
  · exact commonKernel443_shift_four M a hsmall
  · exact commonKernel443_shift_four M (-q.coeff 0) (by omega)

/-- Every complex three-by-three identity pencil admits an exact four-term decomposition. -/
theorem commonKernel443_identity_four (M : Matrix (Fin 3) (Fin 3) ℂ) :
    HasRankLe (fun k : Fin 2 ↦ if k = 0 then 1 else M) 4 := by
  have hpos := minpoly.natDegree_pos (Matrix.isIntegral M)
  have hle : (minpoly ℂ M).natDegree ≤ 3 := by
    simpa using Polynomial.natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly M)
      (Matrix.charpoly_monic M).ne_zero
  have hcases : (minpoly ℂ M).natDegree = 1 ∨ (minpoly ℂ M).natDegree = 2 ∨
      (minpoly ℂ M).natDegree = 3 := by omega
  rcases hcases with hone | htwo | hthree
  · obtain ⟨a, ha⟩ := minpoly.natDegree_eq_one_iff.mp hone
    apply commonKernel443_shift_four M a
    rw [← ha, Algebra.algebraMap_eq_smul_one, sub_self, Matrix.rank_zero]
    decide
  · exact commonKernel443_quadratic_four M htwo
  · exact commonKernel443_cyclic_four M hthree

/-- Left normalization transports the four-term construction to any invertible first slice. -/
theorem commonKernel443_regular_four (A D : Matrix (Fin 3) (Fin 3) ℂ)
    (hA : A.det ≠ 0) :
    HasRankLe (fun k : Fin 2 ↦ if k = 0 then A else D) 4 := by
  convert hasRankLe_mul_left A (commonKernel443_identity_four (A⁻¹ * D)) using 1
  funext k
  by_cases hk : k = 0
  · simp [hk]
  · simp [hk, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA)]

/-- Extend a three-by-three matrix by a zero final row and column. -/
private def commonKernel443Pad (M : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j ↦ Fin.lastCases 0 (fun i : Fin 3 ↦ Fin.lastCases 0 (M i) j) i

private theorem commonKernel443_last {α : Type*} (x : α) (v : Fin 3 → α) :
    Fin.lastCases x v (3 : Fin 4) = x := rfl

private theorem commonKernel443_cast_ne_last (i : Fin 3) : i.castSucc ≠ (3 : Fin 4) :=
  Fin.castSucc_ne_last i

/-- Padding the first two factors of every term preserves its term count. -/
private theorem commonKernel443_pad_rank {p r : ℕ} (T : Tensor3 ℂ 3 3 p)
    (hT : HasRankLe T r) : HasRankLe (fun k ↦ commonKernel443Pad (T k)) r := by
  obtain ⟨u, v, w, hw⟩ := hT
  refine ⟨fun l ↦ Fin.lastCases 0 (u l), fun l ↦ Fin.lastCases 0 (v l), w, ?_⟩
  intro k i j
  induction i using Fin.lastCases with
  | last => simp [commonKernel443Pad, commonKernel443_last]
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp [commonKernel443Pad, commonKernel443_last]
    | cast j => simpa [commonKernel443Pad] using hw k i j

/-- Once the rank-three member is normalized and the last row is zero,
the top block costs four terms and the last column costs one. -/
theorem commonKernel443_normalized_five (C : Matrix (Fin 4) (Fin 4) ℂ)
    (hC : ∀ j, C 3 j = 0) :
    HasRankLe (fun k : Fin 2 ↦ if k = 0 then
      Matrix.diagonal (Fin.lastCases 0 (fun _ : Fin 3 ↦ 1)) else C) 5 := by
  let X : Matrix (Fin 3) (Fin 3) ℂ := fun i j ↦ C i.castSucc j.castSucc
  have ht := commonKernel443_pad_rank _ (commonKernel443_identity_four X)
  have hc := hasRankLe_rankOne (fun i ↦ C i 3)
    (fun j : Fin 4 ↦ if j = 3 then 1 else 0)
    (fun k : Fin 2 ↦ if k = 0 then 0 else 1)
  convert hasRankLe_add ht hc using 1
  funext k i j
  cases k using fin2_rec <;>
    induction i using Fin.lastCases with
    | last =>
      simp [commonKernel443Pad, rankOne, hC, Matrix.diagonal_apply, commonKernel443_last]
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp [commonKernel443Pad, rankOne, commonKernel443_last,
          commonKernel443_cast_ne_last]
      | cast j =>
        simp [commonKernel443Pad, rankOne, X, Matrix.diagonal_apply, Matrix.one_apply,
          commonKernel443_cast_ne_last]

/-- In a rank-three normal form, any common left kernel is the final coordinate row.
The inverse coordinate matrices then transport the five exact terms back. -/
theorem commonKernel443_left_rankThree_five (B C : Matrix (Fin 4) (Fin 4) ℂ)
    (hB : B.rank = 3) (u : Fin 4 → ℂ) (hu : u ≠ 0)
    (huB : Matrix.vecMul u B = 0) (huC : Matrix.vecMul u C = 0) :
    HasRankLe (fun k : Fin 2 ↦ if k = 0 then B else C) 5 := by
  obtain ⟨L, W, hL, hW, hn⟩ := exists_rankThree_normal_form443 B hB
  have hLd := (Matrix.isUnit_iff_isUnit_det L).mp hL
  have hWd := (Matrix.isUnit_iff_isUnit_det W).mp hW
  let D := L * C * W
  let v := Matrix.vecMul u L⁻¹
  have hvL : Matrix.vecMul v L = u := by
    dsimp only [v]
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul L hLd, Matrix.vecMul_one]
  have hvne : v ≠ 0 := by
    intro hz
    apply hu
    rw [← hvL, hz, Matrix.zero_vecMul]
  have hvB : Matrix.vecMul v
      (Matrix.diagonal (Fin.lastCases 0 (fun _ : Fin 3 ↦ (1 : ℂ)))) = 0 := by
    rw [← hn, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hvL, huB,
      Matrix.zero_vecMul]
  have hvC : Matrix.vecMul v D = 0 := by
    dsimp only [D]
    rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hvL, huC, Matrix.zero_vecMul]
  have hvsmall (i : Fin 3) : v i.castSucc = 0 := by
    simpa only [Matrix.vecMul_diagonal, Fin.lastCases_castSucc, mul_one, Pi.zero_apply]
      using congrFun hvB i.castSucc
  have hvlast : v 3 ≠ 0 := by
    intro hz
    apply hvne
    funext i
    induction i using Fin.lastCases with
    | last => exact hz
    | cast i => exact hvsmall i
  have hD : ∀ j, D 3 j = 0 := by
    intro j
    have h₀ : v 0 = 0 := hvsmall 0
    have h₁ : v 1 = 0 := hvsmall 1
    have h₂ : v 2 = 0 := hvsmall 2
    have hz : v 3 * D 3 j = 0 := by
      simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, h₀, h₁, h₂]
        using congrFun hvC j
    exact (mul_eq_zero.mp hz).resolve_left hvlast
  have hcancel (M : Matrix (Fin 4) (Fin 4) ℂ) :
      L⁻¹ * (L * M * W) * W⁻¹ = M := by
    calc
      L⁻¹ * (L * M * W) * W⁻¹ = (L⁻¹ * L) * M * (W * W⁻¹) := by
        simp only [Matrix.mul_assoc]
      _ = M := by
        rw [Matrix.nonsing_inv_mul L hLd, Matrix.mul_nonsing_inv W hWd]
        simp
  have hp := hasRankLe_mul_right W⁻¹
    (hasRankLe_mul_left L⁻¹ (commonKernel443_normalized_five D hD))
  convert hp using 1
  funext k
  by_cases hk : k = 0
  · simp only [hk, ite_true]
    rw [← hn]
    exact (hcancel B).symm
  · simp only [hk, ite_false]
    exact (hcancel C).symm

/-- Transposition turns a constant right kernel into a constant left kernel. -/
theorem commonKernel443_rankThree_five (B C : Matrix (Fin 4) (Fin 4) ℂ)
    (hB : B.rank = 3) (hkernel : HasCommonKernel443 B C) :
    HasRankLe (fun k : Fin 2 ↦ if k = 0 then B else C) 5 := by
  rcases hkernel with ⟨v, hv, hvB, hvC⟩ | ⟨u, hu, huB, huC⟩
  · have hp := commonKernel443_left_rankThree_five B.transpose C.transpose
      (by simpa only [Matrix.rank_transpose] using hB) v hv
      (by simpa only [Matrix.vecMul_transpose] using hvB)
      (by simpa only [Matrix.vecMul_transpose] using hvC)
    simpa only [apply_ite, Matrix.transpose_transpose] using hasRankLe_transpose hp
  · exact commonKernel443_left_rankThree_five B C hB u hu huB huC

/-- All members of a pencil retain its constant right or left kernel. -/
theorem commonKernel443_kernel_span (B C : Matrix (Fin 4) (Fin 4) ℂ)
    (hkernel : HasCommonKernel443 B C) (s t a b : ℂ) :
    HasCommonKernel443 (s • B + t • C) (a • B + b • C) := by
  rcases hkernel with ⟨v, hv, hvB, hvC⟩ | ⟨u, hu, huB, huC⟩
  · exact Or.inl ⟨v, hv,
      by simp [Matrix.add_mulVec, Matrix.smul_mulVec, hvB, hvC],
      by simp [Matrix.add_mulVec, Matrix.smul_mulVec, hvB, hvC]⟩
  · exact Or.inr ⟨u, hu,
      by simp [Matrix.vecMul_add, Matrix.vecMul_smul, huB, huC],
      by simp [Matrix.vecMul_add, Matrix.vecMul_smul, huB, huC]⟩

/-- Choosing an arbitrary rank-three member and then undoing the slice change
preserves the five-term bound. Neither original slice has to have rank three. -/
theorem commonKernel443_member_five (B C : Matrix (Fin 4) (Fin 4) ℂ) (s t : ℂ)
    (hrank : (s • B + t • C).rank = 3) (hkernel : HasCommonKernel443 B C) :
    HasRankLe (fun k : Fin 2 ↦ if k = 0 then B else C) 5 := by
  let A := s • B + t • C
  by_cases hs : s = 0
  · have ht : t ≠ 0 := by
      intro ht
      simp [hs, ht, Matrix.rank_zero] at hrank
    have hk : HasCommonKernel443 A B := by
      simpa only [one_smul, zero_smul, add_zero] using
        commonKernel443_kernel_span B C hkernel s t 1 0
    have hp := commonKernel443_rankThree_five A B hrank hk
    convert hasRankLe_of_pencil_span A B ![0, t⁻¹] ![1, 0] hp using 1
    funext k
    cases k using fin2_rec <;> simp [A, hs, ht, smul_smul]
  · have hk : HasCommonKernel443 A C := by
      simpa only [one_smul, zero_smul, zero_add] using
        commonKernel443_kernel_span B C hkernel s t 0 1
    have hp := commonKernel443_rankThree_five A C hrank hk
    convert hasRankLe_of_pencil_span A C ![s⁻¹, 0] ![-(s⁻¹ * t), 1] hp using 1
    funext k i j
    cases k using fin2_rec <;> simp [A, smul_add, smul_smul, hs]

/-- The constant-kernel branch of the singular four-by-four pencil construction
is unconditional: four terms for the regular three-by-three block and one for the border. -/
theorem gap_singular443CommonKernel : Singular443CommonKernelGap := by
  intro B C _hsing hrank hkernel
  obtain ⟨s, t, hrank⟩ := hrank
  exact commonKernel443_member_five B C s t hrank hkernel

end Maxrank444
