module

public import Maxrank444.UpperBound.MaxRank443
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-!
# Degree-two regular pencils

Exact degree-two classification for Step 1 §1.1 of
`docs/research/step1_omega_pfaffian.md` and its audit, Part A §1.
-/

@[expose] public section

namespace Maxrank444

open scoped BigOperators Polynomial

@[elab_as_elim]
private lemma fin2_rec {motive : Fin 2 → Prop} (h0 : motive 0) (h1 : motive 1) : ∀ i, motive i := by
  rintro ⟨_ | _ | n, hn⟩; exacts [h0, h1, by omega]

@[elab_as_elim]
private lemma fin4_rec {motive : Fin 4 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2)
    (h3 : motive 3) : ∀ i, motive i := by
  rintro ⟨_ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, by omega]

/-- Every monic quadratic over the complex numbers factors exactly into two linear factors. -/
theorem degreeTwo_monic_factors (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 2) :
    ∃ a b : ℂ, p = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) := by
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
  refine ⟨a, -q.coeff 0, ?_⟩
  calc
    p = (Polynomial.X - Polynomial.C a) * q :=
      (Polynomial.mul_divByMonic_eq_iff_isRoot.mpr ha).symm
    _ = _ := by rw [hq.eq_X_add_C hqd]; simp

/-- A semisimple complex operator supplies the exact diagonal similarity. -/
theorem degreeTwo_diagonal_of_semisimple (A : Matrix (Fin 4) (Fin 4) ℂ)
    (hA : Module.End.IsSemisimple A.toLin') :
    ∃ (S V : Matrix (Fin 4) (Fin 4) ℂ) (d : Fin 4 → ℂ),
      S * V = 1 ∧ A = S * Matrix.diagonal d * V := by
  classical
  let f : Module.End ℂ (Fin 4 → ℂ) := A.toLin'
  let s : Set (Fin 4 → ℂ) := {v | ∃ μ : ℂ, v ∈ f.eigenspace μ}
  have hs : ⊤ ≤ Submodule.span ℂ s := by
    rw [← hA.iSup_eigenspace_eq_top]
    exact iSup_le fun μ ↦ fun v hv ↦ Submodule.subset_span ⟨μ, hv⟩
  let b := Module.Basis.ofSpan hs
  let ι := (linearIndepOn_empty ℂ (@id (Fin 4 → ℂ))).extend (Set.empty_subset s)
  have : Fintype ι := FiniteDimensional.fintypeBasisIndex b
  have hcard : Fintype.card ι = Fintype.card (Fin 4) := by
    rw [← Module.finrank_eq_card_basis b]
    simp
  let e := Fintype.equivOfCardEq hcard
  let b' := b.reindex e
  have he (i : Fin 4) : ∃ μ : ℂ, f (b' i) = μ • b' i := by
    obtain ⟨μ, hμ⟩ := Module.Basis.ofSpan_subset hs (Set.mem_range_self (e.symm i))
    exact ⟨μ, Module.End.mem_eigenspace_iff.mp (by simpa [b', b] using hμ)⟩
  choose d hd using he
  let b₀ := Pi.basisFun ℂ (Fin 4)
  let S := b₀.toMatrix b'
  let V := b'.toMatrix b₀
  have hSV : S * V = 1 := b₀.toMatrix_mul_toMatrix_flip b'
  refine ⟨S, V, d, hSV, ?_⟩
  have hAS : A * S = S * Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal]
    have hij := congrFun (hd j) i
    simpa [S, b₀, Module.Basis.toMatrix_apply, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm, f] using hij
  calc
    A = A * (S * V) := by rw [hSV, Matrix.mul_one]
    _ = S * Matrix.diagonal d * V := by rw [← Matrix.mul_assoc, hAS]

/-- The exceptional rank is the only obstruction among square-zero scalar shifts. -/
theorem degreeTwo_shift_rank_le_one (X : Matrix (Fin 4) (Fin 4) ℂ) (a : ℂ)
    (hsq : (X - a • 1) * (X - a • 1) = 0)
    (hne : ¬ IsExceptional443Quotient X) : (X - a • 1).rank ≤ 1 := by
  have ht : (X - a • 1).trace = 0 :=
    (Matrix.isNilpotent_trace_of_isNilpotent ⟨2, by simpa [pow_two] using hsq⟩).eq_zero
  have hta : X.trace / 4 = a := by
    simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul] at ht
    linear_combination (1 / 4 : ℂ) * ht
  have hr := Matrix.rank_add_rank_le_card_of_mul_eq_zero hsq
  have hnr : (X - a • 1).rank ≠ 2 := by
    intro h
    exact hne (by simpa only [IsExceptional443Quotient, hta] using And.intro hsq h)
  simp only [Fintype.card_fin] at hr
  omega

/-- Two prescribed distinct elements can occupy the first two positions of a finite basis. -/
private theorem degreeTwo_equiv_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hc : Fintype.card ι = 4) (i j : ι) (hij : i ≠ j) :
    ∃ e : Fin 4 ≃ ι, e 0 = i ∧ e 1 = j := by
  let e₀ : Fin 4 ≃ ι := (Fintype.equivOfCardEq (by simpa using hc)).symm
  let e₁ := e₀.setValue 0 i
  have h₁ : e₁ 0 = i := Equiv.setValue_eq _ _ _
  have hj : e₁.symm j ≠ 0 := by
    intro h
    have := congrArg e₁ h
    simp only [Equiv.apply_symm_apply, h₁] at this
    exact hij this.symm
  refine ⟨e₁.setValue 1 j, ?_, Equiv.setValue_eq _ _ _⟩
  simp only [Equiv.setValue, Equiv.trans_apply]
  rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hj), h₁]

/-- A nonzero square-zero map of rank at most one has an exact adapted basis. -/
theorem degreeTwo_squareZero_basis (N : Matrix (Fin 4) (Fin 4) ℂ)
    (hsq : N * N = 0) (hr : N.rank ≤ 1) (hn : N ≠ 0) :
    ∃ b : Module.Basis (Fin 4) ℂ (Fin 4 → ℂ),
      N.mulVec (b 0) = b 1 ∧ ∀ k : Fin 4, k ≠ 0 → N.mulVec (b k) = 0 := by
  classical
  obtain ⟨u, v, hfac⟩ := exists_outerProduct_of_matrix_rank_le_one N hr
  change N = Matrix.vecMulVec u v at hfac
  have huv : u ≠ 0 ∧ v ≠ 0 := by
    simpa only [ne_eq, Matrix.vecMulVec_eq_zero, not_or] using
      (show Matrix.vecMulVec u v ≠ 0 from hfac ▸ hn)
  let f : (Fin 4 → ℂ) →ₗ[ℂ] ℂ := dotProductBilin ℂ ℂ v
  have hfu : f u = 0 := by
    change v ⬝ᵥ u = 0
    rw [dotProduct_comm, ← Matrix.trace_vecMulVec, ← hfac]
    exact (Matrix.isNilpotent_trace_of_isNilpotent ⟨2, by simpa [pow_two] using hsq⟩).eq_zero
  have hf : f ≠ 0 := by
    intro hz
    apply huv.2
    ext k
    have h := congrArg (fun g : (Fin 4 → ℂ) →ₗ[ℂ] ℂ ↦ g (Pi.single k 1)) hz
    simpa [f] using h
  obtain ⟨ι, b, i, j, hij, hu, hfcoord⟩ := exists_basis_of_pairing_eq_zero hfu hf huv.1
  have : Fintype ι := FiniteDimensional.fintypeBasisIndex b
  have hc : Fintype.card ι = 4 := by
    rw [← Module.finrank_eq_card_basis b]
    simp
  obtain ⟨e, he₀, he₁⟩ := degreeTwo_equiv_pair hc j i hij.symm
  let b' := b.reindex e.symm
  have hb₁ : b' 1 = u := by simp [b', he₁, hu]
  have hfc (k : Fin 4) : f (b' k) = if k = 0 then 1 else 0 := by
    rw [hfcoord]
    by_cases hk : k = 0
    · subst k
      simp [b', he₀]
    · have hej : e k ≠ j := by
        intro h
        exact hk (e.injective (h.trans he₀.symm))
      simp [b', hk, Ne.symm hej]
  have hN (z : Fin 4 → ℂ) : N.mulVec z = f z • u := by
    rw [hfac]
    ext k
    simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec, f, Finset.mul_sum,
      mul_comm, mul_left_comm]
  refine ⟨b', ?_, ?_⟩
  · simpa only [hN, hfc, ite_true, one_smul] using hb₁.symm
  · intro k hk
    simp only [hN, hfc, hk, ite_false, zero_smul]

/-- A rank-one square-zero scalar shift gives one companion block and two scalar blocks. -/
theorem degreeTwo_companion_of_squareZero_shift (X : Matrix (Fin 4) (Fin 4) ℂ)
    (a : ℂ) (hsq : (X - a • 1) * (X - a • 1) = 0)
    (hr : (X - a • 1).rank ≤ 1) (hn : X - a • 1 ≠ 0) :
    ∃ S V : Matrix (Fin 4) (Fin 4) ℂ,
      S * V = 1 ∧ X = S * companionTwoScalars ![-a ^ 2, 2 * a] a a * V := by
  classical
  obtain ⟨b, hb₀, hb⟩ := degreeTwo_squareZero_basis (X - a • 1) hsq hr hn
  have hX (z : Fin 4 → ℂ) : X.mulVec z = (X - a • 1).mulVec z + a • z := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact (sub_add_cancel _ _).symm
  have hx₀ : X.toLin' (b 0) = a • b 0 + b 1 := by
    change X.mulVec (b 0) = _
    rw [hX, hb₀, add_comm]
  have hx (k : Fin 4) (hk : k ≠ 0) : X.toLin' (b k) = a • b k := by
    change X.mulVec (b k) = _
    rw [hX, hb k hk, zero_add]
  let J : Matrix (Fin 4) (Fin 4) ℂ :=
    !![a, 0, 0, 0; 1, a, 0, 0; 0, 0, a, 0; 0, 0, 0, a]
  have hc : LinearMap.toMatrix b b X.toLin' = J := by
    ext i j
    cases j using fin4_rec <;> cases i using fin4_rec <;>
      simp [LinearMap.toMatrix_apply, hx₀, hx, J]
  let b₀ := Pi.basisFun ℂ (Fin 4)
  let S := b₀.toMatrix b
  let V := b.toMatrix b₀
  have hSV : S * V = 1 := b₀.toMatrix_mul_toMatrix_flip b
  have hXJ : X = S * J * V := by
    rw [← hc]
    exact ((basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b₀ b b₀ b
      X.toLin').trans (LinearMap.toMatrix'_toLin' X)).symm
  let P : Matrix (Fin 4) (Fin 4) ℂ :=
    !![1, a, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  let Q : Matrix (Fin 4) (Fin 4) ℂ :=
    !![1, -a, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  have hPQ : P * Q = 1 := by
    ext i j
    cases i using fin4_rec <;> cases j using fin4_rec <;>
      simp [P, Q, Matrix.mul_apply, Fin.sum_univ_succ]
  have hJC : J = P * companionTwoScalars ![-a ^ 2, 2 * a] a a * Q := by
    ext i j
    cases i using fin4_rec <;> cases j using fin4_rec <;>
      simp [J, P, Q, companionTwoScalars, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
  refine ⟨S * P, Q * V, ?_, ?_⟩
  · calc
      S * P * (Q * V) = S * (P * Q) * V := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hPQ, Matrix.mul_one, hSV]
  · rw [hXJ, hJC]
    simp only [Matrix.mul_assoc]

/-- The degree-two classification is unconditional: split distinct roots into eigenspaces,
and use an adapted square-zero basis at a repeated root. -/
theorem gap_regular443DegreeTwoBlock : Regular443DegreeTwoBlockGap := by
  classical
  intro X hdeg hne
  obtain ⟨a, b, hp⟩ := degreeTwo_monic_factors (minpoly ℂ X)
    (minpoly.monic (Matrix.isIntegral X)) hdeg
  by_cases hab : a = b
  · subst b
    have hsq : (X - a • 1) * (X - a • 1) = 0 := by
      simpa only [hp, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one] using minpoly.aeval ℂ X
    have hr := degreeTwo_shift_rank_le_one X a hsq hne
    by_cases hz : X - a • 1 = 0
    · refine ⟨1, 1, Matrix.diagonal (fun _ ↦ a), by simp, ?_, Or.inr ⟨_, rfl⟩⟩
      simp only [Matrix.one_mul, Matrix.mul_one]
      rw [sub_eq_zero.mp hz]
      ext i j
      by_cases hij : i = j <;> simp [hij]
    · obtain ⟨S, V, hSV, hX⟩ := degreeTwo_companion_of_squareZero_shift X a hsq hr hz
      exact ⟨S, V, companionTwoScalars ![-a ^ 2, 2 * a] a a,
        hSV, hX, Or.inl ⟨_, a, a, rfl⟩⟩
  · have hi : Function.Injective (![a, b] : Fin 2 → ℂ) := by
      intro i j
      cases i using fin2_rec <;> cases j using fin2_rec <;> simp [hab, Ne.symm hab]
    have hsep : (minpoly ℂ X).Separable := by
      rw [hp]
      simpa only [Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Fin.prod_univ_zero, mul_one] using Polynomial.separable_prod_X_sub_C_iff.mpr hi
    have hsf : Squarefree (minpoly ℂ X.toLin') := by
      rw [Matrix.minpoly_toLin']
      exact hsep.squarefree
    obtain ⟨S, V, d, hSV, hX⟩ := degreeTwo_diagonal_of_semisimple X
      (Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsf (minpoly.aeval ℂ X.toLin'))
    exact ⟨S, V, Matrix.diagonal d, hSV, hX, Or.inr ⟨d, rfl⟩⟩

end Maxrank444
