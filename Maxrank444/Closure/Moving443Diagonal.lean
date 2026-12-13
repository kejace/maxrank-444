module

public import Maxrank444.Closure.Moving443

/-!
# Exact diagonal factors for moving singular pencils

The square-free perturbation from §1.1 of `docs/research/step1_omega_pfaffian.md`
has four distinct projective roots. In degree three the root at infinity gives
the zero eigenvalue of the adjugate quotient.
-/

@[expose] public section

namespace Maxrank444

open scoped BigOperators Polynomial

namespace Moving443Diagonal

/-- The eigenbasis argument of `DiagonalizablePencil`, allowing an arbitrary
four-element indexing type for the distinct eigenvalues. -/
private theorem factors_of_eigenvalues {ι : Type*} [Fintype ι]
    (A : Matrix (Fin 4) (Fin 4) ℂ) (hc : Fintype.card ι = 4)
    (a : ι → ℂ) (ha : Function.Injective a)
    (he : ∀ i, Polynomial.IsRoot A.charpoly (a i)) :
    ∃ S V : Matrix (Fin 4) (Fin 4) ℂ, ∃ d : Fin 4 → ℂ,
      S * V = 1 ∧ A = S * Matrix.diagonal d * V := by
  classical
  let e : Fin 4 ≃ ι := (Fintype.equivOfCardEq (by simpa using hc)).symm
  let d : Fin 4 → ℂ := a ∘ e
  have hd : Function.Injective d := ha.comp e.injective
  have he' (i : Fin 4) : Module.End.HasEigenvalue A.toLin' (d i) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    exact he (e i)
  choose v hv using fun i ↦ (he' i).exists_hasEigenvector
  let b := basisOfPiSpaceOfLinearIndependent
    (Module.End.eigenvectors_linearIndependent' A.toLin' d hd v hv)
  have hb (i : Fin 4) : A.toLin' (b i) = d i • b i := by
    simpa [b] using (hv i).apply_eq_smul
  let b₀ := Pi.basisFun ℂ (Fin 4)
  let S := b₀.toMatrix b
  let V := b.toMatrix b₀
  have hSV : S * V = 1 := b₀.toMatrix_mul_toMatrix_flip b
  refine ⟨S, V, d, hSV, ?_⟩
  have hAS : A * S = S * Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal]
    have hij := congrFun (hb j) i
    simpa [S, b₀, Module.Basis.toMatrix_apply, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm] using hij
  calc
    A = A * (S * V) := by rw [hSV, Matrix.mul_one]
    _ = S * Matrix.diagonal d * V := by rw [← Matrix.mul_assoc, hAS]

/-- Finite roots give distinct nonzero quotient eigenvalues, and a cubic
determinant supplies the remaining zero eigenvalue. -/
private theorem quotient_factors (B C : Matrix (Fin 4) (Fin 4) ℂ)
    (hs : ((Polynomial.X : ℂ[X]) • C.map Polynomial.C + B.map Polynomial.C).det.Separable)
    (hlo : 3 ≤ ((Polynomial.X : ℂ[X]) • C.map Polynomial.C + B.map Polynomial.C).det.natDegree)
    (hhi : ((Polynomial.X : ℂ[X]) • C.map Polynomial.C + B.map Polynomial.C).det.natDegree ≤ 4) :
    ∃ (t : ℂ) (S V : Matrix (Fin 4) (Fin 4) ℂ) (d : Fin 4 → ℂ),
      (B + t • C).det ≠ 0 ∧ S * V = 1 ∧
        (B + t • C).adjugate * C = S * Matrix.diagonal d * V := by
  classical
  let Q := (Polynomial.X : ℂ[X]) • C.map Polynomial.C + B.map Polynomial.C
  let q := Q.det
  change 3 ≤ q.natDegree at hlo
  change q.natDegree ≤ 4 at hhi
  have hq : q ≠ 0 := by
    intro hz
    have hh : 3 ≤ q.natDegree := hlo
    rw [hz, Polynomial.natDegree_zero] at hh
    omega
  have hev (x : ℂ) : q.eval x = (B + x • C).det := by
    change (Polynomial.evalRingHom x) Q.det = _
    rw [(Polynomial.evalRingHom x).map_det]
    congr 1
    ext i j
    simp only [Q, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact add_comm _ _
  obtain ⟨t, ht⟩ : ∃ t : ℂ, q.eval t ≠ 0 := by
    by_contra! hz
    exact hq (Polynomial.funext fun x ↦ by simpa using hz x)
  have ht' : (B + t • C).det ≠ 0 := by rwa [hev] at ht
  let A := (B + t • C).adjugate * C
  let g : q.rootSet ℂ → ℂ := fun x ↦ (B + t • C).det / (t - x.val)
  have hr (x : q.rootSet ℂ) : (B + x.val • C).det = 0 := by
    rw [← hev]
    simpa [Polynomial.aeval_def] using
      Polynomial.aeval_eq_zero_of_mem_rootSet x.property
  have htx (x : q.rootSet ℂ) : t ≠ x.val := by
    intro hx
    exact ht' (hx ▸ hr x)
  have hg0 (x : q.rootSet ℂ) : g x ≠ 0 :=
    div_ne_zero ht' (sub_ne_zero.mpr (htx x))
  have hginj : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    change (B + t • C).det * (t - x.val)⁻¹ =
      (B + t • C).det * (t - y.val)⁻¹ at hxy
    have he : (t - x.val)⁻¹ = (t - y.val)⁻¹ :=
      mul_left_cancel₀ ht' hxy
    exact sub_right_injective (inv_injective he)
  have hroot (x : q.rootSet ℂ) : Polynomial.IsRoot A.charpoly (g x) :=
    moving443_charpoly_root_of_pencil_root B C t x.val ht' (hr x) (htx x)
  have hc : Fintype.card (q.rootSet ℂ) = q.natDegree :=
    Polynomial.card_rootSet_eq_natDegree hs (IsAlgClosed.splits _)
  by_cases hd : q.natDegree = 4
  · obtain ⟨S, V, d, hSV, hA⟩ := factors_of_eigenvalues A (hc.trans hd) g hginj hroot
    exact ⟨t, S, V, d, ht', hSV, hA⟩
  · have hd3 : q.natDegree = 3 := by omega
    have hC : C.det = 0 := by
      have hh := Polynomial.coeff_det_X_add_C_card C B
      have hz : q.coeff 4 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simpa only [Fintype.card_fin] using hh.symm.trans hz
    have hzero : Polynomial.IsRoot A.charpoly 0 := by
      change A.charpoly.eval 0 = 0
      rw [Matrix.eval_charpoly]
      simp [A, Matrix.det_neg, Matrix.det_mul, hC]
    let a : Option (q.rootSet ℂ) → ℂ := Option.elim' 0 g
    have ha : Function.Injective a := by
      intro x y hxy
      cases x with
      | none =>
        cases y with
        | none => rfl
        | some y => exact False.elim (hg0 y hxy.symm)
      | some x =>
        cases y with
        | none => exact False.elim (hg0 x hxy)
        | some y => exact congrArg some (hginj hxy)
    have he : ∀ i, Polynomial.IsRoot A.charpoly (a i) := by
      intro i
      cases i with
      | none => exact hzero
      | some x => exact hroot x
    obtain ⟨S, V, d, hSV, hA⟩ := factors_of_eigenvalues A
      (by simp [hc, hd3]) a ha he
    exact ⟨t, S, V, d, ht', hSV, hA⟩

/-- Recover common left and right factors from an adjugate quotient. -/
private theorem pencil_factors (B C : Matrix (Fin 4) (Fin 4) ℂ)
    (hs : ((Polynomial.X : ℂ[X]) • C.map Polynomial.C + B.map Polynomial.C).det.Separable)
    (hlo : 3 ≤ ((Polynomial.X : ℂ[X]) • C.map Polynomial.C + B.map Polynomial.C).det.natDegree)
    (hhi : ((Polynomial.X : ℂ[X]) • C.map Polynomial.C + B.map Polynomial.C).det.natDegree ≤ 4) :
    ∃ (U V : Matrix (Fin 4) (Fin 4) ℂ) (b c : Fin 4 → ℂ),
      B = U * Matrix.diagonal b * V ∧ C = U * Matrix.diagonal c * V := by
  obtain ⟨t, S, V, d, ht, hSV, hA⟩ := quotient_factors B C hs hlo hhi
  let N := B + t • C
  let U := N.det⁻¹ • (N * S)
  have hC : U * Matrix.diagonal d * V = C := by
    dsimp only [U]
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc N S,
      Matrix.mul_assoc N, ← hA]
    change N.det⁻¹ • (N * (N.adjugate * C)) = C
    rw [← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul,
      Matrix.one_mul, smul_smul, inv_mul_cancel₀ ht, one_smul]
  have hN : U * Matrix.diagonal (fun _ : Fin 4 ↦ N.det) * V = N := by
    rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    dsimp only [U]
    rw [Matrix.smul_mul, smul_smul, mul_inv_cancel₀ ht, one_smul,
      Matrix.mul_assoc, hSV, Matrix.mul_one]
  refine ⟨U, V, fun i ↦ N.det - t * d i, d, ?_, hC.symm⟩
  symm
  calc
    U * Matrix.diagonal (fun i ↦ N.det - t * d i) * V =
        U * (Matrix.diagonal (fun _ : Fin 4 ↦ N.det) - t • Matrix.diagonal d) * V := by
      rw [← Matrix.diagonal_smul, Matrix.diagonal_sub]
      rfl
    _ = U * Matrix.diagonal (fun _ : Fin 4 ↦ N.det) * V -
        t • (U * Matrix.diagonal d * V) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = B := by rw [hN, hC]; exact add_sub_cancel_right B (t • C)

end Moving443Diagonal

/-- The exact conclusion of `Singular443MovingKernelPerturbationGap` when
the constant pencil member has rank three. Both perturbed slices have common
exact diagonal factors, including when their determinant has degree three. -/
theorem moving443_diagonal_perturbation_of_rank_three
    (B C : Matrix (Fin 4) (Fin 4) ℂ)
    (hsing : ∀ s t : ℂ, (s • B + t • C).det = 0)
    (hB : B.rank = 3) (hn : ¬ HasCommonKernel443 B C) :
    ∃ (u v : Fin 4 → ℂ) (ell : Fin 2 → ℂ)
      (S V : Matrix (Fin 4) (Fin 4) ℂ) (d : Fin 2 → Fin 4 → ℂ),
      ∀ k, (if k = 0 then B else C) + ell k • Matrix.vecMulVec u v =
        S * Matrix.diagonal (d k) * V := by
  classical
  obtain ⟨u, v, z, hs, hlo, hhi⟩ :=
    moving443_squarefree_perturbation_of_rank_three B C hsing hB hn
  let R := Matrix.vecMulVec u v
  let B' := B - z • R
  let C' := C + R
  have hQ : Polynomial.C.mapMatrix B + (Polynomial.X : ℂ[X]) • Polynomial.C.mapMatrix C +
      (Polynomial.X - Polynomial.C z) •
        Matrix.vecMulVec (fun i ↦ Polynomial.C (u i)) (fun i ↦ Polynomial.C (v i)) =
      (Polynomial.X : ℂ[X]) • C'.map Polynomial.C + B'.map Polynomial.C := by
    ext i j
    simp only [B', C', R, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
      map_sub, map_add, map_mul]
    ring_nf
  rw [hQ] at hs hlo hhi
  obtain ⟨S, V, b, c, hB', hC'⟩ := Moving443Diagonal.pencil_factors B' C' hs hlo hhi
  refine ⟨u, v, (fun k ↦ if k = 0 then -z else 1), S, V,
    (fun k ↦ if k = 0 then b else c), ?_⟩
  intro k
  by_cases hk : k = 0
  · simp only [hk, ite_true]
    simpa only [B', R, neg_smul, sub_eq_add_neg] using hB'
  · simp only [hk, ite_false, one_smul]
    exact hC'

end Maxrank444
