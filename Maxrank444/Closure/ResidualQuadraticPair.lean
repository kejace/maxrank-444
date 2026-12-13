module

public import Maxrank444.Closure.MovingQuadraticPair
public import Maxrank444.Closure.MovingLinearPlane
public import Maxrank444.Closure.FixedRepeatedSpectrum

/-!
# Pairing moving eigenlines on a residual determinant quadric

For `det T(c) = ell(c)^2 Q(c)`, simplicity excludes the repeated linear
root. On the null quadric, the other simple root is therefore the polar
root exchanged with zero by reflection. Simplicity at these two roots
replaces the cyclic-slice assumption in `MovingQuadraticPair`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.ResidualQuadraticPair

open scoped BigOperators
open Polynomial MovingQuadraticPair QuadNullThreeMinors

/-- The derivative at a selected eigenvalue is the adjugate trace after
scalar centering. -/
theorem charpoly_derivative (M : AssemblyMatrix) (μ : ℂ) :
    M.charpoly.derivative.eval μ = -(M - μ • 1).adjugate.trace := by
  have hp : (M - μ • 1).charpoly = M.charpoly.comp (X + C μ) := by
    simpa only [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] using
      Matrix.charpoly_sub_scalar M μ
  have hd := MovingLinearPlane.charpoly_derivative_zero (M - μ • 1)
  simpa only [hp, derivative_comp, derivative_add, derivative_X, derivative_C,
    add_zero, one_mul, eval_comp, eval_add, eval_X, eval_C, zero_add] using hd

/-- Simplicity alone bounds the eigenspace dimension; no cyclic member is
needed, and no assertion about the other eigenvalues is made. -/
theorem simple_eigenspace_bound (M : AssemblyMatrix) (μ : ℂ)
    (hs : M.charpoly.derivative.eval μ ≠ 0) :
    Module.finrank ℂ (LinearMap.ker (M - μ • 1).mulVecLin) ≤ 1 := by
  have hr : ¬ (M - μ • 1).rank ≤ 2 := by
    intro h
    apply hs
    rw [charpoly_derivative, KernelBasePoint.adjugate_zero_of_rank_le_two _ h,
      Matrix.trace_zero, neg_zero]
  have hd := (M - μ • 1).mulVecLin.finrank_range_add_finrank_ker
  change (M - μ • 1).rank +
    Module.finrank ℂ (LinearMap.ker (M - μ • 1).mulVecLin) =
      Module.finrank ℂ AssemblyVector at hd
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
  omega

/-- For a symmetric normalized witness, the residual quadratic's linear
coefficient is twice the reflection's polar coordinate. -/
theorem polarForm_eq (Q : AssemblyMatrix) (hQ : Q.transpose = Q)
    (h00 : Q 0 0 = 1) (b : AssemblyVector) :
    FixedRepeatedSpectrum.polarForm Q b = 2 * polar Q b := by
  have hs : Q.mulVec b 0 = b ⬝ᵥ Q.mulVec (Pi.single 0 1) := by
    have he : (Pi.single 0 1 : AssemblyVector) ⬝ᵥ Q.mulVec b =
        b ⬝ᵥ Q.mulVec (Pi.single 0 1) := by
      rw [← Matrix.dotProduct_transpose_mulVec, hQ, dotProduct_comm]
    simpa only [single_dotProduct, one_mul] using he
  rw [FixedRepeatedSpectrum.polarForm_apply, hs, polar_apply, h00, div_one, two_mul]

/-- A simple nonzero eigenvalue on the residual null quadric is its other
quadratic root: the repeated root `ell b` is excluded by simplicity. -/
theorem nonzero_eigenvalue (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : T 0 = 1) (hQ : Q.transpose = Q) (h00 : Q 0 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hell : ell (Pi.single 0 1) = 1)
    (hdet : ∀ c, (assemblyCombination T c).det = ell c ^ 2 * (c ⬝ᵥ Q.mulVec c))
    (b f : AssemblyVector) (δ : ℂ) (hb : b ⬝ᵥ Q.mulVec b = 0)
    (hf : f ≠ 0) (hδ : δ ≠ 0)
    (hev : (assemblyCombination T b).mulVec f = δ • f)
    (hs : (assemblyCombination T b).charpoly.derivative.eval δ ≠ 0) :
    δ = 2 * polar Q b := by
  have hfactor := FixedRepeatedSpectrum.charpoly_factor T hT ell hell Q hdet b
  have hne : δ ≠ ell b := by
    intro heq
    apply hs
    rw [heq]
    exact (FixedRepeatedSpectrum.root_and_derivative_of_square_dvd _ (ell b)
      ⟨FixedRepeatedSpectrum.residualQuadratic Q b, hfactor⟩).2
  have hk : (δ • 1 - assemblyCombination T b).mulVec f = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hev, sub_self]
  have hd : (δ • 1 - assemblyCombination T b).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨f, hf, hk⟩
  have hr : (assemblyCombination T b).charpoly.eval δ = 0 := by
    simpa only [Matrix.eval_charpoly, Matrix.scalar_apply,
      Matrix.smul_one_eq_diagonal] using hd
  rw [hfactor] at hr
  have hquad : δ ^ 2 - FixedRepeatedSpectrum.polarForm Q b * δ = 0 := by
    simpa only [eval_mul, eval_pow, eval_sub, eval_add, eval_X, eval_C,
      FixedRepeatedSpectrum.residualQuadratic, hb, add_zero,
      mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0),
      sub_eq_zero, hne, false_or] using hr
  have hz : δ * (δ - FixedRepeatedSpectrum.polarForm Q b) = 0 := by
    linear_combination hquad
  rw [← polarForm_eq Q hQ h00 b]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hδ)

/-- Pair the inclusions at a null point and its reflection. Only zero and
the selected nonzero eigenvalue need one-dimensional eigenspaces. -/
theorem invariantPlane_of_reflected_pair (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : T 0 = 1) (hQ : Q.transpose = Q) (h00 : Q 0 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hell : ell (Pi.single 0 1) = 1)
    (hdet : ∀ c, (assemblyCombination T c).det = ell c ^ 2 * (c ⬝ᵥ Q.mulVec c))
    (b : AssemblyVector) (hb : b ⬝ᵥ Q.mulVec b = 0)
    (hzero : (assemblyCombination T b).charpoly.derivative.eval 0 ≠ 0)
    (hP : ∃ (e f : AssemblyVector) (δ : ℂ), e ≠ 0 ∧ f ≠ 0 ∧ δ ≠ 0 ∧
      (assemblyCombination T b).mulVec e = 0 ∧
      (assemblyCombination T b).mulVec f = δ • f ∧
      (∀ d, (assemblyCombination T d).mulVec e ∈ Submodule.span ℂ {e, f}) ∧
      (assemblyCombination T b).charpoly.derivative.eval δ ≠ 0)
    (hR : ∃ (e f : AssemblyVector) (δ : ℂ), e ≠ 0 ∧ f ≠ 0 ∧ δ ≠ 0 ∧
      (assemblyCombination T (reflection Q b)).mulVec e = 0 ∧
      (assemblyCombination T (reflection Q b)).mulVec f = δ • f ∧
      (∀ d, (assemblyCombination T d).mulVec e ∈ Submodule.span ℂ {e, f}) ∧
      (assemblyCombination T (reflection Q b)).charpoly.derivative.eval δ ≠ 0) :
    Step3InvariantPlane T := by
  obtain ⟨e, f, δ, he, hf, hδ, hMe, hMf, hinc, hs⟩ := hP
  obtain ⟨e', f', δ', he', hf', hδ', hRe, hRf, hinc', hs'⟩ := hR
  have h00ne : Q 0 0 ≠ 0 := by rw [h00]; exact one_ne_zero
  have hbr : reflection Q b ⬝ᵥ Q.mulVec (reflection Q b) = 0 := by
    rw [reflection_quadratic Q hQ h00ne, hb]
  have hδroot := nonzero_eigenvalue T Q hT hQ h00 ell hell hdet
    b f δ hb hf hδ hMf hs
  have hδroot' := nonzero_eigenvalue T Q hT hQ h00 ell hell hdet
    _ f' δ' hbr hf' hδ' hRf hs'
  have hswap : δ' = -δ := by
    rw [hδroot', polar_reflection Q h00ne, hδroot]
    ring
  have hshift : assemblyCombination T (reflection Q b) =
      assemblyCombination T b - δ • 1 := by
    rw [reflection_apply, ← hδroot, FixedQuadraticDescent.centered_combination T hT]
  rw [hshift, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hRe hRf
  have hMe' : (assemblyCombination T b).mulVec e' = δ • e' := sub_eq_zero.mp hRe
  have hMf' : (assemblyCombination T b).mulVec f' = 0 := by
    rw [hswap] at hRf
    simpa only [neg_smul, neg_add_cancel] using sub_eq_iff_eq_add.mp hRf
  have hfe : f ∈ Submodule.span ℂ {e'} :=
    eigenline_mem _ δ (simple_eigenspace_bound _ δ hs) f e' he' hMf hMe'
  have hef : e' ∈ Submodule.span ℂ {f} :=
    eigenline_mem _ δ (simple_eigenspace_bound _ δ hs) e' f hf hMe' hMf
  have hff : f' ∈ Submodule.span ℂ {e} :=
    eigenline_mem _ 0 (simple_eigenspace_bound _ 0 hzero) f' e he
      (by simpa using hMf') (by simpa using hMe)
  have hsub : Submodule.span ℂ {e', f'} ≤ Submodule.span ℂ {e, f} := by
    apply Submodule.span_le.mpr
    intro v hv
    rcases hv with rfl | hv
    · exact (Submodule.span_mono (by simp : ({f} : Set AssemblyVector) ⊆ {e, f})) hef
    · exact (Submodule.span_mono (by simp : ({e} : Set AssemblyVector) ⊆ {e, f}))
        (Set.mem_singleton_iff.mp hv ▸ hff)
  apply MovingQuadratic.invariantPlane_of_paired_inclusions T e f
    (eigenpair_independent _ e f δ he hf hδ hMe hMf) hinc
  intro d
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hfe
  have heq : (assemblyCombination T d).mulVec f =
      a • (assemblyCombination T d).mulVec e' := by rw [← ha, Matrix.mulVec_smul]
  rw [heq]
  exact Submodule.smul_mem _ a (hsub (hinc' d))

/-- The residual-quadric version of `MovingQuadraticPair.invariantPlane`.
The moving-eigenline existential retains simplicity at its own `δ`.
Simplicity at zero is required on a further nonempty quadric open. -/
theorem invariantPlane (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : T 0 = 1) (hQ : Q.transpose = Q) (h00 : Q 0 0 = 1)
    (hrank : 2 < Q.rank)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hell : ell (Pi.single 0 1) = 1)
    (hdet : ∀ c, (assemblyCombination T c).det = ell c ^ 2 * (c ⬝ᵥ Q.mulVec c))
    (hzero : Step3GeneralOn {b | b ⬝ᵥ Q.mulVec b = 0} (fun b ↦
      (assemblyCombination T b).charpoly.derivative.eval 0 ≠ 0))
    (hgeneral : Step3GeneralOn {b | b ⬝ᵥ Q.mulVec b = 0} (fun b ↦
      ∃ (e f : AssemblyVector) (δ : ℂ), e ≠ 0 ∧ f ≠ 0 ∧ δ ≠ 0 ∧
        (assemblyCombination T b).mulVec e = 0 ∧
        (assemblyCombination T b).mulVec f = δ • f ∧
        (∀ d, (assemblyCombination T d).mulVec e ∈ Submodule.span ℂ {e, f}) ∧
        (assemblyCombination T b).charpoly.derivative.eval δ ≠ 0)) :
    Step3InvariantPlane T := by
  have h00ne : Q 0 0 ≠ 0 := by rw [h00]; exact one_ne_zero
  have hirr := QuadNullNonvanishing.quadratic_irreducible_of_rank_gt_two
    Q hQ hrank h00ne
  have href := general_reflection Q hQ h00ne _ hgeneral
  have hpair := general_inter (quadratic Q) hirr _ _
    (by simpa only [eval_quadratic] using hgeneral)
    (by simpa only [eval_quadratic] using href)
  have hfull := general_inter (quadratic Q) hirr _ _ hpair
    (by simpa only [eval_quadratic] using hzero)
  obtain ⟨p, ⟨b, hb, hpb⟩, hp⟩ := hfull
  obtain ⟨⟨hP, hR⟩, hs⟩ := hp b hb hpb
  exact invariantPlane_of_reflected_pair T Q hT hQ h00 ell hell hdet b
    (by simpa only [Set.mem_ofPred_eq, eval_quadratic] using hb) hs hP hR

end Maxrank444.ResidualQuadraticPair
