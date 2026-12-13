module

public import Maxrank444.Closure.MovingSimpleCorrection
public import Maxrank444.Closure.RepeatedInvariantExclusion
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The fixed plane of a moving linear eigenvalue

Polynomial continuation and the first-order adjugate calculation in
`docs/research/step3_final_closure.md`, §2.3. The kernel plane is supplied.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.MovingLinearInvariant

open scoped BigOperators

private theorem functional_sum (φ : AssemblyVector →ₗ[ℂ] ℂ) (v : AssemblyVector) :
    φ v = ∑ i, v i * φ (Pi.single i 1) := by
  exact (congrArg φ (show v = ∑ i, v i • Pi.single i 1 by
    ext j
    simp [Pi.single_apply])).trans (by simp)

/-- Apply a linear functional to a column before evaluating its variables. -/
def columnPolynomial (φ : AssemblyVector →ₗ[ℂ] ℂ)
    (P : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) ℂ)) (j : Fin 4) :=
  ∑ i, P i j * MvPolynomial.C (φ (Pi.single i 1))

theorem eval_columnPolynomial (φ : AssemblyVector →ₗ[ℂ] ℂ)
    (P : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) ℂ))
    (j : Fin 4) (c : AssemblyVector) :
    MvPolynomial.eval c (columnPolynomial φ P j) =
      φ (fun i ↦ MvPolynomial.eval c (P i j)) := by
  rw [functional_sum φ (fun i ↦ MvPolynomial.eval c (P i j))]
  simp only [columnPolynomial, map_sum, map_mul, MvPolynomial.eval_C]

/-- Generic kernel containment continues to every adjugate column, including
at points where the rank drops. It does not assert kernel containment there. -/
theorem adjugate_columns_mem (T : Tensor3 ℂ 4 4 4)
    (lam : AssemblyVector →ₗ[ℂ] ℂ) (hlam : lam (Pi.single 0 1) = 1)
    (K : Submodule ℂ AssemblyVector) (hK : Step3KernelPlane T lam K)
    (c : AssemblyVector) (hc : lam c = 0) (j : Fin 4) :
    (fun i ↦ (assemblyCombination T c).adjugate i j) ∈ K := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff K _).mp
  intro φ hφ
  have hφ := (Submodule.mem_dualAnnihilator φ).mp hφ
  let p := columnPolynomial φ (KernelBasePoint.matrixPolynomial T).adjugate j
  have he (d : AssemblyVector) : MvPolynomial.eval d p =
      φ (fun i ↦ (assemblyCombination T d).adjugate i j) := by
    rw [eval_columnPolynomial]
    exact congrArg φ (funext fun i ↦
      congrFun (congrFun (KernelBasePoint.eval_adjugate T d) i) j)
  have hg : Step3GeneralOn (lam.ker : Set AssemblyVector)
      (fun d ↦ MvPolynomial.eval d p = 0) := by
    obtain ⟨q, hq, h⟩ := hK.2
    refine ⟨q, hq, fun d hd hne ↦ ?_⟩
    obtain ⟨hr, hk⟩ := h d hd hne
    rw [he]
    exact hφ _ (hk (KernelBasePoint.adjugate_column_kernel _
      (MovingTangent.det_zero_of_rank_three _ hr) j))
  exact (he c).symm.trans
    (KernelBasePoint.polynomial_zero_of_general lam hlam p hg c hc)

/-- Coefficients of a polynomial vector whose values lie in a fixed subspace
also lie in that subspace. This is exact polynomial identity descent. -/
theorem coefficient_mem (K : Submodule ℂ AssemblyVector)
    (v : Fin 4 → Polynomial ℂ)
    (h : ∀ t : ℂ, (fun i ↦ (v i).eval t) ∈ K) (n : ℕ) :
    (fun i ↦ (v i).coeff n) ∈ K := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff K _).mp
  intro φ hφ
  have hφ := (Submodule.mem_dualAnnihilator φ).mp hφ
  let p : Polynomial ℂ := ∑ i, v i * Polynomial.C (φ (Pi.single i 1))
  have hp : p = 0 := Polynomial.funext fun t ↦ by
    rw [Polynomial.eval_zero, ← Polynomial.coe_evalRingHom]
    simpa only [p, map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      ← functional_sum] using hφ _ (h t)
  have hn := congrArg (fun q : Polynomial ℂ ↦ q.coeff n) hp
  simpa only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C,
    ← functional_sum, Polynomial.coeff_zero] using hn

/-- Evaluation commutes with taking an adjugate column of an affine pencil. -/
theorem eval_adjugate_pencil (B Y : AssemblyMatrix) (t : ℂ) (i j : Fin 4) :
    ((MovingTangent.pencil B Y).adjugate i j).eval t =
      (B + t • Y).adjugate i j := by
  have h := (Polynomial.evalRingHom t).map_adjugate (MovingTangent.pencil B Y)
  rw [MovingTangent.eval_pencil] at h
  exact congrFun (congrFun h i) j

/-- All coefficients of every adjugate column along a line in `lam.ker`
belong to the supplied plane. -/
theorem adjugate_coefficient_mem (T : Tensor3 ℂ 4 4 4)
    (lam : AssemblyVector →ₗ[ℂ] ℂ) (hlam : lam (Pi.single 0 1) = 1)
    (K : Submodule ℂ AssemblyVector) (hK : Step3KernelPlane T lam K)
    (b v : AssemblyVector) (hb : lam b = 0) (hv : lam v = 0) (j : Fin 4) (n : ℕ) :
    (fun i ↦ ((MovingTangent.pencil (assemblyCombination T b)
      (assemblyCombination T v)).adjugate i j).coeff n) ∈ K := by
  apply coefficient_mem
  intro t
  have he : assemblyCombination T b + t • assemblyCombination T v =
      assemblyCombination T (b + t • v) := by
    simpa only [one_smul] using (MovingTangent.combination_add_smul T b v 1 t).symm
  simpa only [eval_adjugate_pencil, he] using
    adjugate_columns_mem T lam hlam K hK (b + t • v) (by simp [hb, hv]) j

private theorem pencil_coeff_zero (B Y : AssemblyMatrix) (i j : Fin 4) :
    (MovingTangent.pencil B Y i j).coeff 0 = B i j := by
  simp [MovingTangent.pencil]

private theorem pencil_coeff_one (B Y : AssemblyMatrix) (i j : Fin 4) :
    (MovingTangent.pencil B Y i j).coeff 1 = Y i j := by
  simp [MovingTangent.pencil]

private theorem adjugate_coeff_zero (B Y : AssemblyMatrix) (i j : Fin 4) :
    ((MovingTangent.pencil B Y).adjugate i j).coeff 0 = B.adjugate i j := by
  simpa only [Polynomial.coeff_zero_eq_eval_zero, zero_smul, add_zero] using
    eval_adjugate_pencil B Y 0 i j

/-- Differentiating the polynomial adjugate identity gives the first-order
null-vector equation. The determinant is identically zero on the pencil. -/
theorem adjugate_first_equation (B Y : AssemblyMatrix)
    (hdet : (MovingTangent.pencil B Y).det = 0) (j : Fin 4) :
    B.mulVec (fun i ↦ ((MovingTangent.pencil B Y).adjugate i j).coeff 1) =
      -Y.mulVec (fun i ↦ B.adjugate i j) := by
  have h := Matrix.mul_adjugate (MovingTangent.pencil B Y)
  rw [hdet, zero_smul] at h
  apply eq_neg_iff_add_eq_zero.mpr
  ext i
  have hi := congrArg (fun A : Matrix (Fin 4) (Fin 4) (Polynomial ℂ) ↦
    (A i j).coeff 1) h
  simpa only [Matrix.mul_apply, Polynomial.finsetSum_coeff,
    Polynomial.mul_coeff_one, pencil_coeff_zero, pencil_coeff_one,
    adjugate_coeff_zero, Matrix.zero_apply, Polynomial.coeff_zero,
    Finset.sum_add_distrib, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.zero_apply]
    using hi

/-- The supplied kernel plane also certifies determinant vanishing on the
whole coefficient hyperplane. -/
theorem determinant_on_kernel (T : Tensor3 ℂ 4 4 4)
    (lam : AssemblyVector →ₗ[ℂ] ℂ) (hlam : lam (Pi.single 0 1) = 1)
    (K : Submodule ℂ AssemblyVector) (hK : Step3KernelPlane T lam K) :
    ∀ b, lam b = 0 → (assemblyCombination T b).det = 0 := by
  have h : Step3GeneralOn (lam.ker : Set AssemblyVector)
      (fun b ↦ MvPolynomial.eval b (step3DeterminantPolynomial T) = 0) := by
    obtain ⟨q, hq, h⟩ := hK.2
    exact ⟨q, hq, fun b hb hne ↦ (step3_determinant_polynomial_eval T b).trans
      (MovingTangent.det_zero_of_rank_three _ (h b hb hne).1)⟩
  exact fun b hb ↦ (step3_determinant_polynomial_eval T b).symm.trans
    (KernelBasePoint.polynomial_zero_of_general lam hlam _ h b hb)

/-- A nonzero adjugate column is a nonzero multiple of any chosen kernel
generator at a rank-three point. -/
theorem exists_adjugate_column_multiple (B : AssemblyMatrix) (hr : B.rank = 3)
    (e : AssemblyVector) (he : e ≠ 0) (hBe : B.mulVec e = 0) :
    ∃ j : Fin 4, ∃ s : ℂ, s ≠ 0 ∧ (fun i ↦ B.adjugate i j) = s • e := by
  classical
  obtain ⟨i, j, hij⟩ : ∃ i j, B.adjugate i j ≠ 0 := by
    by_contra! hz
    exact KernelBasePoint.adjugate_ne_zero_of_rank_three B hr (by ext i j; exact hz i j)
  have hm : (fun i ↦ B.adjugate i j) ∈ Submodule.span ℂ {e} := by
    rw [← KernelBasePoint.rank_three_kernel_span B hr e he hBe]
    exact KernelBasePoint.adjugate_column_kernel B
      (MovingTangent.det_zero_of_rank_three B hr) j
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hm
  exact ⟨j, s, fun hz ↦ hij (by simpa [hz] using (congrFun hs i).symm), hs.symm⟩

/-- The exact first correction along any direction in the coefficient
hyperplane lies in `K`. There is no eigenvector selection in this statement. -/
theorem first_correction (T : Tensor3 ℂ 4 4 4)
    (lam : AssemblyVector →ₗ[ℂ] ℂ) (hlam : lam (Pi.single 0 1) = 1)
    (K : Submodule ℂ AssemblyVector) (hK : Step3KernelPlane T lam K)
    (b : AssemblyVector) (hb : lam b = 0)
    (hr : (assemblyCombination T b).rank = 3)
    (e : AssemblyVector) (he : e ≠ 0) (hBe : (assemblyCombination T b).mulVec e = 0) :
    e ∈ K ∧ ∀ d, lam d = 0 → ∃ v ∈ K,
      (assemblyCombination T b).mulVec v = -(assemblyCombination T d).mulVec e := by
  obtain ⟨j, s, hs, hcol⟩ := exists_adjugate_column_multiple _ hr e he hBe
  have heK : e ∈ K := by
    have hm := adjugate_columns_mem T lam hlam K hK b hb j
    rw [hcol] at hm
    exact (K.smul_mem_iff_of_isUnit (isUnit_iff_ne_zero.mpr hs)).mp hm
  refine ⟨heK, fun d hd ↦ ?_⟩
  let B := assemblyCombination T b
  let Y := assemblyCombination T d
  let v : AssemblyVector := fun i ↦ ((MovingTangent.pencil B Y).adjugate i j).coeff 1
  have hdet : (MovingTangent.pencil B Y).det = 0 := by
    apply Polynomial.funext
    intro t
    simpa only [Polynomial.eval_zero] using
      (MovingSimpleLinear.determinant_pencil_eval T b d t).trans
        (determinant_on_kernel T lam hlam K hK (b + t • d) (by simp [hb, hd]))
  have hv := adjugate_first_equation B Y hdet j
  change B.mulVec v = -Y.mulVec (fun i ↦ B.adjugate i j) at hv
  rw [hcol, Matrix.mulVec_smul] at hv
  refine ⟨s⁻¹ • v, K.smul_mem _
    (adjugate_coefficient_mem T lam hlam K hK b d hb hd j 1), ?_⟩
  change B.mulVec (s⁻¹ • v) = -Y.mulVec e
  simp only [Matrix.mulVec_smul, hv, smul_neg, smul_smul,
    inv_mul_cancel₀ hs, one_smul]

/-- A nonzero first correction on a distinct eigenline puts that eigenline
in the fixed plane. Only the one-dimensional kernel is used here. -/
theorem other_mem_of_correction (B : AssemblyMatrix) (K : Submodule ℂ AssemblyVector)
    (e f v : AssemblyVector) (a δ : ℂ)
    (hker : LinearMap.ker B.mulVecLin = Submodule.span ℂ {e})
    (he : e ∈ K) (hv : v ∈ K) (ha : a ≠ 0) (hδ : δ ≠ 0)
    (hf : B.mulVec f = δ • f) (hfirst : B.mulVec v = -(a • f)) : f ∈ K := by
  have hw : v + (a / δ) • f ∈ Submodule.span ℂ {e} := by
    rw [← hker]
    change B.mulVec (v + (a / δ) • f) = 0
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hfirst, hf, smul_smul,
      div_mul_cancel₀ a hδ, neg_add_cancel]
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hw
  have heq : (a / δ) • f = t • e - v :=
    eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using ht.symm)
  exact (K.smul_mem_iff_of_isUnit (isUnit_iff_ne_zero.mpr (div_ne_zero ha hδ))).mp
    (heq.symm ▸ K.sub_mem (K.smul_mem t he) hv)

/-- The column inclusion at one rank-three member, together with a normalized
left null row, forces the other eigenvector into `K`. The nonzero direction
is forced by the standing small-slice exclusion. -/
theorem other_eigenvector_mem (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (lam : AssemblyVector →ₗ[ℂ] ℂ) (hlam : lam (Pi.single 0 1) = 1)
    (K : Submodule ℂ AssemblyVector) (hK : Step3KernelPlane T lam K)
    (b : AssemblyVector) (hb : lam b = 0)
    (hr : (assemblyCombination T b).rank = 3)
    (e f l : AssemblyVector) (δ : ℂ) (hδ : δ ≠ 0)
    (he : e ≠ 0) (hBe : (assemblyCombination T b).mulVec e = 0)
    (hf : (assemblyCombination T b).mulVec f = δ • f)
    (hl : Matrix.vecMul l (assemblyCombination T b) = 0) (hle : l ⬝ᵥ e = 1)
    (hcol : ∀ d, (assemblyCombination T d).mulVec e ∈ Submodule.span ℂ {e, f}) :
    e ∈ K ∧ f ∈ K ∧ ∀ d, (assemblyCombination T d).mulVec e ∈ K := by
  obtain ⟨heK, hfirst⟩ := first_correction T lam hlam K hK b hb hr e he hBe
  obtain ⟨d, hd, hde⟩ := KernelBasePoint.nonconstant_kernel T hT lam hlam e he
  obtain ⟨v, hvK, hv⟩ := hfirst d hd
  have hly : l ⬝ᵥ (assemblyCombination T d).mulVec e = 0 := by
    have hz : l ⬝ᵥ (assemblyCombination T b).mulVec v = 0 := by
      rw [Matrix.dotProduct_mulVec, hl, zero_dotProduct]
    rw [hv, dotProduct_neg, neg_eq_zero] at hz
    exact hz
  obtain ⟨a, ha⟩ := MovingSimpleCorrection.normalized_forcing
    (assemblyCombination T d) e f l hle
    (MovingSimpleJet.left_null_orthogonal _ l f δ hδ hl hf) (hcol d)
  simp only [hly, zero_smul, sub_zero] at ha
  have han : a ≠ 0 := fun hz ↦ hde (by simpa only [hz, zero_smul] using ha)
  have hfK : f ∈ K := other_mem_of_correction _ K e f v a δ
    (KernelBasePoint.rank_three_kernel_span _ hr e he hBe) heK hvK han hδ hf
    (hv.trans (congrArg Neg.neg ha))
  exact ⟨heK, hfK, fun d ↦ (Submodule.span_le.mpr
    (by simp only [Set.insert_subset_iff, Set.singleton_subset_iff]; exact ⟨heK, hfK⟩))
      (hcol d)⟩

/-- Jacobi's formula at zero, in the characteristic-polynomial convention
for four-by-four matrices. -/
theorem charpoly_coeff_one (B : AssemblyMatrix) :
    B.charpoly.coeff 1 = -B.adjugate.trace := by
  have hp : B.charpoly = (MovingTangent.pencil B (-1)).det := by
    apply Polynomial.funext
    intro t
    rw [Matrix.eval_charpoly, ← Polynomial.coe_evalRingHom,
      (Polynomial.evalRingHom t).map_det,
      MovingTangent.eval_pencil]
    have hm : Matrix.scalar (Fin 4) t - B = -(B + t • (-1 : AssemblyMatrix)) := by
      rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
      module
    rw [hm, Matrix.det_neg]
    norm_num
  rw [hp, MovingTangent.first_coefficient]
  simp [Matrix.trace, Matrix.neg_apply, Matrix.one_apply]

/-- Simplicity supplies a normalized left null row; no row or kernel-plane
choice is assumed in this interface. -/
theorem normalized_left_null_of_simple (B : AssemblyMatrix) (hr : B.rank = 3)
    (e : AssemblyVector) (he : e ≠ 0) (hBe : B.mulVec e = 0)
    (hs : B.charpoly.derivative.eval 0 ≠ 0) :
    ∃ l : AssemblyVector, Matrix.vecMul l B = 0 ∧ l ⬝ᵥ e = 1 := by
  obtain ⟨ρ, hρ, hρB⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr
    (MovingTangent.det_zero_of_rank_three B hr)
  obtain ⟨a, _, hfac⟩ := MovingTangent.adjugate_factorization B hr e ρ he hρ hBe hρB
  have ht : B.adjugate.trace ≠ 0 := by
    intro hz
    apply hs
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp [charpoly_coeff_one, hz]
  have hp : ρ ⬝ᵥ e ≠ 0 := by
    intro hz
    apply ht
    rw [hfac, Matrix.trace_smul, Matrix.trace_vecMulVec, dotProduct_comm e ρ,
      hz, smul_zero]
  refine ⟨(ρ ⬝ᵥ e)⁻¹ • ρ, ?_, ?_⟩
  · simp only [Matrix.smul_vecMul, hρB, smul_zero]
  · simp only [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ hp]

/-- Centering at a simple eigenvalue preserves its derivative test. -/
theorem centered_simple (M : AssemblyMatrix) (ν : ℂ)
    (hs : M.charpoly.derivative.eval ν ≠ 0) :
    (M - ν • 1).charpoly.derivative.eval 0 ≠ 0 := by
  have hp : (M - ν • 1).charpoly =
      M.charpoly.comp (Polynomial.X + Polynomial.C ν) := by
    simpa only [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] using
      Matrix.charpoly_sub_scalar M ν
  simpa [hp, Polynomial.derivative_comp] using hs

/-- At any simple linear-branch point with centered rank three, equation (3)
puts the entire orbit of the supplied eigenvector in the fixed plane. -/
theorem orbit_mem_of_simple (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (lam : AssemblyVector →ₗ[ℂ] ℂ) (hlam : lam (Pi.single 0 1) = 1)
    (K : Submodule ℂ AssemblyVector) (hK : Step3KernelPlane T lam K)
    (c e f : AssemblyVector) (θ : ℂ) (he : e ≠ 0) (hθ : θ ≠ lam c)
    (hs : (assemblyCombination T c).charpoly.derivative.eval (lam c) ≠ 0)
    (hr : (assemblyCombination T c - lam c • 1).rank = 3)
    (heigen : (assemblyCombination T c).mulVec e = lam c • e)
    (hf : (assemblyCombination T c).mulVec f = θ • f)
    (hcol : ∀ d, (assemblyCombination T d).mulVec e ∈ Submodule.span ℂ {e, f}) :
    e ∈ K ∧ f ∈ K ∧ ∀ d, (assemblyCombination T d).mulVec e ∈ K := by
  let b := c - lam c • Pi.single 0 1
  have hb : lam b = 0 := MovingSimpleLinear.corrected_direction_mem_kernel lam hlam c
  have hc : assemblyCombination T b = assemblyCombination T c - lam c • 1 :=
    MovingSimpleLinear.combination_corrected T hT.1 c (lam c)
  have hBe : (assemblyCombination T b).mulVec e = 0 := by
    rw [hc]
    simpa only [sub_self, zero_smul] using
      MovingSimpleCorrection.centered_right _ e (lam c) (lam c) heigen
  have hbf : (assemblyCombination T b).mulVec f = (θ - lam c) • f := by
    rw [hc]
    exact MovingSimpleCorrection.centered_right _ f θ (lam c) hf
  have hrb : (assemblyCombination T b).rank = 3 := by
    rw [hc]
    exact hr
  obtain ⟨l, hl, hle⟩ := normalized_left_null_of_simple _ hrb e he hBe
    (by rw [hc]; exact centered_simple _ (lam c) hs)
  exact other_eigenvector_mem T hT lam hlam K hK b hb hrb e f l (θ - lam c)
    (sub_ne_zero.mpr hθ) he hBe hbf hl hle hcol

private theorem open_inter (p q : MvPolynomial (Fin 4) ℂ)
    (hp : ∃ c, MvPolynomial.eval c p ≠ 0)
    (hq : ∃ c, MvPolynomial.eval c q ≠ 0) :
    ∃ c, MvPolynomial.eval c (p * q) ≠ 0 := by
  have hn : p * q ≠ 0 := mul_ne_zero
    (fun hz ↦ hp.elim fun c hc ↦ hc (by simp [hz]))
    (fun hz ↦ hq.elim fun c hc ↦ hc (by simp [hz]))
  by_contra! h
  exact hn (MvPolynomial.funext (by simpa only [map_zero] using h))

/-- Generic null generators with their orbits in `K` span `K`: otherwise
their common line would contradict the standing small-slice exclusion.
Only polynomial opens and two explicit independent vectors are used. -/
theorem invariant_of_general_orbits (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (lam : AssemblyVector →ₗ[ℂ] ℂ) (hlam : lam (Pi.single 0 1) = 1)
    (K : Submodule ℂ AssemblyVector) (hdim : Module.finrank ℂ K = 2)
    (hgeneral : Step3GeneralOn Set.univ (fun c ↦ ∃ e : AssemblyVector,
      e ≠ 0 ∧ e ∈ K ∧ (assemblyCombination T c - lam c • 1).mulVec e = 0 ∧
        ∀ d, (assemblyCombination T d).mulVec e ∈ K)) :
    Step3InvariantPlane T := by
  classical
  obtain ⟨q, ⟨c₀, _, hq₀⟩, hq⟩ := hgeneral
  obtain ⟨e₀, he₀, he₀K, _, horbit₀⟩ := hq c₀ (Set.mem_univ _) hq₀
  obtain ⟨d, hd, hde⟩ := KernelBasePoint.nonconstant_kernel T hT lam hlam e₀ he₀
  obtain ⟨i, hi⟩ : ∃ i, ((assemblyCombination T d).mulVec e₀) i ≠ 0 := by
    by_contra! hz
    exact hde (funext hz)
  let C : AssemblyVector →ₗ[ℂ] AssemblyVector :=
    LinearMap.id - lam.smulRight (Pi.single 0 1)
  let r := step3LinearPolynomial
    (((LinearMap.proj i).comp (step3Evaluation T e₀)).comp C)
  have hr (c : AssemblyVector) : MvPolynomial.eval c r =
      ((assemblyCombination T (c - lam c • Pi.single 0 1)).mulVec e₀) i :=
    step3_linear_polynomial_eval _ c
  have hrnonempty : ∃ c, MvPolynomial.eval c r ≠ 0 := by
    refine ⟨d, ?_⟩
    simpa only [hr, hd, zero_smul, sub_zero] using hi
  obtain ⟨c₁, hc₁⟩ := open_inter q r ⟨c₀, hq₀⟩ hrnonempty
  have hprod : MvPolynomial.eval c₁ q ≠ 0 ∧ MvPolynomial.eval c₁ r ≠ 0 := by
    simpa only [map_mul, mul_ne_zero_iff] using hc₁
  obtain ⟨e₁, he₁, he₁K, hnull₁, horbit₁⟩ := hq c₁ (Set.mem_univ _) hprod.1
  have hbad : (assemblyCombination T c₁ - lam c₁ • 1).mulVec e₀ ≠ 0 := by
    intro hz
    apply hprod.2
    rw [hr, MovingSimpleLinear.combination_corrected T hT.1, hz]
    rfl
  have hli : LinearIndependent ℂ ![e₀, e₁] := by
    apply linearIndependent_fin2.mpr
    refine ⟨he₁, fun a ha ↦ hbad ?_⟩
    change a • e₁ = e₀ at ha
    rw [← ha, Matrix.mulVec_smul, hnull₁, smul_zero]
  have hspan : Submodule.span ℂ ({e₀, e₁} : Set AssemblyVector) = K := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (by
        simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
        exact ⟨he₀K, he₁K⟩)
    · rw [hdim, ← Matrix.range_cons_cons_empty e₀ e₁ ![]]
      exact finrank_span_eq_card hli
  refine ⟨K, hdim, fun d x hx ↦ ?_⟩
  have hs : Submodule.span ℂ ({e₀, e₁} : Set AssemblyVector) ≤
      K.comap (assemblyCombination T d).mulVecLin :=
    Submodule.span_le.mpr (by
      simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨horbit₀ d, horbit₁ d⟩)
  exact hs (hspan.symm ▸ hx)

/-- The moving linear branch of §2.3 preserves its supplied kernel plane.
The eigenvectors are existential at each point of one nonempty coefficient
open; no global choice of roots, eigenvectors, or kernel planes is needed. -/
theorem invariantPlane_of_general_simple (T : Tensor3 ℂ 4 4 4)
    (hT : AssemblyStanding T)
    (lam : AssemblyVector →ₗ[ℂ] ℂ) (hlam : lam (Pi.single 0 1) = 1)
    (K : Submodule ℂ AssemblyVector) (hK : Step3KernelPlane T lam K)
    (hgeneral : Step3GeneralOn Set.univ (fun c ↦
      ∃ e f : AssemblyVector, ∃ θ : ℂ, e ≠ 0 ∧ θ ≠ lam c ∧
        (assemblyCombination T c).charpoly.derivative.eval (lam c) ≠ 0 ∧
        (assemblyCombination T c).mulVec e = lam c • e ∧
        (assemblyCombination T c).mulVec f = θ • f ∧
        ∀ d, (assemblyCombination T d).mulVec e ∈ Submodule.span ℂ {e, f})) :
    Step3InvariantPlane T := by
  obtain ⟨q, ⟨c₀, _, hq₀⟩, hq⟩ := hgeneral
  obtain ⟨p, ⟨b₀, hb₀, hp₀⟩, hp⟩ := hK.2
  let C : AssemblyVector →ₗ[ℂ] AssemblyVector :=
    LinearMap.id - lam.smulRight (Pi.single 0 1)
  let r := step3PolynomialPullback C p
  have hr (c : AssemblyVector) : MvPolynomial.eval c r =
      MvPolynomial.eval (c - lam c • Pi.single 0 1) p :=
    step3_polynomial_pullback_eval C p c
  have hrnonempty : ∃ c, MvPolynomial.eval c r ≠ 0 := by
    refine ⟨b₀, ?_⟩
    simpa only [hr, show lam b₀ = 0 from hb₀, zero_smul, sub_zero] using hp₀
  obtain ⟨c₁, hc₁⟩ := open_inter q r ⟨c₀, hq₀⟩ hrnonempty
  apply invariant_of_general_orbits T hT lam hlam K hK.1
  refine ⟨q * r, ⟨c₁, Set.mem_univ _, hc₁⟩, fun c _ hc ↦ ?_⟩
  have hprod : MvPolynomial.eval c q ≠ 0 ∧ MvPolynomial.eval c r ≠ 0 := by
    simpa only [map_mul, mul_ne_zero_iff] using hc
  obtain ⟨e, f, θ, he, hθ, hs, heigen, hf, hcol⟩ := hq c (Set.mem_univ _) hprod.1
  have hb : c - lam c • Pi.single 0 1 ∈ lam.ker :=
    MovingSimpleLinear.corrected_direction_mem_kernel lam hlam c
  have hrank : (assemblyCombination T c - lam c • 1).rank = 3 := by
    rw [← MovingSimpleLinear.combination_corrected T hT.1 c (lam c)]
    exact (hp _ hb (by simpa only [hr] using hprod.2)).1
  have horbit := orbit_mem_of_simple T hT lam hlam K hK c e f θ he hθ hs hrank
    heigen hf hcol
  refine ⟨e, he, horbit.1, ?_, horbit.2.2⟩
  simpa only [sub_self, zero_smul] using
    MovingSimpleCorrection.centered_right _ e (lam c) (lam c) heigen

/-- The repeated-factor exit for the moving simple linear branch. -/
theorem repeated_linear_excluded (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (lam : AssemblyVector →ₗ[ℂ] ℂ) (hlam : lam (Pi.single 0 1) = 1)
    (K : Submodule ℂ AssemblyVector) (hK : Step3KernelPlane T lam K)
    (hgeneral : Step3GeneralOn Set.univ (fun c ↦
      ∃ e f : AssemblyVector, ∃ θ : ℂ, e ≠ 0 ∧ θ ≠ lam c ∧
        (assemblyCombination T c).charpoly.derivative.eval (lam c) ≠ 0 ∧
        (assemblyCombination T c).mulVec e = lam c • e ∧
        (assemblyCombination T c).mulVec f = θ • f ∧
        ∀ d, (assemblyCombination T d).mulVec e ∈ Submodule.span ℂ {e, f})) : False :=
  RepeatedInvariantExclusion.repeated_invariant_excluded T hT ell hf
    (invariantPlane_of_general_simple T hT lam hlam K hK hgeneral)

end Maxrank444.MovingLinearInvariant
