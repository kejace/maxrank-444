module

public import Maxrank444.Closure.MovingTangent

/-!
# Kernel planes for a simple linear eigenvalue

At a simple zero eigenvalue the determinant differential in the identity
direction is nonzero. Its restriction to the slice space is a multiple of
the normalized eigenvalue functional. A direction fixing the kernel vector
has zero determinant differential, hence belongs to the eigenvalue kernel.
The remaining fibre and finite-cover argument uses `KernelBasePoint`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.MovingLinearPlane

open scoped BigOperators

/-- Jacobi's coefficient identity expressed as a trace. -/
theorem pencil_first_coefficient (B A : AssemblyMatrix) :
    (MovingTangent.pencil B A).det.coeff 1 = (A * B.adjugate).trace := by
  rw [MovingTangent.first_coefficient]
  rfl

/-- In dimension four, simplicity at zero detects the adjugate trace. -/
theorem charpoly_derivative_zero (B : AssemblyMatrix) :
    B.charpoly.derivative.eval 0 = -B.adjugate.trace := by
  have hp : Matrix.charmatrix B = MovingTangent.pencil (-B) 1 := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [MovingTangent.pencil, sub_eq_add_neg, add_comm]
    · simp [MovingTangent.pencil, h]
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
  simp only [zero_add]
  rw [Matrix.charpoly, hp, pencil_first_coefficient, Matrix.one_mul,
    ← neg_one_smul ℂ B, Matrix.adjugate_smul]
  norm_num

/-- A direction within the eigenvalue hyperplane has zero determinant tangent. -/
theorem tangent_zero_on_kernel (T : Tensor3 ℂ 4 4 4)
    (lam : AssemblyVector →ₗ[ℂ] ℂ)
    (hdet : ∀ x ∈ lam.ker, (assemblyCombination T x).det = 0)
    (c d : AssemblyVector) (hc : c ∈ lam.ker) (hd : d ∈ lam.ker) :
    (assemblyCombination T d * (assemblyCombination T c).adjugate).trace = 0 := by
  have hp : (MovingTangent.pencil (assemblyCombination T c)
      (assemblyCombination T d)).det = 0 := by
    apply Polynomial.funext
    intro t
    change (Polynomial.evalRingHom t) _ = _
    rw [RingHom.map_det, MovingTangent.eval_pencil]
    have he : assemblyCombination T (c + t • d) =
        assemblyCombination T c + t • assemblyCombination T d := by
      simpa only [one_smul] using MovingTangent.combination_add_smul T c d 1 t
    rw [← he, hdet _ (lam.ker.add_mem hc (lam.ker.smul_mem t hd))]
    simp
  rw [← pencil_first_coefficient, hp]
  simp

/-- The determinant tangent on the slice space is the normalized eigenvalue
functional times its value in the identity direction. -/
theorem tangent_eq_eigenvalue (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (lam : AssemblyVector →ₗ[ℂ] ℂ) (hlam : lam (Pi.single 0 1) = 1)
    (hdet : ∀ x ∈ lam.ker, (assemblyCombination T x).det = 0)
    (c : AssemblyVector) (hc : c ∈ lam.ker) (d : AssemblyVector) :
    (assemblyCombination T d * (assemblyCombination T c).adjugate).trace =
      lam d * (assemblyCombination T c).adjugate.trace := by
  have hd : d - lam d • Pi.single 0 1 ∈ lam.ker := by
    simp only [LinearMap.mem_ker, map_sub, map_smul, hlam, smul_eq_mul,
      mul_one, sub_self]
  have hz := tangent_zero_on_kernel T lam hdet c _ hc hd
  have he : assemblyCombination T (d - lam d • Pi.single 0 1) =
      assemblyCombination T d - lam d • (1 : AssemblyMatrix) := by
    simp [assemblyCombination, sub_smul, Finset.sum_sub_distrib,
      Pi.single_apply, hT]
  rw [he, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_sub, Matrix.trace_smul] at hz
  exact sub_eq_zero.mp hz

/-- A fibre through a rank-three point with a simple zero eigenvalue stays
in the selected linear component. No repeated-factor assumption is used. -/
theorem annihilator_le_kernel (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (lam : AssemblyVector →ₗ[ℂ] ℂ) (hlam : lam (Pi.single 0 1) = 1)
    (hdet : ∀ x ∈ lam.ker, (assemblyCombination T x).det = 0)
    (c e : AssemblyVector) (hc : c ∈ lam.ker)
    (hr : (assemblyCombination T c).rank = 3)
    (hs : (assemblyCombination T c).charpoly.derivative.eval 0 ≠ 0)
    (he : e ≠ 0) (hce : (assemblyCombination T c).mulVec e = 0) :
    LinearMap.ker (step3Evaluation T e) ≤ lam.ker := by
  have htrace : (assemblyCombination T c).adjugate.trace ≠ 0 := by
    simpa only [charpoly_derivative_zero, neg_ne_zero] using hs
  intro d hd
  have hle : LinearMap.ker (assemblyCombination T c).mulVecLin ≤
      LinearMap.ker (assemblyCombination T d).mulVecLin := by
    rw [KernelBasePoint.rank_three_kernel_span _ hr e he hce]
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hd)
  have hzero := (KernelBasePoint.kernel_le_iff_mul_adjugate _ _ hr).mp hle
  have ht := tangent_eq_eigenvalue T hT lam hlam hdet c hc d
  rw [hzero, Matrix.trace_zero] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_right htrace

/-- The base-point assembly only needs the normalized hyperplane and its
fibre input. The repeated determinant factor in the older interface is unused. -/
theorem basePoint_of_fibre_input (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (lam : AssemblyVector →ₗ[ℂ] ℂ) (hlam : lam (Pi.single 0 1) = 1)
    (hinput : Step3KernelFibreInput T lam) :
    ∃ b : AssemblyVector, lam b = 0 ∧ (assemblyCombination T b).rank = 2 ∧
      Step3GeneralOn (lam.ker : Set AssemblyVector) (fun c ↦
        (assemblyCombination T c).rank = 3 ∧
          LinearMap.ker (assemblyCombination T c).mulVecLin ≤
            LinearMap.ker (assemblyCombination T b).mulVecLin) := by
  obtain ⟨q, hqopen, hq⟩ := hinput
  obtain ⟨c₀, hc₀, hq₀⟩ := hqopen
  obtain ⟨hr₀, e₀, he₀, hce₀, hd₀, hk₀⟩ := hq c₀ hc₀ hq₀
  let U := LinearMap.ker (step3Evaluation T e₀)
  have hU : Module.finrank ℂ U = 2 :=
    KernelBasePoint.fibre_finrank T hT lam hlam e₀ he₀ hd₀ hk₀
  have hc₀U : c₀ ∈ U := hce₀
  obtain ⟨s, hs, hsgood, hscover⟩ :=
    KernelBasePoint.finite_rank_two_representatives T U hU c₀ hc₀U hr₀
  apply KernelBasePoint.basePoint_of_finite_cover T lam hlam s hs
  · intro b hb
    exact ⟨hk₀ (hsgood b hb).2.1, (hsgood b hb).2.2⟩
  obtain ⟨c₁, hc₁, hc₁e₀⟩ := KernelBasePoint.nonconstant_kernel T hT lam hlam e₀ he₀
  obtain ⟨j, hj⟩ : ∃ j, ((assemblyCombination T c₁).mulVec e₀) j ≠ 0 := by
    by_contra! hz
    exact hc₁e₀ (funext hz)
  let p := step3LinearPolynomial ((LinearMap.proj j).comp (step3Evaluation T e₀))
  have hp (c : AssemblyVector) : MvPolynomial.eval c p =
      ((assemblyCombination T c).mulVec e₀) j :=
    step3_linear_polynomial_eval _ c
  have hpopen : ∃ c, lam c = 0 ∧ MvPolynomial.eval c p ≠ 0 :=
    ⟨c₁, hc₁, by rwa [hp]⟩
  refine ⟨q * p, step3_hyperplane_open_inter lam hlam q p
    ⟨c₀, hc₀, hq₀⟩ hpopen, ?_⟩
  intro c hc hne
  have hprod : MvPolynomial.eval c q ≠ 0 ∧ MvPolynomial.eval c p ≠ 0 := by
    simpa only [map_mul, mul_ne_zero_iff] using hne
  obtain ⟨hr, e, he, hce, hd, hk⟩ := hq c hc hprod.1
  have hce₀' : (assemblyCombination T c).mulVec e₀ ≠ 0 := by
    intro hz
    apply hprod.2
    rw [hp, hz]
    rfl
  obtain ⟨b, hbn, _, hbr, hb₀, hbe⟩ :=
    KernelBasePoint.distinct_fibres_meet T hT lam hlam c e₀ e he hce hce₀'
      hd₀ hd hk₀ hk
  obtain ⟨d, hds, a, ha, hbd⟩ := hscover b hb₀ hbn hbr
  have hde : (assemblyCombination T d).mulVec e = 0 := by
    change step3Evaluation T e b = 0 at hbe
    rw [hbd, map_smul] at hbe
    exact (smul_eq_zero.mp hbe).resolve_left ha
  refine ⟨hr, d, hds, ?_⟩
  rw [KernelBasePoint.rank_three_kernel_span _ hr e he hce]
  exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hde)

/-- General simple zero eigenvectors with orbit dimension at most two give
a fixed kernel plane for the normalized linear eigenvalue. -/
theorem exists_kernelPlane (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (lam : AssemblyVector →ₗ[ℂ] ℂ) (hlam : lam (Pi.single 0 1) = 1)
    (hinput : Step3GeneralOn (lam.ker : Set AssemblyVector) (fun c ↦
      (assemblyCombination T c).rank = 3 ∧ ∃ e : AssemblyVector,
        e ≠ 0 ∧ (assemblyCombination T c).mulVec e = 0 ∧
          Module.finrank ℂ (step3Orbit T e) ≤ 2 ∧
            (assemblyCombination T c).charpoly.derivative.eval 0 ≠ 0)) :
    ∃ K, Step3KernelPlane T lam K := by
  have hdet_general : Step3GeneralOn (lam.ker : Set AssemblyVector) (fun c ↦
      MvPolynomial.eval c (step3DeterminantPolynomial T) = 0) := by
    obtain ⟨q, hq, h⟩ := hinput
    refine ⟨q, hq, ?_⟩
    intro c hc hne
    rw [step3_determinant_polynomial_eval]
    exact MovingTangent.det_zero_of_rank_three _ (h c hc hne).1
  have hdet : ∀ x ∈ lam.ker, (assemblyCombination T x).det = 0 := by
    intro x hx
    rw [← step3_determinant_polynomial_eval]
    exact KernelBasePoint.polynomial_zero_of_general lam hlam
      (step3DeterminantPolynomial T) hdet_general x hx
  have hfibre : Step3KernelFibreInput T lam := by
    obtain ⟨q, hq, h⟩ := hinput
    refine ⟨q, hq, ?_⟩
    intro c hc hne
    obtain ⟨hr, e, he, hce, horbit, hsimple⟩ := h c hc hne
    exact ⟨hr, e, he, hce, step3_annihilator_dimension T e horbit,
      annihilator_le_kernel T hT.1 lam hlam hdet c e hc hr hsimple he hce⟩
  obtain ⟨b, _, hb, hgeneral⟩ := basePoint_of_fibre_input T hT lam hlam hfibre
  refine ⟨LinearMap.ker (assemblyCombination T b).mulVecLin, ?_, hgeneral⟩
  have hd := (assemblyCombination T b).mulVecLin.finrank_range_add_finrank_ker
  change (assemblyCombination T b).rank +
    Module.finrank ℂ (LinearMap.ker (assemblyCombination T b).mulVecLin) =
      Module.finrank ℂ AssemblyVector at hd
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
  rw [hb] at hd
  exact Nat.add_left_cancel hd

end Maxrank444.MovingLinearPlane
