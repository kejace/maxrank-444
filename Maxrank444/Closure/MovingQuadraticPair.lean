module

public import Maxrank444.Closure.MovingQuadratic
public import Maxrank444.Closure.FixedQuadraticDescent
public import Maxrank444.Closure.QuadNullNonvanishing
public import Maxrank444.Closure.FixedLiftRationalSelection

/-!
# Pairing the moving inclusions on the determinant quadric

Reflection exchanges the two roots. Nonempty principal opens on the
irreducible quadric can be intersected, so the two inclusions can be paired
at a point with one-dimensional eigenspaces.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.MovingQuadraticPair

open scoped BigOperators
open QuadNullThreeMinors

/-- Intersect two nonempty principal opens of an irreducible hypersurface. -/
theorem general_inter (F : Poly) (hF : Irreducible F)
    (P R : AssemblyVector → Prop)
    (hP : Step3GeneralOn {b | MvPolynomial.eval b F = 0} P)
    (hR : Step3GeneralOn {b | MvPolynomial.eval b F = 0} R) :
    Step3GeneralOn {b | MvPolynomial.eval b F = 0} (fun b ↦ P b ∧ R b) := by
  obtain ⟨p, hp, hP⟩ := hP
  obtain ⟨r, ⟨c, hc, hrc⟩, hR⟩ := hR
  have hex : ∃ b, MvPolynomial.eval b F = 0 ∧ MvPolynomial.eval b (p * r) ≠ 0 := by
    by_contra! hn
    have hd : F ∣ r := dvd_of_general_zero F r hF ⟨p, hp, fun b hb hpb ↦
      (mul_eq_zero.mp (by simpa only [map_mul] using hn b hb)).resolve_left hpb⟩
    obtain ⟨s, hs⟩ := hd
    exact hrc (by rw [hs, map_mul, hc, zero_mul])
  refine ⟨p * r, hex, ?_⟩
  intro b hb hpr
  rw [map_mul, mul_ne_zero_iff] at hpr
  exact ⟨hP b hb hpr.1, hR b hb hpr.2⟩

/-- Polar coordinate normalized at the identity slice. When `Q 0 0 = 1`,
this is simply `b ⬝ᵥ Q.mulVec e₀`. -/
def polar (Q : AssemblyMatrix) : AssemblyVector →ₗ[ℂ] ℂ :=
  (Q 0 0)⁻¹ • dotProductBilin ℂ ℂ (Q.mulVec (Pi.single 0 1))

theorem polar_apply (Q : AssemblyMatrix) (b : AssemblyVector) :
    polar Q b = (b ⬝ᵥ Q.mulVec (Pi.single 0 1)) / Q 0 0 := by
  change (Q 0 0)⁻¹ * (Q.mulVec (Pi.single 0 1) ⬝ᵥ b) = _
  rw [dotProduct_comm]
  ring

theorem polar_identity (Q : AssemblyMatrix) (h00 : Q 0 0 ≠ 0) :
    polar Q (Pi.single 0 1) = 1 := by
  rw [polar_apply]
  simp [dotProduct, Matrix.mulVec, Pi.single_apply, h00]

/-- The coefficient reflection in the identity direction. -/
def reflection (Q : AssemblyMatrix) : AssemblyVector →ₗ[ℂ] AssemblyVector :=
  LinearMap.id - ((2 : ℂ) • polar Q).smulRight (Pi.single 0 1)

theorem reflection_apply (Q : AssemblyMatrix) (b : AssemblyVector) :
    reflection Q b = b - (2 * polar Q b) • Pi.single 0 1 := rfl

theorem polar_reflection (Q : AssemblyMatrix) (h00 : Q 0 0 ≠ 0)
    (b : AssemblyVector) : polar Q (reflection Q b) = -polar Q b := by
  rw [reflection_apply, map_sub, map_smul, polar_identity Q h00, smul_eq_mul]
  ring

theorem reflection_involutive (Q : AssemblyMatrix) (h00 : Q 0 0 ≠ 0) :
    Function.Involutive (reflection Q) := by
  intro b
  rw [reflection_apply, polar_reflection Q h00, reflection_apply]
  simp only [mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]

theorem quadratic_shift (Q : AssemblyMatrix) (hQ : Q.transpose = Q)
    (b : AssemblyVector) (t : ℂ) :
    (b - t • Pi.single 0 1) ⬝ᵥ Q.mulVec (b - t • Pi.single 0 1) =
      b ⬝ᵥ Q.mulVec b - 2 * t * (b ⬝ᵥ Q.mulVec (Pi.single 0 1)) + t ^ 2 * Q 0 0 := by
  have hs : (Pi.single 0 1 : AssemblyVector) ⬝ᵥ Q.mulVec b =
      b ⬝ᵥ Q.mulVec (Pi.single 0 1) := by
    rw [← Matrix.dotProduct_transpose_mulVec, hQ, dotProduct_comm]
  have he : (Pi.single 0 1 : AssemblyVector) ⬝ᵥ Q.mulVec (Pi.single 0 1) =
      Q 0 0 := by simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct,
    dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hs, he]
  ring

theorem reflection_quadratic (Q : AssemblyMatrix) (hQ : Q.transpose = Q)
    (h00 : Q 0 0 ≠ 0) (b : AssemblyVector) :
    reflection Q b ⬝ᵥ Q.mulVec (reflection Q b) = b ⬝ᵥ Q.mulVec b := by
  rw [reflection_apply, quadratic_shift Q hQ, polar_apply]
  field_simp
  ring

/-- Pull a principal open back through reflection, retaining its witness. -/
theorem general_reflection (Q : AssemblyMatrix) (hQ : Q.transpose = Q)
    (h00 : Q 0 0 ≠ 0) (P : AssemblyVector → Prop)
    (hg : Step3GeneralOn {b | b ⬝ᵥ Q.mulVec b = 0} P) :
    Step3GeneralOn {b | b ⬝ᵥ Q.mulVec b = 0} (fun b ↦ P (reflection Q b)) := by
  obtain ⟨p, ⟨b, hb, hpb⟩, hP⟩ := hg
  refine ⟨step3PolynomialPullback (reflection Q) p,
    ⟨reflection Q b, ?_, ?_⟩, ?_⟩
  · simpa only [Set.mem_ofPred_eq, reflection_quadratic Q hQ h00] using hb
  · simpa only [step3_polynomial_pullback_eval, reflection_involutive Q h00 b] using hpb
  · intro c hc hpc
    exact hP _ (by simpa only [Set.mem_ofPred_eq, reflection_quadratic Q hQ h00] using hc)
      (by simpa only [step3_polynomial_pullback_eval] using hpc)

/-- A nonzero eigenvalue on the null quadric is the reflected root. -/
theorem nonzero_eigenvalue (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : T 0 = 1) (hQ : Step3Quadratic T Q)
    (b f : AssemblyVector) (δ : ℂ) (hb : b ⬝ᵥ Q.mulVec b = 0)
    (hf : f ≠ 0) (hδ : δ ≠ 0)
    (hev : (assemblyCombination T b).mulVec f = δ • f) :
    δ = 2 * polar Q b := by
  have h00 := (step3_quadratic_identity_value T Q hT hQ).2
  have hroot : (b - δ • Pi.single 0 1) ⬝ᵥ Q.mulVec (b - δ • Pi.single 0 1) = 0 :=
    QuadNullNonvanishing.quadratic_zero_right T Q hQ _ f hf (by
      rw [FixedQuadraticDescent.centered_combination T hT,
        Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hev, sub_self])
  rw [quadratic_shift Q hQ.1, hb] at hroot
  have hraw : b ⬝ᵥ Q.mulVec (Pi.single 0 1) = polar Q b * Q 0 0 := by
    rw [polar_apply, div_mul_cancel₀ _ h00]
  rw [hraw] at hroot
  have hz : Q 0 0 * δ * (δ - 2 * polar Q b) = 0 := by linear_combination hroot
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero h00 hδ))

/-- One cyclic slice gives a quadric open with one-dimensional eigenspaces.
Only the corank bound is transported through the scalar shift. -/
theorem general_eigenspace_bound (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : T 0 = 1) (hQ : Step3Quadratic T Q)
    (hcyc : ∃ c, AssemblyCyclic (assemblyCombination T c)) :
    Step3GeneralOn {b | b ⬝ᵥ Q.mulVec b = 0} (fun b ↦ ∀ μ : ℂ,
      Module.finrank ℂ (LinearMap.ker (assemblyCombination T b - μ • 1).mulVecLin) ≤ 1) := by
  obtain ⟨c₀, hc₀⟩ := hcyc
  apply FixedQuadraticDescent.cyclic_incidence_open_descent T _ _ 1
  · obtain ⟨θ, hθ⟩ := FixedQuadraticDescent.exists_selected_root (assemblyCombination T c₀)
    exact ⟨c₀, θ, hc₀,
      (FixedQuadraticDescent.root_iff_centered_quadric T Q hT hQ c₀ θ).mp hθ,
      by simp⟩
  · intro c θ hc _ _ μ
    have he : assemblyCombination T (c - θ • Pi.single 0 1) - μ • 1 =
        assemblyCombination T c - (θ + μ) • 1 := by
      rw [FixedQuadraticDescent.centered_combination T hT, add_smul]
      abel
    rw [he]
    exact Step1Closure.FixedLiftRationalSelection.cyclic_shift_kernel_finrank_le_one
      _ hc _

/-- In an eigenspace of dimension at most one, a nonzero eigenvector spans
every other vector with the same eigenvalue. -/
theorem eigenline_mem (M : AssemblyMatrix) (μ : ℂ)
    (hdim : Module.finrank ℂ (LinearMap.ker (M - μ • 1).mulVecLin) ≤ 1)
    (u v : AssemblyVector) (hv : v ≠ 0)
    (huM : M.mulVec u = μ • u) (hvM : M.mulVec v = μ • v) :
    u ∈ Submodule.span ℂ {v} := by
  let K := LinearMap.ker (M - μ • 1).mulVecLin
  have huK : u ∈ K := by
    change (M - μ • 1).mulVec u = 0
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, huM, sub_self]
  have hvK : v ∈ K := by
    change (M - μ • 1).mulVec v = 0
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hvM, sub_self]
  have hlower : 1 ≤ Module.finrank ℂ K := by
    simpa only [finrank_span_singleton hv] using
      Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvK))
  rw [← eq_span_singleton_of_mem_of_finrank_eq_one (le_antisymm hdim hlower) hvK hv]
  exact huK

/-- Eigenvectors at zero and at a nonzero eigenvalue are independent. -/
theorem eigenpair_independent (M : AssemblyMatrix) (e f : AssemblyVector) (δ : ℂ)
    (he : e ≠ 0) (hf : f ≠ 0) (hδ : δ ≠ 0)
    (hMe : M.mulVec e = 0) (hMf : M.mulVec f = δ • f) :
    LinearIndependent ℂ ![e, f] := by
  apply linearIndependent_fin2.mpr
  refine ⟨hf, ?_⟩
  intro a ha
  change a • f = e at ha
  have hz := congrArg (fun v ↦ M.mulVec v) ha
  rw [Matrix.mulVec_smul, hMf, hMe, smul_smul] at hz
  have ha0 : a = 0 := (mul_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hf)).resolve_right hδ
  exact he (by rw [← ha, ha0, zero_smul])

/-- The reflected witnesses give the second inclusion in the original plane.
This is the pointwise pairing step, with no genericity premise. -/
theorem invariantPlane_of_reflected_pair (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : T 0 = 1) (hQ : Step3Quadratic T Q) (b : AssemblyVector)
    (hb : b ⬝ᵥ Q.mulVec b = 0)
    (hdim : ∀ μ : ℂ,
      Module.finrank ℂ (LinearMap.ker (assemblyCombination T b - μ • 1).mulVecLin) ≤ 1)
    (hP : ∃ (e f : AssemblyVector) (δ : ℂ), e ≠ 0 ∧ f ≠ 0 ∧ δ ≠ 0 ∧
      (assemblyCombination T b).mulVec e = 0 ∧
      (assemblyCombination T b).mulVec f = δ • f ∧
      ∀ d, (assemblyCombination T d).mulVec e ∈ Submodule.span ℂ {e, f})
    (hR : ∃ (e f : AssemblyVector) (δ : ℂ), e ≠ 0 ∧ f ≠ 0 ∧ δ ≠ 0 ∧
      (assemblyCombination T (reflection Q b)).mulVec e = 0 ∧
      (assemblyCombination T (reflection Q b)).mulVec f = δ • f ∧
      ∀ d, (assemblyCombination T d).mulVec e ∈ Submodule.span ℂ {e, f}) :
    Step3InvariantPlane T := by
  obtain ⟨e, f, δ, he, hf, hδ, hMe, hMf, hinc⟩ := hP
  obtain ⟨e', f', δ', he', hf', hδ', hRe, hRf, hinc'⟩ := hR
  have h00 := (step3_quadratic_identity_value T Q hT hQ).2
  have hbr : reflection Q b ⬝ᵥ Q.mulVec (reflection Q b) = 0 := by
    rw [reflection_quadratic Q hQ.1 h00, hb]
  have hδroot := nonzero_eigenvalue T Q hT hQ b f δ hb hf hδ hMf
  have hδroot' := nonzero_eigenvalue T Q hT hQ _ f' δ' hbr hf' hδ' hRf
  have hswap : δ' = -δ := by
    rw [hδroot', polar_reflection Q h00, hδroot]
    ring
  have hshift : assemblyCombination T (reflection Q b) =
      assemblyCombination T b - δ • 1 := by
    rw [reflection_apply, ← hδroot, FixedQuadraticDescent.centered_combination T hT]
  rw [hshift, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hRe hRf
  have hMe' : (assemblyCombination T b).mulVec e' = δ • e' := sub_eq_zero.mp hRe
  have hMf' : (assemblyCombination T b).mulVec f' = 0 := by
    rw [hswap] at hRf
    simpa only [neg_smul, neg_add_cancel] using sub_eq_iff_eq_add.mp hRf
  have hef : e' ∈ Submodule.span ℂ {f} :=
    eigenline_mem _ δ (hdim δ) e' f hf hMe' hMf
  have hfe : f ∈ Submodule.span ℂ {e'} :=
    eigenline_mem _ δ (hdim δ) f e' he' hMf hMe'
  have hff : f' ∈ Submodule.span ℂ {e} :=
    eigenline_mem _ 0 (hdim 0) f' e he (by simpa using hMf') (by simpa using hMe)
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

/-- With the quadratic normalized at the identity, this is the usual polar
reflection `b ↦ b - 2 polar(b,e₀) e₀`. -/
theorem reflection_of_normalized (Q : AssemblyMatrix) (h00 : Q 0 0 = 1)
    (b : AssemblyVector) : reflection Q b =
      b - (2 * (b ⬝ᵥ Q.mulVec (Pi.single 0 1))) • Pi.single 0 1 := by
  rw [reflection_apply, polar_apply, h00, div_one]

/-- Pair the moving inclusions on the irreducible determinant quadric.
The only additional hypothesis is the existence of a cyclic slice. -/
theorem invariantPlane (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : AssemblyStanding T) (hQ : Step3Quadratic T Q)
    (hcyc : ∃ c, AssemblyCyclic (assemblyCombination T c))
    (hgeneral : Step3GeneralOn {b | b ⬝ᵥ Q.mulVec b = 0} (fun b ↦
      ∃ (e f : AssemblyVector) (δ : ℂ), e ≠ 0 ∧ f ≠ 0 ∧ δ ≠ 0 ∧
        (assemblyCombination T b).mulVec e = 0 ∧
        (assemblyCombination T b).mulVec f = δ • f ∧
        ∀ d, (assemblyCombination T d).mulVec e ∈ Submodule.span ℂ {e, f})) :
    Step3InvariantPlane T := by
  have h00 := (step3_quadratic_identity_value T Q hT.1 hQ).2
  have hrank : 2 < Q.rank := by rcases hQ.2.1 with h | h <;> omega
  have hirr := QuadNullNonvanishing.quadratic_irreducible_of_rank_gt_two
    Q hQ.1 hrank h00
  have href := general_reflection Q hQ.1 h00 _ hgeneral
  have hbound := general_eigenspace_bound T Q hT.1 hQ hcyc
  have hpair := general_inter (quadratic Q) hirr _ _
    (by simpa only [eval_quadratic] using hgeneral)
    (by simpa only [eval_quadratic] using href)
  have hfull := general_inter (quadratic Q) hirr _ _ hpair
    (by simpa only [eval_quadratic] using hbound)
  obtain ⟨p, ⟨b, hb, hpb⟩, hp⟩ := hfull
  obtain ⟨⟨hP, hR⟩, hdim⟩ := hp b hb hpb
  exact invariantPlane_of_reflected_pair T Q hT.1 hQ b
    (by simpa only [Set.mem_ofPred_eq, eval_quadratic] using hb) hdim hP hR

end Maxrank444.MovingQuadraticPair
