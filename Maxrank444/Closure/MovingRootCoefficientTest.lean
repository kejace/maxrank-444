module

public import Maxrank444.Closure.MovingRootSkewRank

/-!
# Local consequences of the moving-root coefficient elimination

The local lift construction is §4.2 of `docs/research/step1_omega_pfaffian.md`.
The global argument required by `Gap_MovingRootCoefficientTest` is §5;
the common eigenline at its end must be excluded as in patch P5 of
`docs/research/step1_audit_partB.md`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step1Closure.MovingRootCoefficientTest

open scoped BigOperators Matrix
open UpperBound.Step1Pfaffian

/-- The actual kernel of a rank-two four-by-four matrix is a plane. -/
theorem kernel_finrank_two (S : AssemblyMatrix) (hS : S.rank = 2) :
    Module.finrank ℂ (LinearMap.ker S.mulVecLin) = 2 := by
  have hd := S.mulVecLin.finrank_range_add_finrank_ker
  change S.rank + Module.finrank ℂ (LinearMap.ker S.mulVecLin) =
    Module.finrank ℂ AssemblyVector at hd
  simp only [hS, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
  omega

/-- Rank-nullity turns annihilation of a plane into a rank bound. -/
theorem rank_le_two_of_kills_plane (B : AssemblyMatrix)
    (K : Submodule ℂ AssemblyVector) (hK : Module.finrank ℂ K = 2)
    (hB : ∀ x ∈ K, B.mulVec x = 0) : B.rank ≤ 2 := by
  have hk : 2 ≤ Module.finrank ℂ (LinearMap.ker B.mulVecLin) := by
    rw [← hK]
    exact Submodule.finrank_mono hB
  have hd := B.mulVecLin.finrank_range_add_finrank_ker
  change B.rank + Module.finrank ℂ (LinearMap.ker B.mulVecLin) =
    Module.finrank ℂ AssemblyVector at hd
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
  omega

/-- Every nonzero slice combination has rank at least two under the exclusions. -/
theorem combination_rank_ge_two (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (b : AssemblyVector) (hb : b ≠ 0) : 2 ≤ (assemblyCombination T b).rank := by
  by_contra h
  apply hT.2.1
  refine ⟨0, b, hb, ?_⟩
  change (assemblyCombination T b).rank ≤ 1
  omega

/-- An affine correction stays in the original slice space, with explicit coefficients. -/
theorem corrected_combination (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (c a : AssemblyVector) (α β : ℂ) :
    assemblyCombination T (a - (α • Pi.single 0 1 + β • c)) =
      assemblyCombination T a - (α • 1 + β • assemblyCombination T c) := by
  have hI : assemblyCombination T (Pi.single 0 1) = 1 := by
    simpa [assemblyCombination] using hT
  change MovingRootSkewRank.combinationLinear T (a - (α • Pi.single 0 1 + β • c)) = _
  rw [map_sub, map_add, map_smul, map_smul]
  change assemblyCombination T a -
    (α • assemblyCombination T (Pi.single 0 1) + β • assemblyCombination T c) = _
  rw [hI]

/-- The local conclusion used before (10): a vanishing coefficient gives an
actual rank-two lift, whose kernel is exactly the skew kernel. -/
theorem rankTwo_lift_of_vanishing (helim : Gap_CoefficientElimination)
    (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (c a : AssemblyVector) (ω : AssemblyMatrix) (hc : AssemblyCyclicData T c ω)
    (hrank : (assemblySkewFor ω (assemblyCombination T a)).rank = 2)
    (hvan : CoefficientVanishes (assemblyCombination T c) ω (assemblyCombination T a)
      (LinearMap.ker (assemblySkewFor ω (assemblyCombination T a)).mulVecLin)) :
    ∃ (α β : ℂ) (B : AssemblyMatrix),
      assemblyCombination T a = α • 1 + β • assemblyCombination T c + B ∧
      B.rank = 2 ∧
      LinearMap.ker B.mulVecLin =
        LinearMap.ker (assemblySkewFor ω (assemblyCombination T a)).mulVecLin ∧
      ∀ x ∈ LinearMap.ker B.mulVecLin, ∀ y : AssemblyVector,
        x ⬝ᵥ (ω * B).mulVec y = 0 := by
  let K := LinearMap.ker (assemblySkewFor ω (assemblyCombination T a)).mulVecLin
  have hdim : Module.finrank ℂ K = 2 := kernel_finrank_two _ hrank
  obtain ⟨α, β, B, hA, hB, horth⟩ :=
    (coefficientLemma helim (assemblyCombination T c) ω (assemblyCombination T a) K
      hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hdim (fun _ hx ↦ hx)).mp hvan
  have hBdef : B = assemblyCombination T a - (α • 1 + β • assemblyCombination T c) := by
    rw [hA, add_sub_cancel_left]
  have hskew : assemblySkewFor ω B = assemblySkewFor ω (assemblyCombination T a) := by
    rw [hA]
    change Ω ω B = Ω ω ((α • 1 + β • assemblyCombination T c) + B)
    rw [add_comm, Ω_add_affine ω _ B hc.2.2.2]
  have hBne : B ≠ 0 := by
    intro hz
    have hs : assemblySkewFor ω (assemblyCombination T a) = 0 := by
      rw [← hskew, hz]
      simp [assemblySkewFor]
    rw [hs, Matrix.rank_zero] at hrank
    norm_num at hrank
  let b := a - (α • Pi.single 0 1 + β • c)
  have hbB : assemblyCombination T b = B :=
    (corrected_combination T hT.1 c a α β).trans hBdef.symm
  have hb : b ≠ 0 := by
    intro hz
    apply hBne
    rw [← hbB, hz]
    simp [assemblyCombination]
  have hBrank : B.rank = 2 := le_antisymm
    (rank_le_two_of_kills_plane B K hdim hB)
    (hbB ▸ combination_rank_ge_two T hT b hb)
  have hker : K = LinearMap.ker B.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hB
      (hdim.trans (kernel_finrank_two B hBrank).symm)
  refine ⟨α, β, B, hA, hBrank, hker.symm, ?_⟩
  intro x hx y
  exact horth x (hker.symm ▸ hx) y

/-- The orthogonal-image condition of the coefficient lemma is an equality
for a rank-two lift: both spaces have dimension two. -/
theorem range_eq_orthogonal (ω B : AssemblyMatrix) (hdet : ω.det ≠ 0)
    (hB : B.rank = 2) (K : Submodule ℂ AssemblyVector)
    (hK : Module.finrank ℂ K = 2)
    (horth : ∀ x ∈ K, ∀ y : AssemblyVector, x ⬝ᵥ (ω * B).mulVec y = 0) :
    LinearMap.range B.mulVecLin = ω.toBilin'.orthogonal K := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨y, rfl⟩ x hx
    rw [Matrix.toBilin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    exact horth x hx y
  · change B.rank = _
    rw [LinearMap.BilinForm.finrank_orthogonal
      (Matrix.nondegenerate_of_det_ne_zero hdet).toBilin', hK, hB]
    norm_num

/-- Contraposition of elimination supplies an actual spectral coefficient
witness. This is still the unnormalized test (6), with an arbitrary annihilator
matrix `Z`; it does not assert `AssemblyCoefficientTest`. -/
theorem raw_witness_of_no_affine_lift (helim : Gap_CoefficientElimination)
    (M ω A : AssemblyMatrix) (K : Submodule ℂ AssemblyVector)
    (hcyc : AssemblyCyclic M) (hs : ω.transpose = ω) (hd : ω.det ≠ 0)
    (hm : ω * M = M.transpose * ω) (hK : Module.finrank ℂ K = 2)
    (hker : ∀ x ∈ K, (assemblySkewFor ω A).mulVec x = 0)
    (hno : ¬ AffineLift M A K) :
    ∃ (R : AssemblyMatrixˣ) (d e : AssemblyVector),
      AssemblyC2Coordinates M ω R d e ∧
      ∃ p k : AssemblyVector, (∀ i, p i ≠ 0) ∧
        R.val.mulVec p ∈ K ∧ R.val.mulVec k ∈ K ∧
        (assemblySkew (R.val.transpose * ω * A * R.val)).mulVec p = 0 ∧
        (assemblySkew (R.val.transpose * ω * A * R.val)).mulVec k = 0 ∧
        ∃ Z : AssemblyMatrix, p ⬝ᵥ Z.mulVec p = 0 ∧ k ⬝ᵥ Z.mulVec p = 0 ∧
          bCoefficient (R.val.transpose * ω * A * R.val) Z p k ≠ 0 := by
  classical
  have hnot : ¬ CoefficientVanishes M ω A K :=
    fun hv ↦ hno (helim M ω A K hcyc hs hd hm hK hker hv)
  unfold CoefficientVanishes at hnot
  dsimp only at hnot
  push Not at hnot
  exact hnot

/-- A line invariant under two distinct affine pencil members is invariant
under both generators. This is the linearity assertion at the end of §5. -/
theorem eigenline_of_two_parameters (A D : AssemblyMatrix) (v : AssemblyVector)
    (s t ell μ : ℂ) (hst : s ≠ t)
    (hs : (A + s • D).mulVec v = ell • v)
    (ht : (A + t • D).mulVec v = μ • v) :
    ∃ α β : ℂ, A.mulVec v = α • v ∧ D.mulVec v = β • v := by
  have hs' : A.mulVec v + s • D.mulVec v = ell • v := by
    simpa only [Matrix.add_mulVec, Matrix.smul_mulVec] using hs
  have ht' : A.mulVec v + t • D.mulVec v = μ • v := by
    simpa only [Matrix.add_mulVec, Matrix.smul_mulVec] using ht
  have hdiff : (s - t) • D.mulVec v = (ell - μ) • v := by
    calc
      _ = (A.mulVec v + s • D.mulVec v) -
          (A.mulVec v + t • D.mulVec v) := by module
      _ = ell • v - μ • v := by rw [hs', ht']
      _ = _ := by module
  let β := (s - t)⁻¹ * (ell - μ)
  have hD : D.mulVec v = β • v := by
    have h := congrArg (fun w : AssemblyVector ↦ (s - t)⁻¹ • w) hdiff
    simpa only [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hst), one_smul] using h
  refine ⟨ell - s * β, β, ?_, hD⟩
  calc
    A.mulVec v = (A.mulVec v + s • D.mulVec v) - s • D.mulVec v := by module
    _ = ell • v - s • (β • v) := by rw [hs', hD]
    _ = (ell - s * β) • v := by module

/-- A finite list of candidate lines cannot vary injectively along an
infinite pencil: one line is invariant under both generators. -/
theorem eigenline_of_finite_cover {ι : Type*} [Finite ι]
    (A D : AssemblyMatrix) (v : ι → AssemblyVector)
    (U : Set ℂ) (hU : U.Infinite)
    (hcover : ∀ t ∈ U, ∃ i : ι, ∃ μ : ℂ,
      (A + t • D).mulVec (v i) = μ • v i) :
    ∃ (i : ι) (α β : ℂ), A.mulVec (v i) = α • v i ∧ D.mulVec (v i) = β • v i := by
  classical
  let : Infinite U := hU.to_subtype
  choose f μ h using (fun t : U ↦ hcover t.val t.property)
  obtain ⟨s, t, hft, hst⟩ :=
    Function.not_injective_iff.mp (not_injective_infinite_finite f)
  have hst' : s.val ≠ t.val := fun he ↦ hst (Subtype.ext he)
  have ht : (A + t.val • D).mulVec (v (f s)) = μ t • v (f s) := by
    rw [hft]
    exact h t
  obtain ⟨α, β, hA, hD⟩ :=
    eigenline_of_two_parameters A D (v (f s)) s.val t.val (μ s) (μ t) hst' (h s) ht
  exact ⟨f s, α, β, hA, hD⟩

/-- A right eigenline for the frame is a right eigenline for every slice.
Contraction then gives the rank-one slice required by audit patch P5. -/
theorem smallSlice_of_right_frame (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (c a d : AssemblyVector)
    (hli : LinearIndependent ℂ ![1, assemblyCombination T c,
      assemblyCombination T a, assemblyCombination T d])
    (v : AssemblyVector) (hv : v ≠ 0) (μ α β : ℂ)
    (hM : (assemblyCombination T c).mulVec v = μ • v)
    (hA : (assemblyCombination T a).mulVec v = α • v)
    (hD : (assemblyCombination T d).mulVec v = β • v) : AssemblySmallSlice T := by
  classical
  let G := MovingRootSkewRank.combinationLinear T
  let F : AssemblyVector →ₗ[ℂ] AssemblyVector :=
    { toFun := fun a ↦ (G a).mulVec v
      map_add' := fun x y ↦ by rw [map_add, Matrix.add_mulVec]
      map_smul' := fun s x ↦ by
        simp only [map_smul, Matrix.smul_mulVec, RingHom.id_apply] }
  let b := basisOfPiSpaceOfLinearIndependent
    (MovingRootSkewRank.coefficient_frame_independent T hT c a d hli)
  let l : AssemblyVector →ₗ[ℂ] ℂ := b.constr ℂ ![1, μ, α, β]
  have hF : F = l.smulRight v := by
    apply b.ext
    intro i
    change (assemblyCombination T (b i)).mulVec v = l (b i) • v
    have hl : l (b i) = ![1, μ, α, β] i := b.constr_basis ℂ _ i
    rw [hl]
    have hb : b i = ![Pi.single 0 1, c, a, d] i := by
      simp only [b, coe_basisOfPiSpaceOfLinearIndependent]
    rw [hb]
    fin_cases i
    · simp [assemblyCombination, hT]
    · exact hM
    · exact hA
    · exact hD
  apply smallSlice_of_right_eigenvector T v hv (fun k ↦ l (Pi.single k 1))
  intro k
  have h := LinearMap.congr_fun hF (Pi.single k 1)
  change (assemblyCombination T (Pi.single k 1)).mulVec v = l (Pi.single k 1) • v at h
  simpa [assemblyCombination] using h

/-- The final contradiction of §5, once its finite eigenline cover has been
obtained. The line may depend on the parameter; finiteness suffices. -/
theorem no_finite_eigenline_cover {ι : Type*} [Finite ι]
    (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T) (c a d : AssemblyVector)
    (hli : LinearIndependent ℂ ![1, assemblyCombination T c,
      assemblyCombination T a, assemblyCombination T d])
    (v : ι → AssemblyVector) (hv : ∀ i, v i ≠ 0) (μ : ι → ℂ)
    (hM : ∀ i, (assemblyCombination T c).mulVec (v i) = μ i • v i)
    (U : Set ℂ) (hU : U.Infinite) :
    ¬ (∀ t ∈ U, ∃ i : ι, ∃ α : ℂ,
      (assemblyCombination T a + t • assemblyCombination T d).mulVec (v i) =
        α • v i) := by
  intro hcover
  obtain ⟨i, α, β, hA, hD⟩ := eigenline_of_finite_cover
    (assemblyCombination T a) (assemblyCombination T d) v U hU hcover
  exact hT.2.1
    (smallSlice_of_right_frame T hT.1 c a d hli (v i) (hv i) (μ i) α β (hM i) hA hD)

end Maxrank444.Step1Closure.MovingRootCoefficientTest
