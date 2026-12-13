module

public import Maxrank444.Closure.QuadFrameTransport
public import Maxrank444.Closure.EqualBlock

/-!
# Repeated determinant factors exclude invariant planes

The final invariant-plane exclusion in §2.3 of
`docs/research/step3_final_closure.md`. All continuation below is of
polynomial identities on a linear hyperplane.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.RepeatedInvariantExclusion

open scoped BigOperators Matrix
open QuadFrameTransport

/-- The determinant on an affine line of two-by-two matrices. -/
def detLine (A B : Step3Matrix2) : Polynomial ℂ :=
  (Polynomial.C (A 0 0) + Polynomial.X * Polynomial.C (B 0 0 - A 0 0)) *
    (Polynomial.C (A 1 1) + Polynomial.X * Polynomial.C (B 1 1 - A 1 1)) -
  (Polynomial.C (A 0 1) + Polynomial.X * Polynomial.C (B 0 1 - A 0 1)) *
    (Polynomial.C (A 1 0) + Polynomial.X * Polynomial.C (B 1 0 - A 1 0))

theorem detLine_eval (A B : Step3Matrix2) (t : ℂ) :
    (detLine A B).eval t = (A + t • (B - A)).det := by
  simp [detLine, Matrix.det_fin_two]

/-- A hyperplane cannot be covered by the two proper determinant zero loci. -/
theorem singular_block_alternative (P Z : AssemblyVector →ₗ[ℂ] Step3Matrix2)
    (ell : AssemblyVector →ₗ[ℂ] ℂ)
    (h : ∀ c, ell c = 0 → (P c).det * (Z c).det = 0) :
    (∀ c, ell c = 0 → (P c).det = 0) ∨
      (∀ c, ell c = 0 → (Z c).det = 0) := by
  classical
  by_cases hp : ∀ c, ell c = 0 → (P c).det = 0
  · exact Or.inl hp
  right
  obtain ⟨c, hc⟩ := not_forall.mp hp
  obtain ⟨hc, hpc⟩ := not_imp.mp hc
  intro d hd
  have hz : detLine (P c) (P d) * detLine (Z c) (Z d) = 0 := by
    apply Polynomial.funext
    intro t
    simp only [Polynomial.eval_mul, Polynomial.eval_zero, detLine_eval]
    have he (F : AssemblyVector →ₗ[ℂ] Step3Matrix2) :
        F c + t • (F d - F c) = F (c + t • (d - c)) := by
      rw [map_add, map_smul, map_sub]
    rw [he P, he Z]
    apply h
    simp [hc, hd]
  rcases mul_eq_zero.mp hz with hpzero | hzzero
  · have he := congrArg (Polynomial.eval (0 : ℂ)) hpzero
    exact (hpc (by simpa [detLine_eval] using he)).elim
  · have he := congrArg (Polynomial.eval (1 : ℂ)) hzzero
    simpa [detLine_eval] using he

/-- A row on two-space always has a nonzero null vector. -/
theorem exists_orthogonal (w : Step3Vector2) :
    ∃ v : Step3Vector2, v ≠ 0 ∧ w ⬝ᵥ v = 0 := by
  by_cases h : w 0 = 0
  · refine ⟨![1, 0], ?_, ?_⟩
    · intro hz
      have he := congrFun hz 0
      norm_num at he
    · simp [dotProduct, Fin.sum_univ_two, h]
  · refine ⟨![-w 1, w 0], ?_, ?_⟩
    · intro hz
      exact h (by simpa using congrFun hz 1)
    · simp [dotProduct, Fin.sum_univ_two]
      ring

/-- A linear space of singular two-by-two matrices has a common eigenline.
Its common image line and its common kernel line both suffice. -/
theorem singular_space_eigenline (L : Submodule ℂ Step3Matrix2)
    (hL : ∀ A ∈ L, A.det = 0) :
    ∃ v : Step3Vector2, v ≠ 0 ∧ ∀ A ∈ L, ∃ a : ℂ, A.mulVec v = a • v := by
  classical
  have hr : ∀ A ∈ L, A.rank ≤ 1 :=
    fun A hA ↦ matrix_rank_le_of_det_eq_zero A (hL A hA)
  rcases rank_le_one_space L hr with ⟨u, hu⟩ | ⟨w, hw⟩
  · by_cases hz : u = 0
    · obtain ⟨v, hv, _⟩ := exists_orthogonal 0
      refine ⟨v, hv, ?_⟩
      intro A hA
      obtain ⟨w, hA⟩ := hu A hA
      refine ⟨0, ?_⟩
      simp [hA, hz]
    · refine ⟨u, hz, ?_⟩
      intro A hA
      obtain ⟨w, hA⟩ := hu A hA
      refine ⟨w ⬝ᵥ u, ?_⟩
      rw [hA]
      ext i
      simp [Matrix.mulVec, Matrix.vecMulVec, dotProduct, Fin.sum_univ_two]
      ring
  · obtain ⟨v, hv, horth⟩ := exists_orthogonal w
    refine ⟨v, hv, ?_⟩
    intro A hA
    obtain ⟨u, hA⟩ := hw A hA
    refine ⟨0, ?_⟩
    simp [hA, Matrix.vecMulVec_mulVec, horth]

/-- Restoring the identity direction extends the hyperplane eigenline to
the entire family of diagonal blocks. -/
theorem block_eigenline (F : AssemblyVector →ₗ[ℂ] Step3Matrix2)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (e : AssemblyVector)
    (he : ell e = 1) (hI : F e = 1)
    (hs : ∀ c, ell c = 0 → (F c).det = 0) :
    ∃ v : Step3Vector2, v ≠ 0 ∧ ∀ c, ∃ a : ℂ, (F c).mulVec v = a • v := by
  let L := LinearMap.range (F.comp ell.ker.subtype)
  have hL : ∀ A ∈ L, A.det = 0 := by
    rintro A ⟨c, rfl⟩
    exact hs c.val c.property
  obtain ⟨v, hv, h⟩ := singular_space_eigenline L hL
  refine ⟨v, hv, ?_⟩
  intro c
  let d := c - ell c • e
  have hd : ell d = 0 := by simp [d, he]
  have hmem : F d ∈ L := ⟨⟨d, hd⟩, rfl⟩
  obtain ⟨a, ha⟩ := h (F d) hmem
  have hF : F c = F d + ell c • 1 := by
    simp [d, map_sub, map_smul, hI]
  refine ⟨a + ell c, ?_⟩
  rw [hF, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ha, add_smul]

/-- An invariant plane and a repeated determinant hyperplane force a small
slice. No cyclicity or regular-pencil hypothesis is needed for this exit. -/
theorem smallSlice_of_repeated_invariant (T : Tensor3 ℂ 4 4 4)
    (hT : T 0 = 1) (ell : AssemblyVector →ₗ[ℂ] ℂ)
    (hf : Step3RepeatedFactor T ell) (hinv : Step3InvariantPlane T) :
    AssemblySmallSlice T := by
  classical
  obtain ⟨S, hS⟩ := quadBlock_invariant_frame T hinv
  let P := blockMap T S leading leading
  let Z := blockMap T S trailing trailing
  let Y := blockMap T S leading trailing
  let e : AssemblyVector := Pi.single 0 1
  have hI : P e = 1 ∧ Z e = 1 ∧ Y e = 0 := block_identity T S hT
  have hframe (c : AssemblyVector) :
      assemblyCombination T c = S.val * upperBlock (P c) (Z c) (Y c) * S.inv := by
    exact (unframe T S c).trans
      (congrArg (fun M : AssemblyMatrix ↦ S.val * M * S.inv) (frame_blocks T S hS c))
  have hdet (c : AssemblyVector) (hc : ell c = 0) :
      (P c).det * (Z c).det = 0 := by
    calc
      (P c).det * (Z c).det = (upperBlock (P c) (Z c) (Y c)).det :=
        (upperBlock_det (P c) (Z c) (Y c)).symm
      _ = (frameMap T S c).det :=
        congrArg Matrix.det (frame_blocks T S hS c).symm
      _ = (assemblyCombination T c).det := frame_det T S c
      _ = 0 := by
        obtain ⟨Q, hQ⟩ := hf.2
        rw [hQ, hc]
        simp
  have hslice (k : Fin 4) :
      T k = S.val * Step1Closure.blockUpper (P (Pi.single k 1))
        (Y (Pi.single k 1)) (Z (Pi.single k 1)) * S.inv := by
    change T k = S.val * upperBlock (P (Pi.single k 1))
      (Z (Pi.single k 1)) (Y (Pi.single k 1)) * S.inv
    simpa [assemblyCombination] using hframe (Pi.single k 1)
  rcases singular_block_alternative P Z ell hdet with hp | hz
  · obtain ⟨v, hv, heig⟩ := block_eigenline P ell e hf.1 hI.1 hp
    choose a ha using heig
    exact Step1Closure.EqualBlock.smallSlice_of_block_right_eigenvector T S
      (fun k ↦ P (Pi.single k 1)) (fun k ↦ Y (Pi.single k 1))
      (fun k ↦ Z (Pi.single k 1)) hslice v hv
      (fun k ↦ a (Pi.single k 1)) (fun k ↦ ha (Pi.single k 1))
  · let Ft := (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℂ ℂ).toLinearMap.comp Z
    have htI : Ft e = 1 := by
      change (Z e).transpose = 1
      rw [hI.2.1, Matrix.transpose_one]
    have hts (c : AssemblyVector) (hc : ell c = 0) : (Ft c).det = 0 := by
      change (Z c).transpose.det = 0
      rw [Matrix.det_transpose, hz c hc]
    obtain ⟨v, hv, heig⟩ := block_eigenline Ft ell e hf.1 htI hts
    choose a ha using heig
    apply Step1Closure.EqualBlock.smallSlice_of_block_left_eigenvector T S
      (fun k ↦ P (Pi.single k 1)) (fun k ↦ Y (Pi.single k 1))
      (fun k ↦ Z (Pi.single k 1)) hslice v hv (fun k ↦ a (Pi.single k 1))
    intro k
    have hk := ha (Pi.single k 1)
    change (Z (Pi.single k 1)).transpose.mulVec v = a (Pi.single k 1) • v at hk
    simpa only [Matrix.mulVec_transpose] using hk

/-- The invariant-plane branch at the end of §2.3 is impossible under the
standing exclusions when the determinant has a repeated linear factor. -/
theorem repeated_invariant_excluded (T : Tensor3 ℂ 4 4 4)
    (hT : AssemblyStanding T) (ell : AssemblyVector →ₗ[ℂ] ℂ)
    (hf : Step3RepeatedFactor T ell) : ¬ Step3InvariantPlane T := by
  intro hinv
  exact hT.2.1 (smallSlice_of_repeated_invariant T hT.1 ell hf hinv)

end Maxrank444.RepeatedInvariantExclusion
