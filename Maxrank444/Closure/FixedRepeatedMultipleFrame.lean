module

public import Maxrank444.Closure.FixedRepeatedTransport

/-!
# Fixed members at a multiple eigenvalue in an explicit Jordan frame

Pointwise assembly of §2.2 of `docs/research/step3_final_closure.md`.
The supplied similarity centers the selected repeated determinant factor.
The eigenrow determines the canonical hyperplane; callers need not supply
an identification of hyperplane embeddings or normalize the eigenrow.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.FixedRepeatedMultipleFrame

open FixedQuadraticTransport FixedRepeatedTransport

/-- Centering at the selected eigenvalue makes the transported row a null row. -/
theorem centered_eigenrow {T c ω} (D : Step3RestrictedData T c ω)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hθ : D.θ = ell c) (P : AssemblyMatrixˣ) :
    Matrix.vecMul (Matrix.vecMul D.ρ P.val)
      (inFrame P (assemblyCombination T c - ell c • 1)) = 0 := by
  simpa only [hθ, sub_self, zero_smul] using
    eigenrow_toFrame P (assemblyCombination T c) D.ρ D.θ (ell c) D.eigenrow

/-- The transported row is nonzero because the similarity is invertible. -/
theorem eigenrow_ne {T c ω} (D : Step3RestrictedData T c ω) (P : AssemblyMatrixˣ) :
    Matrix.vecMul D.ρ P.val ≠ 0 :=
  fun hz ↦ D.rho_ne <| by
    simpa only [Matrix.vecMul_vecMul, P.val_inv, Matrix.vecMul_one,
      Matrix.zero_vecMul] using congrArg (fun x ↦ Matrix.vecMul x P.inv) hz

/-- Three entries of a null row of the length-four nilpotent block vanish. -/
theorem nullrow_j4 (ρ : AssemblyVector) (h : Matrix.vecMul ρ step3J4 = 0) :
    ρ 0 = 0 ∧ ρ 1 = 0 ∧ ρ 2 = 0 :=
  ⟨by simpa [step3J4, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] using congrFun h 1,
   by simpa [step3J4, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] using congrFun h 2,
   by simpa [step3J4, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] using congrFun h 3⟩

/-- A row supported at one nonzero coordinate has the corresponding coordinate kernel. -/
theorem row_kernel (ρ : AssemblyVector) (k : Fin 4) (hn : ρ ≠ 0)
    (hs : ρ = Pi.single k (ρ k)) (x : AssemblyVector) :
    ρ ⬝ᵥ x = 0 ↔ x k = 0 :=
  have hk : ρ k ≠ 0 := fun hz ↦ hn (hs.trans (by simp [hz]))
  have hd : ρ ⬝ᵥ x = ρ k * x k :=
    (congrArg (fun r : AssemblyVector ↦ r ⬝ᵥ x) hs).trans (single_dotProduct _ _ _)
  hd ▸ (by simp only [mul_eq_zero, hk, false_or])

/-- At `3+1`, the nonzero simple eigenvalue excludes support on its block. -/
theorem nullrow31 (ρ : AssemblyVector) (θ : ℂ) (hθ : θ ≠ 0)
    (h : Matrix.vecMul ρ (FixedRepeatedBlocks.jordan31 θ) = 0) :
    ρ 0 = 0 ∧ ρ 1 = 0 ∧ ρ 3 = 0 :=
  ⟨by simpa [FixedRepeatedBlocks.jordan31, Matrix.vecMul, dotProduct,
       Fin.sum_univ_succ] using congrFun h 1,
   by simpa [FixedRepeatedBlocks.jordan31, Matrix.vecMul, dotProduct,
       Fin.sum_univ_succ] using congrFun h 2,
   (mul_eq_zero.mp (by simpa [FixedRepeatedBlocks.jordan31, Matrix.vecMul,
     dotProduct, Fin.sum_univ_succ] using congrFun h 3 : ρ 3 * θ = 0)).resolve_right hθ⟩

/-- At `2+2`, invertibility of the second block excludes its two coordinates. -/
theorem nullrow22 (ρ : AssemblyVector) (θ : ℂ) (hθ : θ ≠ 0)
    (h : Matrix.vecMul ρ (FixedRepeatedBlocks.jordan22 θ) = 0) :
    ρ 0 = 0 ∧ ρ 2 = 0 ∧ ρ 3 = 0 :=
  have h₂ : ρ 2 = 0 :=
    (mul_eq_zero.mp (by simpa [FixedRepeatedBlocks.jordan22, Matrix.vecMul,
      dotProduct, Fin.sum_univ_succ] using congrFun h 2 : ρ 2 * θ = 0)).resolve_right hθ
  ⟨by simpa [FixedRepeatedBlocks.jordan22, Matrix.vecMul, dotProduct,
       Fin.sum_univ_succ] using congrFun h 1,
   h₂,
   (mul_eq_zero.mp (by simpa [FixedRepeatedBlocks.jordan22, Matrix.vecMul,
     dotProduct, Fin.sum_univ_succ, h₂] using congrFun h 3 : ρ 3 * θ = 0)).resolve_right hθ⟩

/-- At `2+1+1`, both nonzero simple eigenvalues exclude their coordinates. -/
theorem nullrow211 (ρ : AssemblyVector) (ν θ : ℂ) (hν : ν ≠ 0) (hθ : θ ≠ 0)
    (h : Matrix.vecMul ρ (FixedRepeatedBlocks.jordan211 ν θ) = 0) :
    ρ 0 = 0 ∧ ρ 2 = 0 ∧ ρ 3 = 0 :=
  ⟨by simpa [FixedRepeatedBlocks.jordan211, Matrix.vecMul, dotProduct,
       Fin.sum_univ_succ] using congrFun h 1,
   (mul_eq_zero.mp (by simpa [FixedRepeatedBlocks.jordan211, Matrix.vecMul,
     dotProduct, Fin.sum_univ_succ] using congrFun h 2 : ρ 2 * ν = 0)).resolve_right hν,
   (mul_eq_zero.mp (by simpa [FixedRepeatedBlocks.jordan211, Matrix.vecMul,
     dotProduct, Fin.sum_univ_succ] using congrFun h 3 : ρ 3 * θ = 0)).resolve_right hθ⟩

/-- The canonical `j4` embedding deletes coordinate three (zero-based). -/
theorem range_j4 (x : AssemblyVector) :
    (∃ y, step3J4Hyperplane.mulVec y = x) ↔ x 3 = 0 :=
  ⟨fun ⟨y, hy⟩ ↦ by simpa [step3J4Hyperplane, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ] using (congrFun hy 3).symm,
   fun hx ↦ ⟨![x 0, x 1, x 2], funext fun i ↦ by
     fin_cases i <;> simp [step3J4Hyperplane, Matrix.mulVec, dotProduct,
       Fin.sum_univ_succ, hx]⟩⟩

/-- The canonical `3+1` embedding deletes coordinate two (zero-based). -/
theorem range31 (x : AssemblyVector) :
    (∃ y, FixedRepeatedBlocks.hyperplane31.mulVec y = x) ↔ x 2 = 0 :=
  ⟨fun ⟨y, hy⟩ ↦ by simpa [FixedRepeatedBlocks.hyperplane31, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ] using (congrFun hy 2).symm,
   fun hx ↦ ⟨![x 0, x 1, x 3], funext fun i ↦ by
     fin_cases i <;> simp [FixedRepeatedBlocks.hyperplane31, Matrix.mulVec, dotProduct,
       Fin.sum_univ_succ, hx]⟩⟩

/-- The `2+2` and `2+1+1` embeddings delete coordinate one (zero-based). -/
theorem range22 (x : AssemblyVector) :
    (∃ y, FixedRepeatedBlocks.hyperplane22.mulVec y = x) ↔ x 1 = 0 :=
  ⟨fun ⟨y, hy⟩ ↦ by simpa [FixedRepeatedBlocks.hyperplane22, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ] using (congrFun hy 1).symm,
   fun hx ↦ ⟨![x 0, x 2, x 3], funext fun i ↦ by
     fin_cases i <;> simp [FixedRepeatedBlocks.hyperplane22, Matrix.mulVec, dotProduct,
       Fin.sum_univ_succ, hx]⟩⟩

/-- The original eigenrow supplies the `j4` hyperplane identification. -/
theorem hyperplane_j4 {T c ω} (D : Step3RestrictedData T c ω)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hθ : D.θ = ell c) (P : AssemblyMatrixˣ)
    (hM : inFrame P (assemblyCombination T c - ell c • 1) = step3J4)
    (x : AssemblyVector) :
    (∃ y, step3J4Hyperplane.mulVec y = x) ↔ Matrix.vecMul D.ρ P.val ⬝ᵥ x = 0 :=
  have hr : Matrix.vecMul (Matrix.vecMul D.ρ P.val) step3J4 = 0 :=
    hM ▸ centered_eigenrow D ell hθ P
  have hz := nullrow_j4 _ hr
  (range_j4 x).trans (row_kernel _ 3 (eigenrow_ne D P)
    (funext fun i ↦ by fin_cases i <;> simp [hz.1, hz.2.1, hz.2.2]) x).symm

/-- The original eigenrow supplies the `3+1` hyperplane identification. -/
theorem hyperplane31 {T c ω} (D : Step3RestrictedData T c ω)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hθ : D.θ = ell c) (P : AssemblyMatrixˣ)
    (θ : ℂ) (hθ' : θ ≠ 0)
    (hM : inFrame P (assemblyCombination T c - ell c • 1) = FixedRepeatedBlocks.jordan31 θ)
    (x : AssemblyVector) :
    (∃ y, FixedRepeatedBlocks.hyperplane31.mulVec y = x) ↔
      Matrix.vecMul D.ρ P.val ⬝ᵥ x = 0 :=
  have hr : Matrix.vecMul (Matrix.vecMul D.ρ P.val) (FixedRepeatedBlocks.jordan31 θ) = 0 :=
    hM ▸ centered_eigenrow D ell hθ P
  have hz := nullrow31 _ θ hθ' hr
  (range31 x).trans (row_kernel _ 2 (eigenrow_ne D P)
    (funext fun i ↦ by fin_cases i <;> simp [hz.1, hz.2.1, hz.2.2]) x).symm

/-- The original eigenrow supplies the `2+2` hyperplane identification. -/
theorem hyperplane22 {T c ω} (D : Step3RestrictedData T c ω)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hθ : D.θ = ell c) (P : AssemblyMatrixˣ)
    (θ : ℂ) (hθ' : θ ≠ 0)
    (hM : inFrame P (assemblyCombination T c - ell c • 1) = FixedRepeatedBlocks.jordan22 θ)
    (x : AssemblyVector) :
    (∃ y, FixedRepeatedBlocks.hyperplane22.mulVec y = x) ↔
      Matrix.vecMul D.ρ P.val ⬝ᵥ x = 0 :=
  have hr : Matrix.vecMul (Matrix.vecMul D.ρ P.val) (FixedRepeatedBlocks.jordan22 θ) = 0 :=
    hM ▸ centered_eigenrow D ell hθ P
  have hz := nullrow22 _ θ hθ' hr
  (range22 x).trans (row_kernel _ 1 (eigenrow_ne D P)
    (funext fun i ↦ by fin_cases i <;> simp [hz.1, hz.2.1, hz.2.2]) x).symm

/-- The original eigenrow supplies the `2+1+1` hyperplane identification.
No separation of the two nonzero simple parameters is needed. -/
theorem hyperplane211 {T c ω} (D : Step3RestrictedData T c ω)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hθ : D.θ = ell c) (P : AssemblyMatrixˣ)
    (ν θ : ℂ) (hν : ν ≠ 0) (hθ' : θ ≠ 0)
    (hM : inFrame P (assemblyCombination T c - ell c • 1) = FixedRepeatedBlocks.jordan211 ν θ)
    (x : AssemblyVector) :
    (∃ y, FixedRepeatedBlocks.hyperplane22.mulVec y = x) ↔
      Matrix.vecMul D.ρ P.val ⬝ᵥ x = 0 :=
  have hr : Matrix.vecMul (Matrix.vecMul D.ρ P.val)
      (FixedRepeatedBlocks.jordan211 ν θ) = 0 := hM ▸ centered_eigenrow D ell hθ P
  have hz := nullrow211 _ ν θ hν hθ' hr
  (range22 x).trans (row_kernel _ 1 (eigenrow_ne D P)
    (funext fun i ↦ by fin_cases i <;> simp [hz.1, hz.2.1, hz.2.2]) x).symm

/-- A centered null vector in the chosen frame is an eigenvector of the original slice. -/
theorem eigenvector_fromFrame (P : AssemblyMatrixˣ) (T : Tensor3 ℂ 4 4 4)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (c e : AssemblyVector)
    (he : (inFrame P (assemblyCombination T c - ell c • 1)).mulVec e = 0) :
    (assemblyCombination T c).mulVec (P.val.mulVec e) = ell c • P.val.mulVec e :=
  have hc : (assemblyCombination T c - ell c • 1).mulVec (P.val.mulVec e) = 0 := calc
    _ = P.val.mulVec ((inFrame P (assemblyCombination T c - ell c • 1)).mulVec e) := by
      simp only [Matrix.mulVec_mulVec, inFrame, ← Matrix.mul_assoc, P.val_inv, Matrix.one_mul]
    _ = 0 := by simp only [he, Matrix.mulVec_zero]
  sub_eq_zero.mp (by simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec] using hc)

/-- The first coordinate vector is nonzero. -/
theorem first_ne : (Pi.single 0 1 : AssemblyVector) ≠ 0 :=
  fun hz ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun hz 0)

/-- A small orbit of the framed first eigenvector gives the desired alternative. -/
theorem rightAlternative_of_first_kernel (P : AssemblyMatrixˣ) (T : Tensor3 ℂ 4 4 4)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (c : AssemblyVector)
    (he : (inFrame P (assemblyCombination T c - ell c • 1)).mulVec (Pi.single 0 1) = 0)
    (ho : Module.finrank ℂ (step3Orbit T (P.val.mulVec (Pi.single 0 1))) ≤ 2) :
    FixedRepeatedDescent.rightAlternative T ell c :=
  ⟨P.val.mulVec (Pi.single 0 1), vector_ne_toFrame P _ first_ne,
    eigenvector_fromFrame P T ell c _ he, ho⟩

/-- Fixed members in the length-four frame give the right alternative. -/
theorem rightAlternative_j4 {T c ω} (D : Step3RestrictedData T c ω)
    (hT : T 0 = 1) (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (hfixed : Step3FixedMember D) (hθ : D.θ = ell c) (P : AssemblyMatrixˣ)
    (hM : inFrame P (assemblyCombination T c - ell c • 1) = step3J4) :
    FixedRepeatedDescent.rightAlternative T ell c :=
  rightAlternative_of_first_kernel P T ell c
    (hM.symm ▸ (funext fun i ↦ by
      fin_cases i <;> simp [step3J4, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]))
    (fixed_orbitj4_fromFrame D hT ell hf P hM (hyperplane_j4 D ell hθ P hM) hfixed)

/-- Fixed members in the `3+1` frame give the right alternative at its multiple root. -/
theorem rightAlternative31 {T c ω} (D : Step3RestrictedData T c ω)
    (hT : T 0 = 1) (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (hfixed : Step3FixedMember D) (hθ : D.θ = ell c) (P : AssemblyMatrixˣ)
    (θ : ℂ) (hθ' : θ ≠ 0)
    (hM : inFrame P (assemblyCombination T c - ell c • 1) = FixedRepeatedBlocks.jordan31 θ) :
    FixedRepeatedDescent.rightAlternative T ell c :=
  rightAlternative_of_first_kernel P T ell c
    (hM.symm ▸ (funext fun i ↦ by
      fin_cases i <;> simp [FixedRepeatedBlocks.jordan31, Matrix.mulVec, dotProduct,
        Fin.sum_univ_succ]))
    (fixed_orbit31_fromFrame D hT ell hf P θ hθ' hM
      (hyperplane31 D ell hθ P θ hθ' hM) hfixed)

/-- Fixed members in the `2+2` frame give the right alternative at its first root. -/
theorem rightAlternative22 {T c ω} (D : Step3RestrictedData T c ω)
    (hT : T 0 = 1) (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (hfixed : Step3FixedMember D) (hθ : D.θ = ell c) (P : AssemblyMatrixˣ)
    (θ : ℂ) (hθ' : θ ≠ 0)
    (hM : inFrame P (assemblyCombination T c - ell c • 1) = FixedRepeatedBlocks.jordan22 θ) :
    FixedRepeatedDescent.rightAlternative T ell c :=
  rightAlternative_of_first_kernel P T ell c
    (hM.symm ▸ (funext fun i ↦ by
      fin_cases i <;> simp [FixedRepeatedBlocks.jordan22, Matrix.mulVec, dotProduct,
        Fin.sum_univ_succ]))
    (fixed_orbit22_fromFrame D hT ell hf P θ hθ' hM
      (hyperplane22 D ell hθ P θ hθ' hM) hfixed)

/-- Fixed members in the `2+1+1` frame give the right alternative at its double root. -/
theorem rightAlternative211 {T c ω} (D : Step3RestrictedData T c ω)
    (hT : T 0 = 1) (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (hfixed : Step3FixedMember D) (hθ : D.θ = ell c) (P : AssemblyMatrixˣ)
    (ν θ : ℂ) (hν : ν ≠ 0) (hθ' : θ ≠ 0)
    (hM : inFrame P (assemblyCombination T c - ell c • 1) = FixedRepeatedBlocks.jordan211 ν θ) :
    FixedRepeatedDescent.rightAlternative T ell c :=
  rightAlternative_of_first_kernel P T ell c
    (hM.symm ▸ (funext fun i ↦ by
      fin_cases i <;> simp [FixedRepeatedBlocks.jordan211, Matrix.mulVec, dotProduct,
        Fin.sum_univ_succ]))
    (fixed_orbit211_fromFrame D hT ell hf P ν θ hν hθ' hM
      (hyperplane211 D ell hθ P ν θ hν hθ' hM) hfixed)

/-- Any of the four explicit multiple-root frames proves the right alternative.
The eigenrow and the frame equality supply every hyperplane hypothesis of
the fixed-member transport tests. -/
theorem rightAlternative_of_frame {T c ω} (D : Step3RestrictedData T c ω)
    (hT : T 0 = 1) (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (hfixed : Step3FixedMember D) (hθ : D.θ = ell c) (P : AssemblyMatrixˣ)
    (hM : inFrame P (assemblyCombination T c - ell c • 1) = step3J4 ∨
      (∃ θ : ℂ, θ ≠ 0 ∧ inFrame P (assemblyCombination T c - ell c • 1) =
        FixedRepeatedBlocks.jordan31 θ) ∨
      (∃ θ : ℂ, θ ≠ 0 ∧ inFrame P (assemblyCombination T c - ell c • 1) =
        FixedRepeatedBlocks.jordan22 θ) ∨
      ∃ ν θ : ℂ, ν ≠ 0 ∧ θ ≠ 0 ∧ inFrame P (assemblyCombination T c - ell c • 1) =
        FixedRepeatedBlocks.jordan211 ν θ) :
    FixedRepeatedDescent.rightAlternative T ell c :=
  match hM with
  | .inl hm => rightAlternative_j4 D hT ell hf hfixed hθ P hm
  | .inr (.inl ⟨θ, hn, hm⟩) => rightAlternative31 D hT ell hf hfixed hθ P θ hn hm
  | .inr (.inr (.inl ⟨θ, hn, hm⟩)) => rightAlternative22 D hT ell hf hfixed hθ P θ hn hm
  | .inr (.inr (.inr ⟨ν, θ, hν, hn, hm⟩)) =>
      rightAlternative211 D hT ell hf hfixed hθ P ν θ hν hn hm

end Maxrank444.FixedRepeatedMultipleFrame
