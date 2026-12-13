module

public import Maxrank444.Closure.Moving443

/-!
# Slice transport for the moving-kernel construction

The rank-three member in §1.1 of `docs/research/step1_omega_pfaffian.md`
can be made the first slice by an invertible change of pencil coordinates.
-/

@[expose] public section

namespace Maxrank444.Moving443Transport

/-- A slice combination transports both the rank-one coefficient and the diagonal factors. -/
theorem perturbation_combination
    (B C R S V : Matrix (Fin 4) (Fin 4) ℂ)
    (e f a b : ℂ) (d g : Fin 4 → ℂ)
    (hB : B + e • R = S * Matrix.diagonal d * V)
    (hC : C + f • R = S * Matrix.diagonal g * V) :
    (a • B + b • C) + (a * e + b * f) • R =
      S * Matrix.diagonal (a • d + b • g) * V := by
  change (a • B + b • C) + (a * e + b * f) • R =
    S * Matrix.diagonal (fun i ↦ (a • d) i + (b • g) i) * V
  rw [← Matrix.diagonal_add (a • d) (b • g), Matrix.diagonal_smul,
    Matrix.diagonal_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, ← hB, ← hC]
  simp only [smul_add, add_smul, mul_smul, add_assoc, add_left_comm]

/-- A common left or right kernel survives arbitrary slice combinations. -/
theorem commonKernel_combination
    (B C : Matrix (Fin 4) (Fin 4) ℂ) (a b c d : ℂ)
    (h : HasCommonKernel443 B C) :
    HasCommonKernel443 (a • B + b • C) (c • B + d • C) := by
  rcases h with ⟨v, hv, hB, hC⟩ | ⟨u, hu, hB, hC⟩
  · refine Or.inl ⟨v, hv, ?_, ?_⟩
    all_goals simp only [Matrix.add_mulVec, Matrix.smul_mulVec, hB, hC, smul_zero, add_zero]
  · refine Or.inr ⟨u, hu, ?_, ?_⟩
    all_goals simp only [Matrix.vecMul_add, Matrix.vecMul_smul, hB, hC, smul_zero, add_zero]

/-- Singular pencils remain singular after changing slice coordinates. -/
theorem singular_combination
    (B C : Matrix (Fin 4) (Fin 4) ℂ) (a b c d : ℂ)
    (h : ∀ s t : ℂ, (s • B + t • C).det = 0) (s t : ℂ) :
    (s • (a • B + b • C) + t • (c • B + d • C)).det = 0 := by
  simpa only [smul_add, add_smul, mul_smul, add_assoc, add_left_comm] using
    h (s * a + t * c) (s * b + t * d)

/-- Reconstructing both original slices rules out a new common left or right kernel. -/
theorem noCommonKernel_of_reconstruction
    (B C P Q : Matrix (Fin 4) (Fin 4) ℂ) (a b c d : ℂ)
    (hB : B = a • P + b • Q) (hC : C = c • P + d • Q)
    (hn : ¬ HasCommonKernel443 B C) : ¬ HasCommonKernel443 P Q := by
  exact fun hk ↦ hn (Eq.mpr (congrArg₂ HasCommonKernel443 hB hC)
    (commonKernel_combination P Q a b c d hk))

/-- Reconstruction transfers the exact perturbation back to the original slices. -/
theorem perturbation_of_reconstruction
    (B C P Q : Matrix (Fin 4) (Fin 4) ℂ) (a b c d : ℂ)
    (hB : B = a • P + b • Q) (hC : C = c • P + d • Q)
    (h : ∃ (u v : Fin 4 → ℂ) (ell : Fin 2 → ℂ)
      (S V : Matrix (Fin 4) (Fin 4) ℂ) (f : Fin 2 → Fin 4 → ℂ),
      ∀ k, (if k = 0 then P else Q) + ell k • Matrix.vecMulVec u v =
        S * Matrix.diagonal (f k) * V) :
    ∃ (u v : Fin 4 → ℂ) (ell : Fin 2 → ℂ)
      (S V : Matrix (Fin 4) (Fin 4) ℂ) (f : Fin 2 → Fin 4 → ℂ),
      ∀ k, (if k = 0 then B else C) + ell k • Matrix.vecMulVec u v =
        S * Matrix.diagonal (f k) * V := by
  obtain ⟨u, v, ell, S, V, f, hf⟩ := h
  refine ⟨u, v, ![a * ell 0 + b * ell 1, c * ell 0 + d * ell 1], S, V,
    ![a • f 0 + b • f 1, c • f 0 + d • f 1], fun k ↦ ?_⟩
  fin_cases k
  · simpa [← hB] using
      perturbation_combination P Q (Matrix.vecMulVec u v) S V
        (ell 0) (ell 1) a b (f 0) (f 1) (hf 0) (hf 1)
  · simpa [← hC] using
      perturbation_combination P Q (Matrix.vecMulVec u v) S V
        (ell 0) (ell 1) c d (f 0) (f 1) (hf 0) (hf 1)

end Maxrank444.Moving443Transport

namespace Maxrank444

/-- It suffices to construct the moving-kernel perturbation when the first slice
has rank three. The hypothesis is exactly that restriction of the original statement. -/
theorem moving443_transport_of_rank_three
    (h : ∀ B C : Matrix (Fin 4) (Fin 4) ℂ,
      (∀ s t : ℂ, (s • B + t • C).det = 0) →
      B.rank = 3 → ¬ HasCommonKernel443 B C →
      ∃ (u v : Fin 4 → ℂ) (ell : Fin 2 → ℂ)
        (S V : Matrix (Fin 4) (Fin 4) ℂ) (d : Fin 2 → Fin 4 → ℂ),
        ∀ k, (if k = 0 then B else C) + ell k • Matrix.vecMulVec u v =
          S * Matrix.diagonal (d k) * V) :
    Singular443MovingKernelPerturbationGap := by
  intro B C hsing hrank hn
  obtain ⟨s, t, hr⟩ := hrank
  by_cases hs : s = 0
  · have ht : t ≠ 0 := by
      intro ht
      simp [hs, ht] at hr
    -- The slice change has matrix !![0, t; 1, 0] and determinant -t ≠ 0.
    have hB : B = (0 : ℂ) • (s • B + t • C) + (1 : ℂ) • B := by simp
    have hC : C = t⁻¹ • (s • B + t • C) + (0 : ℂ) • B := by
      simp [hs, smul_smul, ht]
    have hsing' : ∀ x y : ℂ, (x • (s • B + t • C) + y • B).det = 0 := by
      simpa using Moving443Transport.singular_combination B C s t 1 0 hsing
    exact Moving443Transport.perturbation_of_reconstruction
      B C (s • B + t • C) B 0 1 t⁻¹ 0 hB hC
      (h _ _ hsing' hr (Moving443Transport.noCommonKernel_of_reconstruction
        B C (s • B + t • C) B 0 1 t⁻¹ 0 hB hC hn))
  · have hB : B = s⁻¹ • (s • B + t • C) + (-(s⁻¹ * t)) • C := by
      simp [smul_add, smul_smul, hs]
    -- The slice change has matrix !![s, t; 0, 1] and determinant s ≠ 0.
    have hC : C = (0 : ℂ) • (s • B + t • C) + (1 : ℂ) • C := by simp
    have hsing' : ∀ x y : ℂ, (x • (s • B + t • C) + y • C).det = 0 := by
      simpa using Moving443Transport.singular_combination B C s t 0 1 hsing
    exact Moving443Transport.perturbation_of_reconstruction
      B C (s • B + t • C) C s⁻¹ (-(s⁻¹ * t)) 0 1 hB hC
      (h _ _ hsing' hr (Moving443Transport.noCommonKernel_of_reconstruction
        B C (s • B + t • C) C s⁻¹ (-(s⁻¹ * t)) 0 1 hB hC hn))

end Maxrank444
