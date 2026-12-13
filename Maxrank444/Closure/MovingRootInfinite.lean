module

public import Maxrank444.Closure.MovingRootSkewRank
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Perfect

/-!
# Infinitely many rank-two moving-root incidences

The form varies along an explicit affine line through a nonzero multiple
of the initial root form. Nonsingularity and nonzero skew persist near
zero, while the square identity forces the moving skew onto the
Pfaffian quadric.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.MovingRootInfinite

open Step1Closure UpperBound.Step1Pfaffian
open scoped Matrix Topology

/-- Denominator-free form on the hyperplane with root parameter `t`. -/
def movingForm (l₁ l₂ : AssemblyMatrix →ₗ[ℂ] ℂ)
    (ω τ : AssemblyMatrix) (t : ℂ) : AssemblyMatrix :=
  (l₁ τ + t * l₂ τ) • ω - (t * l₂ ω) • τ

theorem movingForm_zero (l₁ l₂ : AssemblyMatrix →ₗ[ℂ] ℂ)
    (ω τ : AssemblyMatrix) : movingForm l₁ l₂ ω τ 0 = l₁ τ • ω := by
  simp [movingForm]

/-- The proposed form satisfies the moving root equation exactly. -/
theorem movingForm_root (l₁ l₂ : AssemblyMatrix →ₗ[ℂ] ℂ)
    (ω τ : AssemblyMatrix) (h₁ : l₁ ω = 0) (t : ℂ) :
    l₁ (movingForm l₁ l₂ ω τ t) + t * l₂ (movingForm l₁ l₂ ω τ t) = 0 := by
  simp [movingForm, h₁, mul_add, mul_comm, mul_left_comm]

/-- The transverse coefficient is constant along the incidence line. -/
theorem movingForm_transverse (l₁ l₂ : AssemblyMatrix →ₗ[ℂ] ℂ)
    (ω τ : AssemblyMatrix) (t : ℂ) :
    l₂ (movingForm l₁ l₂ ω τ t) = l₁ τ * l₂ ω := by
  simp [movingForm, mul_add, mul_comm, mul_left_comm]

theorem movingForm_symmetric (l₁ l₂ : AssemblyMatrix →ₗ[ℂ] ℂ)
    (ω τ : AssemblyMatrix) (hω : ω.transpose = ω) (hτ : τ.transpose = τ) (t : ℂ) :
    (movingForm l₁ l₂ ω τ t).transpose = movingForm l₁ l₂ ω τ t := by
  simp only [movingForm, Matrix.transpose_sub, Matrix.transpose_smul, hω, hτ]

theorem movingForm_selfadjoint (M : AssemblyMatrix)
    (l₁ l₂ : AssemblyMatrix →ₗ[ℂ] ℂ) (ω τ : AssemblyMatrix)
    (hω : ω * M = M.transpose * ω) (hτ : τ * M = M.transpose * τ) (t : ℂ) :
    movingForm l₁ l₂ ω τ t * M = M.transpose * movingForm l₁ l₂ ω τ t := by
  simp only [movingForm, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_sub,
    Matrix.mul_smul, hω, hτ]

theorem continuous_movingForm (l₁ l₂ : AssemblyMatrix →ₗ[ℂ] ℂ)
    (ω τ : AssemblyMatrix) : Continuous (movingForm l₁ l₂ ω τ) := by
  fun_prop [movingForm]

theorem continuous_movingSkew (A D : AssemblyMatrix)
    (l₁ l₂ : AssemblyMatrix →ₗ[ℂ] ℂ) (ω τ : AssemblyMatrix) :
    Continuous (fun t : ℂ ↦ assemblySkewFor (movingForm l₁ l₂ ω τ t) (A + t • D)) := by
  fun_prop [assemblySkewFor, movingForm]

/-- The skew at zero is a nonzero scalar multiple of the initial skew. -/
theorem movingSkew_zero (A D : AssemblyMatrix)
    (l₁ l₂ : AssemblyMatrix →ₗ[ℂ] ℂ) (ω τ : AssemblyMatrix) :
    assemblySkewFor (movingForm l₁ l₂ ω τ 0) (A + (0 : ℂ) • D) =
      l₁ τ • assemblySkewFor ω A := by
  simp only [movingForm_zero, zero_smul, add_zero, assemblySkewFor,
    Matrix.smul_mul, Matrix.mul_smul, smul_sub]

/-- The open set of parameters preserving nonsingularity and nonzero skew. -/
def incidenceOpen (A D : AssemblyMatrix) (l₁ l₂ : AssemblyMatrix →ₗ[ℂ] ℂ)
    (ω τ : AssemblyMatrix) : Set ℂ :=
  {t | (movingForm l₁ l₂ ω τ t).det ≠ 0 ∧
    assemblySkewFor (movingForm l₁ l₂ ω τ t) (A + t • D) ≠ 0}

theorem isOpen_incidenceOpen (A D : AssemblyMatrix)
    (l₁ l₂ : AssemblyMatrix →ₗ[ℂ] ℂ) (ω τ : AssemblyMatrix) :
    IsOpen (incidenceOpen A D l₁ l₂ ω τ) := by
  exact (isOpen_ne.preimage (continuous_movingForm l₁ l₂ ω τ).matrix_det).inter
    (isOpen_ne.preimage (continuous_movingSkew A D l₁ l₂ ω τ))

theorem zero_mem_incidenceOpen (A D : AssemblyMatrix)
    (l₁ l₂ : AssemblyMatrix →ₗ[ℂ] ℂ) (ω τ : AssemblyMatrix)
    (hdet : ω.det ≠ 0) (hskew : assemblySkewFor ω A ≠ 0) (hτ : l₁ τ ≠ 0) :
    0 ∈ incidenceOpen A D l₁ l₂ ω τ := by
  exact ⟨by simpa only [movingForm_zero, Matrix.det_smul] using
      mul_ne_zero (pow_ne_zero (Fintype.card (Fin 4)) hτ) hdet,
    by simpa only [movingSkew_zero] using smul_ne_zero hτ hskew⟩

/-- Every neighborhood supplied by the incidence open contains infinitely
many distinct complex parameters. -/
theorem incidenceOpen_infinite (A D : AssemblyMatrix)
    (l₁ l₂ : AssemblyMatrix →ₗ[ℂ] ℂ) (ω τ : AssemblyMatrix)
    (hdet : ω.det ≠ 0) (hskew : assemblySkewFor ω A ≠ 0) (hτ : l₁ τ ≠ 0) :
    (incidenceOpen A D l₁ l₂ ω τ).Infinite := by
  exact infinite_of_mem_nhds (0 : ℂ)
    ((isOpen_incidenceOpen A D l₁ l₂ ω τ).mem_nhds
      (zero_mem_incidenceOpen A D l₁ l₂ ω τ hdet hskew hτ))

/-- On the determinant open, the constructed form is cyclic data for the
same fixed cyclic slice. -/
theorem cyclicData_movingForm (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector)
    (l₁ l₂ : AssemblyMatrix →ₗ[ℂ] ℂ) (ω τ : AssemblyMatrix)
    (hω : AssemblyCyclicData T c ω) (hτ : AssemblyCyclicData T c τ) (t : ℂ)
    (hdet : (movingForm l₁ l₂ ω τ t).det ≠ 0) :
    AssemblyCyclicData T c (movingForm l₁ l₂ ω τ t) := by
  exact ⟨hω.1, movingForm_symmetric l₁ l₂ ω τ hω.2.1 hτ.2.1 t, hdet,
    movingForm_selfadjoint _ l₁ l₂ ω τ hω.2.2.2 hτ.2.2.2 t⟩

/-- A nonzero moving skew satisfying the square root equation has rank two. -/
theorem rank_two_at_root (A D ρ : AssemblyMatrix) (hs : ρ.transpose = ρ)
    (l₁ l₂ : AssemblyMatrix →ₗ[ℂ] ℂ) (t : ℂ)
    (hroot : l₁ ρ + t * l₂ ρ = 0)
    (hq : ∀ s u : ℂ, assemblyPfaffian (assemblySkewFor ρ (s • A + u • D)) =
      (s * l₁ ρ + u * l₂ ρ) ^ 2)
    (hne : assemblySkewFor ρ (A + t • D) ≠ 0) :
    (assemblySkewFor ρ (A + t • D)).rank = 2 := by
  exact MovingRootSkewRank.rank_two _ (Ω_transpose _ _ hs)
    (by simpa only [one_smul, one_mul, hroot, zero_pow (by decide : 2 ≠ 0)]
      using hq 1 t) hne

/-- Final moving-root incidence, pointwise in the fixed cyclic slice.
The square identity from `MovingDoubleRoot` and the two specified cyclic
forms suffice; no standing exclusion or coefficient-elimination input is
needed. The witnesses are the explicit forms `movingForm l₁ l₂ ω τ t`.
-/
theorem infinite_moving_incidence (T : Tensor3 ℂ 4 4 4) (c a d : AssemblyVector)
    (l₁ l₂ : AssemblyMatrix →ₗ[ℂ] ℂ)
    (hsquare : ∀ ρ, AssemblyCyclicData T c ρ → ∀ s t : ℂ,
      assemblyPfaffian (assemblySkewFor ρ
        (s • assemblyCombination T a + t • assemblyCombination T d)) =
          (s * l₁ ρ + t * l₂ ρ) ^ 2)
    (ω : AssemblyMatrix) (hω : AssemblyCyclicData T c ω)
    (h₁ : l₁ ω = 0) (h₂ : l₂ ω ≠ 0)
    (hr : (assemblySkewFor ω (assemblyCombination T a)).rank = 2)
    (τ : AssemblyMatrix) (hτ : AssemblyCyclicData T c τ) (hτ₁ : l₁ τ ≠ 0) :
    ∃ U : Set ℂ, U.Infinite ∧ ∀ t ∈ U,
      ∃ ρ : AssemblyMatrix, AssemblyCyclicData T c ρ ∧
        l₁ ρ + t * l₂ ρ = 0 ∧ l₂ ρ ≠ 0 ∧
        (assemblySkewFor ρ (assemblyCombination T a + t • assemblyCombination T d)).rank =
          2 := by
  exact
    let A := assemblyCombination T a
    let D := assemblyCombination T d
    have hne : assemblySkewFor ω A ≠ 0 := fun hz ↦ by simp [A, hz] at hr
    ⟨incidenceOpen A D l₁ l₂ ω τ,
      incidenceOpen_infinite A D l₁ l₂ ω τ hω.2.2.1 hne hτ₁,
      fun t ht ↦
        let ρ := movingForm l₁ l₂ ω τ t
        have hc : AssemblyCyclicData T c ρ :=
          cyclicData_movingForm T c l₁ l₂ ω τ hω hτ t ht.1
        have hroot : l₁ ρ + t * l₂ ρ = 0 := movingForm_root l₁ l₂ ω τ h₁ t
        ⟨ρ, hc, hroot,
          (movingForm_transverse l₁ l₂ ω τ t).trans_ne (mul_ne_zero hτ₁ h₂),
          rank_two_at_root A D ρ hc.2.1 l₁ l₂ t hroot (hsquare ρ hc) ht.2⟩⟩

end Maxrank444.MovingRootInfinite
