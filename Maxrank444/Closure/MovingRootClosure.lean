module

public import Maxrank444.Closure.MovingRootAssembly

@[expose] public section

namespace Maxrank444.Step1Closure
open MovingRootSkewRank UpperBound.Step1Pfaffian

/-- Choose a second form transverse to the root of the first, using the two
independent evaluations from the moving-square hypothesis. -/
private theorem transverse_form (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector)
    (l k : AssemblyMatrix →ₗ[ℂ] ℂ) (x y : ℂ) (hn : x ≠ 0 ∨ y ≠ 0)
    (hi : ∃ ρ τ : AssemblyMatrix, AssemblyCyclicData T c ρ ∧
      AssemblyCyclicData T c τ ∧ l ρ * k τ - l τ * k ρ ≠ 0) :
    ∃ τ, AssemblyCyclicData T c τ ∧ y * l τ - x * k τ ≠ 0 := by
  obtain ⟨ρ, τ, hρ, hτ, hdet⟩ := hi
  by_contra! h
  have h₁ := h ρ hρ
  have h₂ := h τ hτ
  rcases hn with hx | hy
  · apply mul_ne_zero hx hdet
    linear_combination l τ * h₁ - l ρ * h₂
  · apply mul_ne_zero hy hdet
    linear_combination k τ * h₁ - k ρ * h₂

/-- Center directly at the nonzero moving skew. The two forms give opposite
transverse determinants, so their root directions form the required frame. -/
theorem gap_movingDoubleRoots : Gap_MovingDoubleRoots := by
  intro helim T hT _ hm
  obtain ⟨q, ⟨c, ω₀, hc, hq⟩, h⟩ := hm
  obtain ⟨a, d, l, k, hli, _, hi, hs⟩ := h c ω₀ hc hq
  obtain ⟨ω, hω, hne⟩ := exists_nonzero_moving_skew T hT c ω₀ hc a d l k hli hi hs
  have hn : l ω ≠ 0 ∨ k ω ≠ 0 := by
    by_contra! hz
    exact hne (by rw [hz.1, hz.2, zero_smul, zero_smul, sub_zero])
  obtain ⟨τ, hτ, ht⟩ := transverse_form T c l k _ _ hn hi
  let a' := k ω • a + (-l ω) • d
  let d' := k τ • a + (-l τ) • d
  let L := k ω • l + (-l ω) • k
  let K := k τ • l + (-l τ) • k
  have ha := combination_add_smul T a d (k ω) (-l ω)
  have hd := combination_add_smul T a d (k τ) (-l τ)
  have ht' : L τ ≠ 0 := by simpa [L, sub_eq_add_neg] using ht
  have hk : K ω ≠ 0 := by
    simp only [K, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    convert neg_ne_zero.mpr ht using 1; ring
  refine MovingRootAssembly.general_good helim T hT c a' d' L K ?_ ?_ ω hω ?_ hk ?_ τ hτ ht'
  · unfold a' d'
    rw [ha, hd]
    apply change_last_two _ hli (k ω) (-l ω) (k τ) (-l τ)
    convert neg_ne_zero.mpr ht using 1; ring
  · intro ρ hρ s t
    unfold a' d'
    rw [ha, hd, show s • (k ω • assemblyCombination T a + (-l ω) • assemblyCombination T d) +
        t • (k τ • assemblyCombination T a + (-l τ) • assemblyCombination T d) =
        (s * k ω + t * k τ) • assemblyCombination T a +
          (s * -l ω + t * -l τ) • assemblyCombination T d by module, hs ρ hρ]
    simp only [L, K, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  · simp only [L, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; ring
  · unfold a'
    rw [ha]
    apply rank_two (assemblySkewFor ω (k ω • assemblyCombination T a + (-l ω) • assemblyCombination T d)) (Ω_transpose ω _ hω.2.1)
    · rw [hs ω hω]; ring
    · rw [show assemblySkewFor ω (k ω • assemblyCombination T a + (-l ω) • assemblyCombination T d) =
          k ω • assemblySkewFor ω (assemblyCombination T a) + (-l ω) • assemblySkewFor ω (assemblyCombination T d) from
          (Ω_add ω _ _).trans (congrArg₂ (· + ·) (Ω_smul ω _ _) (Ω_smul ω _ _))]
      simpa only [neg_smul, sub_eq_add_neg] using hne

end Maxrank444.Step1Closure
