module

public import Maxrank444.Closure.CommutantBlockFrame
public import Maxrank444.Closure.FixedRepeatedBlocks

/-!
# Centered cyclic normal forms for the fixed-member calculation

The pointwise coordinate choices in §2.2 of
`docs/research/step3_final_closure.md`. All similarities are obtained from
matching characteristic polynomials and explicit cyclic generators.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.FixedRepeatedNormalForms

open Polynomial FixedRepeatedBlocks FixedQuadraticJordan
open Step1Closure.CommutantBlockFrame

/-- Factoring out the selected double root leaves precisely two roots. -/
theorem centered_factorization (p : ℂ[X]) (hm : p.Monic)
    (hd : p.natDegree = 4) (hz : X ^ 2 ∣ p) :
    ∃ a b : ℂ, p = X ^ 2 * (X - C a) * (X - C b) := by
  obtain ⟨q, hq⟩ := hz
  have hqm : q.Monic := (monic_X.pow 2).of_mul_monic_left (hq ▸ hm)
  have hqd : q.natDegree = 2 := by
    rw [hq, (monic_X.pow 2).natDegree_mul hqm] at hd
    simp only [natDegree_pow, natDegree_X, mul_one] at hd
    omega
  have hc : q.roots.card = 2 :=
    (IsAlgClosed.splits q).natDegree_eq_card_roots.symm.trans hqd
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hc
  refine ⟨a, b, ?_⟩
  rw [hq, (IsAlgClosed.splits q).eq_prod_roots_of_monic hqm, hab]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton]
  ring

/-- Characteristic polynomials of the four centered models. -/
theorem j4_charpoly : step3J4.charpoly = (X : ℂ[X]) ^ 4 := by
  change (jordan4 0).charpoly = _
  simpa using jordan4_charpoly 0

theorem j31_charpoly (θ : ℂ) :
    (jordan31 θ).charpoly = X ^ 3 * (X - C θ) := by
  change (jordan 0 0 θ 0).charpoly = _
  simpa using jordan_charpoly 0 0 θ 0

theorem j22_charpoly (θ : ℂ) :
    (jordan22 θ).charpoly = X ^ 2 * (X - C θ) ^ 2 := by
  change (jordan 1 0 θ 0).charpoly = _
  simpa using jordan_charpoly 1 0 θ 0

theorem j211_charpoly (ν θ : ℂ) :
    (jordan211 ν θ).charpoly = X ^ 2 * (X - C ν) * (X - C θ) := by
  change (jordan 2 0 ν θ).charpoly = _
  simpa using jordan_charpoly 2 0 ν θ

/-- The terminal vector in the length-four block is cyclic. -/
theorem j4_frame_det : (frame step3J4 ![0, 0, 0, 1]).det = 1 := by
  exact jordan4_frame_det 0

/-- Sum of the terminal vectors of the two blocks of lengths three and one. -/
theorem j31_frame_det (θ : ℂ) :
    (frame (jordan31 θ) ![0, 0, 1, 1]).det = -θ ^ 3 := by
  change (frame (jordan 0 0 θ 0) (Step1Closure.CommutantBlockFrame.generator 0)).det = _
  simpa using jordan_frame_det 0 0 θ 0

/-- Sum of the terminal vectors of the two blocks of length two. -/
theorem j22_frame_det (θ : ℂ) :
    (frame (jordan22 θ) ![0, 1, 0, 1]).det = θ ^ 4 := by
  change (frame (jordan 1 0 θ 0) (Step1Closure.CommutantBlockFrame.generator 1)).det = _
  simpa using jordan_frame_det 1 0 θ 0

/-- The terminal vectors of all three blocks give a cyclic generator. -/
theorem j211_frame_det (ν θ : ℂ) :
    (frame (jordan211 ν θ) ![0, 1, 1, 1]).det =
      -ν ^ 2 * θ ^ 2 * (θ - ν) := by
  change (frame (jordan 2 0 ν θ) (Step1Closure.CommutantBlockFrame.generator 2)).det = _
  simpa using jordan_frame_det 2 0 ν θ

/-- The frame comparison, with the conjugation oriented for transport. -/
theorem conjugate_of_charpoly (N J : AssemblyMatrix) (hc : AssemblyCyclic N)
    (v : AssemblyVector) (hv : (frame J v).det ≠ 0)
    (hp : N.charpoly = J.charpoly) :
    ∃ P : AssemblyMatrixˣ, P.inv * N * P.val = J := by
  obtain ⟨P, hP⟩ := similarity_of_charpoly N J hc v
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hv)) hp
  refine ⟨P, ?_⟩
  calc
    P.inv * N * P.val = P.inv * (P.val * J * P.inv) * P.val := by rw [hP]
    _ = (P.inv * P.val) * J * (P.inv * P.val) := by simp only [Matrix.mul_assoc]
    _ = J := by rw [P.inv_val, Matrix.one_mul, Matrix.mul_one]

theorem normalize_j4 (N : AssemblyMatrix) (hc : AssemblyCyclic N)
    (hp : N.charpoly = X ^ 4) :
    ∃ P : AssemblyMatrixˣ, P.inv * N * P.val = step3J4 := by
  apply conjugate_of_charpoly N step3J4 hc ![0, 0, 0, 1]
    (by rw [j4_frame_det]; exact one_ne_zero) (hp.trans j4_charpoly.symm)

theorem normalize_j31 (N : AssemblyMatrix) (hc : AssemblyCyclic N)
    (θ : ℂ) (hθ : θ ≠ 0) (hp : N.charpoly = X ^ 3 * (X - C θ)) :
    ∃ P : AssemblyMatrixˣ, P.inv * N * P.val = jordan31 θ := by
  apply conjugate_of_charpoly N (jordan31 θ) hc ![0, 0, 1, 1]
    (by rw [j31_frame_det]; exact neg_ne_zero.mpr (pow_ne_zero 3 hθ))
    (hp.trans (j31_charpoly θ).symm)

theorem normalize_j22 (N : AssemblyMatrix) (hc : AssemblyCyclic N)
    (θ : ℂ) (hθ : θ ≠ 0) (hp : N.charpoly = X ^ 2 * (X - C θ) ^ 2) :
    ∃ P : AssemblyMatrixˣ, P.inv * N * P.val = jordan22 θ := by
  apply conjugate_of_charpoly N (jordan22 θ) hc ![0, 1, 0, 1]
    (by rw [j22_frame_det]; exact pow_ne_zero 4 hθ)
    (hp.trans (j22_charpoly θ).symm)

theorem normalize_j211 (N : AssemblyMatrix) (hc : AssemblyCyclic N)
    (ν θ : ℂ) (hν : ν ≠ 0) (hθ : θ ≠ 0) (hne : ν ≠ θ)
    (hp : N.charpoly = X ^ 2 * (X - C ν) * (X - C θ)) :
    ∃ P : AssemblyMatrixˣ, P.inv * N * P.val = jordan211 ν θ := by
  apply conjugate_of_charpoly N (jordan211 ν θ) hc ![0, 1, 1, 1]
    (by rw [j211_frame_det]
        exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hν))
          (pow_ne_zero 2 hθ)) (sub_ne_zero.mpr hne.symm))
    (hp.trans (j211_charpoly ν θ).symm)

/-- The selected double root is zero; the residual quadratic determines
the four possible multiplicity patterns. -/
theorem centered_strata (p : ℂ[X]) (hm : p.Monic)
    (hd : p.natDegree = 4) (hz : X ^ 2 ∣ p) :
    p = X ^ 4 ∨
      (∃ θ : ℂ, θ ≠ 0 ∧ p = X ^ 3 * (X - C θ)) ∨
      (∃ θ : ℂ, θ ≠ 0 ∧ p = X ^ 2 * (X - C θ) ^ 2) ∨
      (∃ ν θ : ℂ, ν ≠ 0 ∧ θ ≠ 0 ∧ ν ≠ θ ∧
        p = X ^ 2 * (X - C ν) * (X - C θ)) := by
  obtain ⟨a, b, hp⟩ := centered_factorization p hm hd hz
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      exact Or.inl (hp.trans (by simp only [map_zero, sub_zero]; ring))
    · exact Or.inr (Or.inl ⟨b, hb,
        hp.trans (by simp only [map_zero, sub_zero]; ring)⟩)
  · by_cases hb : b = 0
    · subst b
      exact Or.inr (Or.inl ⟨a, ha,
        hp.trans (by simp only [map_zero, sub_zero]; ring)⟩)
    · by_cases hab : a = b
      · subst b
        exact Or.inr (Or.inr (Or.inl ⟨a, ha, hp.trans (by ring)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨a, b, ha, hb, hab, hp⟩))

/-- Every centered cyclic matrix with a selected double root has one of
the four fixed-member normal forms, with distinct nonzero residual roots. -/
theorem exists_normalForm (N : AssemblyMatrix) (hc : AssemblyCyclic N)
    (hz : (X : ℂ[X]) ^ 2 ∣ N.charpoly) :
    ∃ P : AssemblyMatrixˣ,
      P.inv * N * P.val = step3J4 ∨
      (∃ θ : ℂ, θ ≠ 0 ∧ P.inv * N * P.val = jordan31 θ) ∨
      (∃ θ : ℂ, θ ≠ 0 ∧ P.inv * N * P.val = jordan22 θ) ∨
      (∃ ν θ : ℂ, ν ≠ 0 ∧ θ ≠ 0 ∧ ν ≠ θ ∧
        P.inv * N * P.val = jordan211 ν θ) := by
  rcases centered_strata N.charpoly N.charpoly_monic (by simp) hz with
    hp | ⟨θ, hθ, hp⟩ | ⟨θ, hθ, hp⟩ | ⟨ν, θ, hν, hθ, hne, hp⟩
  · obtain ⟨P, hP⟩ := normalize_j4 N hc hp
    exact ⟨P, Or.inl hP⟩
  · obtain ⟨P, hP⟩ := normalize_j31 N hc θ hθ hp
    exact ⟨P, Or.inr (Or.inl ⟨θ, hθ, hP⟩)⟩
  · obtain ⟨P, hP⟩ := normalize_j22 N hc θ hθ hp
    exact ⟨P, Or.inr (Or.inr (Or.inl ⟨θ, hθ, hP⟩))⟩
  · obtain ⟨P, hP⟩ := normalize_j211 N hc ν θ hν hθ hne hp
    exact ⟨P, Or.inr (Or.inr (Or.inr ⟨ν, θ, hν, hθ, hne, hP⟩))⟩

/-- A specified simple root can be placed last in the residual quadratic.
The other residual root may be zero, giving the `3+1` case. -/
theorem centered_simple_factorization (p : ℂ[X]) (hm : p.Monic)
    (hd : p.natDegree = 4) (hz : X ^ 2 ∣ p) (ρ : ℂ)
    (hr : p.IsRoot ρ) (hs : ¬ (X - C ρ) ^ 2 ∣ p) :
    ∃ ν : ℂ, ρ ≠ 0 ∧ ν ≠ ρ ∧ p = X ^ 2 * (X - C ν) * (X - C ρ) := by
  have hρ : ρ ≠ 0 := by
    rintro rfl
    exact hs (by simpa only [map_zero, sub_zero] using hz)
  obtain ⟨a, b, hp⟩ := centered_factorization p hm hd hz
  have hr' : ρ = a ∨ ρ = b := by
    simpa [IsRoot.def, hp, hρ, sub_eq_zero] using hr
  have horder : ∃ ν : ℂ, p = X ^ 2 * (X - C ν) * (X - C ρ) := by
    rcases hr' with rfl | rfl
    · exact ⟨b, hp.trans (by ring)⟩
    · exact ⟨a, hp⟩
  obtain ⟨ν, hp'⟩ := horder
  refine ⟨ν, hρ, ?_, hp'⟩
  intro he
  subst ν
  apply hs
  refine ⟨X ^ 2, ?_⟩
  rw [hp']
  ring

/-- At a specified simple root, only `3+1` and `2+1+1` occur, and that
root is the LAST simple eigenvalue in the displayed coordinate convention. -/
theorem exists_simple_normalForm (N : AssemblyMatrix) (hc : AssemblyCyclic N)
    (hz : (X : ℂ[X]) ^ 2 ∣ N.charpoly) (ρ : ℂ)
    (hr : N.charpoly.IsRoot ρ) (hs : ¬ (X - C ρ) ^ 2 ∣ N.charpoly) :
    ∃ P : AssemblyMatrixˣ, ρ ≠ 0 ∧
      (P.inv * N * P.val = jordan31 ρ ∨
        ∃ ν : ℂ, ν ≠ 0 ∧ ν ≠ ρ ∧ P.inv * N * P.val = jordan211 ν ρ) := by
  obtain ⟨ν, hρ, hne, hp⟩ := centered_simple_factorization N.charpoly
    N.charpoly_monic (by simp) hz ρ hr hs
  by_cases hν : ν = 0
  · subst ν
    have hp' : N.charpoly = X ^ 3 * (X - C ρ) :=
      hp.trans (by simp only [map_zero, sub_zero]; ring)
    obtain ⟨P, hP⟩ := normalize_j31 N hc ρ hρ hp'
    exact ⟨P, hρ, Or.inl hP⟩
  · obtain ⟨P, hP⟩ := normalize_j211 N hc ν ρ hν hρ hne hp
    exact ⟨P, hρ, Or.inr ⟨ν, hν, hne, hP⟩⟩

/-- The usual derivative test for a specified simple root gives the same
ordering, with that root in the last coordinate. -/
theorem exists_simple_normalForm_of_derivative (N : AssemblyMatrix)
    (hc : AssemblyCyclic N) (hz : (X : ℂ[X]) ^ 2 ∣ N.charpoly) (ρ : ℂ)
    (hr : N.charpoly.IsRoot ρ) (hs : N.charpoly.derivative.eval ρ ≠ 0) :
    ∃ P : AssemblyMatrixˣ, ρ ≠ 0 ∧
      (P.inv * N * P.val = jordan31 ρ ∨
        ∃ ν : ℂ, ν ≠ 0 ∧ ν ≠ ρ ∧ P.inv * N * P.val = jordan211 ν ρ) := by
  apply exists_simple_normalForm N hc hz ρ hr
  rintro ⟨q, hq⟩
  apply hs
  rw [hq]
  simp [derivative_mul, derivative_pow]

/-- A multiplicity-one hypothesis includes both the root and simplicity
conditions; it likewise fixes the last simple eigenvalue. -/
theorem exists_simple_normalForm_of_multiplicity (N : AssemblyMatrix)
    (hc : AssemblyCyclic N) (hz : (X : ℂ[X]) ^ 2 ∣ N.charpoly) (ρ : ℂ)
    (hs : N.charpoly.rootMultiplicity ρ = 1) :
    ∃ P : AssemblyMatrixˣ, ρ ≠ 0 ∧
      (P.inv * N * P.val = jordan31 ρ ∨
        ∃ ν : ℂ, ν ≠ 0 ∧ ν ≠ ρ ∧ P.inv * N * P.val = jordan211 ν ρ) := by
  have hr : N.charpoly.IsRoot ρ :=
    (rootMultiplicity_pos N.charpoly_monic.ne_zero).mp (by rw [hs]; exact Nat.zero_lt_one)
  apply exists_simple_normalForm N hc hz ρ hr
  intro hd
  have hle : 2 ≤ N.charpoly.rootMultiplicity ρ :=
    (le_rootMultiplicity_iff N.charpoly_monic.ne_zero).mpr hd
  omega

end Maxrank444.FixedRepeatedNormalForms
