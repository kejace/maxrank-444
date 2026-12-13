module

public import Maxrank444.Closure.C3MomentIntegrality
public import Maxrank444.Closure.C3MomentDivisibility
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

namespace Maxrank444.C3MomentIntegrality
open MvPolynomial

/-- Reduce the fraction before taking the determinant. This keeps the full
    multiplicity at each prime not dividing the norm. -/
theorem reduced_dvd (T B : R) (P : Mat) (ht : T ≠ 0)
    (h : (T • P + B • (1 : Mat)).det = 0) : T ∣ B := by
  obtain ⟨t, b, c, hrel, rfl, rfl⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors T ht B
  have hc : c ≠ 0 := left_ne_zero_of_mul ht
  rw [mul_smul, mul_smul, ← smul_add, Matrix.det_smul] at h
  have hd := dvd_fourth t b P ((mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hc))
  have hrel' : IsRelPrime t (b ^ 4) := (IsRelPrime.pow_right_iff (by decide : 0 < 4)).mpr hrel
  have hu : IsUnit t := hrel'.isUnit_of_dvd hd
  exact mul_dvd_mul_left c hu.dvd

/-- The only possible denominator factors of the moment ratio are norm factors. -/
theorem norm_only (N T B : R) (k : ℕ) (P : Mat) (hn : N ≠ 0) (ht : T ≠ 0)
    (h : ∀ s : Fin 4 → ℂ, eval s N ≠ 0 →
      (eval s T • (eval s).mapMatrix P + (eval s N ^ k * eval s B) • (1 : AssemblyMatrix)).det = 0) :
    T ∣ N ^ k * B := by
  apply reduced_dvd T _ P ht
  apply (mul_eq_zero.mp (show N * (T • P + (N ^ k * B) • (1 : Mat)).det = 0 from ?_)).resolve_left hn
  apply MvPolynomial.funext
  intro s
  rw [map_mul, map_zero]
  by_cases hs : eval s N = 0
  · rw [hs, zero_mul]
  have he : (eval s).mapMatrix (T • P + (N ^ k * B) • (1 : Mat)) =
      eval s T • (eval s).mapMatrix P + (eval s N ^ k * eval s B) • (1 : AssemblyMatrix) := by
    ext i j
    simp [RingHom.mapMatrix_apply, Matrix.one_apply, apply_ite (eval s)]
  rw [RingHom.map_det, he, h s hs, mul_zero]

/-- The reduced determinant identity controls multiplicities away from the norm;
    on norm factors use the explicit pole bound instead. -/
theorem linear_ratio (N T B : R) (k : ℕ) (P : Mat) (hn : N ≠ 0) (ht : T ≠ 0)
    (hT : T.IsHomogeneous 3) (hB : B.IsHomogeneous 4)
    (h : ∀ s : Fin 4 → ℂ, eval s N ≠ 0 →
      (eval s T • (eval s).mapMatrix P + (eval s N ^ k * eval s B) • (1 : AssemblyMatrix)).det = 0)
    (hp : ∀ p : R, Prime p → p ∣ N → ∀ j : ℕ, 1 ≤ j → p ^ j ∣ T → p ^ j ∣ B) :
    ∃ l : (Fin 4 → ℂ) →ₗ[ℂ] ℂ, ∀ s, eval s B = eval s T * l s := by
  have hd := C3MomentDivisibility.dvd_of_pole_control T N B k ht
    (norm_only N T B k P hn ht h) hp
  obtain ⟨_, l, _, _, _, he, _⟩ := C3MomentDivisibility.exists_linear_quotient T B hT hB hd
  exact ⟨l, he⟩

end Maxrank444.C3MomentIntegrality
