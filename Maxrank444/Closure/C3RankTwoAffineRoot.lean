module

public import Maxrank444.Closure.C3LeadingSquare
public import Maxrank444.Closure.C3RankTwoDerivative

/-!
# The affine root in the defective rank-two case

The two-variable homogeneous pencil supplies the persistent root used in
Step 2, §6 of `docs/research/step2_c2c3_proof.md`; see also the rank-two
paragraph of `docs/research/step2_audit.md`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3RankTwoAffineRoot

open Polynomial
open scoped BigOperators

/-- Homogenization of the affine pencil, with coordinates ordered as `(L,T)`. -/
def pencil (L T : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 2) ℂ) :=
  fun i j ↦ MvPolynomial.X 0 * MvPolynomial.C (L i j) +
    MvPolynomial.X 1 * MvPolynomial.C (T i j)

theorem pencil_homogeneous (L T : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) :
    (pencil L T i j).IsHomogeneous 1 := by
  exact ((MvPolynomial.isHomogeneous_X ℂ 0).mul
    (MvPolynomial.isHomogeneous_C _ (L i j))).add
    ((MvPolynomial.isHomogeneous_X ℂ 1).mul
      (MvPolynomial.isHomogeneous_C _ (T i j)))

theorem eval_pencil (L T : Matrix (Fin 4) (Fin 4) ℂ) (u : Fin 2 → ℂ) :
    (MvPolynomial.eval u).mapMatrix (pencil L T) = u 0 • L + u 1 • T := by
  ext i j
  simp [pencil, RingHom.mapMatrix_apply, Matrix.map_apply]

theorem eval_coeff (L T : Matrix (Fin 4) (Fin 4) ℂ) (u : Fin 2 → ℂ) (i : ℕ) :
    MvPolynomial.eval u ((pencil L T).charpoly.coeff i) =
      (u 0 • L + u 1 • T).charpoly.coeff i := by
  rw [← Polynomial.coeff_map, ← Matrix.charpoly_map]
  change (((MvPolynomial.eval u).mapMatrix (pencil L T)).charpoly.coeff i) = _
  rw [eval_pencil]

/-- An affine chart determines a homogeneous polynomial exactly. -/
theorem homogeneous_zero_of_affine_zero (p : MvPolynomial (Fin 2) ℂ) (n : ℕ)
    (hp : p.IsHomogeneous n) (hz : ∀ c : ℂ, MvPolynomial.eval ![c, 1] p = 0) :
    p = 0 := by
  have h : MvPolynomial.X 1 * p = 0 := by
    apply MvPolynomial.funext
    intro u
    simp only [map_mul, MvPolynomial.eval_X, map_zero]
    by_cases hu : u 1 = 0
    · simp [hu]
    · have he : u = u 1 • ![u 0 / u 1, 1] := by
        ext i
        fin_cases i <;> simp [div_eq_mul_inv, mul_left_comm, hu]
      rw [he, hp.eval_smul, hz, mul_zero, mul_zero]
  exact (mul_eq_zero.mp h).resolve_left (MvPolynomial.X_ne_zero 1)

/-- The quotient cubic of the homogenized pencil. -/
def cubic (L T : Matrix (Fin 4) (Fin 4) ℂ) : Cubic (MvPolynomial (Fin 2) ℂ) :=
  Cubic.mk 1 ((pencil L T).charpoly.coeff 3) ((pencil L T).charpoly.coeff 2)
    ((pencil L T).charpoly.coeff 1)

theorem cubic_discr_homogeneous (L T : Matrix (Fin 4) (Fin 4) ℂ) :
    (cubic L T).discr.IsHomogeneous 6 := by
  have ha := C3LeadingSquare.homogeneous_charpoly_coeff
    (pencil L T) (pencil_homogeneous L T) 3 1 (by decide)
  have hb := C3LeadingSquare.homogeneous_charpoly_coeff
    (pencil L T) (pencil_homogeneous L T) 2 2 (by decide)
  have hc := C3LeadingSquare.homogeneous_charpoly_coeff
    (pencil L T) (pencil_homogeneous L T) 1 3 (by decide)
  have h1 : (((pencil L T).charpoly.coeff 3) ^ 2 *
      ((pencil L T).charpoly.coeff 2) ^ 2).IsHomogeneous 6 :=
    (ha.pow 2).mul (hb.pow 2)
  have h2 : (((pencil L T).charpoly.coeff 2) ^ 3).IsHomogeneous 6 := hb.pow 3
  have h3 : (((pencil L T).charpoly.coeff 3) ^ 3 *
      (pencil L T).charpoly.coeff 1).IsHomogeneous 6 := (ha.pow 3).mul hc
  have h4 : (((pencil L T).charpoly.coeff 1) ^ 2).IsHomogeneous 6 := hc.pow 2
  have h5 : ((pencil L T).charpoly.coeff 3 * (pencil L T).charpoly.coeff 2 *
      (pencil L T).charpoly.coeff 1).IsHomogeneous 6 := (ha.mul hb).mul hc
  simpa only [cubic, Cubic.discr, one_pow, mul_one, mul_assoc,
    map_ofNat] using
    (((h1.sub (h2.C_mul 4)).sub (h3.C_mul 4)).sub (h4.C_mul 27)).add (h5.C_mul 18)

theorem pencil_discr_zero (L T : Matrix (Fin 4) (Fin 4) ℂ)
    (hcollision : ∀ c : ℂ, ¬ (T + c • L).charpoly.divX.Separable) :
    (cubic L T).discr = 0 := by
  apply homogeneous_zero_of_affine_zero _ 6 (cubic_discr_homogeneous L T)
  intro c
  have h := C3LeadingSquare.cubic_discr_zero
    ((T + c • L).charpoly.coeff 3) ((T + c • L).charpoly.coeff 2)
    ((T + c • L).charpoly.coeff 1)
    (by rw [← C3LeadingSquare.quotient_as_cubic]; exact hcollision c)
  simpa only [cubic, Cubic.discr, map_sub, map_add, map_mul, map_pow,
    map_one, map_ofNat, eval_coeff, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_smul, add_comm (c • L) T] using h

/-- Extraction is over the entire two-variable polynomial ring. -/
theorem exists_squared_factor (L T : Matrix (Fin 4) (Fin 4) ℂ)
    (hcollision : ∀ c : ℂ, ¬ (T + c • L).charpoly.divX.Separable) :
    ∃ r s : MvPolynomial (Fin 2) ℂ, r.IsHomogeneous 1 ∧ s.IsHomogeneous 1 ∧
      (cubic L T).toPoly = (X - C r) ^ 2 * (X - C s) := by
  exact C3RepeatedRoot.homogeneous_monic_factor _ _ _
    (C3LeadingSquare.homogeneous_charpoly_coeff
      (pencil L T) (pencil_homogeneous L T) 3 1 (by decide))
    (C3LeadingSquare.homogeneous_charpoly_coeff
      (pencil L T) (pencil_homogeneous L T) 2 2 (by decide))
    (pencil_discr_zero L T hcollision)

theorem eval_cubic (L T : Matrix (Fin 4) (Fin 4) ℂ) (u : Fin 2 → ℂ) :
    (cubic L T).toPoly.map (MvPolynomial.eval u) =
      (u 0 • L + u 1 • T).charpoly.divX := by
  rw [C3LeadingSquare.quotient_as_cubic]
  simp only [cubic, Cubic.toPoly, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, Polynomial.map_one,
    map_one, eval_coeff]

/-- Homogeneous linear roots restrict to affine linear functions. -/
theorem eval_linear (r : MvPolynomial (Fin 2) ℂ) (hr : r.IsHomogeneous 1)
    (ε : ℂ) :
    MvPolynomial.eval ![1, ε] r =
      MvPolynomial.eval ![1, 0] r + ε * MvPolynomial.eval ![0, 1] r := by
  have hm : r ∈ Submodule.span ℂ
      (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℂ)) := by
    rw [← MvPolynomial.homogeneousSubmodule_one_eq_span_X]
    exact hr
  clear hr
  induction hm using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨i, rfl⟩ := hp
    fin_cases i <;> simp
  | zero => simp
  | add p q _ _ hp hq =>
    simp only [map_add, hp, hq]
    ring
  | smul c p _ hp =>
    simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, hp]
    ring

/-- At `(1,0)` the quotient has the unique repeated root `τ ≠ 0`. -/
theorem repeated_root_forced (τ r s : ℂ) (hτ : τ ≠ 0)
    (hf : (X : ℂ[X]) * (X - C τ) ^ 2 = (X - C r) ^ 2 * (X - C s)) :
    r = τ := by
  have he := congrArg (Polynomial.eval r) hf
  have hr : r = 0 ∨ r = τ := by
    simpa only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self,
      zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, mul_eq_zero,
      pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0), sub_eq_zero] using he
  rcases hr with hr | hr
  · subst r
    have hc := congrArg (fun p : ℂ[X] ↦ p.coeff 1) hf
    have hz : τ ^ 2 = 0 := by
      simpa [pow_two, Polynomial.mul_coeff_one] using hc
    exact False.elim (hτ (sq_eq_zero_iff.mp hz))
  · exact hr

/-- The rectangular Jordan factorization fixes the leading quotient cubic. -/
theorem factor_quotient
    (U : Matrix (Fin 4) (Fin 2) ℂ) (V : Matrix (Fin 2) (Fin 4) ℂ)
    (τ ν : ℂ) (hVU : V * U = !![τ, ν; 0, τ]) :
    (U * V).charpoly.divX = X * (X - C τ) ^ 2 := by
  have hf := C3RankTwoDerivative.factor_charpoly U V τ ν hVU
  have hx : (X : ℂ[X]) ^ 2 * (X - C τ) ^ 2 = X * (X * (X - C τ) ^ 2) := by
    ring
  ext n
  rw [Polynomial.coeff_divX, hf, hx, Polynomial.coeff_X_mul]

/-- A common nonzero kernel removes the constant characteristic coefficient. -/
theorem charpoly_eq_X_mul_divX (B : Matrix (Fin 4) (Fin 4) ℂ)
    (v : Fin 4 → ℂ) (hv : v ≠ 0) (hB : B.mulVec v = 0) :
    B.charpoly = X * B.charpoly.divX := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hd : B.det = 0 :=
    Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hB
      (mem_nonZeroDivisors_of_ne_zero hi)
  have hc : B.charpoly.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpoly]
    simpa [Matrix.det_neg] using hd
  simpa only [hc, Polynomial.C_0, add_zero] using
    (Polynomial.X_mul_divX_add B.charpoly).symm

/-- The persistent affine root required by the rank-two derivative theorem.
Specialization at `(1,0)` forces its constant term to be the nonzero Jordan
eigenvalue, rather than the forced zero eigenvalue of the quotient cubic. -/
theorem exists_affine_root
    (L T : Matrix (Fin 4) (Fin 4) ℂ)
    (U : Matrix (Fin 4) (Fin 2) ℂ) (V : Matrix (Fin 2) (Fin 4) ℂ)
    (τ ν : ℂ) (hL : L = U * V) (hVU : V * U = !![τ, ν; 0, τ])
    (hτν : τ * ν ≠ 0)
    (hkernel : ∃ v : Fin 4 → ℂ, v ≠ 0 ∧ L.mulVec v = 0 ∧ T.mulVec v = 0)
    (hcollision : ∀ c : ℂ, ¬ (T + c • L).charpoly.divX.Separable) :
    ∃ ρ : ℂ, ∀ ε : ℂ, (L + ε • T).charpoly.IsRoot (τ + ε * ρ) := by
  obtain ⟨r, s, hr, _, hf⟩ := exists_squared_factor L T hcollision
  have hspec (u : Fin 2 → ℂ) :
      (u 0 • L + u 1 • T).charpoly.divX =
        (X - C (MvPolynomial.eval u r)) ^ 2 *
          (X - C (MvPolynomial.eval u s)) := by
    have h := C3RepeatedRoot.specialize_factor (cubic L T) r s hf u
    rwa [eval_cubic] at h
  have hbase := hspec ![1, 0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    one_smul, zero_smul, add_zero] at hbase
  rw [hL, factor_quotient U V τ ν hVU] at hbase
  have hr0 : MvPolynomial.eval ![1, 0] r = τ :=
    repeated_root_forced τ _ _ (mul_ne_zero_iff.mp hτν).1 hbase
  refine ⟨MvPolynomial.eval ![0, 1] r, ?_⟩
  intro ε
  have hε := hspec ![1, ε]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    one_smul] at hε
  rw [eval_linear r hr ε, hr0] at hε
  obtain ⟨v, hv, hLv, hTv⟩ := hkernel
  have hkv : (L + ε • T).mulVec v = 0 := by
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, hLv, hTv, smul_zero, add_zero]
  rw [Polynomial.IsRoot, charpoly_eq_X_mul_divX _ v hv hkv, hε]
  simp

/-- Collision of every quotient cubic forces the derivative pairing to vanish,
with the affine root hypothesis discharged by `exists_affine_root`. -/
theorem complex_pairing_zero
    (L T : Matrix (Fin 4) (Fin 4) ℂ)
    (U : Matrix (Fin 4) (Fin 2) ℂ) (V : Matrix (Fin 2) (Fin 4) ℂ)
    (τ ν : ℂ) (hL : L = U * V) (hVU : V * U = !![τ, ν; 0, τ])
    (hτν : τ * ν ≠ 0)
    (hkernel : ∃ v : Fin 4 → ℂ, v ≠ 0 ∧ L.mulVec v = 0 ∧ T.mulVec v = 0)
    (hcollision : ∀ c : ℂ, ¬ (T + c • L).charpoly.divX.Separable) :
    V 1 ⬝ᵥ T.mulVec (fun a ↦ U a 0) = 0 := by
  obtain ⟨ρ, hroot⟩ := exists_affine_root L T U V τ ν hL hVU hτν hkernel hcollision
  exact C3RankTwoDerivative.complex_persistent_root_pairing_zero
    L T U V τ ν ρ hL hVU (mul_ne_zero_iff.mp hτν).1 (mul_ne_zero_iff.mp hτν).2 hroot

end Maxrank444.C3RankTwoAffineRoot
