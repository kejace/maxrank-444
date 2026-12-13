module

public import Maxrank444.Closure.MovingLiftRows
public import Maxrank444.Closure.MovingLiftColumns

/-!
# Normalized rows at a moving simple root

The cyclic characteristic algebra supplies the simple-root pairing and a
repeated-root eigenvector in the recorded eigen-hyperplane. The slice
inclusions are the existing moving row and column lifts.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.MovingSimpleRows

open MovingQuotient Polynomial
open scoped BigOperators

/-- A character of a polynomial quotient is evaluation at its selected root. -/
theorem character_mk (m : ℂ[X]) (χ : AdjoinRoot m →ₐ[ℂ] ℂ) (p : ℂ[X]) :
    χ (AdjoinRoot.mk m p) = p.eval (χ (AdjoinRoot.root m)) := by
  exact (congrArg χ (AdjoinRoot.aeval_eq p).symm).trans
    ((Polynomial.aeval_algHom_apply χ (AdjoinRoot.root m) p).symm.trans
      (by simp [Polynomial.aeval_def]))

/-- At a simple root, evaluation detects every nonzero eigenclass in the
cyclic characteristic algebra. This is polynomial cancellation, including
when the other roots are multiple. -/
theorem simple_root_evaluation_ne_zero (m q p : ℂ[X]) (ν : ℂ)
    (hm : m = (X - Polynomial.C ν) * q)
    (hsimple : m.derivative.eval ν ≠ 0)
    (heigen : m ∣ (X - Polynomial.C ν) * p) (hne : ¬ m ∣ p) :
    p.eval ν ≠ 0 := by
  exact fun hz ↦
    let hq : q.eval ν ≠ 0 := fun hq ↦ hsimple (by
      simpa only [hm, Polynomial.derivative_mul, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        sub_self, zero_mul, add_zero, one_mul] using hq)
    let ⟨s, hs⟩ := (mul_dvd_mul_iff_left (X_sub_C_ne_zero ν)).mp (hm ▸ heigen)
    let hs0 : s.eval ν = 0 := (mul_eq_zero.mp
      (show q.eval ν * s.eval ν = 0 from by simpa only [hs, Polynomial.eval_mul] using hz)).resolve_left hq
    let ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hs0
    hne ⟨r, by simp only [hs, hr, hm, mul_left_comm, mul_assoc]⟩

/-- A simple characteristic root pairs nontrivially with its actual
nonzero eigenclass, for any character selecting that root. -/
theorem character_ne_zero_on_eigenclass (m : ℂ[X])
    (χ : AdjoinRoot m →ₐ[ℂ] ℂ) (v : AdjoinRoot m) (hne : v ≠ 0)
    (heigen : AdjoinRoot.root m * v = χ (AdjoinRoot.root m) • v)
    (hsimple : m.derivative.eval (χ (AdjoinRoot.root m)) ≠ 0) : χ v ≠ 0 := by
  exact
    let ν := χ (AdjoinRoot.root m)
    let hmroot : m.IsRoot ν := by
      simpa only [Polynomial.IsRoot, ν, AdjoinRoot.mk_self, map_zero] using
        (character_mk m χ m).symm
    let ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hmroot
    let ⟨p, hp⟩ := AdjoinRoot.mk_surjective v
    let he : AdjoinRoot.mk m ((X - Polynomial.C ν) * p) = 0 := by
      simp only [map_mul, map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
        ← AdjoinRoot.algebraMap_eq, sub_mul, ← Algebra.smul_def, hp,
        heigen, ν, sub_self]
    let hn : ¬ m ∣ p := fun hd ↦ hne (hp.symm.trans (AdjoinRoot.mk_eq_zero.mpr hd))
    fun hz ↦ simple_root_evaluation_ne_zero m q p ν hq hsimple
      (AdjoinRoot.mk_eq_zero.mp he) hn
      ((character_mk m χ p).symm.trans ((congrArg χ hp).trans hz))

/-- Rescaling the distinguished row preserves its two-row slice inclusion. -/
theorem rescale_row_mem_span (l r : AssemblyVector) (A : AssemblyMatrix) (s : ℂ)
    (h : Matrix.vecMul l A ∈ Submodule.span ℂ {l, r}) :
    Matrix.vecMul (s • l) A ∈ Submodule.span ℂ {s • l, r} := by
  exact
    let ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp h
    Submodule.mem_span_pair.mpr ⟨a, s * b, by
      simpa only [Matrix.smul_vecMul, smul_add, smul_smul, mul_comm] using
        congrArg (fun v : AssemblyVector ↦ s • v) hab⟩

/-- The cofactor of a selected linear factor is a right eigenclass. -/
theorem cofactor_eigenclass (θ : ℂ) (q : ℂ[X]) :
    AdjoinRoot.root ((X - Polynomial.C θ) * q) *
      AdjoinRoot.mk ((X - Polynomial.C θ) * q) q =
        θ • AdjoinRoot.mk ((X - Polynomial.C θ) * q) q := by
  exact
    let m := (X - Polynomial.C θ) * q
    let h : AdjoinRoot.mk m ((X - Polynomial.C θ) * q) = 0 := AdjoinRoot.mk_self
    sub_eq_zero.mp (by
      simpa only [map_mul, map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
        sub_mul, ← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def] using h)

section Model

variable {T : Tensor3 ℂ 4 4 4} {c : AssemblyVector} {ω : AssemblyMatrix}
  {D : Step3RestrictedData T c ω} (C : RestrictedModel D) (S : MovingCharacter C)

/-- The row and column constructed from the same moving character pair
nontrivially at a simple root of the actual characteristic polynomial. -/
theorem eigenrow_pairing_ne_zero
    (hsimple : (assemblyCombination T c).charpoly.derivative.eval
      (MovingLiftColumns.eigenvalue S) ≠ 0) :
    MovingLiftRows.eigenrow C S ⬝ᵥ MovingLiftColumns.vector S ≠ 0 := by
  exact ne_of_eq_of_ne (MovingLiftRows.eigenrow_dot C S _)
    (character_ne_zero_on_eigenclass _ (MovingLiftRows.ambientCharacter C S)
      (C.e (MovingLiftColumns.vector S))
      (fun hz ↦ (MovingLiftColumns.vector_spec S).1
        (C.e.injective (hz.trans (map_zero _).symm)))
      ((C.intertwines _).symm.trans
        ((congrArg C.e (MovingLiftColumns.vector_spec S).2).trans
          (C.e.map_smul _ _)))
      (by simpa only [C.modulus_eq_charpoly, MovingLiftRows.ambientCharacter,
        AlgHom.comp_apply, MovingLiftColumns.eigenvalue] using hsimple))

/-- Normalize the actual moving eigenrow against the actual lifted column. -/
def normalizedRow : AssemblyVector :=
  (MovingLiftRows.eigenrow C S ⬝ᵥ MovingLiftColumns.vector S)⁻¹ •
    MovingLiftRows.eigenrow C S

/-- Normalization retains the eigenrow equation and every slice inclusion. -/
theorem normalizedRow_spec (hT : T 0 = 1)
    (hsimple : (assemblyCombination T c).charpoly.derivative.eval
      (MovingLiftColumns.eigenvalue S) ≠ 0)
    (hdistinct : MovingLiftColumns.eigenvalue S ≠ D.θ) :
    normalizedRow C S ⬝ᵥ MovingLiftColumns.vector S = 1 ∧
      Matrix.vecMul (normalizedRow C S) (assemblyCombination T c) =
        MovingLiftColumns.eigenvalue S • normalizedRow C S ∧
      ∀ w, Matrix.vecMul (normalizedRow C S) (assemblyCombination T w) ∈
        Submodule.span ℂ {normalizedRow C S, D.ρ} := by
  exact ⟨by simp only [normalizedRow, smul_dotProduct, smul_eq_mul,
      inv_mul_cancel₀ (eigenrow_pairing_ne_zero C S hsimple)],
    by simp only [normalizedRow, Matrix.smul_vecMul, MovingLiftRows.eigenrow_eigen,
      MovingLiftRows.ν, MovingLiftColumns.eigenvalue, smul_smul, mul_comm],
    fun w ↦ rescale_row_mem_span _ _ _ _ (MovingLiftRows.row_mem_span_all C S hT hdistinct w)⟩

/-- At the recorded root, the cubic cofactor evaluates to the derivative
of the actual characteristic polynomial. -/
theorem cofactor_evaluation :
    C.q.eval D.θ = (assemblyCombination T c).charpoly.derivative.eval D.θ := by
  exact (by simpa [Polynomial.derivative_mul] using
    congrArg (fun p : ℂ[X] ↦ p.derivative.eval D.θ) C.modulus_eq_charpoly)

/-- The degree-three cofactor, pulled back to the original four coordinates. -/
def repeatedVector : AssemblyVector :=
  C.e.symm (AdjoinRoot.mk ((X - Polynomial.C D.θ) * C.q) C.q)

/-- At a multiple recorded root, the cofactor supplies a nonzero right
eigenvector annihilated by the recorded left eigenrow. -/
theorem repeatedVector_spec
    (hmultiple : (assemblyCombination T c).charpoly.derivative.eval D.θ = 0) :
    repeatedVector C ≠ 0 ∧
      (assemblyCombination T c).mulVec (repeatedVector C) = D.θ • repeatedVector C ∧
      D.ρ ⬝ᵥ repeatedVector C = 0 := by
  exact
    let hn := AdjoinRoot.mk_ne_zero_of_natDegree_lt
      ((monic_X_sub_C D.θ).mul C.monic) C.monic.ne_zero
      (by simpa only [C.degree, C.modulus_eq_charpoly, Matrix.charpoly_natDegree_eq_dim,
        Fintype.card_fin] using (show 3 < 4 by decide))
    ⟨fun hz ↦ hn (C.e.symm.injective (hz.trans (map_zero _).symm)),
      C.e.injective (by simpa only [C.intertwines, repeatedVector,
        C.e.apply_symm_apply, map_smul] using cofactor_eigenclass D.θ C.q),
      (eigenFunctional_polynomial _ D.θ
        ((dotProductBilin ℂ ℂ D.ρ).comp C.e.symm.toLinearMap)
        (restricted_eigenFunctional D _ C.e C.intertwines).2 C.q).trans
          (by simp only [cofactor_evaluation C, hmultiple, zero_mul])⟩

/-- The moving simple-root interface in the original coordinates.

The supplied model already contains the cyclic coordinates. Simplicity and
multiplicity refer to the actual characteristic polynomial, and the column
in the normalization and slice conclusions is exactly `vector S`.
-/
theorem exists_normalized_row_and_repeated_vector (hT : AssemblyStanding T)
    (hsimple : (assemblyCombination T c).charpoly.derivative.eval
      (MovingLiftColumns.eigenvalue S) ≠ 0)
    (hdistinct : D.θ ≠ MovingLiftColumns.eigenvalue S)
    (hmultiple : (assemblyCombination T c).charpoly.derivative.eval D.θ = 0) :
    ∃ l eθ : AssemblyVector,
      l ≠ 0 ∧
      Matrix.vecMul l (assemblyCombination T c) = MovingLiftColumns.eigenvalue S • l ∧
      l ⬝ᵥ MovingLiftColumns.vector S = 1 ∧
      eθ ≠ 0 ∧ (assemblyCombination T c).mulVec eθ = D.θ • eθ ∧
      D.ρ ⬝ᵥ eθ = 0 ∧
      ∀ w, Matrix.vecMul l (assemblyCombination T w) ∈ Submodule.span ℂ {l, D.ρ} ∧
        (assemblyCombination T w).mulVec (MovingLiftColumns.vector S) ∈
          Submodule.span ℂ {MovingLiftColumns.vector S, eθ} := by
  exact
    let hl := normalizedRow_spec C S hT.1 hsimple hdistinct.symm
    let he := repeatedVector_spec C hmultiple
    ⟨normalizedRow C S, repeatedVector C,
      fun hz ↦ zero_ne_one (by simpa only [hz, zero_dotProduct] using hl.1),
      hl.2.1, hl.1, he.1, he.2.1, he.2.2,
      fun w ↦ ⟨hl.2.2 w, MovingLiftColumns.distinct_root_column S hT.1 hdistinct.symm
        (repeatedVector C) he.1 he.2.1 w⟩⟩

end Model

end Maxrank444.MovingSimpleRows
