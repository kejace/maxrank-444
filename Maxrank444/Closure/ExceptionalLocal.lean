module

public import Maxrank444.Closure.HyperplanePairReduction
public import Maxrank444.Closure.FixedRepeatedBlocks
public import Maxrank444.Closure.FixedQuadratic
public import Maxrank444.Closure.DeterminantForms
public import Maxrank444.Closure.DeterminantRepeated

/-!
# Exceptional hyperplanes at a leading repeated Jordan block

Local exclusion tests for §2.3 of `docs/research/step1_omega_pfaffian.md`.
The exceptional row is the last coordinate of the leading block.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step1Closure.ExceptionalLocal

open scoped BigOperators Matrix
open Polynomial
open HyperplanePairReduction

@[elab_as_elim]
private lemma fin3_rec {motive : Fin 3 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2) :
    ∀ i, motive i := by
  rintro ⟨_ | _ | _ | n, hn⟩; exacts [h0, h1, h2, by omega]

@[elab_as_elim]
private lemma fin4_rec {motive : Fin 4 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2)
    (h3 : motive 3) : ∀ i, motive i := by
  rintro ⟨_ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, by omega]

/-- Exceptional containment implies every coordinate restriction test on the
specified eigen-hyperplane, including tests using singular symmetrizers. -/
theorem restriction_of_exceptional (M A : AssemblyMatrix) (r : Fin 4)
    (E : Matrix (Fin 4) (Fin 3) ℂ) (hE : ∀ j, E r j = 0)
    (hA : A ∈ exceptionalSpace M (Pi.single r 1)) :
    ∀ σ, Step3Symmetrizer M σ → step3Restriction E σ A = 0 := by
  intro σ hσ
  have hz (i j : Fin 3) :
      (E.transpose * assemblySkewFor σ A * E) i j = 0 := by
    rw [Matrix.mul_assoc]
    change E.col i ⬝ᵥ (assemblySkewFor σ A).mulVec (E.col j) = 0
    exact hA σ hσ.1 hσ.2 _ (by simpa using hE i) _ (by simpa using hE j)
  ext i
  cases i using fin3_rec <;> exact hz _ _

/-- A common right eigenline gives a forbidden column-mode slice. -/
theorem no_common_right (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (e : AssemblyVector) (he : e ≠ 0)
    (h : ∀ a, ∃ d : ℂ, (assemblyCombination T a).mulVec e = d • e) : False := by
  have hs (k : Fin 4) : ∃ d : ℂ, (T k).mulVec e = d • e := by
    simpa [assemblyCombination, Pi.single_apply] using h (Pi.single k 1)
  choose d hd using hs
  apply hT.2.1
  refine ⟨2, e, he, ?_⟩
  have hm : assemblyCombination (assemblyView 2 T) e = Matrix.vecMulVec e d := by
    ext i k
    simpa [assemblyCombination, assemblyView, modeB, Matrix.vecMulVec,
      Matrix.mulVec, dotProduct, mul_comm] using congrFun (hd k) i
  rw [hm]
  exact Matrix.rank_vecMulVec_le e d

/-- The nilpotent model has no nonzero characteristic root. -/
theorem charpoly_j4 : step3J4.charpoly = (X : Polynomial ℂ) ^ 4 := by
  change Matrix.det (Matrix.charmatrix _) = _
  norm_num [step3J4, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- A repeated linear determinant factor is centered on the leading J4 block. -/
theorem repeated_center_j4 (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (c : AssemblyVector) (hM : assemblyCombination T c = step3J4) : ell c = 0 := by
  have h := (FixedRepeated.repeated_root T hT ell hf c).1
  rw [hM, charpoly_j4] at h
  simpa using h

/-- Under a repeated linear factor, exceptional containment at J4 preserves
both the first column line and the last row line, for every slice combination. -/
theorem eigenlines_j4_of_repeated (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (c : AssemblyVector) (hM : assemblyCombination T c = step3J4)
    (hspace : ∀ a, assemblyCombination T a ∈ exceptionalSpace step3J4 (Pi.single 3 1)) :
    ∀ a, ∃ dR dL : ℂ,
      (assemblyCombination T a).mulVec (Pi.single 0 1) = dR • Pi.single 0 1 ∧
        Matrix.vecMul (Pi.single 3 1) (assemblyCombination T a) = dL • Pi.single 3 1 := by
  intro a
  apply FixedRepeated.j4_fixed_eigenlines T hT ell hf c a
    (repeated_center_j4 T hT ell hf c hM) hM
  exact restriction_of_exceptional _ _ 3 step3J4Hyperplane
    (by intro j; cases j using fin3_rec <;> rfl) (hspace a)

/-- The repeated-linear branch of exceptional containment at J4 is impossible. -/
theorem not_contained_j4_of_repeated (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (c : AssemblyVector) (hM : assemblyCombination T c = step3J4) :
    ¬ ∀ a, assemblyCombination T a ∈ exceptionalSpace step3J4 (Pi.single 3 1) := by
  intro hspace
  apply no_common_right T hT (Pi.single 0 1) (by simp)
  intro a
  obtain ⟨dR, dL, hR, hL⟩ := eigenlines_j4_of_repeated T hT.1 ell hf c hM hspace a
  exact ⟨dR, hR⟩

/-- A quadratic determinant square specializes to a characteristic-polynomial
square at every member, including nongeneric members. -/
theorem charpoly_isSquare (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (Q : AssemblyMatrix) (hQ : Step3Quadratic T Q) (c : AssemblyVector) :
    IsSquare (assemblyCombination T c).charpoly := by
  have h := FixedQuadratic.determinant_pencil_square T Q hQ (-c) (Pi.single 0 1)
  have he : FixedQuadratic.pencil (assemblyCombination T (-c))
      (assemblyCombination T (Pi.single 0 1)) =
      Matrix.charmatrix (assemblyCombination T c) := by
    rw [FixedRepeated.identity_combination T hT]
    ext i j
    simp [FixedQuadratic.pencil, assemblyCombination, Matrix.charmatrix,
      Matrix.scalar, Matrix.one_apply, Matrix.diagonal_apply, Finset.sum_neg_distrib]
    ring
  rwa [he] at h

/-- Every root of a square polynomial also annihilates its first derivative. -/
theorem square_derivative_root (p : Polynomial ℂ) (hp : IsSquare p)
    (z : ℂ) (hz : p.eval z = 0) : p.derivative.eval z = 0 := by
  obtain ⟨q, rfl⟩ := hp
  have hq : q.eval z = 0 := mul_self_eq_zero.mp (by simpa using hz)
  simp [Polynomial.derivative_mul, hq]

/-- Scalar translation of the nilpotent length-four block. -/
theorem determinant_j4_scalar (z : ℂ) :
    (step3J4 + z • (1 : AssemblyMatrix)).det = z ^ 4 := by
  norm_num [step3J4, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove,
    Matrix.one_apply]
  ring

/-- Extract the initial coefficient after any positive ramification. -/
theorem constant_of_power_vanishing (q : Polynomial ℂ) (n : ℕ)
    (h : ∀ s : ℂ, s ^ n * q.eval s = 0) : q.eval 0 = 0 := by
  have hp : X ^ n * q = 0 := by
    apply Polynomial.funext
    intro s
    simpa only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_zero] using h s
  have hq : q = 0 := (mul_eq_zero.mp hp).resolve_left (pow_ne_zero n X_ne_zero)
  simp [hq]

/-- The square root of the determinant has order at least two at J4 in
the identity direction. This is an exact coefficient calculation. -/
theorem quadratic_center_j4 (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (Q : AssemblyMatrix) (hQ : Step3Quadratic T Q)
    (c : AssemblyVector) (hM : assemblyCombination T c = step3J4) :
    c ⬝ᵥ Q.mulVec c = 0 ∧
      c ⬝ᵥ Q.mulVec (Pi.single 0 1) + (Pi.single 0 1) ⬝ᵥ Q.mulVec c = 0 ∧
      ((Pi.single 0 1) ⬝ᵥ Q.mulVec (Pi.single 0 1)) ^ 2 = 1 := by
  let e : AssemblyVector := Pi.single 0 1
  have h0 : c ⬝ᵥ Q.mulVec c = 0 := by
    have hd := hQ.2.2 c
    rw [hM] at hd
    have hz : step3J4.det = 0 := by simpa using determinant_j4_scalar 0
    rw [hz] at hd
    exact sq_eq_zero_iff.mp hd.symm
  have hI : (e ⬝ᵥ Q.mulVec e) ^ 2 = 1 := by
    simpa only [e, FixedRepeated.identity_combination T hT, Matrix.det_one]
      using (hQ.2.2 e).symm
  refine ⟨h0, ?_, hI⟩
  let b := c ⬝ᵥ Q.mulVec e + e ⬝ᵥ Q.mulVec c
  let H := e ⬝ᵥ Q.mulVec e
  let q : Polynomial ℂ := X ^ 2 - (C b + X * C H) ^ 2
  have he (t : ℂ) : t ^ 2 * q.eval t = 0 := by
    have hd := hQ.2.2 (c + t • e)
    have hm : assemblyCombination T (c + t • e) = step3J4 + t • 1 := by
      simpa only [one_smul, hM,
        show assemblyCombination T e = 1 from FixedRepeated.identity_combination T hT]
        using FixedQuadratic.combination_add_smul T c e 1 t
    rw [hm, determinant_j4_scalar, FixedQuadratic.quadratic_line, h0] at hd
    simp only [q, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    dsimp only [b, H]
    linear_combination hd
  have hb := FixedRepeated.constant_of_double_vanishing q he
  have hb0 : b = 0 := by simpa [q] using hb
  exact hb0

/-- Comparing the ramified quartic with a quadratic square kills the local
backward shift. No analytic root lifting or numerical calculation is used. -/
theorem j4_backwardShift_of_quadratic (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (Q : AssemblyMatrix) (hQ : Step3Quadratic T Q)
    (c a : AssemblyVector) (hM : assemblyCombination T c = step3J4)
    (v : AssemblyVector) (w : Fin 3 → ℂ) (h₀ h₁ k : ℂ)
    (hA : assemblyCombination T a = step3J4FixedFamily v w h₀ h₁ k) : k = 0 := by
  let e : AssemblyVector := Pi.single 0 1
  obtain ⟨hc, hec, hI⟩ := quadratic_center_j4 T hT Q hQ c hM
  let K := c ⬝ᵥ Q.mulVec a + a ⬝ᵥ Q.mulVec c
  let B := a ⬝ᵥ Q.mulVec e + e ⬝ᵥ Q.mulVec a
  let L := a ⬝ᵥ Q.mulVec a
  let H := e ⬝ᵥ Q.mulVec e
  have hquartic (y : ℂ) : y ^ 4 - 3 * k * y ^ 2 + k ^ 2 = (K + y ^ 2 * H) ^ 2 := by
    let V : Polynomial ℂ := C (v 0) * X - C y
    let Y : Polynomial ℂ := C h₀ * X - C y
    let W : Polynomial ℂ := C (w 2) * X - C y
    let U : Polynomial ℂ := 1 + C (v 1) * X ^ 2
    let S : Polynomial ℂ := 1 + C h₁ * X ^ 2
    let Z : Polynomial ℂ := 1 + C (w 1) * X ^ 2
    let D : Polynomial ℂ :=
      V * Y ^ 2 * W - V * Y * Z * C k - V * S * C k * W +
        X ^ 3 * V * C (w 0) * C k ^ 2 - U * C k * Y * W + U * Z * C k ^ 2 +
        X ^ 3 * C (v 2) * C k ^ 2 * W - X ^ 4 * C (v 3) * C k ^ 3
    let R : Polynomial ℂ := C K + X ^ 2 * C L - X * C (y * B) + C (y ^ 2 * H)
    have hform (s : ℂ) :
        (c + s ^ 2 • a - (s * y) • e) ⬝ᵥ
          Q.mulVec (c + s ^ 2 • a - (s * y) • e) = s ^ 2 * R.eval s := by
      simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul,
        sub_dotProduct, add_dotProduct, smul_dotProduct, dotProduct_sub,
        dotProduct_add, dotProduct_smul, smul_eq_mul, R,
        Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
      dsimp only [K, B, L, H]
      linear_combination hc - (s * y) * hec
    have hdet (s : ℂ) : s ^ 4 * (D - R ^ 2).eval s = 0 := by
      have hd := hQ.2.2 (c + s ^ 2 • a - (s * y) • e)
      have hcomb : assemblyCombination T (c + s ^ 2 • a - (s * y) • e) =
          step3J4 + s ^ 2 • step3J4FixedFamily v w h₀ h₁ k - (s * y) • 1 := by
        change HyperplanePersistence.combinationLinear T _ = _
        rw [map_sub, map_add, map_smul, map_smul]
        change assemblyCombination T c + s ^ 2 • assemblyCombination T a -
          (s * y) • assemblyCombination T e = _
        rw [hM, hA, show assemblyCombination T e = 1 from
          FixedRepeated.identity_combination T hT]
      have hm : step3J4 + s ^ 2 • step3J4FixedFamily v w h₀ h₁ k - (s * y) • 1 =
          !![s * (v 0 * s - y), 1 + v 1 * s ^ 2, v 2 * s ^ 2, v 3 * s ^ 2;
            k * s ^ 2, s * (h₀ * s - y), 1 + h₁ * s ^ 2, w 0 * s ^ 2;
            0, k * s ^ 2, s * (h₀ * s - y), 1 + w 1 * s ^ 2;
            0, 0, k * s ^ 2, s * (w 2 * s - y)] := by
        ext i j
        cases i using fin4_rec <;> cases j using fin4_rec <;>
          simp [step3J4, step3J4FixedFamily] <;> ring
      rw [hcomb, hm, FixedRepeated.hessenberg_det, hform] at hd
      simp only [D, V, Y, W, U, S, Z, R, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_one] at hd ⊢
      linear_combination hd
    have hz := constant_of_power_vanishing (D - R ^ 2) 4 hdet
    simp only [D, V, Y, W, U, S, Z, R, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one] at hz
    linear_combination hz
  have h0 : k ^ 2 = K ^ 2 := by simpa using hquartic 0
  have h1 : 3 * k + 2 * H * K = 0 := by
    have hh := hquartic 1
    linear_combination -hh + h0 - hI
  have hk : 5 * k ^ 2 = 0 := by
    linear_combination (3 * k - 2 * H * K) * h1 - 4 * h0 + 4 * K ^ 2 * hI
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hk).resolve_left (by norm_num))

/-- Quadratic-square persistence also preserves both J4 eigenlines. -/
theorem eigenlines_j4_of_quadratic (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (Q : AssemblyMatrix) (hQ : Step3Quadratic T Q)
    (c : AssemblyVector) (hM : assemblyCombination T c = step3J4)
    (hspace : ∀ a, assemblyCombination T a ∈ exceptionalSpace step3J4 (Pi.single 3 1)) :
    ∀ a, ∃ dR dL : ℂ,
      (assemblyCombination T a).mulVec (Pi.single 0 1) = dR • Pi.single 0 1 ∧
        Matrix.vecMul (Pi.single 3 1) (assemblyCombination T a) = dL • Pi.single 3 1 := by
  intro a
  have hr := restriction_of_exceptional _ _ 3 step3J4Hyperplane
    (by intro j; cases j using fin3_rec <;> rfl) (hspace a)
  obtain ⟨v, w, h₀, h₁, k, hA⟩ := (step3J4_fixed_family_iff _).mp hr
  have hk := j4_backwardShift_of_quadratic T hT Q hQ c a hM v w h₀ h₁ k hA
  refine ⟨v 0, w 2, ?_, ?_⟩
  · rw [hA, hk]
    ext i
    cases i using fin4_rec <;> simp [step3J4FixedFamily, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · rw [hA, hk]
    ext i
    cases i using fin4_rec <;> simp [step3J4FixedFamily, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]

/-- No exceptional hyperplane at the last row of J4 can contain the entire
normalized standing slice space. Both determinant alternatives are covered. -/
theorem not_contained_j4 (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (c : AssemblyVector) (hM : assemblyCombination T c = step3J4) :
    ¬ ∀ a, assemblyCombination T a ∈ exceptionalSpace step3J4 (Pi.single 3 1) := by
  intro hspace
  rcases DeterminantForms.determinant_cases_of_repeated_factor T hT.1
    (DeterminantRepeated.exists_repeated_irreducible T hT) with ⟨ell, hf⟩ | ⟨Q, hQ⟩
  · exact not_contained_j4_of_repeated T hT ell hf c hM hspace
  · apply no_common_right T hT (Pi.single 0 1) (by simp)
    intro a
    obtain ⟨dR, dL, hR, hL⟩ := eigenlines_j4_of_quadratic T hT.1 Q hQ c hM hspace a
    exact ⟨dR, hR⟩

/-- Characteristic polynomial of the triple block and its distinct simple root. -/
theorem charpoly31 (θ : ℂ) :
    (FixedRepeatedBlocks.jordan31 θ).charpoly = X ^ 3 * (X - C θ) := by
  change Matrix.det (Matrix.charmatrix _) = _
  norm_num [FixedRepeatedBlocks.jordan31, Matrix.det_succ_row_zero,
    Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- Characteristic polynomial of the double block and two simple roots. -/
theorem charpoly211 (ν θ : ℂ) :
    (FixedRepeatedBlocks.jordan211 ν θ).charpoly = X ^ 2 * (X - C ν) * (X - C θ) := by
  change Matrix.det (Matrix.charmatrix _) = _
  norm_num [FixedRepeatedBlocks.jordan211, Matrix.det_succ_row_zero,
    Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- The selected repeated factor cannot be centered at the simple 31 root. -/
theorem repeated_center31 (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (c : AssemblyVector) (θ : ℂ) (hθ : θ ≠ 0)
    (hM : assemblyCombination T c = FixedRepeatedBlocks.jordan31 θ) : ell c = 0 := by
  obtain ⟨hr, hd⟩ := FixedRepeated.repeated_root T hT ell hf c
  rw [hM, charpoly31] at hr hd
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_sub, Polynomial.eval_C] at hr
  by_contra hn
  have he : ell c = θ := sub_eq_zero.mp
    ((mul_eq_zero.mp hr).resolve_left (pow_ne_zero 3 hn))
  have hz : θ ^ 3 = 0 := by
    simpa [he, Polynomial.derivative_mul, Polynomial.derivative_pow] using hd
  exact (pow_ne_zero 3 hθ) hz

/-- Distinct nonzero simple roots cannot be selected by a repeated 211 factor. -/
theorem repeated_center211 (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (c : AssemblyVector) (ν θ : ℂ) (hν : ν ≠ 0) (hθ : θ ≠ 0) (hne : ν ≠ θ)
    (hM : assemblyCombination T c = FixedRepeatedBlocks.jordan211 ν θ) : ell c = 0 := by
  obtain ⟨hr, hd⟩ := FixedRepeated.repeated_root T hT ell hf c
  rw [hM, charpoly211] at hr hd
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_sub, Polynomial.eval_C] at hr
  by_contra hn
  rcases mul_eq_zero.mp hr with hr | hr
  · have he : ell c = ν := sub_eq_zero.mp
      ((mul_eq_zero.mp hr).resolve_left (pow_ne_zero 2 hn))
    have hz : ν ^ 2 * (ν - θ) = 0 := by
      simpa [he, Polynomial.derivative_mul, Polynomial.derivative_pow] using hd
    exact (mul_ne_zero (pow_ne_zero 2 hν) (sub_ne_zero.mpr hne)) hz
  · have he : ell c = θ := sub_eq_zero.mp hr
    have hz : θ ^ 2 * (θ - ν) = 0 := by
      simpa [he, Polynomial.derivative_mul, Polynomial.derivative_pow] using hd
    exact (mul_ne_zero (pow_ne_zero 2 hθ) (sub_ne_zero.mpr (Ne.symm hne))) hz

/-- The simple 31 root excludes a characteristic-polynomial square. -/
theorem not_quadratic31 (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (c : AssemblyVector) (θ : ℂ) (hθ : θ ≠ 0)
    (hM : assemblyCombination T c = FixedRepeatedBlocks.jordan31 θ)
    (Q : AssemblyMatrix) : ¬ Step3Quadratic T Q := by
  intro hQ
  have hs := charpoly_isSquare T hT Q hQ c
  rw [hM, charpoly31] at hs
  have hd := square_derivative_root _ hs θ (by simp)
  have hz : θ ^ 3 = 0 := by
    simpa [Polynomial.derivative_mul, Polynomial.derivative_pow] using hd
  exact (pow_ne_zero 3 hθ) hz

/-- Either distinct simple 211 root excludes a characteristic-polynomial square. -/
theorem not_quadratic211 (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (c : AssemblyVector) (ν θ : ℂ) (hν : ν ≠ 0) (hne : ν ≠ θ)
    (hM : assemblyCombination T c = FixedRepeatedBlocks.jordan211 ν θ)
    (Q : AssemblyMatrix) : ¬ Step3Quadratic T Q := by
  intro hQ
  have hs := charpoly_isSquare T hT Q hQ c
  rw [hM, charpoly211] at hs
  have hd := square_derivative_root _ hs ν (by simp)
  have hz : ν ^ 2 * (ν - θ) = 0 := by
    simpa [Polynomial.derivative_mul, Polynomial.derivative_pow] using hd
  exact (mul_ne_zero (pow_ne_zero 2 hν) (sub_ne_zero.mpr hne)) hz

/-- Exceptional containment at the leading triple block contradicts the
standing common-eigenline exclusion. -/
theorem not_contained31 (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (c : AssemblyVector) (θ : ℂ) (hθ : θ ≠ 0)
    (hM : assemblyCombination T c = FixedRepeatedBlocks.jordan31 θ) :
    ¬ ∀ a, assemblyCombination T a ∈
      exceptionalSpace (FixedRepeatedBlocks.jordan31 θ) (Pi.single 2 1) := by
  intro hspace
  rcases DeterminantForms.determinant_cases_of_repeated_factor T hT.1
    (DeterminantRepeated.exists_repeated_irreducible T hT) with ⟨ell, hf⟩ | ⟨Q, hQ⟩
  · have hc := repeated_center31 T hT.1 ell hf c θ hθ hM
    apply no_common_right T hT (Pi.single 0 1) (by simp)
    intro a
    have hr := restriction_of_exceptional _ _ 2 FixedRepeatedBlocks.hyperplane31
      (by intro j; cases j using fin3_rec <;> rfl) (hspace a)
    obtain ⟨dR, dL, hR, hL⟩ :=
      FixedRepeatedBlocks.fixed_eigenlines31 T hT.1 ell hf c a hc θ hθ hM hr
    exact ⟨dR, hR⟩
  · exact not_quadratic31 T hT.1 c θ hθ hM Q hQ

/-- Exceptional containment at the leading double block with two distinct
nonzero simple roots also forces a forbidden common right eigenline. -/
theorem not_contained211 (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (c : AssemblyVector) (ν θ : ℂ) (hν : ν ≠ 0) (hθ : θ ≠ 0) (hne : ν ≠ θ)
    (hM : assemblyCombination T c = FixedRepeatedBlocks.jordan211 ν θ) :
    ¬ ∀ a, assemblyCombination T a ∈
      exceptionalSpace (FixedRepeatedBlocks.jordan211 ν θ) (Pi.single 1 1) := by
  intro hspace
  rcases DeterminantForms.determinant_cases_of_repeated_factor T hT.1
    (DeterminantRepeated.exists_repeated_irreducible T hT) with ⟨ell, hf⟩ | ⟨Q, hQ⟩
  · have hc := repeated_center211 T hT.1 ell hf c ν θ hν hθ hne hM
    apply no_common_right T hT (Pi.single 0 1) (by simp)
    intro a
    have hr := restriction_of_exceptional _ _ 1 FixedRepeatedBlocks.hyperplane22
      (by intro j; cases j using fin3_rec <;> rfl) (hspace a)
    obtain ⟨dR, dL, hR, hL⟩ :=
      FixedRepeatedBlocks.fixed_eigenlines211 T hT.1 ell hf c a hc ν θ hν hθ hM hr
    exact ⟨dR, hR⟩
  · exact not_quadratic211 T hT.1 c ν θ hν hne hM Q hQ

/-- The avoidance form used by the hyperplane pair reduction, in type J4. -/
theorem exists_outside_j4 (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (c : AssemblyVector) (hM : assemblyCombination T c = step3J4) :
    ∃ a, assemblyCombination T a ∉ exceptionalSpace step3J4 (Pi.single 3 1) :=
  not_forall.mp (not_contained_j4 T hT c hM)

/-- The corresponding avoidance statement at the leading triple block. -/
theorem exists_outside31 (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (c : AssemblyVector) (θ : ℂ) (hθ : θ ≠ 0)
    (hM : assemblyCombination T c = FixedRepeatedBlocks.jordan31 θ) :
    ∃ a, assemblyCombination T a ∉
      exceptionalSpace (FixedRepeatedBlocks.jordan31 θ) (Pi.single 2 1) :=
  not_forall.mp (not_contained31 T hT c θ hθ hM)

/-- The corresponding avoidance statement at the leading double block. -/
theorem exists_outside211 (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (c : AssemblyVector) (ν θ : ℂ) (hν : ν ≠ 0) (hθ : θ ≠ 0) (hne : ν ≠ θ)
    (hM : assemblyCombination T c = FixedRepeatedBlocks.jordan211 ν θ) :
    ∃ a, assemblyCombination T a ∉
      exceptionalSpace (FixedRepeatedBlocks.jordan211 ν θ) (Pi.single 1 1) :=
  not_forall.mp (not_contained211 T hT c ν θ hν hθ hne hM)

end Maxrank444.Step1Closure.ExceptionalLocal
