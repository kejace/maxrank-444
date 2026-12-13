module

public import Maxrank444.Closure.HyperplanePairReduction
public import Maxrank444.Closure.FixedRepeatedBlocks
public import Maxrank444.Closure.FixedQuadratic

/-!
# Exceptional hyperplanes for two distinct double Jordan blocks

The exceptional row is coordinate `1`, at the end of the first block.
The determinant alternatives are explicit inputs throughout.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step1Closure.ExceptionalDouble

open scoped BigOperators Matrix

@[elab_as_elim]
private lemma fin3_rec {motive : Fin 3 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2) :
    ∀ i, motive i := by
  rintro ⟨_ | _ | _ | n, hn⟩; exacts [h0, h1, h2, by omega]

@[elab_as_elim]
private lemma fin4_rec {motive : Fin 4 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2)
    (h3 : motive 3) : ∀ i, motive i := by
  rintro ⟨_ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, by omega]
open Polynomial FixedRepeatedBlocks HyperplanePairReduction

/-- Exceptional containment implies all three symmetrizer restriction tests. -/
theorem restriction_of_exceptional (θ : ℂ) (A : AssemblyMatrix)
    (hA : A ∈ exceptionalSpace (jordan22 θ) (Pi.single 1 1)) :
    ∀ σ, Step3Symmetrizer (jordan22 θ) σ →
      step3Restriction hyperplane22 σ A = 0 := by
  intro σ hσ
  have h (i j : Fin 4) (hi : i ≠ 1) (hj : j ≠ 1) :
      assemblySkewFor σ A i j = 0 := by
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using
      hA σ hσ.1 hσ.2 (Pi.single i 1) (by simp [hi])
        (Pi.single j 1) (by simp [hj])
  ext i
  cases i using fin3_rec <;>
    simpa [step3Restriction, hyperplane22, Matrix.mul_apply, Fin.sum_univ_succ] using
      (show assemblySkewFor σ A _ _ = 0 from h _ _ (by decide) (by decide))

/-- The exceptional shape is derived from singular as well as regular tests. -/
theorem family_of_exceptional (θ : ℂ) (A : AssemblyMatrix)
    (hA : A ∈ exceptionalSpace (jordan22 θ) (Pi.single 1 1)) :
    ∃ (v : AssemblyVector) (k e p d a q : ℂ),
      A = family22 v k e p d a q :=
  fixed_family22 θ A (restriction_of_exceptional θ A hA)

/-- The characteristic polynomial retains both off-block couplings. -/
theorem charpoly_family (v : AssemblyVector) (k e p d a q : ℂ) :
    (family22 v k e p d a q).charpoly =
      ((X - C (v 0)) * (X - C e) - C (v 1) * C k) * (X - C d) ^ 2 -
        C (v 2) * C k * C p * (X - C d) - C (v 2) * C k * C a * C q -
        C (v 3) * C k * C q * (X - C d) := by
  change Matrix.det (Matrix.charmatrix _) = _
  convert determinant22 (X - C (v 0)) (X - C e) (X - C d)
    (C (v 1)) (C a) (C (v 2)) (C (v 3)) (C k) (C p) (C q) using 1
  congr 1
  ext i j
  cases i using fin4_rec <;> cases j using fin4_rec <;> simp [family22]

theorem derivative_family (v : AssemblyVector) (k e p d a q z : ℂ) :
    (family22 v k e p d a q).charpoly.derivative.eval z =
      ((z - v 0) + (z - e)) * (z - d) ^ 2 +
        2 * ((z - v 0) * (z - e) - v 1 * k) * (z - d) -
        v 2 * k * p - v 3 * k * q := by
  rw [charpoly_family]
  simp only [Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.derivative_C,
    Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
    Polynomial.eval_zero]
  ring

/-- A coefficient extraction by polynomial cancellation, including order three. -/
theorem constant_of_power_vanishing (n : ℕ) (p : Polynomial ℂ)
    (h : ∀ t : ℂ, t ^ n * p.eval t = 0) : p.eval 0 = 0 := by
  have hp : X ^ n * p = 0 := by
    apply Polynomial.funext
    intro t
    simpa using h t
  have hz : p = 0 := (mul_eq_zero.mp hp).resolve_left (pow_ne_zero n X_ne_zero)
  simp [hz]

/-- The affine perturbation in the same exceptional coordinates. -/
theorem line_family (θ : ℂ) (v : AssemblyVector) (k e p d a q t : ℂ) :
    jordan22 θ + t • family22 v k e p d a q =
      family22 ![v 0 * t, 1 + v 1 * t, v 2 * t, v 3 * t]
        (k * t) (e * t) (p * t) (θ + d * t) (1 + a * t) (q * t) := by
  ext i j
  cases i using fin4_rec <;> cases j using fin4_rec <;> simp [jordan22, family22] <;> ring

/-- First-order derivative persistence determines the velocity of the second
double block, even when the first backward shift is nonzero. -/
theorem second_velocity (θ : ℂ) (v : AssemblyVector) (k e p d a q l : ℂ)
    (hθ : θ ≠ 0)
    (h : ∀ t : ℂ, (jordan22 θ + t • family22 v k e p d a q).charpoly.derivative.eval
      (θ + l * t) = 0) : l = d := by
  let U : Polynomial ℂ := C θ + C (l - v 0) * X
  let V : Polynomial ℂ := C θ + C (l - e) * X
  let D : Polynomial ℂ :=
    X * (U + V) * C ((l - d) ^ 2) +
      C (2 * (l - d)) * (U * V - (1 + C (v 1) * X) * C k * X) -
      X ^ 2 * C (v 2 * k * p + v 3 * k * q)
  have hD (t : ℂ) : t ^ 2 * D.eval t = 0 := by
    have hd := h t
    rw [line_family, derivative_family] at hd
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hd
    simp only [D, U, V, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, Polynomial.eval_one]
    linear_combination t * hd
  have hz := constant_of_power_vanishing 2 D hD
  have he : (2 * (l - d)) * θ ^ 2 = 0 := by
    simpa [D, U, V, pow_two] using hz
  have hl : l - d = 0 := by
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right
      (pow_ne_zero 2 hθ))).resolve_left (by norm_num)
  exact sub_eq_zero.mp hl

/-- At the persistent second root, the cubic coefficient is exactly the
backward shift times the two coupling entries. -/
theorem second_coupling (θ : ℂ) (v : AssemblyVector) (k e p d a q : ℂ)
    (h : ∀ t : ℂ, (jordan22 θ + t • family22 v k e p d a q).charpoly.eval
      (θ + d * t) = 0) : k * v 2 * q = 0 := by
  let P : Polynomial ℂ := C (k * v 2 * q) * (1 + C a * X)
  have hP (t : ℂ) : t ^ 3 * P.eval t = 0 := by
    have hv := h t
    rw [line_family, charpoly_family] at hv
    simp only [Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hv
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one]
    linear_combination -hv
  simpa [P] using constant_of_power_vanishing 3 P hP

theorem second_root_test (θ : ℂ) (v : AssemblyVector) (k e p d a q l : ℂ)
    (hθ : θ ≠ 0)
    (h : ∀ t : ℂ,
      (jordan22 θ + t • family22 v k e p d a q).charpoly.eval (θ + l * t) = 0 ∧
      (jordan22 θ + t • family22 v k e p d a q).charpoly.derivative.eval
        (θ + l * t) = 0) : k * v 2 * q = 0 := by
  have hl := second_velocity θ v k e p d a q l hθ (fun t ↦ (h t).2)
  exact second_coupling θ v k e p d a q (fun t ↦ by simpa only [hl] using (h t).1)

theorem charpoly_jordan (θ : ℂ) :
    (jordan22 θ).charpoly = X ^ 2 * (X - C θ) ^ 2 := by
  change (family22 ![0, 1, 0, 0] 0 0 0 θ 1 0).charpoly = _
  rw [charpoly_family]
  simp [pow_two]

/-- A repeated linear factor on this slice must select one of its two roots. -/
theorem selected_root (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (c : AssemblyVector) (θ : ℂ) (hM : assemblyCombination T c = jordan22 θ) :
    ell c = 0 ∨ ell c = θ := by
  have hr := (FixedRepeated.repeated_root T hT ell hf c).1
  rw [hM, charpoly_jordan] at hr
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_sub, Polynomial.eval_C] at hr
  rcases mul_eq_zero.mp hr with h | h
  · exact Or.inl (eq_zero_of_pow_eq_zero h)
  · exact Or.inr (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h))

/-- The determinant-square case kills the first shift by its linear coefficient. -/
theorem square_shift_zero (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hQ : Step3Quadratic T Q) (c b : AssemblyVector) (θ : ℂ) (hθ : θ ≠ 0)
    (hM : assemblyCombination T c = jordan22 θ)
    (v : AssemblyVector) (k e p d a q : ℂ)
    (hA : assemblyCombination T b = family22 v k e p d a q) : k = 0 := by
  have hs := FixedQuadratic.determinant_pencil_square T Q hQ c b
  rw [hM, hA] at hs
  exact FixedQuadratic.backward_shift_zero θ hθ v ![e, p, q] d k a hs

/-- At the first repeated root the centered determinant has the same
nonzero linear coefficient. -/
theorem first_shift_zero (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (c b : AssemblyVector) (hc : ell c = 0) (θ : ℂ) (hθ : θ ≠ 0)
    (hM : assemblyCombination T c = jordan22 θ)
    (v : AssemblyVector) (k e p d a q : ℂ)
    (hA : assemblyCombination T b = family22 v k e p d a q) : k = 0 := by
  apply backwardShift22_test θ v k e p d a q (ell b) hθ
  intro t
  simpa only [hM, hA] using
    FixedRepeated.centered_line_persistence T hT ell hf c b hc t

/-- Both determinant alternatives force the product defining the three
candidate common eigenlines to vanish at every member. -/
theorem coupling_product (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (hdet : (∃ ell, Step3RepeatedFactor T ell) ∨ ∃ Q, Step3Quadratic T Q)
    (c b : AssemblyVector) (θ : ℂ) (hθ : θ ≠ 0)
    (hM : assemblyCombination T c = jordan22 θ)
    (v : AssemblyVector) (k e p d a q : ℂ)
    (hA : assemblyCombination T b = family22 v k e p d a q) : k * v 2 * q = 0 := by
  rcases hdet with ⟨ell, hf⟩ | ⟨Q, hQ⟩
  · rcases selected_root T hT ell hf c θ hM with hc | hc
    · rw [first_shift_zero T hT ell hf c b hc θ hθ hM v k e p d a q hA,
        zero_mul, zero_mul]
    · apply second_root_test θ v k e p d a q (ell b) hθ
      intro t
      have he : assemblyCombination T (c + t • b) =
          assemblyCombination T c + t • assemblyCombination T b := by
        exact (HyperplanePersistence.combinationLinear T).map_add c (t • b) |>.trans
          (congrArg (assemblyCombination T c + ·)
            ((HyperplanePersistence.combinationLinear T).map_smul t b))
      have hl : ell (c + t • b) = θ + ell b * t := by simp [hc, mul_comm]
      simpa only [he, hl, hM, hA] using
        FixedRepeated.repeated_root T hT ell hf (c + t • b)
  · rw [square_shift_zero T Q hQ c b θ hθ hM v k e p d a q hA,
      zero_mul, zero_mul]

/-- The coordinate form of the cubic obstruction, without chosen parameters. -/
theorem entry_product (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (hdet : (∃ ell, Step3RepeatedFactor T ell) ∨ ∃ Q, Step3Quadratic T Q)
    (c : AssemblyVector) (θ : ℂ) (hθ : θ ≠ 0)
    (hM : assemblyCombination T c = jordan22 θ)
    (hcontain : ∀ b, assemblyCombination T b ∈
      exceptionalSpace (jordan22 θ) (Pi.single 1 1)) (b : AssemblyVector) :
    (assemblyCombination T b) 1 0 * (assemblyCombination T b) 0 2 *
      (assemblyCombination T b) 3 1 = 0 := by
  obtain ⟨v, k, e, p, d, a, q, hA⟩ := family_of_exceptional θ _ (hcontain b)
  rw [hA]
  exact coupling_product T hT hdet c b θ hθ hM v k e p d a q hA

/-- Finite avoidance makes one of the three coordinate factors vanish
identically, rather than selecting its orientation separately for each slice. -/
theorem one_entry_zero (T : Tensor3 ℂ 4 4 4)
    (h : ∀ b, (assemblyCombination T b) 1 0 * (assemblyCombination T b) 0 2 *
      (assemblyCombination T b) 3 1 = 0) :
    (∀ b, (assemblyCombination T b) 1 0 = 0) ∨
      (∀ b, (assemblyCombination T b) 0 2 = 0) ∨
      (∀ b, (assemblyCombination T b) 3 1 = 0) := by
  classical
  let entry (i j : Fin 4) : AssemblyVector →ₗ[ℂ] ℂ :=
    (Matrix.entryLinearMap ℂ ℂ i j).comp (HyperplanePersistence.combinationLinear T)
  let f : Fin 3 → AssemblyVector →ₗ[ℂ] ℂ := ![entry 1 0, entry 0 2, entry 3 1]
  have hcover (b : AssemblyVector) : ∃ i, f i b = 0 := by
    rcases mul_eq_zero.mp (h b) with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  have hex : ∃ i, f i = 0 := by
    by_contra! hn
    obtain ⟨b, hb⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
      (fun i ↦ LinearMap.ker (f i))
      (fun i ht ↦ hn i (LinearMap.ker_eq_top.mp ht))
    obtain ⟨i, hi⟩ := hcover b
    exact hb i hi
  obtain ⟨i, hi⟩ := hex
  cases i using fin3_rec
  · exact Or.inl (fun b ↦ LinearMap.congr_fun hi b)
  · exact Or.inr (Or.inl (fun b ↦ LinearMap.congr_fun hi b))
  · exact Or.inr (Or.inr (fun b ↦ LinearMap.congr_fun hi b))

/-- Each identically vanishing entry in the finite cover has a specified
right or left coordinate eigenline. -/
theorem coordinate_eigenlines (θ : ℂ) (A : AssemblyMatrix)
    (hA : A ∈ exceptionalSpace (jordan22 θ) (Pi.single 1 1)) :
    (A 1 0 = 0 → A.mulVec (Pi.single 0 1) = A 0 0 • Pi.single 0 1) ∧
      (A 0 2 = 0 → A.mulVec (Pi.single 2 1) = A 2 2 • Pi.single 2 1) ∧
      (A 3 1 = 0 → Matrix.vecMul (Pi.single 3 1) A = A 3 3 • Pi.single 3 1) := by
  obtain ⟨v, k, e, p, d, a, q, hform⟩ := family_of_exceptional θ A hA
  rw [hform]
  refine ⟨?_, ?_, ?_⟩
  · intro hk
    change k = 0 at hk
    ext i
    cases i using fin4_rec <;> simp [family22, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hk]
  · intro hv
    change v 2 = 0 at hv
    ext i
    cases i using fin4_rec <;> simp [family22, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hv]
  · intro hq
    change q = 0 at hq
    ext i
    cases i using fin4_rec <;> simp [family22, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, hq]

/-- Exceptional containment gives a small slice under either exact
determinant alternative. No standing hypothesis is needed for this exit. -/
theorem smallSlice_of_containment (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (hdet : (∃ ell, Step3RepeatedFactor T ell) ∨ ∃ Q, Step3Quadratic T Q)
    (c : AssemblyVector) (θ : ℂ) (hθ : θ ≠ 0)
    (hM : assemblyCombination T c = jordan22 θ)
    (hcontain : ∀ b, assemblyCombination T b ∈
      exceptionalSpace (jordan22 θ) (Pi.single 1 1)) : AssemblySmallSlice T := by
  have hsingle (j : Fin 4) : assemblyCombination T (Pi.single j 1) = T j := by
    simp [assemblyCombination]
  have hslice (j : Fin 4) : T j ∈ exceptionalSpace (jordan22 θ) (Pi.single 1 1) := by
    simpa only [hsingle] using hcontain (Pi.single j 1)
  have hne (i : Fin 4) : (Pi.single i 1 : AssemblyVector) ≠ 0 := by
    intro hz
    have hi := congrFun hz i
    simp at hi
  rcases one_entry_zero T (entry_product T hT hdet c θ hθ hM hcontain) with
    hfirst | hright | hleft
  · apply smallSlice_of_right_eigenvector T (Pi.single 0 1) (hne 0)
      (fun j ↦ T j 0 0)
    intro j
    apply (coordinate_eigenlines θ (T j) (hslice j)).1
    simpa only [hsingle] using hfirst (Pi.single j 1)
  · apply smallSlice_of_right_eigenvector T (Pi.single 2 1) (hne 2)
      (fun j ↦ T j 2 2)
    intro j
    apply (coordinate_eigenlines θ (T j) (hslice j)).2.1
    simpa only [hsingle] using hright (Pi.single j 1)
  · apply smallSlice_of_left_eigenvector T (Pi.single 3 1) (hne 3)
      (fun j ↦ T j 3 3)
    intro j
    apply (coordinate_eigenlines θ (T j) (hslice j)).2.2
    simpa only [hsingle] using hleft (Pi.single j 1)

/-- The two-double-block exceptional family cannot contain a normalized
standing slice space. The repeated-factor/square dichotomy is an explicit input. -/
theorem not_exceptional_containment (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (hdet : (∃ ell, Step3RepeatedFactor T ell) ∨ ∃ Q, Step3Quadratic T Q)
    (c : AssemblyVector) (θ : ℂ) (hθ : θ ≠ 0)
    (hM : assemblyCombination T c = jordan22 θ) :
    ¬ ∀ b, assemblyCombination T b ∈
      exceptionalSpace (jordan22 θ) (Pi.single 1 1) := by
  intro hcontain
  exact hT.2.1 (smallSlice_of_containment T hT.1 hdet c θ hθ hM hcontain)

end Maxrank444.Step1Closure.ExceptionalDouble
