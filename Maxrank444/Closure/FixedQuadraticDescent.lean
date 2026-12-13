module

public import Maxrank444.Closure.FixedQuadratic

/-!
# Descent from the selected-root incidence to the determinant quadric

The incidence in §2.2 of `docs/research/step3_final_closure.md` is a
product: `(c, θ)` corresponds to `(c - θ • e₀, θ)`. A nonempty polynomial
open on this incidence descends by the affine section through its witness.
This avoids choosing an eigenvalue as a rational function of `c`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.FixedQuadraticDescent

open scoped BigOperators

abbrev RootVariables := Sum (Fin 4) Unit
abbrev RootPolynomial := MvPolynomial RootVariables ℂ

/-- Coefficients and the selected eigenvalue, in independent coordinates. -/
def rootCoordinates (c : AssemblyVector) (θ : ℂ) : RootVariables → ℂ :=
  Sum.elim c (fun _ ↦ θ)

/-- Restriction to the affine section `c = b + θ e₀` of the root incidence. -/
def sectionPolynomial (q : RootPolynomial) (θ : ℂ) : MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.eval₂ MvPolynomial.C
    (Sum.elim (fun i ↦ MvPolynomial.X i +
      MvPolynomial.C ((θ • (Pi.single 0 1 : AssemblyVector)) i))
      (fun _ ↦ MvPolynomial.C θ)) q

theorem eval_sectionPolynomial (q : RootPolynomial) (θ : ℂ) (b : AssemblyVector) :
    MvPolynomial.eval b (sectionPolynomial q θ) =
      MvPolynomial.eval (rootCoordinates (b + θ • Pi.single 0 1) θ) q := by
  rw [sectionPolynomial, ← MvPolynomial.eval_assoc]
  apply congrArg (fun x ↦ MvPolynomial.eval x q)
  funext i
  cases i <;> simp [rootCoordinates]

/-- Projection of a nonempty basic open in `S × ℂ` contains a basic open
in `S`. The section passes through the given witness; an arbitrary section
could miss the open. No irreducibility assumption on `S` is needed. -/
theorem incidence_open_descent (S : Set AssemblyVector) (P : AssemblyVector → Prop)
    (q : RootPolynomial)
    (hne : ∃ c θ, c - θ • Pi.single 0 1 ∈ S ∧
      MvPolynomial.eval (rootCoordinates c θ) q ≠ 0)
    (hpoint : ∀ c θ, c - θ • Pi.single 0 1 ∈ S →
      MvPolynomial.eval (rootCoordinates c θ) q ≠ 0 → P (c - θ • Pi.single 0 1)) :
    Step3GeneralOn S P := by
  obtain ⟨c₀, θ₀, hc₀, hq₀⟩ := hne
  refine ⟨sectionPolynomial q θ₀, ⟨c₀ - θ₀ • Pi.single 0 1, hc₀, ?_⟩, ?_⟩
  · simpa only [eval_sectionPolynomial, sub_add_cancel] using hq₀
  · intro b hb hqb
    have hcenter : b + θ₀ • Pi.single 0 1 - θ₀ • Pi.single 0 1 = b :=
      add_sub_cancel_right _ _
    have hb' : b + θ₀ • Pi.single 0 1 - θ₀ • Pi.single 0 1 ∈ S := by
      rwa [hcenter]
    simpa only [hcenter] using
      hpoint (b + θ₀ • Pi.single 0 1) θ₀ hb' (by
        rwa [eval_sectionPolynomial] at hqb)

/-- The coefficient shift is exactly subtraction of the selected eigenvalue. -/
theorem centered_combination (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (c : AssemblyVector) (θ : ℂ) :
    assemblyCombination T (c - θ • Pi.single 0 1) =
      assemblyCombination T c - θ • 1 := by
  have hI : assemblyCombination T (Pi.single 0 1) = 1 := by
    simp [assemblyCombination, hT]
  simpa [sub_eq_add_neg, hI] using
    FixedQuadratic.combination_add_smul T c (Pi.single 0 1) 1 (-θ)

/-- The selected-root incidence is precisely the quadric times the shift line. -/
theorem root_iff_centered_quadric (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : T 0 = 1) (hQ : Step3Quadratic T Q) (c : AssemblyVector) (θ : ℂ) :
    (assemblyCombination T c - θ • 1).det = 0 ↔
      (c - θ • Pi.single 0 1) ⬝ᵥ Q.mulVec (c - θ • Pi.single 0 1) = 0 := by
  rw [← centered_combination T hT, hQ.2.2, pow_two, mul_self_eq_zero]

/-- The slice matrix over the selected-root coordinate ring. -/
def slicePolynomial (T : Tensor3 ℂ 4 4 4) : Matrix (Fin 4) (Fin 4) RootPolynomial :=
  ∑ k : Fin 4, (MvPolynomial.X (Sum.inl k) : RootPolynomial) •
    (T k).map (MvPolynomial.C : ℂ →+* RootPolynomial)

theorem eval_slicePolynomial (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector) (θ : ℂ) :
    (slicePolynomial T).map (MvPolynomial.eval (rootCoordinates c θ)) =
      assemblyCombination T c := by
  ext i j
  simp [slicePolynomial, assemblyCombination, Matrix.sum_apply, Matrix.smul_apply,
    rootCoordinates]

/-- The columns are the successive iterates of the specified vector. -/
def cyclicFrame {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R)
    (x : Fin 4 → R) : Matrix (Fin 4) (Fin 4) R :=
  fun i j ↦ ((M ^ j.val).mulVec x) i

/-- A single cyclic vector at the witness supplies a polynomial open on which
the same vector remains cyclic. Repeated eigenvalues are permitted. -/
def cyclicPolynomial (T : Tensor3 ℂ 4 4 4) (x : AssemblyVector) : RootPolynomial :=
  (cyclicFrame (slicePolynomial T) (fun k ↦ MvPolynomial.C (x k))).det

theorem eval_cyclicPolynomial (T : Tensor3 ℂ 4 4 4) (x c : AssemblyVector) (θ : ℂ) :
    MvPolynomial.eval (rootCoordinates c θ) (cyclicPolynomial T x) =
      (cyclicFrame (assemblyCombination T c) x).det := by
  rw [cyclicPolynomial, RingHom.map_det]
  congr 1
  ext i j
  change MvPolynomial.eval (rootCoordinates c θ)
    (((slicePolynomial T ^ j.val).mulVec (fun k ↦ MvPolynomial.C (x k))) i) =
      ((assemblyCombination T c ^ j.val).mulVec x) i
  rw [RingHom.map_mulVec]
  have he : (slicePolynomial T ^ j.val).map (MvPolynomial.eval (rootCoordinates c θ)) =
      assemblyCombination T c ^ j.val := by
    change (MvPolynomial.eval (rootCoordinates c θ)).mapMatrix
      (slicePolynomial T ^ j.val) = _
    rw [map_pow, RingHom.mapMatrix_apply, eval_slicePolynomial]
  rw [he]
  simp only [Function.comp_def, MvPolynomial.eval_C]

theorem cyclicPolynomial_ne_zero_iff (T : Tensor3 ℂ 4 4 4)
    (x c : AssemblyVector) (θ : ℂ) :
    MvPolynomial.eval (rootCoordinates c θ) (cyclicPolynomial T x) ≠ 0 ↔
      AssemblyCyclicVector (assemblyCombination T c) x := by
  rw [eval_cyclicPolynomial]
  change (cyclicFrame (assemblyCombination T c) x).det ≠ 0 ↔
    LinearIndependent ℂ (cyclicFrame (assemblyCombination T c) x).col
  rw [Matrix.linearIndependent_col_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero]

/-- Cyclicity at the witness can be preserved on the descended open by
multiplying the original polynomial by a cyclic-frame determinant. -/
theorem cyclic_incidence_open_descent (T : Tensor3 ℂ 4 4 4)
    (S : Set AssemblyVector) (P : AssemblyVector → Prop) (q : RootPolynomial)
    (hne : ∃ c θ, AssemblyCyclic (assemblyCombination T c) ∧
      c - θ • Pi.single 0 1 ∈ S ∧ MvPolynomial.eval (rootCoordinates c θ) q ≠ 0)
    (hpoint : ∀ c θ, AssemblyCyclic (assemblyCombination T c) →
      c - θ • Pi.single 0 1 ∈ S → MvPolynomial.eval (rootCoordinates c θ) q ≠ 0 →
        P (c - θ • Pi.single 0 1)) :
    Step3GeneralOn S P := by
  obtain ⟨c₀, θ₀, ⟨x, hx⟩, hc₀, hq₀⟩ := hne
  apply incidence_open_descent S P (q * cyclicPolynomial T x)
  · refine ⟨c₀, θ₀, hc₀, ?_⟩
    rw [map_mul]
    exact mul_ne_zero hq₀ ((cyclicPolynomial_ne_zero_iff T x c₀ θ₀).mpr hx)
  · intro c θ hc hn
    have hs := mul_ne_zero_iff.mp (by simpa only [map_mul] using hn)
    exact hpoint c θ ⟨x, (cyclicPolynomial_ne_zero_iff T x c θ).mp hs.2⟩ hc hs.1

/-- Descent of the pointwise shared-null-line conclusion of §2.2. The
polynomial open lives on the selected-root incidence. An affine section
through its cyclic witness gives the required nonempty quadric open. -/
theorem fixed_null_lines_of_cyclic_root_open (T : Tensor3 ℂ 4 4 4)
    (Q : AssemblyMatrix) (hT : T 0 = 1) (hQ : Step3Quadratic T Q)
    (q : RootPolynomial)
    (hne : ∃ c θ, AssemblyCyclic (assemblyCombination T c) ∧
      (assemblyCombination T c - θ • 1).det = 0 ∧
        MvPolynomial.eval (rootCoordinates c θ) q ≠ 0)
    (hpoint : ∀ c θ, AssemblyCyclic (assemblyCombination T c) →
      (assemblyCombination T c - θ • 1).det = 0 →
      MvPolynomial.eval (rootCoordinates c θ) q ≠ 0 →
      (assemblyCombination T c - θ • 1).rank = 3 ∧ ∃ d e l : AssemblyVector,
        LinearIndependent ℂ ![c - θ • Pi.single 0 1, d] ∧ e ≠ 0 ∧ l ≠ 0 ∧
          (assemblyCombination T c - θ • 1).mulVec e = 0 ∧
          Matrix.vecMul l (assemblyCombination T c - θ • 1) = 0 ∧
          (assemblyCombination T d).mulVec e = 0 ∧
          Matrix.vecMul l (assemblyCombination T d) = 0) :
    Step3FixedNullLines T Q := by
  unfold Step3FixedNullLines
  apply cyclic_incidence_open_descent T _ _ q
  · obtain ⟨c, θ, hc, hroot, hn⟩ := hne
    exact ⟨c, θ, hc, (root_iff_centered_quadric T Q hT hQ c θ).mp hroot, hn⟩
  · intro c θ hc hb hn
    have hroot := (root_iff_centered_quadric T Q hT hQ c θ).mpr hb
    simpa only [centered_combination T hT] using hpoint c θ hc hroot hn

/-- Every complex matrix supplies a point on its selected-root incidence. -/
theorem exists_selected_root (M : AssemblyMatrix) : ∃ θ : ℂ, (M - θ • 1).det = 0 := by
  obtain ⟨θ, hθ⟩ := exists_singular_shift_of_regular_matrix (1 : AssemblyMatrix) M (by simp)
  exact ⟨θ, by rw [← neg_sub (θ • (1 : AssemblyMatrix)) M, Matrix.det_neg, hθ, mul_zero]⟩

/-- A coefficient open suffices when the pointwise assertion holds for every
selected eigenvalue. Its pullback to the incidence has a witness because
every complex matrix has an eigenvalue. -/
theorem general_quadric_of_general_cyclic_roots (T : Tensor3 ℂ 4 4 4)
    (Q : AssemblyMatrix) (hT : T 0 = 1) (hQ : Step3Quadratic T Q)
    (P : AssemblyVector → Prop)
    (hgen : Step3GeneralOn Set.univ (fun c ↦ AssemblyCyclic (assemblyCombination T c) ∧
      ∀ θ : ℂ, (assemblyCombination T c - θ • 1).det = 0 →
        P (c - θ • Pi.single 0 1))) :
    Step3GeneralOn {b | b ⬝ᵥ Q.mulVec b = 0} P := by
  obtain ⟨q, ⟨c₀, _, hq₀⟩, hq⟩ := hgen
  have heval (c : AssemblyVector) (θ : ℂ) :
      MvPolynomial.eval (rootCoordinates c θ) (MvPolynomial.rename Sum.inl q) =
        MvPolynomial.eval c q := by
    simp [MvPolynomial.eval_rename, rootCoordinates, Function.comp_def]
  apply cyclic_incidence_open_descent T _ P (MvPolynomial.rename Sum.inl q)
  · obtain ⟨θ₀, hroot⟩ := exists_selected_root (assemblyCombination T c₀)
    refine ⟨c₀, θ₀, (hq c₀ (Set.mem_univ _) hq₀).1,
      (root_iff_centered_quadric T Q hT hQ c₀ θ₀).mp hroot, ?_⟩
    rwa [heval]
  · intro c θ _ hb hn
    exact (hq c (Set.mem_univ _) (by rwa [heval] at hn)).2 θ
      ((root_iff_centered_quadric T Q hT hQ c θ).mpr hb)

end Maxrank444.FixedQuadraticDescent
