module

public import Maxrank444.Foundations.TensorRank
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# The canonical singular-slice family

Exact certificates for §5, Subcases 3B.1 and 3B.2 of
`references/OMR2026/PROOF.md`, independently checked by the Lean kernel.
The slice, row and column indices are zero-based. The final theorem concerns the canonical
family; reducing an arbitrary singular-slice tensor to this family is a separate classification.
-/

@[expose] public section

namespace Maxrank444

/-- The four canonical slices `D₁, D₂, D₃, D₄` of the singular family `T(B)`. -/
def singularFamily {K : Type*} [CommRing K] (B : Matrix (Fin 2) (Fin 2) K) :
    Tensor3 K 4 4 4 :=
  ![!![0, 0, 0, 1; 0, 0, 0, 0; -B 1 0, -B 1 1, 0, 0; 0, 1, 0, 0],
    !![0, 0, 0, 0; 0, 0, 0, 1; B 0 0, B 0 1, 0, 0; -1, 0, 0, 0],
    !![B 0 0, B 0 1, 0, 0; B 1 0, B 1 1, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0],
    !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0]]

/-- A two-dimensional Jordan block with superdiagonal entry one. -/
def singularJordan {K : Type*} [CommRing K] (lam : K) : Matrix (Fin 2) (Fin 2) K :=
  !![lam, 1; 0, lam]

@[elab_as_elim]
private lemma fin2_rec {motive : Fin 2 → Prop} (h0 : motive 0) (h1 : motive 1) : ∀ i, motive i := by
  rintro ⟨_ | _ | n, hn⟩; exacts [h0, h1, by omega]

@[elab_as_elim]
private lemma fin4_rec {motive : Fin 4 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2)
    (h3 : motive 3) : ∀ i, motive i := by
  rintro ⟨_ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, by omega]

private lemma fin2_0 {α} (a b : α) : ![a, b] 0 = a := rfl
private lemma fin2_1 {α} (a b : α) : ![a, b] 1 = b := rfl
private lemma fin4_0 {α} (a b c d : α) : ![a, b, c, d] 0 = a := rfl
private lemma fin4_1 {α} (a b c d : α) : ![a, b, c, d] 1 = b := rfl
private lemma fin4_2 {α} (a b c d : α) : ![a, b, c, d] 2 = c := rfl
private lemma fin4_3 {α} (a b c d : α) : ![a, b, c, d] 3 = d := rfl
private lemma fin8_0 {α} (a b c d e f g h : α) : ![a, b, c, d, e, f, g, h] 0 = a := rfl
private lemma fin8_1 {α} (a b c d e f g h : α) : ![a, b, c, d, e, f, g, h] 1 = b := rfl
private lemma fin8_2 {α} (a b c d e f g h : α) : ![a, b, c, d, e, f, g, h] 2 = c := rfl
private lemma fin8_3 {α} (a b c d e f g h : α) : ![a, b, c, d, e, f, g, h] 3 = d := rfl
private lemma fin8_4 {α} (a b c d e f g h : α) : ![a, b, c, d, e, f, g, h] 4 = e := rfl
private lemma fin8_5 {α} (a b c d e f g h : α) : ![a, b, c, d, e, f, g, h] 5 = f := rfl
private lemma fin8_6 {α} (a b c d e f g h : α) : ![a, b, c, d, e, f, g, h] 6 = g := rfl
private lemma fin8_7 {α} (a b c d e f g h : α) : ![a, b, c, d, e, f, g, h] 7 = h := rfl

/-- The eight symbolic terms from Subcase 3B.1 work over every commutative ring. -/
theorem hasRankLe_singularFamily_diagonal {K : Type*} [CommRing K] (lam₁ lam₂ : K) :
    HasRankLe (singularFamily (Matrix.diagonal ![lam₁, lam₂])) 8 := by
  refine ⟨![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1],
      ![1, 0, 0, 0], ![0, 0, -lam₂, 1], ![0, 1, 0, 0], ![0, 0, lam₁, -1]],
    ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 1, 0],
      ![0, 0, 0, 1], ![0, 1, 0, 0], ![0, 0, 0, 1], ![1, 0, 0, 0]],
    ![![0, 0, lam₁, 1], ![0, 0, lam₂, 1], ![0, 0, 0, 1], ![0, 0, 1, 0],
      ![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 1, 0, 0]], ?_⟩
  intro k i j
  cases k using fin4_rec <;>
    (rw [Fin.sum_univ_eight]
     dsimp only [fin8_0, fin8_1, fin8_2, fin8_3, fin8_4, fin8_5, fin8_6, fin8_7,
       fin4_0, fin4_1, fin4_2, fin4_3]
     simp only [mul_zero, mul_one, add_zero, zero_add]
     cases i using fin4_rec <;> cases j using fin4_rec <;>
       dsimp only [singularFamily, Matrix.of_apply, fin4_0, fin4_1, fin4_2, fin4_3] <;>
       simp only [Matrix.diagonal_apply, fin2_0, fin2_1, mul_zero, zero_mul, mul_one, one_mul,
         add_zero, zero_add, neg_zero, ite_true, ite_false, Fin.reduceEq])

private def jordanU : Fin 8 → Fin 4 → ℤ :=
  ![![1, 0, 0, -1], ![0, 1, -1, 0], ![1, 0, 0, 1], ![0, 1, 1, 0],
    ![-2, 0, 0, 0], ![-2, -2, 0, 4], ![-1, 0, 0, 1], ![2, -2, 2, 0]]

private def jordanV : Fin 8 → Fin 4 → ℤ :=
  ![![1, 1, 1, -2], ![2, 1, 1, -2], ![0, 1, 1, 0], ![0, 1, 1, 0],
    ![0, 0, 1, -1], ![0, 0, 1, -1], ![1, 0, 2, -2], ![1, 0, 1, -1]]

private def jordanW : Fin 8 → Fin 4 → ℤ :=
  ![![-1, 0, 1, 0], ![0, -1, 0, 1], ![1, 0, 1, 0], ![0, 1, 0, 1],
    ![1, 0, 0, 1], ![0, 1, 0, 0], ![-1, -2, 1, 0], ![0, -1, 0, 1]]

/-- The complete integer certificate of Subcase 3B.2, checked by kernel reduction. -/
private theorem jordan_certificate : ∀ k i j : Fin 4,
    2 * singularFamily (singularJordan (0 : ℤ)) k i j =
      ∑ l : Fin 8, jordanU l i * jordanV l j * jordanW l k := by
  decide +kernel

private theorem singularJordan_zero_cast {K : Type*} [CommRing K] : ∀ k i j : Fin 4,
    ((singularFamily (singularJordan (0 : ℤ)) k i j : ℤ) : K) =
      singularFamily (singularJordan (0 : K)) k i j := by
  intro k i j
  cases k using fin4_rec <;> cases i using fin4_rec <;> cases j using fin4_rec <;>
    dsimp only [singularFamily, singularJordan, Matrix.of_apply,
      fin4_0, fin4_1, fin4_2, fin4_3, fin2_0, fin2_1] <;>
    first
    | exact Int.cast_zero
    | exact Int.cast_one
    | exact (Int.cast_neg 1).trans (congrArg Neg.neg Int.cast_one)
    | exact (Int.cast_neg 0).trans (congrArg Neg.neg Int.cast_zero)

/-- The integer certificate transports to every commutative ring. -/
theorem hasRankLe_two_singularFamily_jordan_zero {K : Type*} [CommRing K] :
    HasRankLe ((2 : K) • singularFamily (singularJordan (0 : K))) 8 := by
  refine ⟨fun l i ↦ (jordanU l i : K), fun l j ↦ (jordanV l j : K),
    fun l k ↦ (jordanW l k : K), ?_⟩
  intro k i j
  change (2 : K) * singularFamily (singularJordan (0 : K)) k i j = _
  have h := congrArg (Int.castRingHom K) (jordan_certificate k i j)
  change ((2 * singularFamily (singularJordan (0 : ℤ)) k i j : ℤ) : K) =
    ((∑ l : Fin 8, jordanU l i * jordanV l j * jordanW l k : ℤ) : K) at h
  rw [← singularJordan_zero_cast (K := K) k i j]
  simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_sum] using h

private theorem singular_hasRankLe_smul {K : Type*} [CommRing K] {r : ℕ}
    {T : Tensor3 K 4 4 4} (a : K) (h : HasRankLe T r) : HasRankLe (a • T) r := by
  rcases h with ⟨u, v, w, hT⟩
  refine ⟨fun l i ↦ a * u l i, v, w, ?_⟩
  intro k i j
  change a * T k i j = _
  simpa only [Finset.mul_sum, mul_assoc] using congrArg (a * ·) (hT k i j)

/-- Dividing the exact `2S` certificate by two is valid in every field of characteristic ≠ 2. -/
theorem hasRankLe_singularFamily_jordan_zero {K : Type*} [Field K] (h₂ : (2 : K) ≠ 0) :
    HasRankLe (singularFamily (singularJordan (0 : K))) 8 := by
  simpa only [smul_smul, inv_mul_cancel₀ h₂, one_smul] using
    singular_hasRankLe_smul (2 : K)⁻¹ hasRankLe_two_singularFamily_jordan_zero

/-- The elementary matrix `I₄ + t E₃₄`, used in the Jordan shift. -/
def singularShear {K : Type*} [CommRing K] (t : K) : Matrix (Fin 4) (Fin 4) K :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, t; 0, 0, 0, 1]

private theorem singularShear_mul_entry {K : Type*} [CommRing K]
    (t : K) (M : Matrix (Fin 4) (Fin 4) K) :
    (∀ j, (singularShear t * M) 0 j = M 0 j) ∧
    (∀ j, (singularShear t * M) 1 j = M 1 j) ∧
    (∀ j, (singularShear t * M) 2 j = M 2 j + t * M 3 j) ∧
    (∀ j, (singularShear t * M) 3 j = M 3 j) := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩ <;>
    (rw [Matrix.mul_apply, Fin.sum_univ_four]
     dsimp only [singularShear, Matrix.of_apply, fin4_0, fin4_1, fin4_2, fin4_3]
     simp only [zero_mul, one_mul, zero_add, add_zero])

private theorem singularShear_mul {K : Type*} [CommRing K] (s t : K) :
    singularShear s * singularShear t = singularShear (s + t) := by
  have h := singularShear_mul_entry s (singularShear t)
  ext i j
  cases i using fin4_rec <;>
    (first | rw [h.1] | rw [h.2.1] | rw [h.2.2.1] | rw [h.2.2.2]) <;>
    cases j using fin4_rec <;>
    dsimp only [singularShear, Matrix.of_apply, fin4_0, fin4_1, fin4_2, fin4_3] <;>
    simp only [mul_zero, mul_one, add_zero, zero_add, add_comm]

private theorem singularShear_slice_sum {K : Type*} [CommRing K]
    (t : K) (T : Fin 4 → Matrix (Fin 4) (Fin 4) K) :
    (∑ l : Fin 4, singularShear t 0 l • T l = T 0) ∧
    (∑ l : Fin 4, singularShear t 1 l • T l = T 1) ∧
    (∑ l : Fin 4, singularShear t 2 l • T l = T 2 + t • T 3) ∧
    (∑ l : Fin 4, singularShear t 3 l • T l = T 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [Fin.sum_univ_four]
     dsimp only [singularShear, Matrix.of_apply, fin4_0, fin4_1, fin4_2, fin4_3]
     simp only [zero_smul, one_smul, zero_add, add_zero])

private theorem singularShear_mul_0 {K : Type*} [CommRing K] (t : K) (M : Matrix (Fin 4) (Fin 4) K) (j : Fin 4) :
    (singularShear t * M) 0 j = M 0 j := (singularShear_mul_entry t M).1 j
private theorem singularShear_mul_1 {K : Type*} [CommRing K] (t : K) (M : Matrix (Fin 4) (Fin 4) K) (j : Fin 4) :
    (singularShear t * M) 1 j = M 1 j := (singularShear_mul_entry t M).2.1 j
private theorem singularShear_mul_2 {K : Type*} [CommRing K] (t : K) (M : Matrix (Fin 4) (Fin 4) K) (j : Fin 4) :
    (singularShear t * M) 2 j = M 2 j + t * M 3 j := (singularShear_mul_entry t M).2.2.1 j
private theorem singularShear_mul_3 {K : Type*} [CommRing K] (t : K) (M : Matrix (Fin 4) (Fin 4) K) (j : Fin 4) :
    (singularShear t * M) 3 j = M 3 j := (singularShear_mul_entry t M).2.2.2 j

/-- Subtracting `t D₄` from `D₃` and applying `I₄ + t E₃₄` shifts the eigenvalue by `-t`. -/
theorem singularFamily_jordan_shift {K : Type*} [CommRing K] (lam t : K) :
    (fun k ↦ singularShear t *
      ∑ l : Fin 4, singularShear (-t) k l • singularFamily (singularJordan lam) l) =
      singularFamily (singularJordan (lam - t)) := by
  have hsum := singularShear_slice_sum (-t) (singularFamily (singularJordan lam))
  funext k
  cases k using fin4_rec <;>
    ((first | rw [hsum.1] | rw [hsum.2.1] | rw [hsum.2.2.1] | rw [hsum.2.2.2])
     ext i j
     cases i using fin4_rec <;>
       (first | rw [singularShear_mul_0] | rw [singularShear_mul_1]
              | rw [singularShear_mul_2] | rw [singularShear_mul_3]) <;>
       cases j using fin4_rec <;>
       dsimp only [singularFamily, singularJordan, Matrix.add_apply, Matrix.smul_apply,
         smul_eq_mul, Matrix.of_apply, fin4_0, fin4_1, fin4_2, fin4_3, fin2_0, fin2_1] <;>
       simp only [mul_zero, mul_one, add_zero, zero_add, neg_zero,
         sub_eq_add_neg, neg_add, neg_neg, add_neg_cancel, add_comm, mul_neg])

private theorem singularShear_zero {K : Type*} [CommRing K] :
    singularShear (0 : K) = 1 := by
  ext i j
  cases i using fin4_rec <;> cases j using fin4_rec <;>
    dsimp only [singularShear, Matrix.of_apply, fin4_0, fin4_1, fin4_2, fin4_3] <;>
    simp only [Matrix.one_apply, ite_true, ite_false, Fin.reduceEq]

/-- The shift shear, bundled with its explicit inverse. -/
def singularShearUnit {K : Type*} [CommRing K] (t : K) :
    (Matrix (Fin 4) (Fin 4) K)ˣ where
  val := singularShear t
  inv := singularShear (-t)
  val_inv := by rw [singularShear_mul, add_neg_cancel, singularShear_zero]
  inv_val := by rw [singularShear_mul, neg_add_cancel, singularShear_zero]

/-- The eigenvalue shift is an explicit `GL₄³` equivalence, valid over every commutative ring. -/
theorem singularFamily_jordan_equivalence {K : Type*} [CommRing K] (lam : K) :
    ∃ P Q R : (Matrix (Fin 4) (Fin 4) K)ˣ,
      (fun k ↦ P.val * (∑ l : Fin 4, R.val k l • singularFamily (singularJordan lam) l) *
        Q.val) = singularFamily (singularJordan (0 : K)) := by
  refine ⟨singularShearUnit lam, 1, singularShearUnit (-lam), ?_⟩
  simpa only [singularShearUnit, Units.val_one, Matrix.mul_one, sub_self] using
    singularFamily_jordan_shift lam lam

/-- The reverse shift transfers the fixed certificate to every Jordan eigenvalue. -/
theorem hasRankLe_singularFamily_jordan {K : Type*} [Field K] (h₂ : (2 : K) ≠ 0)
    (lam : K) : HasRankLe (singularFamily (singularJordan lam)) 8 := by
  have h := hasRankLe_mul_left (singularShear (-lam))
    (hasRankLe_slice_map (singularShear lam) (hasRankLe_singularFamily_jordan_zero h₂))
  have heq := singularFamily_jordan_shift (0 : K) (-lam)
  simp only [neg_neg, zero_sub] at heq
  rwa [heq] at h

/-- The adjugate of a two-by-two matrix; for determinant one, this is its inverse. -/
def singularAdj {K : Type*} [CommRing K] (g : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 2) (Fin 2) K :=
  !![g 1 1, -g 0 1; -g 1 0, g 0 0]

/-- Embed a two-by-two matrix as `diag(g, 1, 1)`. -/
def singularLift {K : Type*} [CommRing K] (g : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 4) (Fin 4) K :=
  !![g 0 0, g 0 1, 0, 0; g 1 0, g 1 1, 0, 0;
    0, 0, 1, 0; 0, 0, 0, 1]

private theorem singularLift_mul_entry {K : Type*} [CommRing K]
    (g : Matrix (Fin 2) (Fin 2) K) (M : Matrix (Fin 4) (Fin 4) K) :
    (∀ j, (singularLift g * M) 0 j = g 0 0 * M 0 j + g 0 1 * M 1 j) ∧
    (∀ j, (singularLift g * M) 1 j = g 1 0 * M 0 j + g 1 1 * M 1 j) ∧
    (∀ j, (singularLift g * M) 2 j = M 2 j) ∧
    (∀ j, (singularLift g * M) 3 j = M 3 j) := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩ <;>
    (rw [Matrix.mul_apply, Fin.sum_univ_four]
     dsimp only [singularLift, Matrix.of_apply, fin4_0, fin4_1, fin4_2, fin4_3]
     simp only [zero_mul, one_mul, zero_add, add_zero])

private theorem mul_singularLift_entry {K : Type*} [CommRing K]
    (M : Matrix (Fin 4) (Fin 4) K) (h : Matrix (Fin 2) (Fin 2) K) :
    (∀ i, (M * singularLift h) i 0 = M i 0 * h 0 0 + M i 1 * h 1 0) ∧
    (∀ i, (M * singularLift h) i 1 = M i 0 * h 0 1 + M i 1 * h 1 1) ∧
    (∀ i, (M * singularLift h) i 2 = M i 2) ∧
    (∀ i, (M * singularLift h) i 3 = M i 3) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    (rw [Matrix.mul_apply, Fin.sum_univ_four]
     dsimp only [singularLift, Matrix.of_apply, fin4_0, fin4_1, fin4_2, fin4_3]
     simp only [mul_zero, mul_one, zero_add, add_zero])

private def block4 {K : Type*} [CommRing K]
    (A B C D : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 4) (Fin 4) K :=
  !![A 0 0, A 0 1, B 0 0, B 0 1;
     A 1 0, A 1 1, B 1 0, B 1 1;
     C 0 0, C 0 1, D 0 0, D 0 1;
     C 1 0, C 1 1, D 1 0, D 1 1]

private theorem block4_smul {K : Type*} [CommRing K] (c : K)
    (A B C D : Matrix (Fin 2) (Fin 2) K) :
    c • block4 A B C D = block4 (c • A) (c • B) (c • C) (c • D) := by
  ext i j; cases i using fin4_rec <;> cases j using fin4_rec <;> rfl

private theorem block4_add {K : Type*} [CommRing K]
    (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin 2) (Fin 2) K) :
    block4 A₁ B₁ C₁ D₁ + block4 A₂ B₂ C₂ D₂ =
      block4 (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) := by
  ext i j; cases i using fin4_rec <;> cases j using fin4_rec <;> rfl

private theorem singularFamily_block4_0 {K : Type*} [CommRing K] (B : Matrix (Fin 2) (Fin 2) K) :
    singularFamily B 0 = block4 0 !![0, 1; 0, 0] !![-B 1 0, -B 1 1; 0, 1] 0 := by
  ext i j; cases i using fin4_rec <;> cases j using fin4_rec <;> rfl

private theorem singularFamily_block4_1 {K : Type*} [CommRing K] (B : Matrix (Fin 2) (Fin 2) K) :
    singularFamily B 1 = block4 0 !![0, 0; 0, 1] !![B 0 0, B 0 1; -1, 0] 0 := by
  ext i j; cases i using fin4_rec <;> cases j using fin4_rec <;> rfl

private theorem singularFamily_block4_2 {K : Type*} [CommRing K] (B : Matrix (Fin 2) (Fin 2) K) :
    singularFamily B 2 = block4 B 0 0 !![0, 0; 1, 0] := by
  ext i j; cases i using fin4_rec <;> cases j using fin4_rec <;> rfl

private theorem singularFamily_block4_3 {K : Type*} [CommRing K] (B : Matrix (Fin 2) (Fin 2) K) :
    singularFamily B 3 = block4 1 0 0 !![1, 0; 0, 0] := by
  ext i j; cases i using fin4_rec <;> cases j using fin4_rec <;> rfl

private theorem singularLift_mul_block4_mul {K : Type*} [CommRing K]
    (g h A B C D : Matrix (Fin 2) (Fin 2) K) :
    singularLift g * block4 A B C D * singularLift h =
      block4 (g * A * h) (g * B) (C * h) D := by
  have hl := singularLift_mul_entry g (block4 A B C D)
  have hr := mul_singularLift_entry (singularLift g * block4 A B C D) h
  ext i j
  cases i using fin4_rec <;> cases j using fin4_rec <;>
    simp only [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, hl.1, hl.2.1, hl.2.2.1, hl.2.2.2] <;>
    dsimp only [block4, Matrix.of_apply, fin4_0, fin4_1, fin4_2, fin4_3] <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two]

private theorem singular_mul_adj {K : Type*} [CommRing K]
    (g : Matrix (Fin 2) (Fin 2) K) (hg : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1) :
    g * singularAdj g = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  cases i using fin2_rec <;> cases j using fin2_rec <;>
    dsimp only [singularAdj, Matrix.of_apply, fin2_0, fin2_1] <;>
    simp only [Matrix.one_apply, ite_true, ite_false, Fin.reduceEq] <;>
    first | ring1 | linear_combination hg

private theorem sl2_slice_sum {K : Type*} [CommRing K]
    (g : Matrix (Fin 2) (Fin 2) K) (T : Fin 4 → Matrix (Fin 4) (Fin 4) K) :
    (∑ l : Fin 4, (singularLift (singularAdj g)).transpose 0 l • T l =
      g 1 1 • T 0 + (-g 1 0) • T 1) ∧
    (∑ l : Fin 4, (singularLift (singularAdj g)).transpose 1 l • T l =
      (-g 0 1) • T 0 + g 0 0 • T 1) ∧
    (∑ l : Fin 4, (singularLift (singularAdj g)).transpose 2 l • T l = T 2) ∧
    (∑ l : Fin 4, (singularLift (singularAdj g)).transpose 3 l • T l = T 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [Fin.sum_univ_four]
     dsimp only [Matrix.transpose_apply, singularLift, singularAdj, Matrix.of_apply,
       fin4_0, fin4_1, fin4_2, fin4_3, fin2_0, fin2_1]
     simp only [zero_smul, one_smul, zero_add, add_zero])

private theorem singularAdj_one {K : Type*} [CommRing K] :
    singularAdj (1 : Matrix (Fin 2) (Fin 2) K) = 1 := by
  ext i j
  cases i using fin2_rec <;> cases j using fin2_rec <;>
    dsimp only [singularAdj, Matrix.of_apply, fin2_0, fin2_1] <;>
    simp only [Matrix.one_apply, Fin.reduceEq, ite_true, ite_false, neg_zero]

private theorem sl2_botLeft_0 {K : Type*} [CommRing K]
    (g B : Matrix (Fin 2) (Fin 2) K) (hga : g * singularAdj g = 1) :
    !![-(g * B * singularAdj g) 1 0, -(g * B * singularAdj g) 1 1; 0, 1] =
      (g 1 1 • !![-B 1 0, -B 1 1; 0, 1] + (-g 1 0) • !![B 0 0, B 0 1; -1, 0]) *
        singularAdj g := by
  have h1 : g 1 1 • !![-B 1 0, -B 1 1; 0, 1] + (-g 1 0) • !![B 0 0, B 0 1; -1, 0] =
      !![-(g * B) 1 0, -(g * B) 1 1; g 1 0, g 1 1] := by
    ext i j
    cases i using fin2_rec <;> cases j using fin2_rec <;>
      dsimp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
        fin2_0, fin2_1] <;>
      (try simp only [Matrix.mul_apply, Fin.sum_univ_two]) <;> ring1
  rw [h1]
  have h10 : (g * singularAdj g) 1 0 = 0 := by rw [hga]; rfl
  have h11 : (g * singularAdj g) 1 1 = 1 := by rw [hga]; rfl
  generalize g * B = M
  ext i j
  cases i using fin2_rec <;> cases j using fin2_rec <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_two]
     dsimp only [Matrix.of_apply, fin2_0, fin2_1])
  · ring1
  · ring1
  · rw [← h10, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [← h11, Matrix.mul_apply, Fin.sum_univ_two]

private theorem sl2_botLeft_1 {K : Type*} [CommRing K]
    (g B : Matrix (Fin 2) (Fin 2) K) (hga : g * singularAdj g = 1) :
    !![(g * B * singularAdj g) 0 0, (g * B * singularAdj g) 0 1; -1, 0] =
      ((-g 0 1) • !![-B 1 0, -B 1 1; 0, 1] + g 0 0 • !![B 0 0, B 0 1; -1, 0]) *
        singularAdj g := by
  have h1 : (-g 0 1) • !![-B 1 0, -B 1 1; 0, 1] + g 0 0 • !![B 0 0, B 0 1; -1, 0] =
      !![(g * B) 0 0, (g * B) 0 1; -g 0 0, -g 0 1] := by
    ext i j
    cases i using fin2_rec <;> cases j using fin2_rec <;>
      dsimp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
        fin2_0, fin2_1] <;>
      (try simp only [Matrix.mul_apply, Fin.sum_univ_two]) <;> ring1
  rw [h1]
  have h00 : (g * singularAdj g) 0 0 = 1 := by rw [hga]; rfl
  have h01 : (g * singularAdj g) 0 1 = 0 := by rw [hga]; rfl
  generalize g * B = M
  ext i j
  cases i using fin2_rec <;> cases j using fin2_rec <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_two]
     dsimp only [Matrix.of_apply, fin2_0, fin2_1])
  · rw [← h00, Matrix.mul_apply, Fin.sum_univ_two]; ring1
  · rw [show (-g 0 0) * singularAdj g 0 1 + (-g 0 1) * singularAdj g 1 1 =
        -(g * singularAdj g) 0 1 by rw [Matrix.mul_apply, Fin.sum_univ_two]; ring1,
      h01, neg_zero]

/-- Exact `SL₂` equivariance, with the inverse and all three mode maps displayed. -/
theorem singularFamily_sl2_equivariance {K : Type*} [CommRing K]
    (g B : Matrix (Fin 2) (Fin 2) K) (hg : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1) :
    singularFamily (g * B * singularAdj g) =
      (fun k ↦ singularLift g *
        (∑ l : Fin 4, (singularLift (singularAdj g)).transpose k l • singularFamily B l) *
          singularLift (singularAdj g)) := by
  have hga : g * singularAdj g = 1 := singular_mul_adj g hg
  have hsum := sl2_slice_sum g (singularFamily B)
  funext k
  cases k using fin4_rec
  · rw [hsum.1, singularFamily_block4_0 B, singularFamily_block4_1 B, block4_smul, block4_smul,
      block4_add]
    simp only [smul_zero, add_zero]
    rw [singularLift_mul_block4_mul, Matrix.mul_zero, Matrix.zero_mul,
      singularFamily_block4_0 (g * B * singularAdj g)]
    congr 1
    · ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
      cases i using fin2_rec <;> cases j using fin2_rec <;>
        dsimp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
          fin2_0, fin2_1] <;>
        first | ring1 | linear_combination -hg
    · exact sl2_botLeft_0 g B hga
  · rw [hsum.2.1, singularFamily_block4_0 B, singularFamily_block4_1 B, block4_smul, block4_smul,
      block4_add]
    simp only [smul_zero, add_zero]
    rw [singularLift_mul_block4_mul, Matrix.mul_zero, Matrix.zero_mul,
      singularFamily_block4_1 (g * B * singularAdj g)]
    congr 1
    · ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
      cases i using fin2_rec <;> cases j using fin2_rec <;>
        dsimp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
          fin2_0, fin2_1] <;>
        first | ring1 | linear_combination -hg
    · exact sl2_botLeft_1 g B hga
  · rw [hsum.2.2.1, singularFamily_block4_2 B, singularLift_mul_block4_mul, Matrix.mul_zero,
      Matrix.zero_mul, singularFamily_block4_2 (g * B * singularAdj g)]
  · rw [hsum.2.2.2, singularFamily_block4_3 B, singularLift_mul_block4_mul, Matrix.mul_one, hga,
      Matrix.mul_zero, Matrix.zero_mul, singularFamily_block4_3 (g * B * singularAdj g)]

private theorem singular_adj_det {K : Type*} [CommRing K]
    (g : Matrix (Fin 2) (Fin 2) K) (hg : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1) :
    singularAdj g 0 0 * singularAdj g 1 1 -
      singularAdj g 0 1 * singularAdj g 1 0 = 1 := by
  simpa [singularAdj, mul_comm] using hg

private theorem singularAdj_adj {K : Type*} [CommRing K]
    (g : Matrix (Fin 2) (Fin 2) K) : singularAdj (singularAdj g) = g := by
  ext i j
  cases i using fin2_rec <;> cases j using fin2_rec <;> simp [singularAdj]

/-- Applying the displayed `SL₂` action preserves every upper rank bound. -/
theorem hasRankLe_singularFamily_sl2 {K : Type*} [CommRing K] {r : ℕ}
    (g B : Matrix (Fin 2) (Fin 2) K) (hg : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1)
    (h : HasRankLe (singularFamily B) r) :
    HasRankLe (singularFamily (g * B * singularAdj g)) r := by
  rw [singularFamily_sl2_equivariance g B hg]
  exact hasRankLe_mul_right (singularLift (singularAdj g))
    (hasRankLe_mul_left (singularLift g)
      (hasRankLe_slice_map (singularLift (singularAdj g)).transpose h))

/-- Conjugation by a determinant-one matrix preserves upper rank bounds in both directions. -/
theorem hasRankLe_singularFamily_sl2_iff {K : Type*} [CommRing K] {r : ℕ}
    (g B : Matrix (Fin 2) (Fin 2) K) (hg : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1) :
    HasRankLe (singularFamily (g * B * singularAdj g)) r ↔
      HasRankLe (singularFamily B) r := by
  refine ⟨?_, hasRankLe_singularFamily_sl2 g B hg⟩
  intro h
  have had := singular_adj_det g hg
  have hleft := singular_mul_adj (singularAdj g) had
  rw [singularAdj_adj] at hleft
  have h' := hasRankLe_singularFamily_sl2 (singularAdj g) (g * B * singularAdj g) had h
  simp only [singularAdj_adj] at h'
  have hc : singularAdj g * (g * B * singularAdj g) * g = B := by
    calc
      _ = (singularAdj g * g) * B * (singularAdj g * g) := by
        simp only [Matrix.mul_assoc]
      _ = B := by rw [hleft, Matrix.one_mul, Matrix.mul_one]
  rwa [hc] at h'

private theorem singular_upper_jordan {K : Type*} [Field K] [IsAlgClosed K] (a b d : K) :
    ∃ g : Matrix (Fin 2) (Fin 2) K,
      g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 ∧
      ((∃ x y, g * !![a, b; 0, d] * singularAdj g = Matrix.diagonal ![x, y]) ∨
        (∃ x, g * !![a, b; 0, d] * singularAdj g = singularJordan x)) := by
  by_cases had : a = d
  · subst d
    by_cases hb : b = 0
    · subst b
      refine ⟨1, by simp, Or.inl ⟨a, a, ?_⟩⟩
      rw [singularAdj_one, Matrix.one_mul, Matrix.mul_one]
      ext i j
      cases i using fin2_rec <;> cases j using fin2_rec <;>
        dsimp only [Matrix.of_apply, fin2_0, fin2_1] <;>
        simp only [Matrix.diagonal_apply, Fin.reduceEq, ite_true, ite_false, fin2_0, fin2_1]
    · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq b zero_lt_two
      have hs₀ : s ≠ 0 := by
        rintro rfl
        exact hb (by simpa using hs.symm)
      refine ⟨!![s⁻¹, 0; 0, s], by simp [hs₀], Or.inr ⟨a, ?_⟩⟩
      subst b
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      cases i using fin2_rec <;> cases j using fin2_rec <;>
        dsimp only [singularAdj, singularJordan, Matrix.of_apply, fin2_0, fin2_1] <;>
        simp only [mul_zero, zero_mul, add_zero, zero_add, neg_zero]
      · rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hs₀, one_mul]
      · rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hs₀, one_mul, mul_inv_cancel₀ hs₀]
      · rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ hs₀, one_mul]
  · have hne : a - d ≠ 0 := sub_ne_zero.mpr had
    refine ⟨!![1, b / (a - d); 0, 1], by simp, Or.inl ⟨a, d, ?_⟩⟩
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    cases i using fin2_rec <;> cases j using fin2_rec <;>
      dsimp only [singularAdj, Matrix.of_apply, fin2_0, fin2_1] <;>
      simp only [Matrix.diagonal_apply, Fin.reduceEq, ite_true, ite_false, fin2_0, fin2_1,
        mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, neg_zero]
    rw [show a * -(b / (a - d)) + (b + b / (a - d) * d) =
        b - b / (a - d) * (a - d) by ring, div_mul_cancel₀ _ hne, sub_self]

private theorem singular_triangularize {K : Type*} [Field K] [IsAlgClosed K]
    (h₂ : (2 : K) ≠ 0) (B : Matrix (Fin 2) (Fin 2) K) :
    ∃ g : Matrix (Fin 2) (Fin 2) K,
      g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 ∧
      ∃ a b d, g * B * singularAdj g = !![a, b; 0, d] := by
  by_cases hc : B 1 0 = 0
  · refine ⟨1, by simp, B 0 0, B 0 1, B 1 1, ?_⟩
    rw [singularAdj_one, Matrix.one_mul, Matrix.mul_one]
    ext i j
    cases i using fin2_rec <;> cases j using fin2_rec <;>
      dsimp only [Matrix.of_apply, fin2_0, fin2_1]
    exact hc
  · have : NeZero (2 : K) := ⟨h₂⟩
    obtain ⟨t, ht⟩ : ∃ t : K,
        B 1 0 * (t * t) + (B 1 1 - B 0 0) * t + (-B 0 1) = 0 := by
      apply exists_quadratic_eq_zero hc
      obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq
        (discrim (B 1 0) (B 1 1 - B 0 0) (-B 0 1)) zero_lt_two
      exact ⟨s, by simpa only [pow_two] using hs.symm⟩
    refine ⟨!![0, 1; -1, t], by simp, B 1 0 * t + B 1 1, -B 1 0,
      B 0 0 - B 1 0 * t, ?_⟩
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    cases i using fin2_rec <;> cases j using fin2_rec <;>
      dsimp only [singularAdj, Matrix.of_apply, fin2_0, fin2_1] <;>
      first | ring1 | linear_combination ht

/-- Every canonical singular-family tensor over an algebraically closed field of
characteristic different from two has rank at most eight. The proof performs the two-by-two
Jordan reduction using determinant-one changes of basis. -/
theorem hasRankLe_singularFamily_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K]
    (h₂ : (2 : K) ≠ 0) (B : Matrix (Fin 2) (Fin 2) K) :
    HasRankLe (singularFamily B) 8 := by
  obtain ⟨g, hg, a, b, d, htri⟩ := singular_triangularize h₂ B
  apply (hasRankLe_singularFamily_sl2_iff g B hg).mp
  rw [htri]
  obtain ⟨h, hh, hform⟩ := singular_upper_jordan a b d
  apply (hasRankLe_singularFamily_sl2_iff h !![a, b; 0, d] hh).mp
  rcases hform with (⟨x, y, heq⟩ | ⟨x, heq⟩)
  · rw [heq]
    exact hasRankLe_singularFamily_diagonal x y
  · rw [heq]
    exact hasRankLe_singularFamily_jordan h₂ x

/-- Subcases 3B.1 and 3B.2 exhaust the canonical family over `ℂ`. -/
theorem hasRankLe_singularFamily_complex (B : Matrix (Fin 2) (Fin 2) ℂ) :
    HasRankLe (singularFamily B) 8 :=
  hasRankLe_singularFamily_of_isAlgClosed (by norm_num) B

end Maxrank444
