module

public import Maxrank444.Closure.Step1Pfaffian

/-!
# Exterior algebra for the Step 1 coefficient reduction

The six upper triangular entries represent the exterior square. Symmetric
tensors are represented by symmetric matrices, with `v ⊙ w = vwᵀ + wvᵀ`.
All calculations include arbitrary coefficients of the monic quartic; in
particular no separability or invertibility of its roots is assumed.

This module proves the algebraic preimage and contraction steps. It does not
yet prove `Gap_CoefficientExteriorReduction`: the remaining step is to deduce
annihilator contraction from `CoefficientVanishes`, using admissible spectral
frames, identity (8), and density of their perturbing vectors.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step1Closure.CoefficientExteriorReduction

open scoped BigOperators Matrix
open UpperBound.Step2Cyclic
open Module

@[elab_as_elim]
private lemma fin2_rec {motive : Fin 2 → Prop} (h0 : motive 0) (h1 : motive 1) :
    ∀ i, motive i := by
  rintro ⟨_ | _ | n, hn⟩; exacts [h0, h1, by omega]

@[elab_as_elim]
private lemma fin4_rec {motive : Fin 4 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2)
    (h3 : motive 3) : ∀ i, motive i := by
  rintro ⟨_ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, by omega]

@[elab_as_elim]
private lemma fin6_rec {motive : Fin 6 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2)
    (h3 : motive 3) (h4 : motive 4) (h5 : motive 5) : ∀ i, motive i := by
  rintro ⟨_ | _ | _ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, h4, h5, by omega]

private lemma vec4_0 {α} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
private lemma vec4_1 {α} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
private lemma vec4_2 {α} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
private lemma vec4_3 {α} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

private lemma mul_apply_fin4 (A B : AssemblyMatrix) (i j : Fin 4) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]

private lemma symm_mat4_ext {A B : AssemblyMatrix}
    (hA : A.transpose = A) (hB : B.transpose = B)
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2) (h03 : A 0 3 = B 0 3)
    (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2) (h13 : A 1 3 = B 1 3)
    (h22 : A 2 2 = B 2 2) (h23 : A 2 3 = B 2 3) (h33 : A 3 3 = B 3 3) : A = B := by
  have sym (i j : Fin 4) (h : A j i = B j i) : A i j = B i j := by
    have ha : A i j = A j i := (congrFun (congrFun hA i) j).symm
    have hb : B i j = B j i := (congrFun (congrFun hB i) j).symm
    exact ha.trans (h.trans hb.symm)
  ext i j
  cases i using fin4_rec <;> cases j using fin4_rec
  · exact h00
  · exact h01
  · exact h02
  · exact h03
  · exact sym 1 0 h01
  · exact h11
  · exact h12
  · exact h13
  · exact sym 2 0 h02
  · exact sym 2 1 h12
  · exact h22
  · exact h23
  · exact sym 3 0 h03
  · exact sym 3 1 h13
  · exact sym 3 2 h23
  · exact h33

private lemma skew_mat4_ext {A B : AssemblyMatrix}
    (hA : A.transpose = -A) (hB : B.transpose = -B)
    (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2) (h03 : A 0 3 = B 0 3)
    (h12 : A 1 2 = B 1 2) (h13 : A 1 3 = B 1 3) (h23 : A 2 3 = B 2 3) : A = B := by
  have diag (i : Fin 4) : A i i = B i i := by
    have ha : A i i = 0 := CharZero.eq_neg_self_iff.mp (congrFun (congrFun hA i) i)
    have hb : B i i = 0 := CharZero.eq_neg_self_iff.mp (congrFun (congrFun hB i) i)
    rw [ha, hb]
  have anti (i j : Fin 4) (h : A j i = B j i) : A i j = B i j := by
    have ha : -A i j = A j i := (congrFun (congrFun hA i) j).symm
    have hb : -B i j = B j i := (congrFun (congrFun hB i) j).symm
    exact neg_injective (ha.trans (h.trans hb.symm))
  ext i j
  cases i using fin4_rec <;> cases j using fin4_rec
  · exact diag 0
  · exact h01
  · exact h02
  · exact h03
  · exact anti 1 0 h01
  · exact diag 1
  · exact h12
  · exact h13
  · exact anti 2 0 h02
  · exact anti 2 1 h12
  · exact diag 2
  · exact h23
  · exact anti 3 0 h03
  · exact anti 3 1 h13
  · exact anti 3 2 h23
  · exact diag 3

abbrev ExteriorCoordinates := Fin 6 → ℂ

/-- Coordinates in the order `01,02,03,12,13,23`. -/
def exteriorMatrix (p : ExteriorCoordinates) : AssemblyMatrix :=
  !![0, p 0, p 1, p 2;
     -p 0, 0, p 3, p 4;
     -p 1, -p 3, 0, p 5;
     -p 2, -p 4, -p 5, 0]

/-- The map `∂(v∧w) = Mv⊙w - v⊙Mw` in the quartic power basis. -/
def exteriorBoundary (c : AssemblyVector) (p : ExteriorCoordinates) : AssemblyMatrix :=
  !![2 * c 0 * p 2, c 0 * p 4 + c 1 * p 2,
       c 0 * p 5 - p 0 + c 2 * p 2, -p 1 + c 3 * p 2;
     c 0 * p 4 + c 1 * p 2, 2 * p 0 + 2 * c 1 * p 4,
       p 1 + c 1 * p 5 + c 2 * p 4, p 2 - p 3 + c 3 * p 4;
     c 0 * p 5 - p 0 + c 2 * p 2, p 1 + c 1 * p 5 + c 2 * p 4,
       2 * p 3 + 2 * c 2 * p 5, p 4 + c 3 * p 5;
     -p 1 + c 3 * p 2, p 2 - p 3 + c 3 * p 4,
       p 4 + c 3 * p 5, 2 * p 5]

/-- A polynomial left inverse, defined on every symmetric tensor. -/
def exteriorPreimage (c : AssemblyVector) (H : AssemblyMatrix) : ExteriorCoordinates :=
  let f := H 3 3 / 2
  let e := H 2 3 - c 3 * f
  let d := H 2 2 / 2 - c 2 * f
  let a := H 1 3 + d - c 3 * e
  ![c 2 * a + c 0 * f - H 0 2, c 3 * a - H 0 3, a, d, e, f]

private def compVec (c : AssemblyVector) : AssemblyMatrix :=
  !![0, 0, 0, -c 0;
     1, 0, 0, -c 1;
     0, 1, 0, -c 2;
     0, 0, 1, -c 3]

private lemma exteriorMatrix_transpose_aux (q : ExteriorCoordinates) :
    (exteriorMatrix q).transpose = -exteriorMatrix q := by
  ext i j
  cases i using fin4_rec <;> cases j using fin4_rec <;>
    first | rfl | exact neg_zero.symm | exact (neg_neg _).symm

private lemma exteriorBoundary_transpose (c : AssemblyVector) (p : ExteriorCoordinates) :
    (exteriorBoundary c p).transpose = exteriorBoundary c p := by
  ext i j
  cases i using fin4_rec <;> cases j using fin4_rec <;> rfl

private lemma exteriorBoundary_eq_commutator (c : AssemblyVector) (p : ExteriorCoordinates) :
    exteriorBoundary c p =
      compVec c * exteriorMatrix p - exteriorMatrix p * (compVec c).transpose := by
  have hsym : (compVec c * exteriorMatrix p - exteriorMatrix p * (compVec c).transpose).transpose =
      compVec c * exteriorMatrix p - exteriorMatrix p * (compVec c).transpose := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, exteriorMatrix_transpose_aux, Matrix.mul_neg, Matrix.neg_mul,
      sub_neg_eq_add, neg_add_eq_sub]
  have hpc (i : Fin 6) (j : Fin 4) : p i * c j = c j * p i := mul_comm _ _
  refine symm_mat4_ext (exteriorBoundary_transpose c p) hsym ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    rw [Matrix.sub_apply, mul_apply_fin4, mul_apply_fin4]
    dsimp [exteriorBoundary, compVec, exteriorMatrix, vec4_0, vec4_1, vec4_2, vec4_3]
    simp only [zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add,
      neg_mul, mul_neg, neg_neg, two_mul, add_mul, hpc]
    abel

/-- Recovering the six exterior coefficients proves injectivity without
dimension counting. -/
theorem exteriorPreimage_boundary (c : AssemblyVector) (p : ExteriorCoordinates) :
    exteriorPreimage c (exteriorBoundary c p) = p := by
  have h2 (x : ℂ) : 2 * x / 2 = x := mul_div_cancel_left₀ x two_ne_zero
  have hf : exteriorBoundary c p 3 3 / 2 = p 5 := by
    dsimp [exteriorBoundary, vec4_3]; exact h2 _
  have he : exteriorBoundary c p 2 3 - c 3 * p 5 = p 4 := by
    dsimp [exteriorBoundary, vec4_2, vec4_3]; abel
  have hd : exteriorBoundary c p 2 2 / 2 - c 2 * p 5 = p 3 := by
    dsimp [exteriorBoundary, vec4_2]
    rw [add_div, h2, mul_assoc, h2]; abel
  have ha : exteriorBoundary c p 1 3 + p 3 - c 3 * p 4 = p 2 := by
    dsimp [exteriorBoundary, vec4_1, vec4_3]; abel
  ext i
  cases i using fin6_rec
  · change c 2 * _ + c 0 * _ - exteriorBoundary c p 0 2 = p 0
    rw [hf, he, hd, ha]; dsimp [exteriorBoundary, vec4_0, vec4_2]; abel
  · change c 3 * _ - exteriorBoundary c p 0 3 = p 1
    rw [hf, he, hd, ha]; dsimp [exteriorBoundary, vec4_0, vec4_3]; abel
  · change exteriorBoundary c p 1 3 + _ - c 3 * _ = p 2
    rw [hf, he, hd, ha]
  · change exteriorBoundary c p 2 2 / 2 - c 2 * _ = p 3
    rw [hf, hd]
  · change exteriorBoundary c p 2 3 - c 3 * _ = p 4
    rw [hf, he]
  · exact hf

theorem exteriorBoundary_injective (c : AssemblyVector) :
    Function.Injective (exteriorBoundary c) :=
  Function.LeftInverse.injective (exteriorPreimage_boundary c)

/-- The coordinate formula is the intrinsic companion commutator. -/
theorem exteriorBoundary_eq (m : Polynomial ℂ) (p : ExteriorCoordinates) :
    exteriorBoundary (fun i ↦ m.coeff i) p =
      companion m * exteriorMatrix p - exteriorMatrix p * (companion m).transpose :=
  exteriorBoundary_eq_commutator (fun i ↦ m.coeff i) p

/-- The multiplication map from symmetric tensors to the cyclic quartic. -/
def productProjection (c : AssemblyVector) (H : AssemblyMatrix) : AssemblyVector :=
  let q := 2 * H 1 3 + H 2 2 - 2 * c 3 * H 2 3 + (c 3 ^ 2 - c 2) * H 3 3
  let r := 2 * H 2 3 - c 3 * H 3 3
  ![H 0 0 - c 0 * q,
    2 * H 0 1 - c 1 * q - c 0 * r,
    2 * H 0 2 + H 1 1 - c 2 * q - c 1 * r - c 0 * H 3 3,
    2 * H 0 3 + 2 * H 1 2 - c 3 * q - c 2 * r - c 1 * H 3 3]

private def ppQ (c : AssemblyVector) (H : AssemblyMatrix) : ℂ :=
  2 * H 1 3 + H 2 2 - 2 * c 3 * H 2 3 + (c 3 ^ 2 - c 2) * H 3 3

private def ppR (c : AssemblyVector) (H : AssemblyMatrix) : ℂ :=
  2 * H 2 3 - c 3 * H 3 3

private lemma productProjection_eq (c : AssemblyVector) (H : AssemblyMatrix) :
    productProjection c H =
      ![H 0 0 - c 0 * ppQ c H,
        2 * H 0 1 - c 1 * ppQ c H - c 0 * ppR c H,
        2 * H 0 2 + H 1 1 - c 2 * ppQ c H - c 1 * ppR c H - c 0 * H 3 3,
        2 * H 0 3 + 2 * H 1 2 - c 3 * ppQ c H - c 2 * ppR c H - c 1 * H 3 3] := rfl

private lemma ppQ_boundary (c : AssemblyVector) (p : ExteriorCoordinates) :
    ppQ c (exteriorBoundary c p) = 2 * p 2 := by
  dsimp [ppQ, exteriorBoundary, vec4_0, vec4_1, vec4_2, vec4_3]; ring

private lemma ppR_boundary (c : AssemblyVector) (p : ExteriorCoordinates) :
    ppR c (exteriorBoundary c p) = 2 * p 4 := by
  dsimp [ppR, exteriorBoundary, vec4_0, vec4_1, vec4_2, vec4_3]; ring

/-- Multiplication kills the exterior boundary. -/
theorem productProjection_boundary (c : AssemblyVector) (p : ExteriorCoordinates) :
    productProjection c (exteriorBoundary c p) = 0 := by
  rw [productProjection_eq, ppQ_boundary, ppR_boundary]
  ext i
  cases i using fin4_rec <;>
    (dsimp [exteriorBoundary, vec4_0, vec4_1, vec4_2, vec4_3];
     simp only [mul_add, mul_sub, mul_neg, mul_left_comm _ (2 : ℂ), ← mul_assoc]; abel)

private lemma ppQ_sub (c : AssemblyVector) (H J : AssemblyMatrix) :
    ppQ c (H - J) = ppQ c H - ppQ c J := by
  dsimp [ppQ]; simp only [mul_sub]; abel

private lemma ppR_sub (c : AssemblyVector) (H J : AssemblyMatrix) :
    ppR c (H - J) = ppR c H - ppR c J := by
  dsimp [ppR]; simp only [mul_sub]; abel

theorem productProjection_sub (c : AssemblyVector) (H J : AssemblyMatrix) :
    productProjection c (H - J) = productProjection c H - productProjection c J := by
  rw [productProjection_eq, productProjection_eq, productProjection_eq, ppQ_sub, ppR_sub]
  ext i
  cases i using fin4_rec <;>
    (dsimp [vec4_0, vec4_1, vec4_2, vec4_3]; simp only [mul_sub]; abel)

/-- A section of multiplication, used only to state the exact remainder. -/
def productSection (q : AssemblyVector) : AssemblyMatrix :=
  !![q 0, q 1 / 2, 0, 0;
     q 1 / 2, q 2, q 3 / 2, 0;
     0, q 3 / 2, 0, 0;
     0, 0, 0, 0]

private lemma productSection_transpose (q : AssemblyVector) :
    (productSection q).transpose = productSection q := by
  ext i j
  cases i using fin4_rec <;> cases j using fin4_rec <;> rfl

theorem productSection_zero : productSection 0 = 0 := by
  ext i j
  cases i using fin4_rec <;> cases j using fin4_rec <;>
    first | rfl | exact zero_div (2 : ℂ)

private def preF (H : AssemblyMatrix) : ℂ := H 3 3 / 2
private def preE (c : AssemblyVector) (H : AssemblyMatrix) : ℂ := H 2 3 - c 3 * preF H
private def preD (c : AssemblyVector) (H : AssemblyMatrix) : ℂ := H 2 2 / 2 - c 2 * preF H
private def preA (c : AssemblyVector) (H : AssemblyMatrix) : ℂ :=
  H 1 3 + preD c H - c 3 * preE c H

private lemma exteriorPreimage_eq (c : AssemblyVector) (H : AssemblyMatrix) :
    exteriorPreimage c H =
      ![c 2 * preA c H + c 0 * preF H - H 0 2, c 3 * preA c H - H 0 3,
        preA c H, preD c H, preE c H, preF H] := rfl

private lemma ppQ_eq_two_preA (c : AssemblyVector) (H : AssemblyMatrix) :
    ppQ c H = 2 * preA c H := by
  dsimp [ppQ, preA, preD, preE, preF]; ring

private lemma ppR_eq_two_preE (c : AssemblyVector) (H : AssemblyMatrix) :
    ppR c H = 2 * preE c H := by
  dsimp [ppR, preE, preF]; ring

theorem exteriorBoundary_preimage (c : AssemblyVector) (H : AssemblyMatrix)
    (hH : H.transpose = H) :
    exteriorBoundary c (exteriorPreimage c H) =
      H - productSection (productProjection c H) := by
  rw [exteriorPreimage_eq, productProjection_eq, ppQ_eq_two_preA, ppR_eq_two_preE]
  have h33 : H 3 3 = 2 * preF H := by dsimp [preF]; rw [mul_div_cancel₀ _ two_ne_zero]
  have h23 : H 2 3 = preE c H + c 3 * preF H := by dsimp [preE]; abel
  have h22 : H 2 2 = 2 * preD c H + 2 * c 2 * preF H := by
    dsimp [preD]; rw [mul_sub, mul_div_cancel₀ _ two_ne_zero, mul_assoc]; abel
  have h13 : H 1 3 = preA c H - preD c H + c 3 * preE c H := by dsimp [preA]; abel
  have h2d (x : ℂ) : (2 : ℂ) * x / 2 = x := mul_div_cancel_left₀ x two_ne_zero
  refine symm_mat4_ext (exteriorBoundary_transpose c _)
    (by rw [Matrix.transpose_sub, hH, productSection_transpose]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · dsimp [exteriorBoundary, productSection, vec4_0]; rw [← mul_assoc, mul_comm (c 0) 2]; abel
  · dsimp [exteriorBoundary, productSection, vec4_0, vec4_1]
    simp only [sub_div, mul_left_comm _ (2 : ℂ), h2d]; abel
  · dsimp [exteriorBoundary, productSection, vec4_0, vec4_2]; abel
  · dsimp [exteriorBoundary, productSection, vec4_0, vec4_3]; abel
  · dsimp [exteriorBoundary, productSection, vec4_1, vec4_2]; rw [h33]
    simp only [mul_add, mul_sub, mul_left_comm _ (2 : ℂ), ← mul_assoc]; abel
  · dsimp [exteriorBoundary, productSection, vec4_1, vec4_2, vec4_3]; rw [h33]
    simp only [sub_div, add_div, mul_left_comm _ (2 : ℂ), h2d]; abel
  · dsimp [exteriorBoundary, productSection, vec4_1, vec4_3]; rw [h13]; abel
  · dsimp [exteriorBoundary, productSection, vec4_2]; rw [h22]; abel
  · dsimp [exteriorBoundary, productSection, vec4_2, vec4_3]; rw [h23]; abel
  · dsimp [exteriorBoundary, productSection, vec4_3]; rw [h33]; abel

/-- Exactness `im ∂ = ker π`, with the preimage explicitly specified. -/
theorem exists_exteriorBoundary_iff (c : AssemblyVector) (H : AssemblyMatrix)
    (hH : H.transpose = H) :
    (∃ p, exteriorBoundary c p = H) ↔ productProjection c H = 0 := by
  constructor
  · rintro ⟨p, rfl⟩
    exact productProjection_boundary c p
  · intro h
    refine ⟨exteriorPreimage c H, ?_⟩
    simpa [h, productSection_zero] using exteriorBoundary_preimage c H hH

/-- The symmetric tensor convention used by `SymmetricRelation`. -/
def symmetricMatrix (v w : AssemblyVector) : AssemblyMatrix :=
  Matrix.vecMulVec v w + Matrix.vecMulVec w v

private theorem quotientVec_expansion (c v w : AssemblyVector) :
    quotientVec c v w =
      ![v 1 * w 3 + v 2 * w 2 + v 3 * w 1 - c 3 * (v 2 * w 3 + v 3 * w 2) +
          (c 3 ^ 2 - c 2) * (v 3 * w 3),
        v 2 * w 3 + v 3 * w 2 - c 3 * (v 3 * w 3), v 3 * w 3, 0] := rfl

private lemma ppQ_symmetricMatrix (c v w : AssemblyVector) :
    ppQ c (symmetricMatrix v w) = 2 * quotientVec c v w 0 := by
  rw [quotientVec_expansion]
  dsimp [ppQ, symmetricMatrix, Matrix.vecMulVec, vec4_0]; ring

private lemma ppR_symmetricMatrix (c v w : AssemblyVector) :
    ppR c (symmetricMatrix v w) = 2 * quotientVec c v w 1 := by
  rw [quotientVec_expansion]
  dsimp [ppR, symmetricMatrix, Matrix.vecMulVec, vec4_1]; ring

theorem productProjection_symmetricMatrix (c v w : AssemblyVector) :
    productProjection c (symmetricMatrix v w) = 2 • productVec c v w := by
  rw [productProjection_eq, ppQ_symmetricMatrix, ppR_symmetricMatrix]
  have hq2 : quotientVec c v w 2 = v 3 * w 3 := by rw [quotientVec_expansion]; rfl
  have hvw (i j : Fin 4) : w i * v j = v j * w i := mul_comm _ _
  ext i
  cases i using fin4_rec <;>
    (simp only [Pi.smul_apply, two_smul];
     dsimp [symmetricMatrix, Matrix.vecMulVec, productVec, vec4_0, vec4_1, vec4_2, vec4_3];
     try rw [hq2]
     simp only [two_mul, mul_add, hvw]; abel)

/-- A product-balanced pair has a unique exterior preimage. -/
theorem balanced_pair_preimage (m : Polynomial ℂ) (hm : m.Monic)
    (hd : m.natDegree = 4) (p k u v : AssemblyVector)
    (h : encode m p * encode m u = encode m k * encode m v) :
    ∃! q : ExteriorCoordinates,
      exteriorBoundary (fun i ↦ m.coeff i) q =
        symmetricMatrix p u - symmetricMatrix k v := by
  have hp : productVec (fun i ↦ m.coeff i) p u =
      productVec (fun i ↦ m.coeff i) k v :=
    encode_injective m hm hd (by simpa only [mul_encode m hm hd] using h)
  have hzero : productProjection (fun i ↦ m.coeff i)
      (symmetricMatrix p u - symmetricMatrix k v) = 0 := by
    rw [productProjection_sub, productProjection_symmetricMatrix,
      productProjection_symmetricMatrix, hp, sub_self]
  have hs : (symmetricMatrix p u - symmetricMatrix k v).transpose =
      symmetricMatrix p u - symmetricMatrix k v := by
    simp [symmetricMatrix, Matrix.transpose_sub, Matrix.transpose_add, add_comm]
  obtain ⟨q, hq⟩ := (exists_exteriorBoundary_iff _ _ hs).mpr hzero
  exact ⟨q, hq, fun r hr ↦ exteriorBoundary_injective _ (hr.trans hq.symm)⟩

/-- Contraction by the annihilator detects the exterior square of a plane.
The argument is independent of the cyclic algebra and of a pairing. -/
theorem contraction_supported_on_plane (K : Submodule ℂ AssemblyVector)
    (b : Basis (Fin 2) ℂ K)
    (P : Module.Dual ℂ AssemblyVector →ₗ[ℂ] AssemblyVector)
    (hskew : ∀ f g : Module.Dual ℂ AssemblyVector, f (P g) = -g (P f))
    (hkill : ∀ f ∈ K.dualAnnihilator, P f = 0) :
    ∃ β : ℂ, ∀ l : Module.Dual ℂ AssemblyVector,
      P l = β • (l (b 1) • (b 0 : AssemblyVector) -
        l (b 0) • (b 1 : AssemblyVector)) := by
  classical
  obtain ⟨f, hf⟩ := (b.coord 0).exists_extend
  obtain ⟨g, hg⟩ := (b.coord 1).exists_extend
  have hmem (l : Module.Dual ℂ AssemblyVector) : P l ∈ K := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff K (P l)).mp
    intro t ht
    rw [hskew t l, hkill t ht, map_zero, neg_zero]
  have hrepr (v : K) : (v : AssemblyVector) =
      f v • (b 0 : AssemblyVector) + g v • (b 1 : AssemblyVector) := by
    have h := congrArg (fun w : K ↦ (w : AssemblyVector)) (b.sum_repr v)
    rw [show f v = b.repr v 0 from LinearMap.congr_fun hf v,
      show g v = b.repr v 1 from LinearMap.congr_fun hg v]
    simpa only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul] using h.symm
  have hff : f (P f) = 0 := CharZero.eq_neg_self_iff.mp (hskew f f)
  have hgg : g (P g) = 0 := CharZero.eq_neg_self_iff.mp (hskew g g)
  have hPf : P f = (-f (P g)) • (b 1 : AssemblyVector) := by
    simpa [hff, hskew g f] using hrepr ⟨P f, hmem f⟩
  have hPg : P g = f (P g) • (b 0 : AssemblyVector) := by
    simpa [hgg] using hrepr ⟨P g, hmem g⟩
  refine ⟨f (P g), fun l ↦ ?_⟩
  have hfl : f (P l) = f (P g) * l (b 1) := by
    rw [hskew f l, hPf, map_smul, smul_eq_mul]
    ring
  have hgl : g (P l) = -(f (P g) * l (b 0)) := by
    rw [hskew g l]
    conv_lhs => rw [hPg]
    rw [map_smul, smul_eq_mul]
  calc
    P l = f (P l) • (b 0 : AssemblyVector) +
        g (P l) • (b 1 : AssemblyVector) := hrepr ⟨P l, hmem l⟩
    _ = _ := by
      rw [hfl, hgl]
      simp [smul_smul, neg_smul, sub_eq_add_neg]

/-- A bivector acts on covectors by contraction. -/
def contractionMap (q : ExteriorCoordinates) :
    Module.Dual ℂ AssemblyVector →ₗ[ℂ] AssemblyVector :=
  (Matrix.toLin' (exteriorMatrix q)).comp (dotProductEquiv ℂ (Fin 4)).symm.toLinearMap

theorem exteriorMatrix_transpose (q : ExteriorCoordinates) :
    (exteriorMatrix q).transpose = -exteriorMatrix q :=
  exteriorMatrix_transpose_aux q

theorem contractionMap_skew (q : ExteriorCoordinates)
    (f g : Module.Dual ℂ AssemblyVector) :
    f (contractionMap q g) = -g (contractionMap q f) := by
  let u := (dotProductEquiv ℂ (Fin 4)).symm f
  let v := (dotProductEquiv ℂ (Fin 4)).symm g
  have hf : dotProductEquiv ℂ (Fin 4) u = f := LinearEquiv.apply_symm_apply _ f
  have hg : dotProductEquiv ℂ (Fin 4) v = g := LinearEquiv.apply_symm_apply _ g
  change f ((exteriorMatrix q).mulVec v) = -g ((exteriorMatrix q).mulVec u)
  rw [← hf, ← hg]
  change u ⬝ᵥ (exteriorMatrix q).mulVec v = -(v ⬝ᵥ (exteriorMatrix q).mulVec u)
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, exteriorMatrix_transpose,
    Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]

/-- Explicit contraction form of `P ∈ ∧²K`. -/
theorem exterior_contraction_supported_on_plane (K : Submodule ℂ AssemblyVector)
    (b : Basis (Fin 2) ℂ K) (q : ExteriorCoordinates)
    (hkill : ∀ f ∈ K.dualAnnihilator, contractionMap q f = 0) :
    ∃ β : ℂ, ∀ l : Module.Dual ℂ AssemblyVector,
      contractionMap q l = β • (l (b 1) • (b 0 : AssemblyVector) -
        l (b 0) • (b 1 : AssemblyVector)) :=
  contraction_supported_on_plane K b (contractionMap q) (contractionMap_skew q) hkill

/-- Coordinates of the wedge of two vectors. -/
def wedgeCoordinates (p k : AssemblyVector) : ExteriorCoordinates :=
  ![p 0 * k 1 - k 0 * p 1, p 0 * k 2 - k 0 * p 2, p 0 * k 3 - k 0 * p 3,
    p 1 * k 2 - k 1 * p 2, p 1 * k 3 - k 1 * p 3, p 2 * k 3 - k 2 * p 3]

theorem exteriorMatrix_wedge (p k : AssemblyVector) :
    exteriorMatrix (wedgeCoordinates p k) =
      Matrix.vecMulVec p k - Matrix.vecMulVec k p := by
  have hskew : (Matrix.vecMulVec p k - Matrix.vecMulVec k p).transpose =
      -(Matrix.vecMulVec p k - Matrix.vecMulVec k p) := by
    rw [Matrix.transpose_sub, Matrix.transpose_vecMulVec, Matrix.transpose_vecMulVec, neg_sub]
  refine skew_mat4_ext (exteriorMatrix_transpose _) hskew rfl rfl rfl rfl rfl rfl

theorem exteriorMatrix_smul (a : ℂ) (q : ExteriorCoordinates) :
    exteriorMatrix (a • q) = a • exteriorMatrix q := by
  have hskew : (a • exteriorMatrix q).transpose = -(a • exteriorMatrix q) := by
    rw [Matrix.transpose_smul, exteriorMatrix_transpose, smul_neg]
  refine skew_mat4_ext (exteriorMatrix_transpose _) hskew rfl rfl rfl rfl rfl rfl

theorem contractionMap_smul (a : ℂ) (q : ExteriorCoordinates) :
    contractionMap (a • q) = a • contractionMap q := by
  ext l i
  simp [contractionMap, exteriorMatrix_smul]

theorem contractionMap_wedge (p k : AssemblyVector)
    (l : Module.Dual ℂ AssemblyVector) :
    contractionMap (wedgeCoordinates p k) l = l k • p - l p • k := by
  let z := (dotProductEquiv ℂ (Fin 4)).symm l
  have hl (v : AssemblyVector) : v ⬝ᵥ z = l v := by
    rw [dotProduct_comm]
    exact LinearMap.congr_fun ((dotProductEquiv ℂ (Fin 4)).apply_symm_apply l) v
  change (exteriorMatrix (wedgeCoordinates p k)).mulVec z = _
  simp only [exteriorMatrix_wedge, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec,
    op_smul_eq_smul, hl]

theorem exteriorMatrix_injective : Function.Injective exteriorMatrix := by
  intro p q h
  ext i
  cases i using fin6_rec
  · exact congrFun (congrFun h 0) 1
  · exact congrFun (congrFun h 0) 2
  · exact congrFun (congrFun h 0) 3
  · exact congrFun (congrFun h 1) 2
  · exact congrFun (congrFun h 1) 3
  · exact congrFun (congrFun h 2) 3

theorem contractionMap_injective : Function.Injective contractionMap := by
  intro p q h
  apply exteriorMatrix_injective
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  have hv := congrArg (fun P ↦ P (dotProductEquiv ℂ (Fin 4) v)) h
  simpa [contractionMap] using hv

/-- The annihilator condition puts the unique preimage on the single line
spanned by the basis wedge, including the zero preimage. -/
theorem exterior_eq_wedge_of_contraction (K : Submodule ℂ AssemblyVector)
    (b : Basis (Fin 2) ℂ K) (q : ExteriorCoordinates)
    (hkill : ∀ f ∈ K.dualAnnihilator, contractionMap q f = 0) :
    ∃ β : ℂ, q = β • wedgeCoordinates (b 0) (b 1) := by
  obtain ⟨β, hβ⟩ := exterior_contraction_supported_on_plane K b q hkill
  refine ⟨β, contractionMap_injective ?_⟩
  apply LinearMap.ext
  intro l
  simpa [contractionMap_smul, contractionMap_wedge] using hβ l

theorem exteriorBoundary_smul (c : AssemblyVector) (a : ℂ) (q : ExteriorCoordinates) :
    exteriorBoundary c (a • q) = a • exteriorBoundary c q := by
  rw [exteriorBoundary_eq_commutator, exteriorMatrix_smul, Matrix.mul_smul, Matrix.smul_mul,
    ← smul_sub, ← exteriorBoundary_eq_commutator]

theorem exteriorBoundary_wedge (m : Polynomial ℂ) (p k : AssemblyVector) :
    exteriorBoundary (fun i ↦ m.coeff i) (wedgeCoordinates p k) =
      symmetricMatrix ((companion m).mulVec p) k -
        symmetricMatrix p ((companion m).mulVec k) := by
  rw [exteriorBoundary_eq, exteriorMatrix_wedge]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.vecMul_transpose, symmetricMatrix]
  abel

/-- The last exterior step of §4.2, with its sign matched to the coefficient
of `M` in `PlaneSymmetricRelation`. -/
theorem boundary_on_plane (m : Polynomial ℂ) (K : Submodule ℂ AssemblyVector)
    (b : Basis (Fin 2) ℂ K) (H : AssemblyMatrix) (q : ExteriorCoordinates)
    (hq : exteriorBoundary (fun i ↦ m.coeff i) q = H)
    (hkill : ∀ f ∈ K.dualAnnihilator, contractionMap q f = 0) :
    ∃ β : ℂ, H = β •
      (symmetricMatrix (b 0) ((companion m).mulVec (b 1)) -
        symmetricMatrix (b 1) ((companion m).mulVec (b 0))) := by
  obtain ⟨β, hβ⟩ := exterior_eq_wedge_of_contraction K b q hkill
  refine ⟨-β, ?_⟩
  rw [← hq, hβ, exteriorBoundary_smul, exteriorBoundary_wedge]
  have hs (v w : AssemblyVector) : symmetricMatrix v w = symmetricMatrix w v :=
    add_comm _ _
  rw [hs ((companion m).mulVec (b 0)) (b 1)]
  simp only [smul_sub, neg_smul]
  abel

/-- Equality of the concrete symmetric tensors implies the existing intrinsic
relation, tested by arbitrary covectors. -/
theorem symmetricRelation_of_matrix_eq (p k u v : AssemblyVector)
    (h : symmetricMatrix p u = symmetricMatrix k v) : SymmetricRelation p k u v := by
  intro f g
  let F := (dotProductEquiv ℂ (Fin 4)).symm f
  let G := (dotProductEquiv ℂ (Fin 4)).symm g
  have hf (w : AssemblyVector) : F ⬝ᵥ w = f w :=
    LinearMap.congr_fun ((dotProductEquiv ℂ (Fin 4)).apply_symm_apply f) w
  have hg (w : AssemblyVector) : G ⬝ᵥ w = g w :=
    LinearMap.congr_fun ((dotProductEquiv ℂ (Fin 4)).apply_symm_apply g) w
  have he := congrArg (fun H : AssemblyMatrix ↦ F ⬝ᵥ H.mulVec G) h
  simp only [symmetricMatrix, Matrix.add_mulVec, dotProduct_add,
    Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul] at he
  rw [dotProduct_comm u G, dotProduct_comm p G,
    dotProduct_comm v G, dotProduct_comm k G] at he
  simp only [hf, hg] at he
  simpa only [mul_comm (g _)] using he

/-- Once the contraction has been obtained, the remainder of the coefficient
lemma is exact linear algebra. The basis pair suffices; no extra uniformity
over all pairs in the plane is needed. -/
theorem affineLift_of_contracted_preimage (m : Polynomial ℂ) (A : AssemblyMatrix)
    (K : Submodule ℂ AssemblyVector) (b : Basis (Fin 2) ℂ K) (q : ExteriorCoordinates)
    (hq : exteriorBoundary (fun i ↦ m.coeff i) q =
      symmetricMatrix (b 0) (A.mulVec (b 1)) - symmetricMatrix (b 1) (A.mulVec (b 0)))
    (hkill : ∀ f ∈ K.dualAnnihilator, contractionMap q f = 0) :
    AffineLift (companion m) A K := by
  obtain ⟨β, hβ⟩ := boundary_on_plane m K b _ q hq hkill
  have heq : symmetricMatrix (b 0) ((A - β • companion m).mulVec (b 1)) =
      symmetricMatrix (b 1) ((A - β • companion m).mulVec (b 0)) := by
    ext i j
    have he := congrArg (fun H : AssemblyMatrix ↦ H i j) hβ
    simp only [symmetricMatrix, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, mul_add, mul_sub, sub_mul, mul_left_comm _ β, mul_assoc] at he ⊢
    rw [← sub_eq_zero] at he ⊢
    rw [← he]; abel
  obtain ⟨f, hf⟩ := (b.coord 0).exists_extend
  obtain ⟨g, hg⟩ := (b.coord 1).exists_extend
  have hfp : f (b 0) = 1 := by simpa using LinearMap.congr_fun hf (b 0)
  have hfk : f (b 1) = 0 := by simpa using LinearMap.congr_fun hf (b 1)
  have hgp : g (b 0) = 0 := by simpa using LinearMap.congr_fun hg (b 0)
  have hgk : g (b 1) = 1 := by simpa using LinearMap.congr_fun hg (b 1)
  obtain ⟨α, hu, hv⟩ := scalar_pair_of_symmetricRelation (b 0) (b 1) _ _
    f g hfp hfk hgp hgk (symmetricRelation_of_matrix_eq _ _ _ _ heq)
  have hlin : (Matrix.toLin' (A - β • companion m)).comp K.subtype = α • K.subtype := by
    apply b.ext
    intro i
    cases i using fin2_rec
    · exact hv
    · exact hu
  refine ⟨α, β, fun x hx ↦ ?_⟩
  have ha : (A - β • companion m).mulVec x = α • x :=
    LinearMap.congr_fun hlin ⟨x, hx⟩
  calc
    (A - (α • 1 + β • companion m)).mulVec x =
        (A - β • companion m).mulVec x - α • x := by
      simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      abel
    _ = 0 := by rw [ha, sub_self]

/-- The exterior preimage supplied by cyclic product balance, in the actual
quotient algebra appearing in the gap statement. -/
theorem cyclicProductBalanced_preimage (M A : AssemblyMatrix)
    (K : Submodule ℂ AssemblyVector) (h : CyclicProductBalanced M A K)
    (x : AssemblyVector) (hx : x ∈ K) (y : AssemblyVector) (hy : y ∈ K) :
    ∃ (m : Polynomial ℂ) (hm : m.Monic) (_hd : m.natDegree = 4)
      (e : AssemblyVector ≃ₗ[ℂ] D m),
      (∀ v, e (M.mulVec v) = AdjoinRoot.root m * e v) ∧
      ∃! q : ExteriorCoordinates,
        exteriorBoundary (fun i ↦ m.coeff i) q =
          symmetricMatrix (coordinates m hm (e x)) (coordinates m hm (e (A.mulVec y))) -
          symmetricMatrix (coordinates m hm (e y)) (coordinates m hm (e (A.mulVec x))) := by
  obtain ⟨m, e, hm, hd, hM, hbal⟩ := h
  refine ⟨m, hm, hd, e, hM, ?_⟩
  apply balanced_pair_preimage m hm hd
  simpa only [encode_coordinates m hm hd] using hbal x hx y hy

end Maxrank444.Step1Closure.CoefficientExteriorReduction
