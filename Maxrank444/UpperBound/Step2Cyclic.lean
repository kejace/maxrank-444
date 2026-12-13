module

public import Maxrank444.Foundations.TensorRank
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Exact identities for the cyclic quartic algebra

The algebra is the actual quotient `AdjoinRoot m`, without any separability assumption.
`encode` identifies it with the four coefficients of its unique representative.
The coordinate formulas below are polynomial identities, valid even in positive characteristic.
The final left-kernel statement includes the hypothesis `x* A = (Ax)*` from §3 of
`docs/research/step2_c2c3_proof.md` (see also audit patches P1–P2).
-/

@[expose] public section

noncomputable section

namespace Maxrank444.UpperBound.Step2Cyclic

open Polynomial
open scoped Classical

@[elab_as_elim]
private lemma fin4_rec {motive : Fin 4 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2)
    (h3 : motive 3) : ∀ i, motive i := by
  rintro ⟨_ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, by omega]

variable {K : Type*} [Field K]

abbrev Vec (K : Type*) := Fin 4 → K

def p4 (a b : Vec K) := a 1 * b 3 + a 2 * b 2 + a 3 * b 1
def p5 (a b : Vec K) := a 2 * b 3 + a 3 * b 2
def p6 (a b : Vec K) := a 3 * b 3

/-- The three coefficients of the ordinary division quotient. -/
def quotientVec (c a b : Vec K) : Vec K :=
  ![p4 a b - c 3 * p5 a b + (c 3 ^ 2 - c 2) * p6 a b,
    p5 a b - c 3 * p6 a b, p6 a b, 0]

/-- Multiplication modulo `X⁴ + c₃X³ + c₂X² + c₁X + c₀`. -/
def productVec (c a b : Vec K) : Vec K :=
  let q := quotientVec c a b
  ![a 0 * b 0 - c 0 * q 0,
    a 0 * b 1 + a 1 * b 0 - c 1 * q 0 - c 0 * q 1,
    a 0 * b 2 + a 1 * b 1 + a 2 * b 0 - c 2 * q 0 - c 1 * q 1 - c 0 * q 2,
    a 0 * b 3 + a 1 * b 2 + a 2 * b 1 + a 3 * b 0 -
      c 3 * q 0 - c 2 * q 1 - c 1 * q 2]

private theorem ofFn_four (a : Vec K) :
    ofFn 4 a = C (a 0) + C (a 1) * X + C (a 2) * X ^ 2 + C (a 3) * X ^ 3 := by
  classical
  simp [ofFn_eq_sum_monomial, Fin.sum_univ_succ, ← C_mul_X_pow_eq_monomial, add_assoc]

private theorem coordinate_division (c a b : Vec K) :
    ofFn 4 (productVec c a b) + (X ^ 4 + ofFn 4 c) * ofFn 4 (quotientVec c a b) =
      ofFn 4 a * ofFn 4 b := by
  classical
  simp only [ofFn_four, productVec, quotientVec, p4, p5, p6, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, C_0]
  simp only [map_add, map_sub, map_mul, map_pow]
  ring

variable (m : K[X]) (hm : m.Monic) (hd : m.natDegree = 4)

include hm hd

/-- The cyclic quotient algebra `K[X]/(m)`. -/
abbrev D := AdjoinRoot m

/-- The unique polynomial representative of degree less than four. -/
def representative : D m →ₗ[K] K[X] := AdjoinRoot.modByMonicHom hm

omit hd in
@[simp] theorem mk_representative (a : D m) : AdjoinRoot.mk m (representative m hm a) = a :=
  AdjoinRoot.mk_leftInverse hm a

theorem representative_degree (a : D m) : (representative m hm a).degree < 4 := by
  induction a using AdjoinRoot.induction_on with
  | ih p =>
    change (p %ₘ m).degree < 4
    simpa [degree_eq_natDegree hm.ne_zero, hd] using degree_modByMonic_lt p hm

theorem representative_natDegree (a : D m) : (representative m hm a).natDegree < 4 := by
  by_cases h : representative m hm a = 0
  · simp [h]
  · exact (natDegree_lt_iff_degree_lt h).mpr (representative_degree m hm hd a)

/-- Coefficients in the standard basis `1,z,z²,z³`. -/
def coordinates (a : D m) : Vec K := fun i ↦ (representative m hm a).coeff i

/-- Send four coefficients to their residue class. -/
def encode (a : Vec K) : D m := AdjoinRoot.mk m (ofFn 4 a)

@[simp] theorem representative_encode (a : Vec K) :
    representative m hm (encode m a) = ofFn 4 a := by
  classical
  exact (modByMonic_eq_self_iff hm).mpr
    (by simpa [degree_eq_natDegree hm.ne_zero, hd] using ofFn_degree_lt a)

@[simp] theorem coordinates_encode (a : Vec K) : coordinates m hm (encode m a) = a := by
  ext i
  simp [coordinates, representative_encode m hm hd, i.isLt]

theorem encode_coordinates (a : D m) : encode m (coordinates m hm a) = a := by
  classical
  have h := ofFn_comp_toFn_eq_id_of_natDegree_lt (representative_natDegree m hm hd a)
  change AdjoinRoot.mk m (ofFn 4 (toFn 4 (representative m hm a))) = a
  rw [h]
  exact AdjoinRoot.mk_leftInverse hm a

theorem encode_surjective : Function.Surjective (encode m) :=
  fun a ↦ ⟨coordinates m hm a, encode_coordinates m hm hd a⟩

theorem coordinates_injective : Function.Injective (coordinates m hm) :=
  Function.LeftInverse.injective (encode_coordinates m hm hd)

theorem encode_injective : Function.Injective (encode m) :=
  Function.LeftInverse.injective (coordinates_encode m hm hd)

/-- The standard power-basis coordinates, as a linear equivalence. -/
def coordinatesEquiv : D m ≃ₗ[K] Vec K where
  toFun := coordinates m hm
  invFun := encode m
  left_inv := encode_coordinates m hm hd
  right_inv := coordinates_encode m hm hd
  map_add' := fun a b ↦ by ext i; simp [coordinates]
  map_smul' := fun t a ↦ by ext i; simp [coordinates]

omit hm hd in
@[simp] theorem encode_add (a b : Vec K) : encode m (a + b) = encode m a + encode m b := by
  simp [encode]

omit hm hd in
@[simp] theorem encode_sub (a b : Vec K) : encode m (a - b) = encode m a - encode m b := by
  simp [encode]

omit hm hd in
@[simp] theorem encode_smul (t : K) (a : Vec K) : encode m (t • a) = t • encode m a := by
  simp [encode, map_smul]

omit hm hd in
@[simp] theorem encode_zero : encode m (0 : Vec K) = 0 := by simp [encode]

omit hm hd in
@[simp] theorem encode_one : encode m ![1, 0, 0, 0] = 1 := by
  simp [encode, ofFn_four]

omit hm hd in
@[simp] theorem encode_z : encode m ![0, 1, 0, 0] = AdjoinRoot.root m := by
  simp [encode, ofFn_four, AdjoinRoot.mk_X]

theorem modulus_expansion : m = X ^ 4 + ofFn 4 (fun i : Fin 4 ↦ m.coeff i) := by
  classical
  ext n
  by_cases h : n < 4
  · simp [coeff_X_pow, h, Nat.ne_of_lt h]
  · by_cases hn : n = 4
    · subst n
      have hc : m.coeff 4 = 1 := by simpa only [hd] using hm.coeff_natDegree
      simp [hc]
    · have hn' : m.natDegree < n := by omega
      simp [coeff_eq_zero_of_natDegree_lt hn', coeff_X_pow, hn, Nat.le_of_not_gt h]

/-- Ordinary polynomial division quotient, viewed in the cyclic algebra. -/
def Q (a b : D m) : D m :=
  AdjoinRoot.mk m ((representative m hm a * representative m hm b) /ₘ m)

private theorem division_coordinates (a b : Vec K) :
    (ofFn 4 a * ofFn 4 b) /ₘ m =
        ofFn 4 (quotientVec (fun i ↦ m.coeff i) a b) ∧
      (ofFn 4 a * ofFn 4 b) %ₘ m =
        ofFn 4 (productVec (fun i ↦ m.coeff i) a b) := by
  classical
  apply div_modByMonic_unique _ _ hm
  constructor
  · have h := coordinate_division (fun i : Fin 4 ↦ m.coeff i) a b
    rw [← modulus_expansion m hm hd] at h
    exact h
  · simpa [degree_eq_natDegree hm.ne_zero, hd] using
      ofFn_degree_lt (productVec (fun i ↦ m.coeff i) a b)

@[simp] theorem Q_encode (a b : Vec K) :
    Q m hm (encode m a) (encode m b) = encode m (quotientVec (fun i ↦ m.coeff i) a b) := by
  simp only [Q, representative_encode m hm hd, (division_coordinates m hm hd a b).1]
  rfl

@[simp] theorem mul_encode (a b : Vec K) :
    encode m a * encode m b = encode m (productVec (fun i ↦ m.coeff i) a b) := by
  change AdjoinRoot.mk m (ofFn 4 a) * AdjoinRoot.mk m (ofFn 4 b) =
    AdjoinRoot.mk m (ofFn 4 (productVec (fun i ↦ m.coeff i) a b))
  rw [← map_mul, ← (division_coordinates m hm hd a b).2]
  exact (AdjoinRoot.mk_leftInverse hm _).symm

/-- The top-coefficient functional. -/
def φ : D m →ₗ[K] K := (Polynomial.lcoeff K 3).comp (representative m hm)

@[simp] theorem φ_encode (a : Vec K) : φ m hm (encode m a) = a 3 := by
  change (representative m hm (encode m a)).coeff 3 = _
  simp [representative_encode m hm hd]

/-- The symmetric Frobenius pairing. -/
def pairing (a b : D m) : K := φ m hm (a * b)

omit hd in
theorem pairing_symm (a b : D m) : pairing m hm a b = pairing m hm b a := by
  simp [pairing, mul_comm]

omit hd in
theorem pairing_add_right (a b d : D m) :
    pairing m hm a (b + d) = pairing m hm a b + pairing m hm a d := by
  simp [pairing, mul_add]

omit hd in
theorem pairing_smul_right (a b : D m) (t : K) :
    pairing m hm a (t • b) = t * pairing m hm a b := by
  simp [pairing]

/-- Multiplication by the residue class of `X`. -/
def Lz (a : D m) : D m := AdjoinRoot.root m * a

omit hd in
theorem Lz_selfAdjoint (a b : D m) : pairing m hm (Lz m a) b = pairing m hm a (Lz m b) := by
  simp [pairing, Lz, mul_assoc, mul_left_comm]

theorem pairing_nondegenerate (a : D m) (h : ∀ b, pairing m hm a b = 0) : a = 0 := by
  obtain ⟨a, rfl⟩ := encode_surjective m hm hd a
  have h3 : a 3 = 0 := by
    simpa [pairing, mul_encode m hm hd, φ_encode m hm hd, productVec, quotientVec,
      p4, p5, p6] using h (encode m ![1, 0, 0, 0])
  have h2 : a 2 = 0 := by
    simpa [pairing, mul_encode m hm hd, φ_encode m hm hd, productVec, quotientVec,
      p4, p5, p6, h3, -encode_z] using h (encode m ![0, 1, 0, 0])
  have h1 : a 1 = 0 := by
    simpa [pairing, mul_encode m hm hd, φ_encode m hm hd, productVec, quotientVec,
      p4, p5, p6, h3, h2] using h (encode m ![0, 0, 1, 0])
  have h0 : a 0 = 0 := by
    simpa [pairing, mul_encode m hm hd, φ_encode m hm hd, productVec, quotientVec,
      p4, p5, p6, h3, h2, h1] using h (encode m ![0, 0, 0, 1])
  have ha : a = 0 := by ext i; cases i using fin4_rec <;> assumption
  simp [ha]

omit hd in
theorem Q_symm (a b : D m) : Q m hm a b = Q m hm b a := by
  simp [Q, mul_comm]

omit hd in
theorem Q_add_right (a b d : D m) : Q m hm a (b + d) = Q m hm a b + Q m hm a d := by
  simp [Q, map_add, mul_add, add_divByMonic]

theorem Q_smul_right (a b : D m) (t : K) : Q m hm a (t • b) = t • Q m hm a b := by
  obtain ⟨a, rfl⟩ := encode_surjective m hm hd a
  obtain ⟨b, rfl⟩ := encode_surjective m hm hd b
  rw [← encode_smul, Q_encode m hm hd, Q_encode m hm hd, ← encode_smul]
  congr 1
  ext i
  cases i using fin4_rec <;> simp [quotientVec, p4, p5, p6] <;> ring

omit hd in
theorem Q_add_left (a b d : D m) : Q m hm (a + b) d = Q m hm a d + Q m hm b d := by
  rw [Q_symm m hm, Q_add_right m hm, Q_symm m hm d a, Q_symm m hm d b]

theorem Q_smul_left (a b : D m) (t : K) : Q m hm (t • a) b = t • Q m hm a b := by
  rw [Q_symm m hm, Q_smul_right m hm hd, Q_symm m hm b a]

theorem division_quotient_degree (a b : D m) :
    ((representative m hm a * representative m hm b) /ₘ m).natDegree ≤ 2 := by
  rw [natDegree_divByMonic _ hm, hd]
  have h : (representative m hm a * representative m hm b).natDegree ≤
      (representative m hm a).natDegree + (representative m hm b).natDegree := natDegree_mul_le
  have ha := representative_natDegree m hm hd a
  have hb := representative_natDegree m hm hd b
  omega

theorem representative_Q (a b : D m) :
    representative m hm (Q m hm a b) =
      (representative m hm a * representative m hm b) /ₘ m := by
  change (((representative m hm a * representative m hm b) /ₘ m) %ₘ m) = _
  apply (modByMonic_eq_self_iff hm).mpr
  rw [degree_eq_natDegree hm.ne_zero, hd]
  exact degree_le_natDegree.trans_lt (by
    have h := division_quotient_degree m hm hd a b
    exact_mod_cast (show ((representative m hm a * representative m hm b) /ₘ m).natDegree <
      4 by omega))

theorem exact_division (a b : D m) :
    representative m hm a * representative m hm b = representative m hm (a * b) +
      m * ((representative m hm a * representative m hm b) /ₘ m) := by
  obtain ⟨a, rfl⟩ := encode_surjective m hm hd a
  obtain ⟨b, rfl⟩ := encode_surjective m hm hd b
  simp only [representative_encode m hm hd, mul_encode m hm hd]
  rw [← (division_coordinates m hm hd a b).2]
  exact (modByMonic_add_div _ _).symm

theorem exact_division_Q (a b : D m) :
    representative m hm a * representative m hm b =
      representative m hm (a * b) + m * representative m hm (Q m hm a b) := by
  rw [representative_Q m hm hd]
  exact exact_division m hm hd a b

/-- Associativity of ordinary polynomial multiplication gives the quotient cocycle identity. -/
theorem Q_cocycle (a b d : D m) :
    a * Q m hm b d + Q m hm a (b * d) = Q m hm a b * d + Q m hm (a * b) d := by
  let q (x y : D m) := (representative m hm x * representative m hm y) /ₘ m
  have hab := exact_division m hm hd a b
  have hbd := exact_division m hm hd b d
  have habd := exact_division m hm hd (a * b) d
  have habd' := exact_division m hm hd a (b * d)
  rw [mul_assoc] at habd
  have hp : representative m hm a * q b d + q a (b * d) =
      q a b * representative m hm d + q (a * b) d := by
    apply mul_left_cancel₀ hm.ne_zero
    dsimp [q]
    linear_combination -representative m hm a * hbd + representative m hm d * hab -
      habd' + habd
  have h := congrArg (AdjoinRoot.mk m) hp
  simpa only [map_add, map_mul, mk_representative m hm, q, Q] using h

private theorem X_mul_representative (a : D m) :
    X * representative m hm a =
      representative m hm (AdjoinRoot.root m * a) + C (φ m hm a) * m := by
  obtain ⟨a, rfl⟩ := encode_surjective m hm hd a
  rw [← encode_z m, mul_encode m hm hd, representative_encode m hm hd,
    representative_encode m hm hd, φ_encode m hm hd]
  have hm' := modulus_expansion m hm hd
  conv_rhs => rhs; rw [hm']
  simp only [ofFn_four, productVec, quotientVec, p4, p5, p6, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, map_add, map_sub, map_mul, map_pow, map_zero, map_one]
  ring

/-- The fundamental division identity, with all operations in the quotient algebra. -/
theorem fundamental_division (a b : D m) :
    AdjoinRoot.root m * Q m hm a b - Q m hm a (AdjoinRoot.root m * b) =
      (φ m hm b) • a - (φ m hm (a * b)) • (1 : D m) := by
  have hab := exact_division_Q m hm hd a b
  have hazb := exact_division_Q m hm hd a (AdjoinRoot.root m * b)
  have hxb := X_mul_representative m hm hd b
  have hxab := X_mul_representative m hm hd (a * b)
  have hpoly : X * representative m hm (Q m hm a b) -
      representative m hm (Q m hm a (AdjoinRoot.root m * b)) =
      C (φ m hm b) * representative m hm a - C (φ m hm (a * b)) := by
    apply mul_left_cancel₀ hm.ne_zero
    have hmul : a * (AdjoinRoot.root m * b) = AdjoinRoot.root m * (a * b) := by ring
    rw [hmul] at hazb
    linear_combination -X * hab + representative m hm a * hxb + hazb - hxab
  have hmk := congrArg (AdjoinRoot.mk m) hpoly
  simp only [map_sub, map_mul, AdjoinRoot.mk_X, mk_representative m hm, AdjoinRoot.mk_C] at hmk
  rw [Algebra.smul_def, Algebra.smul_def, mul_one]
  exact hmk

/-- The quotient contribution to the Frobenius pairing is symmetric in the outer slots. -/
theorem quotient_pairing (a b d : D m) :
    φ m hm (a * Q m hm b d) = φ m hm (b * Q m hm a d) := by
  obtain ⟨a, rfl⟩ := encode_surjective m hm hd a
  obtain ⟨b, rfl⟩ := encode_surjective m hm hd b
  obtain ⟨d, rfl⟩ := encode_surjective m hm hd d
  simp only [Q_encode m hm hd, mul_encode m hm hd, φ_encode m hm hd]
  simp [productVec, quotientVec, p4, p5, p6]
  ring

/-- The eigenvector-free operator of equation (4). -/
def J (u f y w : D m) : D m :=
  f * y * w + y * Q m hm u w + w * Q m hm u y - u * Q m hm y w

omit hd in
theorem J_symmetric (u f y w : D m) : J m hm u f y w = J m hm u f w y := by
  dsimp [J]
  rw [Q_symm m hm w y]
  ring

omit hd in
theorem J_add (u f y a b : D m) :
    J m hm u f y (a + b) = J m hm u f y a + J m hm u f y b := by
  simp only [J, Q_add_right m hm]
  ring

theorem J_smul (u f y w : D m) (t : K) :
    J m hm u f y (t • w) = t • J m hm u f y w := by
  simp only [J, Q_smul_right m hm hd]
  simp only [Algebra.smul_def]
  ring

/-- Equation (4), bundled as an endomorphism. -/
def Jmap (u f y : D m) : D m →ₗ[K] D m where
  toFun := J m hm u f y
  map_add' := J_add m hm u f y
  map_smul' := fun t w ↦ J_smul m hm hd u f y w t

omit hd in
theorem J_apply_u (u f y : D m) :
    J m hm u f y u = (u * f + Q m hm u u) * y := by
  dsimp [J]
  rw [Q_symm m hm y u]
  ring

theorem J_commutator (u f y w : D m) :
    Lz m (J m hm u f y w) - J m hm u f y (Lz m w) =
      pairing m hm y w • u - pairing m hm u w • y := by
  have hu := fundamental_division m hm hd u w
  have hy := fundamental_division m hm hd y w
  simp only [J, Lz, pairing, Algebra.smul_def] at hu hy ⊢
  linear_combination y * hu - u * hy

private theorem quotient_skew_pairing (u y w v : D m) :
    φ m hm ((y * Q m hm u w - u * Q m hm y w) * v) =
      φ m hm (w * (y * Q m hm u v - u * Q m hm y v)) := by
  have h₁ := congrArg (fun a ↦ φ m hm (u * a)) (Q_cocycle m hm hd y v w)
  have h₂ := congrArg (fun a ↦ φ m hm (y * a)) (Q_cocycle m hm hd u v w)
  simp only [mul_add, map_add] at h₁ h₂
  rw [quotient_pairing m hm hd u (y * v) w,
    quotient_pairing m hm hd u y (v * w)] at h₁
  rw [quotient_pairing m hm hd y (u * v) w] at h₂
  simp only [sub_mul, mul_sub, map_sub]
  simp only [mul_assoc, mul_left_comm, mul_comm] at h₁ h₂ ⊢
  linear_combination h₂ - h₁

/-- Self-adjointness holds for arbitrary `u,f`, without a spectral assumption. -/
theorem J_selfAdjoint (u f y w v : D m) :
    pairing m hm (J m hm u f y w) v = pairing m hm w (J m hm u f y v) := by
  have h := quotient_skew_pairing m hm hd u y w v
  have h₁ : J m hm u f y w * v = (f * y * w * v + w * Q m hm u y * v) +
      (y * Q m hm u w - u * Q m hm y w) * v := by dsimp [J]; ring
  have h₂ : w * J m hm u f y v = (f * y * w * v + w * Q m hm u y * v) +
      w * (y * Q m hm u v - u * Q m hm y v) := by dsimp [J]; ring
  simp only [pairing, h₁, h₂, map_add, h]

/-- The self-adjoint rank-one perturbation. -/
def F (u w : D m) : D m := Lz m w - pairing m hm u w • u

omit hd in
theorem J_normalized_apply_u (u f y : D m) (h : u * f + Q m hm u u = 1) :
    J m hm u f y u = y := by rw [J_apply_u m hm, h, one_mul]

theorem F_J_commute (u f y w : D m) (h : u * f + Q m hm u u = 1) :
    F m hm u (J m hm u f y w) = J m hm u f y (F m hm u w) := by
  have hju := J_normalized_apply_u m hm u f y h
  have hpair : pairing m hm u (J m hm u f y w) = pairing m hm y w := by
    rw [← J_selfAdjoint m hm hd u f y u w, hju]
  have hc := J_commutator m hm hd u f y w
  have hlin := (Jmap m hm hd u f y).map_sub (Lz m w) (pairing m hm u w • u)
  change J m hm u f y (Lz m w - pairing m hm u w • u) =
    J m hm u f y (Lz m w) - J m hm u f y (pairing m hm u w • u) at hlin
  rw [J_smul m hm hd, hju] at hlin
  dsimp only [F]
  rw [hpair, hlin]
  linear_combination hc

/-- The operator `T_x` of equation (3), in its eigenvector-free form. -/
def T (u f : D m) (A : D m →ₗ[K] D m) (x : D m) : D m →ₗ[K] D m :=
  (Jmap m hm hd u f x).comp A - Jmap m hm hd u f (A x)

theorem T_apply_x (u f : D m) (A : D m →ₗ[K] D m) (x : D m) :
    T m hm hd u f A x x = 0 := by
  change J m hm u f x (A x) - J m hm u f (A x) x = 0
  rw [J_symmetric m hm u f x (A x), sub_self]

/-- The left-kernel conclusion on the full scalar-normalization locus (5). -/
theorem T_left_kernel (u f : D m) (A : D m →ₗ[K] D m) (x : D m) (c : K)
    (hn : u * f + Q m hm u u = c • (1 : D m))
    (hx : ∀ w, pairing m hm x (A w) = pairing m hm (A x) w) (w : D m) :
    pairing m hm u (T m hm hd u f A x w) = 0 := by
  have hju (y : D m) : J m hm u f y u = c • y := by
    rw [J_apply_u m hm, hn, smul_mul_assoc, one_mul]
  change φ m hm (u * (J m hm u f x (A w) - J m hm u f (A x) w)) = 0
  rw [mul_sub, map_sub]
  change pairing m hm u (J m hm u f x (A w)) -
    pairing m hm u (J m hm u f (A x) w) = 0
  rw [← J_selfAdjoint m hm hd u f x u (A w),
    ← J_selfAdjoint m hm hd u f (A x) u w, hju, hju]
  have hxw := hx w
  change φ m hm (x * A w) = φ m hm (A x * w) at hxw
  simp only [pairing, smul_mul_assoc, map_smul, hxw, sub_self]

omit hm hd in
/-- The companion matrix in the ordered power basis. -/
def companion : Matrix (Fin 4) (Fin 4) K :=
  !![0, 0, 0, -m.coeff 0;
     1, 0, 0, -m.coeff 1;
     0, 1, 0, -m.coeff 2;
     0, 0, 1, -m.coeff 3]

/-- The row of the linear functional `w ↦ φ(uw)` in the power basis. -/
def dualVec (c u : Vec K) : Vec K :=
  ![u 3,
    u 2 - c 3 * u 3,
    u 1 - c 3 * u 2 + (c 3 ^ 2 - c 2) * u 3,
    u 0 - c 3 * u 1 + (c 3 ^ 2 - c 2) * u 2 +
      (-c 3 ^ 3 + 2 * c 3 * c 2 - c 1) * u 3]

theorem pairing_coordinates (u w : Vec K) :
    pairing m hm (encode m u) (encode m w) =
      ∑ i, dualVec (fun j ↦ m.coeff j) u i * w i := by
  simp only [pairing, mul_encode m hm hd, φ_encode m hm hd]
  simp [Fin.sum_univ_succ, dualVec, productVec, quotientVec, p4, p5, p6]
  ring

theorem companion_represents_Lz (w : Vec K) :
    encode m ((companion m).mulVec w) = Lz m (encode m w) := by
  rw [Lz, ← encode_z m, mul_encode m hm hd]
  congr 1
  ext i
  cases i using fin4_rec <;>
    simp [companion, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      productVec, quotientVec, p4, p5, p6, sub_eq_add_neg]

/-- The matrix of `F = L_z - u ⊗ u*`. -/
def matrixF (u : D m) : Matrix (Fin 4) (Fin 4) K :=
  companion m - Matrix.vecMulVec (coordinates m hm u)
    (dualVec (fun j ↦ m.coeff j) (coordinates m hm u))

theorem matrixF_represents_F (u : D m) (w : Vec K) :
    encode m ((matrixF m hm u).mulVec w) = F m hm u (encode m w) := by
  obtain ⟨u, rfl⟩ := encode_surjective m hm hd u
  simp only [matrixF, coordinates_encode m hm hd, Matrix.sub_mulVec, encode_sub,
    companion_represents_Lz m hm hd, F]
  congr 1
  rw [pairing_coordinates m hm hd, ← encode_smul]
  congr 1
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

omit hm hd in
private theorem companion_rankOne_det (c u v : Vec K) (s : K) :
    (s • (1 : Matrix (Fin 4) (Fin 4) K) -
      (!![0, 0, 0, -c 0; 1, 0, 0, -c 1; 0, 1, 0, -c 2; 0, 0, 1, -c 3] -
        Matrix.vecMulVec u v)).det =
      s ^ 4 +
      (c 3 + u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3) * s ^ 3 +
      (c 2 + u 2 * v 3 + v 0 * (-c 0 * u 3 + c 3 * u 0) +
        v 1 * (-c 1 * u 3 + c 3 * u 1 + u 0) +
        v 2 * (-c 2 * u 3 + c 3 * u 2 + u 1)) * s ^ 2 +
      (c 1 + u 1 * v 3 + v 0 * (-c 0 * u 2 + c 2 * u 0) +
        v 1 * (-c 0 * u 3 - c 1 * u 2 + c 2 * u 1 + c 3 * u 0) +
        v 2 * (-c 1 * u 3 + c 3 * u 1 + u 0)) * s +
      (c 0 + u 0 * v 3 + v 0 * (-c 0 * u 1 + c 1 * u 0) +
        v 1 * (-c 0 * u 2 + c 2 * u 0) +
        v 2 * (-c 0 * u 3 + c 3 * u 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply,
    Matrix.vecMulVec, Matrix.smul_apply, Matrix.one_apply, Fin.succAbove,
    Matrix.vecHead, Matrix.vecTail]
  ring

omit hm hd in
private theorem secular_coordinates (c u : Vec K) (s : K) :
    (s • (1 : Matrix (Fin 4) (Fin 4) K) -
      (!![0, 0, 0, -c 0; 1, 0, 0, -c 1; 0, 1, 0, -c 2; 0, 0, 1, -c 3] -
        Matrix.vecMulVec u (dualVec c u))).det =
      s ^ 4 + c 3 * s ^ 3 + c 2 * s ^ 2 + c 1 * s + c 0 +
        (ofFn 4 (productVec c u u)).eval s := by
  rw [companion_rankOne_det]
  let v := dualVec c u
  have h3 : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 = productVec c u u 3 := by
    simp only [v, dualVec, productVec, quotientVec, p4, p5, p6, Matrix.cons_val]
    ring
  have h2 : u 2 * v 3 + v 0 * (-c 0 * u 3 + c 3 * u 0) +
      v 1 * (-c 1 * u 3 + c 3 * u 1 + u 0) +
      v 2 * (-c 2 * u 3 + c 3 * u 2 + u 1) = productVec c u u 2 := by
    simp only [v, dualVec, productVec, quotientVec, p4, p5, p6, Matrix.cons_val]
    ring
  have h1 : u 1 * v 3 + v 0 * (-c 0 * u 2 + c 2 * u 0) +
      v 1 * (-c 0 * u 3 - c 1 * u 2 + c 2 * u 1 + c 3 * u 0) +
      v 2 * (-c 1 * u 3 + c 3 * u 1 + u 0) = productVec c u u 1 := by
    simp only [v, dualVec, productVec, quotientVec, p4, p5, p6, Matrix.cons_val]
    ring
  have h0 : u 0 * v 3 + v 0 * (-c 0 * u 1 + c 1 * u 0) +
      v 1 * (-c 0 * u 2 + c 2 * u 0) +
      v 2 * (-c 0 * u 3 + c 3 * u 0) = productVec c u u 0 := by
    simp only [v, dualVec, productVec, quotientVec, p4, p5, p6, Matrix.cons_val]
    ring
  simp only [ofFn_four, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  linear_combination s ^ 3 * h3 + s ^ 2 * h2 + s * h1 + h0

/-- The secular determinant identity (2), including all multiple-root quartics. -/
theorem secular_determinant (u : D m) (s : K) :
    (s • (1 : Matrix (Fin 4) (Fin 4) K) - matrixF m hm u).det =
      m.eval s + (representative m hm (u * u)).eval s := by
  obtain ⟨u, rfl⟩ := encode_surjective m hm hd u
  simp only [matrixF, coordinates_encode m hm hd, mul_encode m hm hd,
    representative_encode m hm hd, companion]
  have hs : m.eval s = s ^ 4 + m.coeff 3 * s ^ 3 + m.coeff 2 * s ^ 2 +
      m.coeff 1 * s + m.coeff 0 := by
    have he := congrArg (eval s) (modulus_expansion m hm hd)
    simp only [ofFn_four, eval_add, eval_mul, eval_pow, eval_X, eval_C] at he
    simp at he
    rw [he]
    ring
  rw [hs]
  exact secular_coordinates (fun i ↦ m.coeff i) u s

end Maxrank444.UpperBound.Step2Cyclic
