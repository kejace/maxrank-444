module

public import Maxrank444.Closure.C3LeadingBridge
public import Maxrank444.Closure.C3ScalarExclusion

/-!
# Algebra coordinates for the triangular rank-two frame

The coordinate step in equation (10) of `docs/research/step2_c2c3_proof.md`,
§6, with the bilinear conventions of `docs/research/step2_audit.md`.
Rows are converted explicitly using the inverse Frobenius matrix; no
separability or reducedness of the quartic algebra is required.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3TriangularCoordinates

open scoped BigOperators
open UpperBound.Step2Cyclic
open C3LeadingBridge C3Persistence.CyclicAlgebra

variable (m : Polynomial ℂ) (hm : m.Monic) (hd : m.natDegree = 4)

/-- Explicit inverse of the Frobenius row map in the power basis. -/
def rowElement (r : Vec ℂ) : D m :=
  encode m ![r 3 + m.coeff 3 * r 2 + m.coeff 2 * r 1 + m.coeff 1 * r 0,
    r 2 + m.coeff 3 * r 1 + m.coeff 2 * r 0,
    r 1 + m.coeff 3 * r 0, r 0]

include hm hd

theorem coordinates_rowElement (r : Vec ℂ) :
    coordinates m hm (rowElement m r) =
      ![r 3 + m.coeff 3 * r 2 + m.coeff 2 * r 1 + m.coeff 1 * r 0,
        r 2 + m.coeff 3 * r 1 + m.coeff 2 * r 0,
        r 1 + m.coeff 3 * r 0, r 0] :=
  coordinates_encode m hm hd _

theorem dual_rowElement (r : Vec ℂ) :
    dualVec (fun i ↦ m.coeff i) (coordinates m hm (rowElement m r)) = r := by
  rw [coordinates_rowElement m hm hd]
  ext i
  fin_cases i <;> simp [dualVec] <;> ring

/-- The Frobenius pairing, bundled for the scalar exclusion theorem. -/
def frobeniusPair : D m →ₗ[ℂ] (D m →ₗ[ℂ] ℂ) where
  toFun a :=
    { toFun := pairing m hm a
      map_add' := pairing_add_right m hm a
      map_smul' := fun c b ↦ pairing_smul_right m hm a b c }
  map_add' a b := by
    ext s
    simp [pairing, add_mul]
  map_smul' c a := by
    ext s
    simp [pairing]

theorem frobeniusPair_injective : Function.Injective (frobeniusPair m hm) := by
  intro a b he
  apply sub_eq_zero.mp
  apply pairing_nondegenerate m hm hd
  intro s
  have hs := LinearMap.congr_fun he s
  change pairing m hm a s = pairing m hm b s at hs
  simpa [pairing, sub_mul] using sub_eq_zero.mpr hs

/-- Evaluation of any row, using its explicit algebra representative. -/
theorem rowElement_pairing (r y : Vec ℂ) :
    pairing m hm (rowElement m r) (encode m y) = r ⬝ᵥ y := by
  have he := pairing_coordinates m hm hd (coordinates m hm (rowElement m r)) y
  simpa only [encode_coordinates m hm hd, dual_rowElement m hm hd, dotProduct] using he

/-- Every companion multiplier acts as multiplication in the quartic algebra. -/
theorem encode_multiplier (s y : Vec ℂ) :
    encode m ((companionMultiplier m s).mulVec y) = encode m s * encode m y := by
  change encode m ((∑ i : Fin 4, s i • companion m ^ i.val).mulVec y) = _
  rw [← matrix_multiplier m hm hd]
  exact encode_matrix m hm hd (LinearMap.mul ℂ (D m) (encode m s)) y

/-- Each column is represented by its four given coefficients. -/
def columnElement (U : Matrix (Fin 4) (Fin 2) ℂ) (j : Fin 2) : D m :=
  encode m (fun i ↦ U i j)

theorem coordinates_columnElement (U : Matrix (Fin 4) (Fin 2) ℂ) (j : Fin 2) :
    coordinates m hm (columnElement m U j) = fun i ↦ U i j :=
  coordinates_encode m hm hd _

/-- Entrywise compression, for arbitrary (also nonunit) multipliers. -/
theorem compression_entry (U : Matrix (Fin 4) (Fin 2) ℂ)
    (V : Matrix (Fin 2) (Fin 4) ℂ) (s : Vec ℂ) (i j : Fin 2) :
    (V * companionMultiplier m s * U) i j =
      frobeniusPair m hm (columnElement m U j * rowElement m (V i)) (encode m s) := by
  rw [Matrix.mul_assoc]
  have he := rowElement_pairing m hm hd (V i)
    ((companionMultiplier m s).mulVec (fun k ↦ U k j))
  rw [encode_multiplier m hm hd] at he
  exact he.symm.trans (by simp [frobeniusPair, pairing, columnElement, mul_comm,
    mul_left_comm])

omit hm hd in
/-- A regular compression already guarantees full rank of both factors. -/
theorem factor_injective (U : Matrix (Fin 4) (Fin 2) ℂ)
    (V : Matrix (Fin 2) (Fin 4) ℂ)
    (hregular : ∃ s, (V * companionMultiplier m s * U).det ≠ 0) :
    Function.Injective U.mulVec ∧ Function.Injective V.transpose.mulVec := by
  obtain ⟨s, hs⟩ := hregular
  have hu : IsUnit (V * companionMultiplier m s * U) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hs)
  constructor
  · intro a b hab
    apply Matrix.mulVec_injective_of_isUnit hu
    simp only [← Matrix.mulVec_mulVec, hab]
  · intro a b hab
    apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_transpose _).mpr hu)
    simp only [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hab]

/-- The column orthogonality furnished by the Frobenius left kernel. -/
theorem column_orthogonal (U : Matrix (Fin 4) (Fin 2) ℂ) (x : D m)
    (hleft : U.transpose.mulVec
      (dualVec (fun i ↦ m.coeff i) (coordinates m hm x)) = 0) (j : Fin 2) :
    φ m hm (x * columnElement m U j) = 0 := by
  have he := pairing_coordinates m hm hd (coordinates m hm x) (fun i ↦ U i j)
  rw [encode_coordinates m hm hd] at he
  have hj := congrFun hleft j
  change (fun i ↦ U i j) ⬝ᵥ
    dualVec (fun i ↦ m.coeff i) (coordinates m hm x) = 0 at hj
  exact he.trans ((dotProduct_comm _ _).trans hj)

/-- The row orthogonality furnished by the right kernel. -/
theorem row_orthogonal (V : Matrix (Fin 2) (Fin 4) ℂ) (x : D m)
    (hright : V.mulVec (coordinates m hm x) = 0) (i : Fin 2) :
    φ m hm (x * rowElement m (V i)) = 0 := by
  have he := rowElement_pairing m hm hd (V i) (coordinates m hm x)
  rw [encode_coordinates m hm hd] at he
  simpa only [pairing, mul_comm, Pi.zero_apply] using he.trans (congrFun hright i)

/-- The complete compression before imposing triangularity. -/
theorem compression_formula (U : Matrix (Fin 4) (Fin 2) ℂ)
    (V : Matrix (Fin 2) (Fin 4) ℂ) (s : Vec ℂ) :
    V * companionMultiplier m s * U =
      !![frobeniusPair m hm (columnElement m U 0 * rowElement m (V 0)) (encode m s),
         frobeniusPair m hm (columnElement m U 1 * rowElement m (V 0)) (encode m s);
         frobeniusPair m hm (columnElement m U 0 * rowElement m (V 1)) (encode m s),
         frobeniusPair m hm (columnElement m U 1 * rowElement m (V 1)) (encode m s)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simpa using compression_entry m hm hd U V s _ _

/-- The two outer products represent precisely the original factorization. -/
theorem factor_formula (U : Matrix (Fin 4) (Fin 2) ℂ)
    (V : Matrix (Fin 2) (Fin 4) ℂ) :
    U * V =
      Matrix.vecMulVec (coordinates m hm (columnElement m U 0))
        (dualVec (fun i ↦ m.coeff i) (coordinates m hm (rowElement m (V 0)))) +
      Matrix.vecMulVec (coordinates m hm (columnElement m U 1))
        (dualVec (fun i ↦ m.coeff i) (coordinates m hm (rowElement m (V 1)))) := by
  rw [coordinates_columnElement m hm hd, coordinates_columnElement m hm hd,
    dual_rowElement m hm hd, dual_rowElement m hm hd]
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMulVec_apply]

/-- Triangularity and one regular member give all the product assertions in
(10), including nonscalarity, in the explicit column and row coordinates. -/
theorem triangular_products (U : Matrix (Fin 4) (Fin 2) ℂ)
    (V : Matrix (Fin 2) (Fin 4) ℂ)
    (hlower : ∀ s, (V * companionMultiplier m s * U) 1 0 = 0)
    (hdiag : ∀ s, (V * companionMultiplier m s * U) 0 0 =
      (V * companionMultiplier m s * U) 1 1)
    (hregular : ∃ s, (V * companionMultiplier m s * U).det ≠ 0) :
    let a := columnElement m U 0
    let h := columnElement m U 1
    let b := rowElement m (V 0)
    let d := rowElement m (V 1)
    a * d = 0 ∧ a * b = h * d ∧ a * b ≠ 0 ∧ h * b ≠ 0 ∧
      frobeniusPair m hm (h * b) ≠ 0 := by
  apply C3ScalarExclusion.triangular_products_nonscalar m
    (frobeniusPair m hm) (frobeniusPair_injective m hm hd)
  · intro s
    have he := compression_entry m hm hd U V (coordinates m hm s) 1 0
    rw [encode_coordinates m hm hd] at he
    exact he.symm.trans (hlower _)
  · intro s
    have h₀ := compression_entry m hm hd U V (coordinates m hm s) 0 0
    have h₁ := compression_entry m hm hd U V (coordinates m hm s) 1 1
    rw [encode_coordinates m hm hd] at h₀ h₁
    exact h₀.symm.trans ((hdiag _).trans h₁)
  · obtain ⟨s, hs⟩ := hregular
    exact ⟨encode m s, by rw [← compression_formula m hm hd U V s]; exact hs⟩

/-- The complete algebraic data of (10), in the supplied triangular frame. -/
structure Frame (x : D m) (G : Matrix (Fin 4) (Fin 4) ℂ)
    (U : Matrix (Fin 4) (Fin 2) ℂ) (V : Matrix (Fin 2) (Fin 4) ℂ) where
  a : D m
  h : D m
  b : D m
  d : D m
  g : D m
  a_coordinates : coordinates m hm a = fun i ↦ U i 0
  h_coordinates : coordinates m hm h = fun i ↦ U i 1
  b_explicit : b = rowElement m (V 0)
  d_explicit : d = rowElement m (V 1)
  b_row : dualVec (fun i ↦ m.coeff i) (coordinates m hm b) = V 0
  d_row : dualVec (fun i ↦ m.coeff i) (coordinates m hm d) = V 1
  factorization : G =
    Matrix.vecMulVec (coordinates m hm a)
      (dualVec (fun i ↦ m.coeff i) (coordinates m hm b)) +
    Matrix.vecMulVec (coordinates m hm h)
      (dualVec (fun i ↦ m.coeff i) (coordinates m hm d))
  xa_zero : φ m hm (x * a) = 0
  xh_zero : φ m hm (x * h) = 0
  xb_zero : φ m hm (x * b) = 0
  xd_zero : φ m hm (x * d) = 0
  a_ne_zero : a ≠ 0
  h_ne_zero : h ≠ 0
  b_ne_zero : b ≠ 0
  d_ne_zero : d ≠ 0
  ad_zero : a * d = 0
  ab_eq_g : a * b = g
  hd_eq_g : h * d = g
  g_ne_zero : g ≠ 0
  hb_ne_zero : h * b ≠ 0
  upper_form_ne_zero : frobeniusPair m hm (h * b) ≠ 0
  compression : ∀ s : Vec ℂ, V * companionMultiplier m s * U =
    !![φ m hm (encode m s * g), φ m hm (encode m s * (h * b));
       0, φ m hm (encode m s * g)]

/-- Turn the matrix frame of `C3LeadingBridge.leading_rank_two_frame` into
the algebra data of (10). Only the two kernel equations, triangularity,
and a regular compression are required. All coordinates are explicit. -/
def of_triangular_frame (x : (D m)ˣ) (G : Matrix (Fin 4) (Fin 4) ℂ)
    (U : Matrix (Fin 4) (Fin 2) ℂ) (V : Matrix (Fin 2) (Fin 4) ℂ)
    (hG : G = U * V)
    (hright : G.mulVec (coordinates m hm x.val) = 0)
    (hleft : G.transpose.mulVec
      (dualVec (fun i ↦ m.coeff i) (coordinates m hm x.val)) = 0)
    (hlower : ∀ s, (V * companionMultiplier m s * U) 1 0 = 0)
    (hdiag : ∀ s, (V * companionMultiplier m s * U) 0 0 =
      (V * companionMultiplier m s * U) 1 1)
    (hregular : ∃ s, (V * companionMultiplier m s * U).det ≠ 0) :
    Frame m hm x.val G U V := by
  let a := columnElement m U 0
  let h := columnElement m U 1
  let b := rowElement m (V 0)
  let d := rowElement m (V 1)
  obtain ⟨had, hab, hg, hhb, hform⟩ :=
    triangular_products m hm hd U V hlower hdiag hregular
  change a * d = 0 at had
  change a * b = h * d at hab
  change a * b ≠ 0 at hg
  obtain ⟨hU, hV⟩ := factor_injective m U V hregular
  obtain ⟨hVx, hUx⟩ := C3RankTwo.factor_kernels U V
    (coordinates m hm x.val) (dualVec (fun i ↦ m.coeff i) (coordinates m hm x.val))
    hU hV (hG ▸ hright) (hG ▸ hleft)
  have hcompression (s : Vec ℂ) : V * companionMultiplier m s * U =
      !![φ m hm (encode m s * (a * b)), φ m hm (encode m s * (h * b));
         0, φ m hm (encode m s * (a * b))] := by
    rw [compression_formula m hm hd]
    change !![φ m hm ((a * b) * encode m s), φ m hm ((h * b) * encode m s);
      φ m hm ((a * d) * encode m s), φ m hm ((h * d) * encode m s)] = _
    rw [had, ← hab]
    simp only [zero_mul, map_zero, mul_comm]
  exact
    { a := a
      h := h
      b := b
      d := d
      g := a * b
      a_coordinates := coordinates_columnElement m hm hd U 0
      h_coordinates := coordinates_columnElement m hm hd U 1
      b_explicit := rfl
      d_explicit := rfl
      b_row := dual_rowElement m hm hd (V 0)
      d_row := dual_rowElement m hm hd (V 1)
      factorization := hG.trans (factor_formula m hm hd U V)
      xa_zero := column_orthogonal m hm hd U x.val hUx 0
      xh_zero := column_orthogonal m hm hd U x.val hUx 1
      xb_zero := row_orthogonal m hm hd V x.val hVx 0
      xd_zero := row_orthogonal m hm hd V x.val hVx 1
      a_ne_zero := fun hz ↦ hg (by rw [hz, zero_mul])
      h_ne_zero := fun hz ↦ hg (by rw [hab, hz, zero_mul])
      b_ne_zero := fun hz ↦ hg (by rw [hz, mul_zero])
      d_ne_zero := fun hz ↦ hg (by rw [hab, hz, mul_zero])
      ad_zero := had
      ab_eq_g := rfl
      hd_eq_g := hab.symm
      g_ne_zero := hg
      hb_ne_zero := hhb
      upper_form_ne_zero := hform
      compression := hcompression }

/-- Entry point for a normalized frame `τ(s) I + ν(s) E₁₂`, as returned
by the leading bridge after the contragredient change of frame. -/
def of_normalized_frame (x : (D m)ˣ) (G : Matrix (Fin 4) (Fin 4) ℂ)
    (U : Matrix (Fin 4) (Fin 2) ℂ) (V : Matrix (Fin 2) (Fin 4) ℂ)
    (hG : G = U * V)
    (hright : G.mulVec (coordinates m hm x.val) = 0)
    (hleft : G.transpose.mulVec
      (dualVec (fun i ↦ m.coeff i) (coordinates m hm x.val)) = 0)
    (τ ν : Vec ℂ → ℂ)
    (hframe : ∀ s, V * companionMultiplier m s * U =
      τ s • (1 : C3RankTwo.TwoMatrix) + ν s • !![0, 1; 0, 0])
    (hregular : ∃ s, (V * companionMultiplier m s * U).det ≠ 0) :
    Frame m hm x.val G U V := by
  apply of_triangular_frame m hm hd x G U V hG hright hleft
  · intro s
    rw [hframe s]
    simp
  · intro s
    rw [hframe s]
    simp
  · exact hregular

variable {x : D m} {G : Matrix (Fin 4) (Fin 4) ℂ}
  {U : Matrix (Fin 4) (Fin 2) ℂ} {V : Matrix (Fin 2) (Fin 4) ℂ}

/-- Equation (10) directly parametrized by an arbitrary algebra element. -/
theorem Frame.compression_algebra (F : Frame m hm x G U V) (s : D m) :
    V * companionMultiplier m (coordinates m hm s) * U =
      !![φ m hm (s * F.g), φ m hm (s * (F.h * F.b)); 0, φ m hm (s * F.g)] := by
  simpa only [encode_coordinates m hm hd] using F.compression (coordinates m hm s)

/-- The nonzero diagonal and upper-right forms have a common unit parameter,
so the compression needed for the subsequent size-two block is attained. -/
theorem Frame.unit_parameter (F : Frame m hm x G U V) :
    ∃ s : D m, IsUnit s ∧ φ m hm (s * F.g) ≠ 0 ∧
      φ m hm (s * (F.h * F.b)) ≠ 0 := by
  have hg := C3ScalarExclusion.pairing_functional_ne_zero (frobeniusPair m hm)
    (frobeniusPair_injective m hm hd) F.g F.g_ne_zero
  obtain ⟨s, hs, hsg, hsb⟩ := C3ScalarExclusion.forms_nonzero_at_unit
    (AdjoinRoot.powerBasisAux hm.ne_zero)
    (frobeniusPair m hm F.g) (frobeniusPair m hm (F.h * F.b))
    (DFunLike.ne_iff.mp hg) (DFunLike.ne_iff.mp F.upper_form_ne_zero)
  exact ⟨s, hs, by simpa [frobeniusPair, pairing, mul_comm] using hsg,
    by simpa [frobeniusPair, pairing, mul_comm] using hsb⟩

end Maxrank444.C3TriangularCoordinates
