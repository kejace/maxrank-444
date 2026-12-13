module

public import Maxrank444.Closure.C3LeadingBridge

/-!
# Regular rank-two compressions

The kernel pairing argument of Step 2, §6, in the quartic AdjoinRoot model.
The pairing argument includes the zero-product case singled out by audit P4.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3CompressionRegular

open scoped BigOperators
open Step2Closure
open UpperBound.Step2Cyclic C3Persistence.CyclicAlgebra
open C3LeadingBridge

variable (m : Polynomial ℂ) (hm : m.Monic) (hd : m.natDegree = 4)

/-- The Frobenius pairing as a bilinear map. -/
def frobeniusPair : D m →ₗ[ℂ] (D m →ₗ[ℂ] ℂ) where
  toFun a := (φ m hm).comp (LinearMap.mul ℂ (D m) a)
  map_add' a b := by ext c; simp
  map_smul' t a := by ext c; simp

include hd in
theorem frobeniusPair_injective : Function.Injective (frobeniusPair m hm) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro a ha
  exact pairing_nondegenerate m hm hd a (fun b ↦ LinearMap.congr_fun ha b)

/-- Multiplication by an algebra element in companion coordinates. -/
def algebraMultiplier : D m →ₗ[ℂ] AssemblyMatrix :=
  (matrix m hm hd).comp (LinearMap.mul ℂ (D m))

theorem algebraMultiplier_coordinates (a : D m) :
    algebraMultiplier m hm hd a = companionMultiplier m (coordinates m hm a) := by
  change matrix m hm hd (LinearMap.mul ℂ (D m) a) =
    ∑ i : Fin 4, coordinates m hm a i • companion m ^ i.val
  simpa only [encode_coordinates m hm hd] using
    matrix_multiplier m hm hd (coordinates m hm a)

theorem algebraMultiplier_one : algebraMultiplier m hm hd 1 = 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [Matrix.one_mulVec]
  apply encode_injective m hm hd
  simp only [algebraMultiplier, LinearMap.comp_apply, encode_matrix,
    LinearMap.mul_apply', one_mul]

/-- Algebra units give matrix units, with the expected inverse. -/
def multiplierUnit (a : (D m)ˣ) : AssemblyMatrixˣ where
  val := algebraMultiplier m hm hd a.val
  inv := algebraMultiplier m hm hd a.inv
  val_inv := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    apply encode_injective m hm hd
    simp only [algebraMultiplier, LinearMap.comp_apply, ← Matrix.mulVec_mulVec,
      encode_matrix, LinearMap.mul_apply', Matrix.one_mulVec]
    rw [← mul_assoc, a.val_inv, one_mul]
  inv_val := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    apply encode_injective m hm hd
    simp only [algebraMultiplier, LinearMap.comp_apply, ← Matrix.mulVec_mulVec,
      encode_matrix, LinearMap.mul_apply', Matrix.one_mulVec]
    rw [← mul_assoc, a.inv_val, one_mul]

/-- The Frobenius covector in the standard power basis. -/
abbrev frobeniusRow (a : D m) : AssemblyVector :=
  dualVec (fun i ↦ m.coeff i) (coordinates m hm a)

include hd in
theorem row_pairing (a : D m) (v : AssemblyVector) :
    frobeniusRow m hm a ⬝ᵥ v = pairing m hm a (encode m v) := by
  simpa only [frobeniusRow, dotProduct, encode_coordinates m hm hd] using
    (pairing_coordinates m hm hd (coordinates m hm a) v).symm

/-- Two columns in the algebra, expressed in the power basis. -/
def kernelFrame (x y : D m) : Matrix (Fin 4) (Fin 2) ℂ :=
  fun i j ↦ coordinates m hm (![x, y] j) i

/-- The two Frobenius covectors corresponding to a left kernel plane. -/
def kernelRows (x w : D m) : Matrix (Fin 2) (Fin 4) ℂ :=
  fun i j ↦ frobeniusRow m hm (![x, w] i) j

theorem kernel_pairing_entry (x y w h : D m) (i j : Fin 2) :
    (kernelRows m hm x w * algebraMultiplier m hm hd h * kernelFrame m hm x y) i j =
      frobeniusPair m hm ((![x, w] i) * (![x, y] j)) h := by
  rw [Matrix.mul_assoc]
  change frobeniusRow m hm (![x, w] i) ⬝ᵥ
    (algebraMultiplier m hm hd h).mulVec (coordinates m hm (![x, y] j)) = _
  rw [row_pairing m hm hd, algebraMultiplier, LinearMap.comp_apply, encode_matrix,
    encode_coordinates m hm hd]
  change φ m hm ((![x, w] i) * (h * (![x, y] j))) =
    φ m hm (((![x, w] i) * (![x, y] j)) * h)
  congr 1
  ring

/-- The kernel pairing is a linear matrix family in its multiplier. -/
def kernelPairing (x y w : D m) : D m →ₗ[ℂ] C3RankTwo.TwoMatrix where
  toFun h := kernelRows m hm x w * algebraMultiplier m hm hd h * kernelFrame m hm x y
  map_add' a b := by simp only [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' t a := by
    simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- The nonzero kernel-pairing determinant meets the unit chart. -/
theorem regular_kernel_pairing (x : (D m)ˣ) (y w : D m)
    (hy : ∀ c : ℂ, y ≠ c • x.val) (hw : ∀ c : ℂ, w ≠ c • x.val) :
    ∃ h : (D m)ˣ, (kernelPairing m hm hd x.val y w h.val).det ≠ 0 := by
  let : Nontrivial (D m) := (AdjoinRoot.nontrivial_iff_of_monic hm).mpr (by
    rw [Polynomial.degree_eq_natDegree hm.ne_zero, hd]
    norm_num)
  obtain ⟨h, hh⟩ := C3RankTwo.unit_pairing_determinant_nonzero
    (frobeniusPair m hm) (frobeniusPair_injective m hm hd) x y w hy hw
  have hF : ∃ h, (kernelPairing m hm hd x.val y w h).det ≠ 0 := by
    refine ⟨h, ?_⟩
    simpa only [kernelPairing, LinearMap.coe_mk, AddHom.coe_mk, Matrix.det_fin_two,
      kernel_pairing_entry, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, mul_comm w x.val] using hh
  obtain ⟨h, hpair, hmul⟩ := C3RankTwo.common_regular_parameter
    (kernelPairing m hm hd x.val y w) (algebraMultiplier m hm hd) hF
    ⟨1, by rw [algebraMultiplier_one, Matrix.det_one]; exact one_ne_zero⟩
  have hu : IsUnit h := by
    have hmul' : (companionMultiplier m (coordinates m hm h)).det ≠ 0 := by
      rw [← algebraMultiplier_coordinates m hm hd h]
      exact hmul
    have hi := C3LeadingSquare.unit_of_multiplier_det_ne_zero m hm hd
      (coordinates m hm h) hmul'
    simpa only [encode_coordinates m hm hd] using hi
  exact ⟨hu.unit, by simpa only [hu.unit_spec] using hpair⟩

section Planes

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E]

omit [Module.Finite ℂ E] in
/-- A plane contains a vector outside any prescribed line. -/
theorem plane_partner (K : Submodule ℂ E) (hK : 2 ≤ Module.finrank ℂ K) (x : E) :
    ∃ y ∈ K, ∀ c : ℂ, y ≠ c • x := by
  by_contra hn
  push Not at hn
  have hle : K ≤ Submodule.span ℂ {x} := by
    intro y hy
    obtain ⟨c, hc⟩ := hn y hy
    exact Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩
  have hd := Submodule.finrank_mono hle
  have hl : Module.finrank ℂ (Submodule.span ℂ {x}) ≤ 1 :=
    (finrank_span_le_card ({x} : Set E)).trans (by simp)
  omega

/-- Two independent vectors in a plane span it. -/
theorem plane_span (K : Submodule ℂ E) (hK : Module.finrank ℂ K = 2)
    (x y : E) (hx : x ∈ K) (hy : y ∈ K) (hx₀ : x ≠ 0)
    (hxy : ∀ c : ℂ, y ≠ c • x) : K = Submodule.span ℂ {x, y} := by
  have hli : LinearIndependent ℂ ![y, x] := by
    apply linearIndependent_fin2.mpr
    exact ⟨hx₀, fun c hc ↦ hxy c hc.symm⟩
  have hr : Set.range (![y, x] : Fin 2 → E) = {x, y} := by
    ext z
    simp [Set.mem_insert_iff]
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · exact Submodule.span_le.mpr (by simpa only [Set.insert_subset_iff,
      Set.singleton_subset_iff, SetLike.mem_coe] using And.intro hx hy)
  · rw [← hr, finrank_span_eq_card hli, Fintype.card_fin, hK]

end Planes

include hd in
theorem kernelFrame_mulVec (x y : D m) (c : Fin 2 → ℂ) :
    (kernelFrame m hm x y).mulVec c = coordinates m hm (c 0 • x + c 1 • y) := by
  change _ = (coordinatesEquiv m hm hd) (c 0 • x + c 1 • y)
  rw [map_add, map_smul, map_smul]
  ext i
  simp [kernelFrame, Matrix.mulVec, dotProduct, Fin.sum_univ_two, smul_eq_mul, mul_comm]
  rfl

include hd in
/-- The kernel-frame criterion supplies precisely the regularity input of
`C3LeadingBridge.leading_rank_two_frame`. -/
theorem regular_compression_of_frames (x : (D m)ˣ) (y w : D m)
    (U : Matrix (Fin 4) (Fin 2) ℂ) (V : Matrix (Fin 2) (Fin 4) ℂ)
    (hU : Function.Injective U.mulVec)
    (hy : ∀ c : ℂ, y ≠ c • x.val) (hw : ∀ c : ℂ, w ≠ c • x.val)
    (hX : ∀ v, V.mulVec v = 0 → ∃ c, (kernelFrame m hm x.val y).mulVec c = v)
    (hWU : kernelRows m hm x.val w * U = 0) :
    ∃ s : AssemblyVector, (V * companionMultiplier m s * U).det ≠ 0 := by
  obtain ⟨h, hh⟩ := regular_kernel_pairing m hm hd x y w hy hw
  let S := multiplierUnit m hm hd h⁻¹
  have hp : (kernelRows m hm x.val w * S.inv * kernelFrame m hm x.val y).det ≠ 0 := hh
  have hc := C3RankTwo.compression_det_of_kernel_pairing U
    (kernelFrame m hm x.val y) V (kernelRows m hm x.val w) S hU hX hWU hp
  refine ⟨coordinates m hm h.inv, ?_⟩
  rw [← algebraMultiplier_coordinates m hm hd h.inv]
  exact hc

/-- Pairing with the two columns of a factor, as a linear map. -/
def imagePairing (U : Matrix (Fin 4) (Fin 2) ℂ) : D m →ₗ[ℂ] (Fin 2 → ℂ) :=
  LinearMap.pi (fun j ↦ (frobeniusPair m hm).flip (encode m (U.col j)))

include hd in
theorem imagePairing_apply (U : Matrix (Fin 4) (Fin 2) ℂ) (a : D m) :
    imagePairing m hm U a = Matrix.vecMul (frobeniusRow m hm a) U := by
  ext j
  exact (row_pairing m hm hd a (U.col j)).symm

/-- Rank two of a rectangular factor makes its two columns independent. -/
theorem factor_injective (U : Matrix (Fin 4) (Fin 2) ℂ) (hU : U.rank = 2) :
    Function.Injective U.mulVec := by
  have hd := U.mulVecLin.finrank_range_add_finrank_ker
  change U.rank + Module.finrank ℂ U.mulVecLin.ker = Module.finrank ℂ (Fin 2 → ℂ) at hd
  simp only [hU, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
  have hk : Module.finrank ℂ U.mulVecLin.ker = 0 := by omega
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hk)

/-- Both supplied factors have full rank; no factorization is constructed. -/
theorem factor_ranks (U : Matrix (Fin 4) (Fin 2) ℂ) (V : Matrix (Fin 2) (Fin 4) ℂ)
    (hrank : (U * V).rank = 2) : U.rank = 2 ∧ V.rank = 2 := by
  constructor
  · exact le_antisymm (Matrix.rank_le_width U)
      (by simpa only [hrank] using Matrix.rank_mul_le_left U V)
  · exact le_antisymm (Matrix.rank_le_height V)
      (by simpa only [hrank] using Matrix.rank_mul_le_right U V)

include hd in
/-- Choose both kernel frames from the unit vector and full-rank factors. -/
theorem regular_compression_of_factor_kernels (x : (D m)ˣ)
    (U : Matrix (Fin 4) (Fin 2) ℂ) (V : Matrix (Fin 2) (Fin 4) ℂ)
    (hU : Function.Injective U.mulVec) (hV : V.rank = 2)
    (hright : V.mulVec (coordinates m hm x.val) = 0)
    (hleft : Matrix.vecMul (frobeniusRow m hm x.val) U = 0) :
    ∃ s : AssemblyVector, (V * companionMultiplier m s * U).det ≠ 0 := by
  let e := coordinatesEquiv m hm hd
  let : Module.Finite ℂ (D m) := FiniteDimensional.of_injective e.toLinearMap e.injective
  let : Nontrivial (D m) := (AdjoinRoot.nontrivial_iff_of_monic hm).mpr (by
    rw [Polynomial.degree_eq_natDegree hm.ne_zero, hd]
    norm_num)
  have hdim : Module.finrank ℂ (D m) = 4 := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using e.finrank_eq
  let R := V.mulVecLin.comp e.toLinearMap
  let L := imagePairing m hm U
  have hRrange : R.range = V.mulVecLin.range := by
    ext v
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨e a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨e.symm a, by simp [R]⟩
  have hRdim : Module.finrank ℂ R.ker = 2 := by
    have hh := R.finrank_range_add_finrank_ker
    rw [hRrange, hdim] at hh
    change V.rank + Module.finrank ℂ R.ker = 4 at hh
    omega
  have hLdim : 2 ≤ Module.finrank ℂ L.ker := by
    have hh := L.finrank_range_add_finrank_ker
    have hle := L.range.finrank_le
    rw [hdim] at hh
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle
    omega
  have hxR : x.val ∈ R.ker := hright
  have hxL : x.val ∈ L.ker := by
    change imagePairing m hm U x.val = 0
    rw [imagePairing_apply m hm hd]
    exact hleft
  obtain ⟨y, hyR, hy⟩ := plane_partner R.ker hRdim.ge x.val
  obtain ⟨w, hwL, hw⟩ := plane_partner L.ker hLdim x.val
  have hspan := plane_span R.ker hRdim x.val y hxR hyR x.ne_zero hy
  apply regular_compression_of_frames m hm hd x y w U V hU hy hw
  · intro v hv
    have hvR : encode m v ∈ R.ker := by
      change V.mulVec (coordinates m hm (encode m v)) = 0
      rwa [coordinates_encode m hm hd]
    have hvspan : encode m v ∈ Submodule.span ℂ {x.val, y} := hspan ▸ hvR
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hvspan
    refine ⟨![a, b], ?_⟩
    rw [kernelFrame_mulVec m hm hd]
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hab] using
      coordinates_encode m hm hd v
  · ext i j
    change (Matrix.vecMul (frobeniusRow m hm (![x.val, w] i)) U) j = 0
    rw [← imagePairing_apply m hm hd]
    fin_cases i
    · exact congrFun hxL j
    · exact congrFun hwL j

include hd in
/-- A rank-two matrix with a unit in both Frobenius kernels has a regular
compression in every supplied two-column factorization. -/
theorem compression_regular (G : AssemblyMatrix) (x : (D m)ˣ)
    (U : Matrix (Fin 4) (Fin 2) ℂ) (V : Matrix (Fin 2) (Fin 4) ℂ)
    (hrank : G.rank = 2) (hG : G = U * V)
    (hright : G.mulVec (coordinates m hm x.val) = 0)
    (hleft : Matrix.vecMul (frobeniusRow m hm x.val) G = 0) :
    ∃ s : AssemblyVector, (V * companionMultiplier m s * U).det ≠ 0 := by
  have hrank' : (U * V).rank = 2 := hG ▸ hrank
  obtain ⟨hrU, hrV⟩ := factor_ranks U V hrank'
  have hiU := factor_injective U hrU
  have hiV := factor_injective V.transpose (by rwa [Matrix.rank_transpose])
  have hk := C3RankTwo.factor_kernels U V (coordinates m hm x.val)
    (frobeniusRow m hm x.val) hiU hiV (by rwa [← hG])
    (by rw [Matrix.mulVec_transpose, ← hG]; exact hleft)
  exact regular_compression_of_factor_kernels m hm hd x U V hiU hrV hk.1
    (by simpa only [Matrix.mulVec_transpose] using hk.2)

/-- The regularity input for the canonical leading difference. Its right
kernel equation is automatic from the unit hypothesis. -/
theorem leading_compression_regular (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ)
    (U : Matrix (Fin 4) (Fin 2) ℂ) (V : Matrix (Fin 2) (Fin 4) ℂ)
    (hrank : (cyclicDifference (companion m) (matrix m hm hd A)
      (coordinates m hm x.val)).rank = 2)
    (hG : cyclicDifference (companion m) (matrix m hm hd A)
      (coordinates m hm x.val) = U * V)
    (hleft : Matrix.vecMul (frobeniusRow m hm x.val)
      (cyclicDifference (companion m) (matrix m hm hd A) (coordinates m hm x.val)) = 0) :
    ∃ s : AssemblyVector, (V * companionMultiplier m s * U).det ≠ 0 := by
  exact compression_regular m hm hd _ x U V hrank hG
    (C3RankReduction.difference_kernel _ _ _
      (C3RescaledKrylov.companion_unit_cyclic m hm hd x)) hleft

/-- The leading frame with compression regularity proved from rank two and
the Frobenius left-kernel equation. -/
theorem leading_rank_two_frame (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ)
    (U : Matrix (Fin 4) (Fin 2) ℂ) (V : Matrix (Fin 2) (Fin 4) ℂ)
    (hrank : (cyclicDifference (companion m) (matrix m hm hd A)
      (coordinates m hm x.val)).rank = 2)
    (hG : cyclicDifference (companion m) (matrix m hm hd A)
      (coordinates m hm x.val) = U * V)
    (hleft : Matrix.vecMul (frobeniusRow m hm x.val)
      (cyclicDifference (companion m) (matrix m hm hd A) (coordinates m hm x.val)) = 0)
    (hpersist : PersistentCollision (companion m)
      (C2SpectralOpen.CyclicWitness.frobeniusMatrix m)
      (matrix m hm hd A) (coordinates m hm x.val)) :
    ∃ (P : C3RankTwo.TwoMatrixˣ) (ν : AssemblyVector →ₗ[ℂ] ℂ),
      (U * P.val) * (P.inv * V) = U * V ∧
      ∀ s, (P.inv * V) * companionMultiplier m s * (U * P.val) =
        ((V * companionMultiplier m s * U).trace / 2) • (1 : C3RankTwo.TwoMatrix) +
          ν s • !![0, 1; 0, 0] := by
  exact C3LeadingBridge.leading_rank_two_frame m hm hd A x U V hG
    (leading_compression_regular m hm hd A x U V hrank hG hleft) hpersist

end Maxrank444.C3CompressionRegular
