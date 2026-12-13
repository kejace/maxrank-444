module

public import Maxrank444.Real.M2COneLineNormalForm
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Real invariant-plane constructions

This module establishes left normalization and the transpose-block case.
The universal invariant-plane bound still requires cases E.1, E.2a, and E.3.

The transpose-block case of Astra I §E.2 is certified by integer matrix
multiplication. Coordinates of a two-by-two matrix are ordered by rows.
The sixteen lift columns are ordered first by top/bottom, then by the
rank-one term, then by the coordinate of the extra row or column.
-/

namespace Maxrank444.Real

open Matrix

namespace InvariantPlaneTranspose

/-- The integral lift matrix: 140 times the rational matrix in Astra I §E.2. -/
@[expose] public def liftIntegral : Matrix (Fin 16) (Fin 16) ℤ :=
  !![-210, 0, -126, 0, 308, 0, 168, 0, 180, 0, 60, 0, -180, 0, 80, 0;
      70, 0, 42, 0, -56, 0, -56, 0, 60, 0, 20, 0, -60, 0, -20, 0;
      210, 0, 98, 0, -224, 0, -84, 0, 10, 0, -90, 0, 60, 0, 20, 0;
      -70, 0, -56, 0, 98, 0, 28, 0, 70, 0, 70, 0, -140, 0, 0, 0;
      0, -210, 0, -126, 0, 308, 0, 168, -180, 0, -180, 0, 360, 0, 0, 0;
      0, 70, 0, 42, 0, -56, 0, -56, -60, 0, -60, 0, 120, 0, 0, 0;
      0, 210, 0, 98, 0, -224, 0, -84, -10, 0, 270, 0, -120, 0, 0, 0;
      0, -70, 0, -56, 0, 98, 0, 28, -70, 0, -210, 0, 280, 0, 0, 0;
      -420, 0, 252, 0, 0, 0, 168, 0, 0, 180, 0, 60, 0, -180, 0, 80;
      140, 0, -84, 0, 0, 0, -56, 0, 0, 60, 0, 20, 0, -60, 0, -20;
      420, 0, -196, 0, 0, 0, -84, 0, 0, 10, 0, -90, 0, 60, 0, 20;
      -140, 0, 112, 0, 0, 0, 28, 0, 0, 70, 0, 70, 0, -140, 0, 0;
      0, -420, 0, 252, 0, 0, 0, 168, 0, -180, 0, -180, 0, 360, 0, 0;
      0, 140, 0, -84, 0, 0, 0, -56, 0, -60, 0, -60, 0, 120, 0, 0;
      0, 420, 0, -196, 0, 0, 0, -84, 0, -10, 0, 270, 0, -120, 0, 0;
      0, -140, 0, 112, 0, 0, 0, 28, 0, -70, 0, -210, 0, 280, 0, 0]

/-- An integral multiple of the inverse; the common denominator is 1058400. -/
@[expose] public def liftInverseIntegral : Matrix (Fin 16) (Fin 16) ℤ :=
  !![5352, 9624, -11784, -38256, -1572, -4080, -5352, -9624, -1572, -4080, 2208, -2064, -3020, -6798, 1572, 4080;
      -23616, -66672, 27792, 99648, -14184, -55800, 23616, 66672, -21744, -63360, 23616, 66672, -22440, -57096, 21744, 63360;
      6864, 17184, -10272, -35232, 2208, 9528, -6864, -17184, 2208, 9528, 696, 5496, 6136, 15756, -2208, -9528;
      -6864, -17184, 10272, 35232, -2208, -9528, 6864, 17184, -9768, -32208, 6864, 17184, -13696, -38436, 9768, 32208;
      5184, 13824, -6912, -13392, 3888, 17928, -5184, -13824, 3888, 17928, 2376, 8856, 11736, 26676, -3888, -17928;
      9936, 31536, -8208, -31968, 11232, 27432, -9936, -31536, 3672, 4752, -9936, -31536, -4176, -3996, -3672, -4752;
      -696, -20616, -17832, -50352, -16692, -58512, 696, 20616, -16692, -58512, 8256, 5496, -32294, -74964, 16692, 58512;
      -48744, -140904, 54072, 196272, -32148, -125208, 48744, 140904, -39708, -110088, 48744, 140904, -32406, -94536, 39708, 110088;
      1536, 7176, 1032, 1632, -3048, -13728, 6024, 15504, -3048, -13728, -1536, -7176, -8936, -21216, 3048, 13728;
      6864, 17184, -10272, -35232, 2208, 9528, -6864, -17184, 9768, 32208, -6864, -17184, 6136, 15756, -2208, -9528;
      17328, 50856, -18456, -67584, 12912, 34320, -9768, -43296, 12912, 34320, -17328, -50856, 8900, 26328, -12912, -34320;
      23616, 66672, -27792, -99648, 14184, 55800, -23616, -66672, 21744, 63360, -23616, -66672, 22020, 48276, -14184, -55800;
      7500, 22884, -7116, -26760, 4218, 9372, 60, -7764, 4218, 9372, -7500, -22884, 794, 3333, -4218, -9372;
      15240, 41928, -19032, -67440, 8196, 32664, -15240, -41928, 15756, 47784, -15240, -41928, 15548, 36426, -8196, -32664;
      20016, 39600, 12456, -11808, 26100, 84384, -12456, -62280, 26100, 84384, -20016, -39600, 39588, 97182, -26100, -84384;
      9072, 45360, 9072, 18144, 22680, 81648, -9072, -45360, 30240, 58968, -9072, -45360, 37296, 82404, -22680, -81648]

/-- Exact right inverse certificate, evaluated entirely by the kernel. -/
public theorem liftIntegral_mul_inverse :
    liftIntegral * liftInverseIntegral = 1058400 • (1 : Matrix (Fin 16) (Fin 16) ℤ) := by
  decide +kernel

private theorem liftIntegral_cast_mul_inverse :
    (liftIntegral.map (Int.castRingHom ℝ)) *
      (liftInverseIntegral.map (Int.castRingHom ℝ)) =
        1058400 • (1 : Matrix (Fin 16) (Fin 16) ℝ) := by
  simpa only [map_mul, map_nsmul, map_one, RingHom.mapMatrix_apply] using
    congrArg (Int.castRingHom ℝ).mapMatrix liftIntegral_mul_inverse

/-- The integral certificate solves every real right-hand side. -/
public theorem liftIntegral_solve (y : Fin 16 → ℝ) :
    ∃ x : Fin 16 → ℝ, (liftIntegral.map (Int.castRingHom ℝ)).mulVec x = 140 • y := by
  refine ⟨(1 / 7560 : ℝ) • (liftInverseIntegral.map (Int.castRingHom ℝ)).mulVec y, ?_⟩
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, liftIntegral_cast_mul_inverse,
    Matrix.smul_mulVec, Matrix.one_mulVec]
  norm_num [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

private def a (m : Fin 4) : Fin 2 → ℚ := ![1, (![2, -2, 0, 1] : Fin 4 → ℚ) m]
private def b (m : Fin 4) : Fin 2 → ℚ := ![1, (![1, 3, 3, -2] : Fin 4 → ℚ) m]
private def c (m : Fin 4) : Fin 2 → ℚ := ![1, (![3, 1, 2, -3] : Fin 4 → ℚ) m]
private def d (m : Fin 4) : Fin 2 → ℚ := ![1, (![-1, -3, -2, 0] : Fin 4 → ℚ) m]

private def topCoeff : Matrix (Fin 4) (Fin 4) ℚ :=
  !![-3 / 2, 1 / 2, 3 / 2, -1 / 2;
    -9 / 10, 3 / 10, 7 / 10, -2 / 5;
    11 / 5, -2 / 5, -8 / 5, 7 / 10;
    6 / 5, -2 / 5, -3 / 5, 1 / 5]

private def bottomCoeff : Matrix (Fin 4) (Fin 4) ℚ :=
  !![9 / 7, 3 / 7, 1 / 14, 1 / 2;
    3 / 7, 1 / 7, -9 / 14, 1 / 2;
    -9 / 7, -3 / 7, 3 / 7, -1;
    4 / 7, -1 / 7, 1 / 7, 0]

private def coord (i j : Fin 2) : Fin 4 := ⟨2 * i.val + j.val, by omega⟩
private def rowIndex (i j : Fin 2) (k : Fin 4) : Fin 16 :=
  ⟨(2 * i.val + j.val) * 4 + k.val, by omega⟩
private def topIndex (m : Fin 4) (j : Fin 2) : Fin 16 :=
  ⟨2 * m.val + j.val, by omega⟩
private def bottomIndex (m : Fin 4) (i : Fin 2) : Fin 16 :=
  ⟨8 + 2 * m.val + i.val, by omega⟩

private theorem diagonal_certificate : ∀ (k : Fin 4) (i j : Fin 2),
    (∑ m, a m i * b m j * topCoeff m k) = (if k = coord i j then 1 else 0) ∧
    (∑ m, c m i * d m j * bottomCoeff m k) = (if k = coord j i then 1 else 0) := by
  decide +kernel

private theorem lift_entry (p : Fin 16 → ℝ) (k : Fin 4) (i j : Fin 2) :
    ((liftIntegral.map (Int.castRingHom ℝ)).mulVec p) (rowIndex i j k) =
      140 * ((∑ m, (a m i : ℝ) * p (topIndex m j) * (topCoeff m k : ℝ)) +
        ∑ m, p (bottomIndex m i) * (d m j : ℝ) * (bottomCoeff m k : ℝ)) := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mulVec, dotProduct, liftIntegral, rowIndex, topIndex, bottomIndex,
      a, d, topCoeff, bottomCoeff, Fin.sum_univ_succ] <;> ring

private theorem lifts_surjective (Y : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ ell r : Fin 4 → Fin 2 → ℝ, ∀ (k : Fin 4) (i j : Fin 2),
      (∑ m, (a m i : ℝ) * ell m j * (topCoeff m k : ℝ)) +
        (∑ m, r m i * (d m j : ℝ) * (bottomCoeff m k : ℝ)) = Y k i j := by
  let y : Fin 16 → ℝ :=
    ![Y 0 0 0, Y 1 0 0, Y 2 0 0, Y 3 0 0,
      Y 0 0 1, Y 1 0 1, Y 2 0 1, Y 3 0 1,
      Y 0 1 0, Y 1 1 0, Y 2 1 0, Y 3 1 0,
      Y 0 1 1, Y 1 1 1, Y 2 1 1, Y 3 1 1]
  obtain ⟨p, hp⟩ := liftIntegral_solve y
  refine ⟨fun m j ↦ p (topIndex m j), fun m i ↦ p (bottomIndex m i), ?_⟩
  intro k i j
  have he := congrFun hp (rowIndex i j k)
  rw [lift_entry] at he
  have hy : y (rowIndex i j k) = Y k i j := by
    fin_cases k <;> fin_cases i <;> fin_cases j <;> rfl
  simp only [Pi.smul_apply, nsmul_eq_mul, hy] at he
  exact mul_left_cancel₀ (by norm_num : (140 : ℝ) ≠ 0) (by simpa using he)

private theorem diagonal_real (k : Fin 4) (i j : Fin 2) :
    (∑ m, (a m i : ℝ) * (b m j : ℝ) * (topCoeff m k : ℝ)) =
      (if k = coord i j then 1 else 0) ∧
    (∑ m, (c m i : ℝ) * (d m j : ℝ) * (bottomCoeff m k : ℝ)) =
      (if k = coord j i then 1 else 0) := by
  constructor
  · have h := congrArg (fun q : ℚ ↦ (q : ℝ)) (diagonal_certificate k i j).1
    simpa only [Rat.cast_sum, Rat.cast_mul, apply_ite, Rat.cast_one, Rat.cast_zero] using h
  · have h := congrArg (fun q : ℚ ↦ (q : ℝ)) (diagonal_certificate k i j).2
    simpa only [Rat.cast_sum, Rat.cast_mul, apply_ite, Rat.cast_one, Rat.cast_zero] using h

private def basisMatrix (k : Fin 4) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ if k = coord i j then 1 else 0

private theorem basis_rank (Y : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ) :
    HasRankLe (fun k ↦ doubletBlocks (basisMatrix k) (Y k) 0 (basisMatrix k)ᵀ) 8 := by
  obtain ⟨ell, r, hY⟩ := lifts_surjective Y
  refine ⟨(fun l ↦ Fin.addCases
      (fun m : Fin 4 ↦ ![(a m 0 : ℝ), (a m 1 : ℝ), 0, 0])
      (fun m : Fin 4 ↦ ![r m 0, r m 1, (c m 0 : ℝ), (c m 1 : ℝ)]) l),
    (fun l ↦ Fin.addCases
      (fun m : Fin 4 ↦ ![(b m 0 : ℝ), (b m 1 : ℝ), ell m 0, ell m 1])
      (fun m : Fin 4 ↦ ![0, 0, (d m 0 : ℝ), (d m 1 : ℝ)]) l),
    (fun l ↦ Fin.addCases
      (fun m : Fin 4 ↦ fun k ↦ (topCoeff m k : ℝ))
      (fun m : Fin 4 ↦ fun k ↦ (bottomCoeff m k : ℝ)) l), ?_⟩
  intro k i j
  change _ = ∑ l : Fin (4 + 4), _
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]
  fin_cases i <;> fin_cases j <;>
    simp only [doubletBlocks, basisMatrix, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.zero_apply, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero, zero_add]
  all_goals first
    | exact (diagonal_real k _ _).1.symm
    | exact (diagonal_real k _ _).2.symm
    | exact (hY k _ _).symm

private def coordinates (X : Matrix (Fin 2) (Fin 2) ℝ) : Fin 4 → ℝ :=
  ![X 0 0, X 0 1, X 1 0, X 1 1]

private theorem sum_basis (X : Matrix (Fin 2) (Fin 2) ℝ) :
    ∑ k, coordinates X k • basisMatrix k = X := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coordinates, basisMatrix, coord]

private noncomputable def blockMap
    (Y : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℝ where
  toFun X := doubletBlocks X (Y X) 0 Xᵀ
  map_add' X Z := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [doubletBlocks]
  map_smul' r X := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [doubletBlocks]

end InvariantPlaneTranspose

/-- Astra I §E.2, transpose branch: arbitrary real linear upper-right blocks
are recovered by eight lifted real rank-one terms. No regularity of the
four supplied slices is required. -/
public theorem real_transpose_blocks_rank_le_eight
    (X : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ)
    (Y : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) :
    HasRankLe (fun k ↦ doubletBlocks (X k) (Y (X k)) 0 (X k)ᵀ) 8 := by
  have h := hasRankLe_slice_map
    (fun k j ↦ InvariantPlaneTranspose.coordinates (X k) j)
    (InvariantPlaneTranspose.basis_rank (fun j ↦ Y (InvariantPlaneTranspose.basisMatrix j)))
  convert h using 1
  funext k
  have he := congrArg (InvariantPlaneTranspose.blockMap Y)
    (InvariantPlaneTranspose.sum_basis (X k))
  simpa only [map_sum, map_smul, InvariantPlaneTranspose.blockMap,
    LinearMap.coe_mk, AddHom.coe_mk] using he.symm

private theorem block_diagonal_frame
    (A B C D X Y Z : Matrix (Fin 2) (Fin 2) ℝ) :
    doubletBlocks A 0 0 C * doubletBlocks X Y 0 Z * doubletBlocks B 0 0 D =
      doubletBlocks (A * X * B) (A * Y * D) 0 (C * Z * D) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [doubletBlocks, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]

/-- The transpose-block construction is preserved by independent changes of
basis in the two domain and two codomain blocks. Only the two frames used
to transport the arbitrary upper-right block need be invertible. -/
public theorem real_transpose_equivalent_blocks_rank_le_eight
    (X : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ)
    (Y : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (A B C D : Matrix (Fin 2) (Fin 2) ℝ) (hA : IsUnit A.det) (hD : IsUnit D.det) :
    HasRankLe (fun k ↦ doubletBlocks (A * X k * B) (Y (X k)) 0 (C * (X k)ᵀ * D)) 8 := by
  let Y' : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    { toFun V := A⁻¹ * Y V * D⁻¹
      map_add' V W := by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' t V := by simp }
  have h := hasRankLe_mul_right (doubletBlocks B 0 0 D)
    (hasRankLe_mul_left (doubletBlocks A 0 0 C) (real_transpose_blocks_rank_le_eight X Y'))
  have he (k : Fin 4) : A * Y' (X k) * D = Y (X k) := by
    change A * (A⁻¹ * Y (X k) * D⁻¹) * D = Y (X k)
    simp [← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA,
      Matrix.nonsing_inv_mul_cancel_right D _ hD]
  simpa only [block_diagonal_frame, he] using h

/-- An invertible slice combination maps the given source plane onto the
target plane, because the two finite dimensions agree. -/
public theorem real_plane_image_of_unit_combination
    (U : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → ℝ)
    (hunit : IsUnit (∑ k, c k • U k))
    (P Q : Submodule ℝ (Fin 4 → ℝ))
    (hP : Module.finrank ℝ P = 2) (hQ : Module.finrank ℝ Q = 2)
    (hmap : ∀ k : Fin 4, ∀ v ∈ P, (U k).mulVec v ∈ Q) :
    P.map (∑ k, c k • U k).toLin' = Q := by
  let G := ∑ k, c k • U k
  let e := LinearEquiv.ofInjectiveEndo G.toLin'
    (Matrix.mulVec_injective_iff_isUnit.mpr hunit)
  have hle : P.map G.toLin' ≤ Q := by
    rintro _ ⟨v, hv, rfl⟩
    change G *ᵥ v ∈ Q
    dsimp only [G]
    rw [Matrix.sum_mulVec]
    apply Q.sum_mem
    intro k _
    rw [Matrix.smul_mulVec]
    exact Q.smul_mem _ (hmap k v hv)
  have hd : Module.finrank ℝ (P.map G.toLin') = 2 := (e.finrank_map_eq P).trans hP
  exact Submodule.eq_of_le_of_finrank_le hle (hQ.trans hd.symm).le

/-- Left normalization identifies the two planes and puts the identity in
the real slice span. The normalizing member is retained explicitly. -/
public theorem real_invariant_plane_normalization
    (U : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hinv : ∃ c : Fin 4 → ℝ, IsUnit (∑ k, c k • U k))
    (hplane : ∃ P Q : Submodule ℝ (Fin 4 → ℝ),
      Module.finrank ℝ P = 2 ∧ Module.finrank ℝ Q = 2 ∧
      ∀ k : Fin 4, ∀ v ∈ P, (U k).mulVec v ∈ Q) :
    ∃ (c : Fin 4 → ℝ) (P : Submodule ℝ (Fin 4 → ℝ)),
      IsUnit (∑ k, c k • U k) ∧ Module.finrank ℝ P = 2 ∧
      (∑ k, c k • ((∑ j, c j • U j)⁻¹ * U k)) = 1 ∧
      ∀ k : Fin 4, ∀ v ∈ P, ((∑ j, c j • U j)⁻¹ * U k).mulVec v ∈ P := by
  obtain ⟨c, hc⟩ := hinv
  obtain ⟨P, Q, hP, hQ, hmap⟩ := hplane
  let G := ∑ k, c k • U k
  have hG : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hc
  have hPQ := real_plane_image_of_unit_combination U c hc P Q hP hQ hmap
  refine ⟨c, P, hc, hP, ?_, ?_⟩
  · calc
      (∑ k, c k • (G⁻¹ * U k)) = G⁻¹ * (∑ k, c k • U k) := by
        simp [Matrix.mul_sum]
      _ = 1 := Matrix.nonsing_inv_mul G hG
  · intro k v hv
    have hm : U k *ᵥ v ∈ P.map G.toLin' := hPQ.symm ▸ hmap k v hv
    obtain ⟨w, hw, he⟩ := hm
    have hh := congrArg (fun z ↦ G⁻¹ *ᵥ z) he
    change G⁻¹ *ᵥ (G *ᵥ w) = G⁻¹ *ᵥ (U k *ᵥ v) at hh
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hG,
      Matrix.one_mulVec] at hh
    exact hh ▸ hw

end Maxrank444.Real
