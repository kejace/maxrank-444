module

public import Maxrank444.Closure.Step3Quadratic
public import Maxrank444.Closure.QuadBlock
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# The vertex of the rank-three quadratic cone

The cone geometry in Step 3, §4.2, as checked in §4 of `step3_audit.md`.
All orthogonality here uses the complex bilinear pairing.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.QuadNullThreeVertex

open scoped BigOperators

/-- Matrix and bilinear radicals agree for a symmetric matrix. -/
theorem radical_eq (Q : AssemblyMatrix) (hQ : Q.transpose = Q) :
    Q.toBilin'.ker = LinearMap.ker Q.mulVecLin := by
  ext x
  simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply,
    Matrix.toBilin'_apply']
  constructor
  · intro h
    apply dotProduct_eq_zero_iff.mp
    intro y
    have hs : x ⬝ᵥ Q.mulVec y = y ⬝ᵥ Q.mulVec x := by
      simpa only [hQ] using Matrix.dotProduct_transpose_mulVec Q x y
    change Q.mulVec x ⬝ᵥ y = 0
    rw [dotProduct_comm, ← hs]
    exact h y
  · intro h y
    change Q.mulVec x = 0 at h
    have hs : x ⬝ᵥ Q.mulVec y = y ⬝ᵥ Q.mulVec x := by
      simpa only [hQ] using Matrix.dotProduct_transpose_mulVec Q x y
    rw [hs, h, dotProduct_zero]

/-- Totally isotropic subspaces of a rank-three form have dimension at most two. -/
theorem isotropic_finrank_le_two (Q : AssemblyMatrix) (hQ : Q.transpose = Q)
    (hrank : Q.rank = 3) (L : Submodule ℂ AssemblyVector)
    (hL : ∀ x ∈ L, ∀ y ∈ L, x ⬝ᵥ Q.mulVec y = 0) :
    Module.finrank ℂ L ≤ 2 := by
  have hle : L ≤ Q.toBilin'.orthogonal L := by
    intro y hy x hx
    simpa only [Matrix.toBilin'_apply'] using hL x hx y hy
  have hd := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := Q.toBilin') L
  have hi : Module.finrank ℂ ↥(L ⊓ Q.toBilin'.ker) ≤ 1 := by
    rw [← quadBlock_radical_finrank Q hrank, ← radical_eq Q hQ]
    exact Submodule.finrank_mono inf_le_right
  have hl := Submodule.finrank_mono hle
  have ha : Module.finrank ℂ AssemblyVector = 4 := by simp
  rw [ha] at hd
  change Module.finrank ℂ L + Module.finrank ℂ ↥(Q.toBilin'.orthogonal L) =
    4 + Module.finrank ℂ ↥(L ⊓ Q.toBilin'.ker) at hd
  change Module.finrank ℂ L ≤ Module.finrank ℂ ↥(Q.toBilin'.orthogonal L) at hl
  omega

/-- A maximal isotropic plane contains the radical line of the cone. -/
theorem radical_le_isotropic_plane (Q : AssemblyMatrix) (hQ : Q.transpose = Q)
    (hrank : Q.rank = 3) (L : Submodule ℂ AssemblyVector)
    (hdim : Module.finrank ℂ L = 2)
    (hL : ∀ x ∈ L, ∀ y ∈ L, x ⬝ᵥ Q.mulVec y = 0) :
    LinearMap.ker Q.mulVecLin ≤ L := by
  let R := LinearMap.ker Q.mulVecLin
  have hiso : ∀ x ∈ L ⊔ R, ∀ y ∈ L ⊔ R, x ⬝ᵥ Q.mulVec y = 0 := by
    intro x hx y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.mp hy
    change Q.mulVec b = 0 at hb
    change Q.mulVec d = 0 at hd
    have hs : b ⬝ᵥ Q.mulVec c = c ⬝ᵥ Q.mulVec b := by
      simpa only [hQ] using Matrix.dotProduct_transpose_mulVec Q b c
    simp only [Matrix.mulVec_add, hd, add_zero, add_dotProduct, hs, hb,
      dotProduct_zero, add_zero, hL a ha c hc]
  have he : L = L ⊔ R := Submodule.eq_of_le_of_finrank_le le_sup_left
    (by rw [hdim]; exact isotropic_finrank_le_two Q hQ hrank (L ⊔ R) hiso)
  exact he.symm ▸ (le_sup_right : R ≤ L ⊔ R)

/-- Slice combinations applied to a fixed vector form a linear map. -/
def rightNullMap (T : Tensor3 ℂ 4 4 4) (e : AssemblyVector) :
    AssemblyVector →ₗ[ℂ] AssemblyVector where
  toFun c := (assemblyCombination T c).mulVec e
  map_add' c d := by
    simp [assemblyCombination, add_smul, Finset.sum_add_distrib, Matrix.add_mulVec]
  map_smul' a c := by
    simp only [assemblyCombination, Pi.smul_apply, smul_eq_mul, mul_smul,
      ← Finset.smul_sum, Matrix.smul_mulVec, RingHom.id_apply]

/-- A common right null vector puts the entire coefficient line on the quadric. -/
theorem null_line_isotropic (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hQ : Step3Quadratic T Q) (c d e : AssemblyVector) (he : e ≠ 0)
    (hc : (assemblyCombination T c).mulVec e = 0)
    (hd : (assemblyCombination T d).mulVec e = 0) :
    ∀ x ∈ Submodule.span ℂ ({c, d} : Set AssemblyVector),
      ∀ y ∈ Submodule.span ℂ ({c, d} : Set AssemblyVector), x ⬝ᵥ Q.mulVec y = 0 := by
  let L := Submodule.span ℂ ({c, d} : Set AssemblyVector)
  have hle : L ≤ LinearMap.ker (rightNullMap T e) := by
    apply Submodule.span_le.mpr
    intro x hx
    rcases hx with rfl | hx
    · exact hc
    · exact Set.mem_singleton_iff.mp hx ▸ hd
  have hz (x : AssemblyVector) (hx : x ∈ L) : x ⬝ᵥ Q.mulVec x = 0 := by
    have hk : (assemblyCombination T x).mulVec e = 0 := hle hx
    have hdet : (assemblyCombination T x).det = 0 :=
      (Matrix.exists_mulVec_eq_zero_iff).mp ⟨e, he, hk⟩
    have hsq := hQ.2.2 x
    rw [hdet] at hsq
    exact (sq_eq_zero_iff).mp hsq.symm
  intro x hx y hy
  have hp := quadBlock_quadratic_polar Q hQ.1 y x
  rw [hz (y + x) (L.add_mem hy hx), hz y hy, hz x hx] at hp
  linear_combination -hp / 2

/-- Every projective line on the cone contains its radical line. -/
theorem vertex_mem_null_line (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hQ : Step3Quadratic T Q) (hrank : Q.rank = 3)
    (c d e : AssemblyVector) (hli : LinearIndependent ℂ ![c, d]) (he : e ≠ 0)
    (hc : (assemblyCombination T c).mulVec e = 0)
    (hd : (assemblyCombination T d).mulVec e = 0) :
    LinearMap.ker Q.mulVecLin ≤ Submodule.span ℂ ({c, d} : Set AssemblyVector) := by
  apply radical_le_isotropic_plane Q hQ.1 hrank
  · rw [← Matrix.range_cons_cons_empty c d ![]]
    exact finrank_span_eq_card hli
  · exact null_line_isotropic T Q hQ c d e he hc hd

/-- A rank-three matrix has only one kernel line, so killing one nonzero
kernel vector kills its entire kernel. -/
theorem kernel_le_of_common_null (A B : AssemblyMatrix) (hrank : A.rank = 3)
    (e : AssemblyVector) (he : e ≠ 0) (hA : A.mulVec e = 0)
    (hB : B.mulVec e = 0) :
    LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin := by
  have hd := A.mulVecLin.finrank_range_add_finrank_ker
  change A.rank + Module.finrank ℂ (LinearMap.ker A.mulVecLin) =
    Module.finrank ℂ AssemblyVector at hd
  have hdim : Module.finrank ℂ (LinearMap.ker A.mulVecLin) = 1 := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hrank] at hd
    omega
  have hspan : Submodule.span ℂ {e} = LinearMap.ker A.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem e _).mpr hA)
      ((finrank_span_singleton he).trans hdim.symm)
  rw [← hspan]
  exact (Submodule.span_singleton_le_iff_mem e _).mpr hB

/-- Enlarge a proper small subspace by one dimension. -/
theorem grow_subspace (L : Submodule ℂ AssemblyVector) (hL : Module.finrank ℂ L < 2) :
    ∃ K : Submodule ℂ AssemblyVector, L ≤ K ∧
      Module.finrank ℂ K = Module.finrank ℂ L + 1 := by
  have hsmall : Module.finrank ℂ L < Module.finrank ℂ AssemblyVector := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega
  obtain ⟨x, hx⟩ := L.exists_of_finrank_lt hsmall
  refine ⟨L ⊔ Submodule.span ℂ {x}, le_sup_left, ?_⟩
  exact Submodule.finrank_sup_span_singleton (by simpa using hx 1 one_ne_zero)

/-- A subspace of dimension at most two is contained in a plane. -/
theorem exists_plane_over (L : Submodule ℂ AssemblyVector) (hL : Module.finrank ℂ L ≤ 2) :
    ∃ K : Submodule ℂ AssemblyVector, Module.finrank ℂ K = 2 ∧ L ≤ K := by
  by_cases htwo : Module.finrank ℂ L = 2
  · exact ⟨L, htwo, le_rfl⟩
  obtain ⟨K, hLK, hK⟩ := grow_subspace L (by omega)
  by_cases hKtwo : Module.finrank ℂ K = 2
  · exact ⟨K, hKtwo, hLK⟩
  obtain ⟨J, hKJ, hJ⟩ := grow_subspace K (by omega)
  exact ⟨J, by omega, hLK.trans hKJ⟩

/-- The standing small-slice exclusion bounds the kernel of the nonzero vertex. -/
theorem vertex_kernel_finrank_le_two (T : Tensor3 ℂ 4 4 4)
    (hT : AssemblyStanding T) (b : AssemblyVector) (hb : b ≠ 0) :
    Module.finrank ℂ (LinearMap.ker (assemblyCombination T b).mulVecLin) ≤ 2 := by
  have hlarge : ¬ (assemblyCombination T b).rank ≤ 1 := by
    intro h
    exact hT.2.1 ⟨0, b, hb, h⟩
  have hd := (assemblyCombination T b).mulVecLin.finrank_range_add_finrank_ker
  change (assemblyCombination T b).rank +
    Module.finrank ℂ (LinearMap.ker (assemblyCombination T b).mulVecLin) =
      Module.finrank ℂ AssemblyVector at hd
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
  omega

end Maxrank444.QuadNullThreeVertex

namespace Maxrank444

open QuadNullThreeVertex

/-- The cone vertex kills every general kernel line. Its kernel has dimension
at most two by the small-slice exclusion; extending it to a plane gives exactly
the required conclusion, without an additional generic spanning argument. -/
theorem gap_step3QuadraticNullThreeVertex : Gap_Step3QuadraticNullThreeVertex := by
  intro T Q hT hQ hrank hnull
  have hrad : LinearMap.ker Q.mulVecLin ≠ ⊥ :=
    Submodule.one_le_finrank_iff.mp (by rw [quadBlock_radical_finrank Q hrank])
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hrad
  obtain ⟨K, hK, hcontain⟩ := exists_plane_over
    (LinearMap.ker (assemblyCombination T b).mulVecLin)
    (vertex_kernel_finrank_le_two T hT b hb0)
  obtain ⟨q, hq, hgeneral⟩ := hnull
  refine ⟨K, hK, q, hq, ?_⟩
  intro c hc hqc
  obtain ⟨hr, d, e, l, hli, he, _, hce, _, hde, _⟩ := hgeneral c hc hqc
  have hbline := vertex_mem_null_line T Q hQ hrank c d e hli he hce hde hb
  obtain ⟨a, z, haz⟩ := Submodule.mem_span_pair.mp hbline
  have hbe : (assemblyCombination T b).mulVec e = 0 := by
    change rightNullMap T e b = 0
    rw [← haz, map_add, map_smul, map_smul]
    change a • (assemblyCombination T c).mulVec e +
      z • (assemblyCombination T d).mulVec e = 0
    rw [hce, hde, smul_zero, smul_zero, add_zero]
  exact ⟨hr, (kernel_le_of_common_null _ _ hr e he hce hbe).trans hcontain⟩

/-- The vertex construction leaves only the restriction-minors identity. -/
theorem gap_step3QuadraticNullThree_of_minors
    (hminors : Gap_Step3QuadraticNullThreeMinors) : Gap_Step3QuadraticNullThree :=
  gap_step3QuadraticNullThree_of_subgaps gap_step3QuadraticNullThreeVertex hminors

end Maxrank444
