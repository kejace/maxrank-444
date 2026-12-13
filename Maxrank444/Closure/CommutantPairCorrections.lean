module

public import Maxrank444.Closure.Step1Pfaffian
public import Maxrank444.Closure.FixedCommutingChart

/-!
# Reconstruction from two genuine commutant corrections

The genuine-sum calculation in §2.3 of `docs/research/step1_omega_pfaffian.md`,
checked in Part A §3 of the audit. All helpers have a dedicated namespace.

The reconstruction and common-frame commutant calculations are proved here.
`blockCoreCorrections_of_frame` closes the branch once a cyclic member's
surviving block frame is supplied. Establishing such a frame from the standing
exclusions and the hyperplane condition, including elimination of the local
length-four case in §2.3, is still needed for `Gap_CommutantPairCorrections`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step1Closure.CommutantPairCorrections

open scoped BigOperators Matrix

@[elab_as_elim]
private lemma fin3_rec {motive : Fin 3 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2) :
    ∀ i, motive i := by
  rintro ⟨_ | _ | _ | n, hn⟩; exacts [h0, h1, h2, by omega]

@[elab_as_elim]
private lemma fin4_rec {motive : Fin 4 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2)
    (h3 : motive 3) : ∀ i, motive i := by
  rintro ⟨_ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, by omega]

private lemma vec3_0 {α} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl
private lemma vec3_1 {α} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
private lemma vec3_2 {α} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

private lemma vec4_0 {α} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
private lemma vec4_1 {α} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
private lemma vec4_2 {α} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
private lemma vec4_3 {α} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

private lemma mul_apply_fin4 (A B : AssemblyMatrix) (i j : Fin 4) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]

/-- Contraction, with its linear structure retained for coefficient changes. -/
def combination (T : Tensor3 ℂ 4 4 4) : AssemblyVector →ₗ[ℂ] AssemblyMatrix where
  toFun := assemblyCombination T
  map_add' a b := by simp [assemblyCombination, add_smul, Finset.sum_add_distrib]
  map_smul' s a := by simp [assemblyCombination, mul_smul, Finset.smul_sum]

/-- Four independent members give a basis of the coefficient space. -/
theorem coefficient_frame_independent (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (c a d : AssemblyVector)
    (hli : LinearIndependent ℂ ![1, assemblyCombination T c,
      assemblyCombination T a, assemblyCombination T d]) :
    LinearIndependent ℂ ![Pi.single 0 1, c, a, d] := by
  apply LinearIndependent.of_comp (combination T)
  convert hli using 1
  funext i
  change assemblyCombination T (![Pi.single 0 1, c, a, d] i) = _
  cases i using fin4_rec <;> simp [assemblyCombination, hT]

/-- The coefficients expressing every original slice in the chosen frame.
They are obtained by a single basis inverse, so the correction directions
remain fixed as the slice varies. -/
theorem slices_in_frame (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (c a d : AssemblyVector)
    (hli : LinearIndependent ℂ ![1, assemblyCombination T c,
      assemblyCombination T a, assemblyCombination T d]) :
    ∃ f : Fin 4 → AssemblyVector, ∀ k,
      T k = f 0 k • 1 + f 1 k • assemblyCombination T c +
        f 2 k • assemblyCombination T a + f 3 k • assemblyCombination T d := by
  classical
  let b := basisOfPiSpaceOfLinearIndependent
    (coefficient_frame_independent T hT c a d hli)
  refine ⟨fun i k ↦ b.repr (Pi.single k 1) i, ?_⟩
  intro k
  have he := congrArg (combination T) (b.sum_repr (Pi.single k 1))
  simp only [map_sum, map_smul] at he
  change (∑ i, b.repr (Pi.single k 1) i • assemblyCombination T (b i)) =
    assemblyCombination T (Pi.single k 1) at he
  have hb (i : Fin 4) : b i = ![Pi.single 0 1, c, a, d] i := by
    simp only [b, coe_basisOfPiSpaceOfLinearIndependent]
  rw [Fin.sum_univ_four] at he
  simpa [hb, vec4_0, vec4_1, vec4_2, vec4_3, assemblyCombination, hT] using he.symm

/-- Reconstruction in a specified independent frame preserves the two fixed
rank-one directions. The remaining slices commute with the specified `M`. -/
theorem commuting_core_of_frame (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (c a d : AssemblyVector) (H J : AssemblyMatrix) (u v x y : AssemblyVector)
    (hli : LinearIndependent ℂ ![1, assemblyCombination T c,
      assemblyCombination T a, assemblyCombination T d])
    (hH : assemblyCombination T c * H = H * assemblyCombination T c)
    (hJ : assemblyCombination T c * J = J * assemblyCombination T c)
    (hA : assemblyCombination T a = H + Matrix.vecMulVec u v)
    (hD : assemblyCombination T d = J + Matrix.vecMulVec x y) :
    ∃ (C : Tensor3 ℂ 4 4 4) (r s : AssemblyVector),
      (∀ k, assemblyCombination T c * C k = C k * assemblyCombination T c) ∧
      T = C + rankOne u v r + rankOne x y s := by
  obtain ⟨f, hf⟩ := slices_in_frame T hT c a d hli
  let C : Tensor3 ℂ 4 4 4 := fun k ↦ f 0 k • 1 +
    f 1 k • assemblyCombination T c + f 2 k • H + f 3 k • J
  refine ⟨C, f 2, f 3, ?_, ?_⟩
  · intro k
    simp only [C, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, hH, hJ]
  · funext k
    rw [hf k, hA, hD]
    ext i j
    simp only [C, Pi.add_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, rankOne, Matrix.of_apply, Matrix.vecMulVec_apply, mul_add]
    rw [mul_comm (f 2 k) (u i * v j), mul_comm (f 3 k) (x i * y j)]
    abel

/-- A genuine pair supplies an exact commuting core and two tensor terms. -/
theorem commuting_core_of_pair (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (hpair : CommutantPair T) :
    ∃ (c : AssemblyVector) (C : Tensor3 ℂ 4 4 4) (u v x y r s : AssemblyVector),
      AssemblyCyclic (assemblyCombination T c) ∧
      (∀ k, assemblyCombination T c * C k = C k * assemblyCombination T c) ∧
      T = C + rankOne u v r + rankOne x y s := by
  obtain ⟨c, a, d, H, J, u, v, x, y, hc, hli, hH, hJ, hA, hD⟩ := hpair
  obtain ⟨C, r, s, hcomm, he⟩ :=
    commuting_core_of_frame T hT c a d H J u v x y hli hH hJ hA hD
  exact ⟨c, C, u, v, x, y, r, s, hc, hcomm, he⟩

/-- The four coordinates of each surviving multiplication algebra. -/
def coreMap (kind : Fin 3) : AssemblyVector →ₗ[ℂ] AssemblyMatrix where
  toFun z := blockCore kind (z 0) (z 1) (z 2) (z 3)
  map_add' z w := by
    cases kind using fin3_rec <;>
      (ext i j; cases i using fin4_rec <;> cases j using fin4_rec <;>
        first | rfl | exact (add_zero (0 : ℂ)).symm)
  map_smul' s z := by
    cases kind using fin3_rec <;>
      (ext i j; cases i using fin4_rec <;> cases j using fin4_rec <;>
        first | rfl | exact (mul_zero s).symm)

/-- The identity belongs to all three surviving multiplication algebras. -/
theorem one_mem_core (kind : Fin 3) :
    (1 : AssemblyMatrix) ∈ LinearMap.range (coreMap kind) := by
  cases kind using fin3_rec
  · refine ⟨![1, 0, 0, 1], ?_⟩
    ext i j; cases i using fin4_rec <;> cases j using fin4_rec <;> rfl
  · refine ⟨![1, 0, 1, 0], ?_⟩
    ext i j; cases i using fin4_rec <;> cases j using fin4_rec <;> rfl
  · refine ⟨![1, 0, 1, 1], ?_⟩
    ext i j; cases i using fin4_rec <;> cases j using fin4_rec <;> rfl

/-- Closure under multiplication uses the exact truncated-product formulas. -/
theorem mul_mem_core (kind : Fin 3) (A B : AssemblyMatrix)
    (hA : A ∈ LinearMap.range (coreMap kind))
    (hB : B ∈ LinearMap.range (coreMap kind)) :
    A * B ∈ LinearMap.range (coreMap kind) := by
  obtain ⟨z, rfl⟩ := hA
  obtain ⟨w, rfl⟩ := hB
  cases kind using fin3_rec
  · refine ⟨![z 0 * w 0, z 0 * w 1 + z 1 * w 0,
        z 0 * w 2 + z 1 * w 1 + z 2 * w 0, z 3 * w 3], ?_⟩
    change blockCore 0 _ _ _ _ = blockCore 0 _ _ _ _ * blockCore 0 _ _ _ _
    ext i j; rw [mul_apply_fin4]
    cases i using fin4_rec <;> cases j using fin4_rec <;>
      dsimp [blockCore, vec3_0, vec4_0, vec4_1, vec4_2, vec4_3] <;>
      simp only [zero_mul, mul_zero, add_zero, zero_add]
  · refine ⟨![z 0 * w 0, z 0 * w 1 + z 1 * w 0,
        z 2 * w 2, z 2 * w 3 + z 3 * w 2], ?_⟩
    change blockCore 1 _ _ _ _ = blockCore 1 _ _ _ _ * blockCore 1 _ _ _ _
    ext i j; rw [mul_apply_fin4]
    cases i using fin4_rec <;> cases j using fin4_rec <;>
      dsimp [blockCore, vec3_1, vec4_0, vec4_1, vec4_2, vec4_3] <;>
      simp only [zero_mul, mul_zero, add_zero, zero_add]
  · refine ⟨![z 0 * w 0, z 0 * w 1 + z 1 * w 0, z 2 * w 2, z 3 * w 3], ?_⟩
    change blockCore 2 _ _ _ _ = blockCore 2 _ _ _ _ * blockCore 2 _ _ _ _
    ext i j; rw [mul_apply_fin4]
    cases i using fin4_rec <;> cases j using fin4_rec <;>
      dsimp [blockCore, vec3_2, vec4_0, vec4_1, vec4_2, vec4_3] <;>
      simp only [zero_mul, mul_zero, add_zero, zero_add]

/-- Every power stays in the same four-dimensional multiplication algebra. -/
theorem pow_mem_core (kind : Fin 3) (M : AssemblyMatrix)
    (hM : M ∈ LinearMap.range (coreMap kind)) (n : ℕ) :
    M ^ n ∈ LinearMap.range (coreMap kind) := by
  induction n with
  | zero => exact one_mem_core kind
  | succ n ih => simpa [pow_succ] using mul_mem_core kind _ _ ih hM

/-- Cyclicity makes the whole commutant lie in the same block algebra.
This avoids selecting separate Jordan frames for the two corrections. -/
theorem commutant_mem_core (kind : Fin 3) (M A : AssemblyMatrix)
    (hcyclic : AssemblyCyclic M) (hM : M ∈ LinearMap.range (coreMap kind))
    (hA : Commute A M) : A ∈ LinearMap.range (coreMap kind) := by
  obtain ⟨a, ha⟩ := FixedCommutingChart.commuting_eq_sum_powers M A hcyclic hA
  rw [ha]
  exact Submodule.sum_mem _ (fun i _ ↦
    Submodule.smul_mem _ (a i) (pow_mem_core kind M hM i.val))

/-- A single common change of matrix coordinates. -/
def conjugate (P : AssemblyMatrixˣ) : AssemblyMatrix →ₗ[ℂ] AssemblyMatrix where
  toFun A := P.inv * A * P.val
  map_add' A B := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' s A := by simp

theorem conjugate_one (P : AssemblyMatrixˣ) : conjugate P 1 = 1 := by
  change P.inv * 1 * P.val = 1
  rw [Matrix.mul_one, P.inv_val]

theorem conjugate_mul (P : AssemblyMatrixˣ) (A B : AssemblyMatrix) :
    conjugate P (A * B) = conjugate P A * conjugate P B := by
  change P.inv * (A * B) * P.val = (P.inv * A * P.val) * (P.inv * B * P.val)
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc P.val P.inv, P.val_inv,
    Matrix.one_mul]

theorem conjugate_pow (P : AssemblyMatrixˣ) (A : AssemblyMatrix) (n : ℕ) :
    conjugate P (A ^ n) = conjugate P A ^ n := by
  induction n with
  | zero => exact conjugate_one P
  | succ n ih => rw [pow_succ, conjugate_mul, ih, pow_succ]

/-- The cyclic polynomial calculation transports through one common frame. -/
theorem conjugate_commutant_mem_core (kind : Fin 3) (P : AssemblyMatrixˣ)
    (M A : AssemblyMatrix) (hcyclic : AssemblyCyclic M)
    (hM : conjugate P M ∈ LinearMap.range (coreMap kind)) (hA : Commute A M) :
    conjugate P A ∈ LinearMap.range (coreMap kind) := by
  obtain ⟨a, ha⟩ := FixedCommutingChart.commuting_eq_sum_powers M A hcyclic hA
  rw [ha, map_sum]
  simp_rw [map_smul, conjugate_pow]
  exact Submodule.sum_mem _ (fun i _ ↦
    Submodule.smul_mem _ (a i) (pow_mem_core kind _ hM i.val))

/-- Once the cyclic member is in a surviving block algebra, reconstruction
gives the precise normal-form conclusion, including the original tensor's
four slices and the two fixed correction terms. -/
theorem blockCoreCorrections_of_core_frame (T : Tensor3 ℂ 4 4 4)
    (c : AssemblyVector) (C : Tensor3 ℂ 4 4 4) (u v x y r s : AssemblyVector)
    (hc : AssemblyCyclic (assemblyCombination T c))
    (hcomm : ∀ k, assemblyCombination T c * C k = C k * assemblyCombination T c)
    (he : T = C + rankOne u v r + rankOne x y s)
    (kind : Fin 3) (P : AssemblyMatrixˣ)
    (hM : conjugate P (assemblyCombination T c) ∈ LinearMap.range (coreMap kind)) :
    BlockCoreCorrections T := by
  have hcore (k : Fin 4) : conjugate P (C k) ∈ LinearMap.range (coreMap kind) :=
    conjugate_commutant_mem_core kind P _ _ hc hM (hcomm k).symm
  choose z hz using hcore
  have hC : C = fun k ↦ P.val * blockCore kind (z k 0) (z k 1) (z k 2) (z k 3) * P.inv := by
    funext k
    have hk := hz k
    change blockCore kind (z k 0) (z k 1) (z k 2) (z k 3) = P.inv * C k * P.val at hk
    rw [hk]
    simp only [← Matrix.mul_assoc, P.val_inv, Matrix.one_mul]
    rw [Matrix.mul_assoc, P.val_inv, Matrix.mul_one]
  refine ⟨kind, P, P⁻¹, fun k ↦ z k 0, fun k ↦ z k 1,
    fun k ↦ z k 2, fun k ↦ z k 3, u, v, x, y, r, s, ?_⟩
  change T = (fun k ↦ P.val * blockCore kind (z k 0) (z k 1) (z k 2) (z k 3) * P.inv) +
    rankOne u v r + rankOne x y s
  rw [← hC]
  exact he

/-- The entire genuine-sum branch with a specified surviving cyclic frame.
The block coordinates of both commuting corrections are consequences, rather
than additional input. -/
theorem blockCoreCorrections_of_frame (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (c a d : AssemblyVector) (H J : AssemblyMatrix) (u v x y : AssemblyVector)
    (hc : AssemblyCyclic (assemblyCombination T c))
    (hli : LinearIndependent ℂ ![1, assemblyCombination T c,
      assemblyCombination T a, assemblyCombination T d])
    (hH : assemblyCombination T c * H = H * assemblyCombination T c)
    (hJ : assemblyCombination T c * J = J * assemblyCombination T c)
    (hA : assemblyCombination T a = H + Matrix.vecMulVec u v)
    (hD : assemblyCombination T d = J + Matrix.vecMulVec x y)
    (kind : Fin 3) (P : AssemblyMatrixˣ) (z : AssemblyVector)
    (hM : assemblyCombination T c = P.val * coreMap kind z * P.inv) :
    BlockCoreCorrections T := by
  obtain ⟨C, r, s, hcomm, he⟩ :=
    commuting_core_of_frame T hT c a d H J u v x y hli hH hJ hA hD
  apply blockCoreCorrections_of_core_frame T c C u v x y r s hc hcomm he kind P
  refine ⟨z, ?_⟩
  change coreMap kind z = P.inv * assemblyCombination T c * P.val
  rw [hM]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc P.inv P.val, P.inv_val,
    Matrix.one_mul]
  rw [Matrix.mul_one]

end Maxrank444.Step1Closure.CommutantPairCorrections
