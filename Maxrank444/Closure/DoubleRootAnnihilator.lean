module

public import Maxrank444.Main
public import Maxrank444.UpperBound.Step1Pfaffian
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The annihilator plane at a double Pfaffian root

This is the fixed-coordinate linear algebra in §4 of
`docs/research/step1_omega_pfaffian.md`, with the original/spectral coordinate
convention of `step1_audit_partB.md`. All pairings are bilinear dot products.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.DoubleRootAnnihilator

open scoped Matrix BigOperators

/-- Congruence preserves skew symmetry, including singular coordinate maps. -/
theorem congruence_skew (S R : AssemblyMatrix) (hS : S.transpose = -S) :
    (R.transpose * S * R).transpose = -(R.transpose * S * R) := by
  simp [Matrix.transpose_mul, hS, Matrix.mul_assoc]

/-- A determinant calculation avoids choosing a sign for the Pfaffian. -/
theorem pfaffian_congruence_sq (S R : AssemblyMatrix) (hS : S.transpose = -S) :
    assemblyPfaffian (R.transpose * S * R) ^ 2 =
      R.det ^ 2 * assemblyPfaffian S ^ 2 := by
  calc
    _ = (R.transpose * S * R).det :=
      (UpperBound.Step1Pfaffian.det_eq_pf4_sq _ (congruence_skew S R hS)).symm
    _ = _ := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
        UpperBound.Step1Pfaffian.det_eq_pf4_sq S hS]
      change R.det * assemblyPfaffian S ^ 2 * R.det = _
      ring

private theorem pfaffian_add (S H : AssemblyMatrix) :
    assemblyPfaffian (S + H) = assemblyPfaffian S + assemblyPfaffian H -
      assemblyPfaffianLinear S H := by
  simp only [assemblyPfaffianLinear, assemblyPfaffian, Matrix.add_apply, Matrix.sub_apply]
  ring

/-- Double-root vanishing survives every congruence, even a singular one. -/
theorem double_root_congruence (S H R : AssemblyMatrix)
    (hS : S.transpose = -S) (hH : H.transpose = -H)
    (hp : assemblyPfaffian S = 0) (hl : assemblyPfaffianLinear S H = 0) :
    assemblyPfaffian (R.transpose * S * R) = 0 ∧
      assemblyPfaffianLinear (R.transpose * S * R) (R.transpose * H * R) = 0 := by
  let S' := R.transpose * S * R
  let H' := R.transpose * H * R
  have hp' : assemblyPfaffian S' = 0 := by
    apply sq_eq_zero_iff.mp
    simpa only [hp, zero_pow two_ne_zero, mul_zero] using pfaffian_congruence_sq S R hS
  have hd := pfaffian_congruence_sq H R hH
  have ha := pfaffian_congruence_sq (S + H) R
    (by rw [Matrix.transpose_add, hS, hH]; abel)
  have hs := pfaffian_congruence_sq (S - H) R
    (by rw [Matrix.transpose_sub, hS, hH]; abel)
  simp only [Matrix.mul_add, Matrix.add_mul] at ha
  simp only [Matrix.mul_sub, Matrix.sub_mul] at hs
  change assemblyPfaffian (S' + H') ^ 2 = _ at ha
  change assemblyPfaffian (S' - H') ^ 2 = _ at hs
  rw [pfaffian_add, pfaffian_add, hp', hp, hl] at ha
  have hminus (U V : AssemblyMatrix) : assemblyPfaffian (U - V) =
      assemblyPfaffianLinear U V + assemblyPfaffian U + assemblyPfaffian V := by
    unfold assemblyPfaffianLinear
    ring
  rw [hminus, hminus, hp', hp, hl] at hs
  refine ⟨hp', sq_eq_zero_iff.mp ?_⟩
  linear_combination ha / 2 + hs / 2 - hd

/-- Evaluate a congruence on two coordinate columns. -/
theorem congruence_entry (S R : AssemblyMatrix) (i j : Fin 4) :
    (R.transpose * S * R) i j =
      (fun a ↦ R a i) ⬝ᵥ S.mulVec (fun a ↦ R a j) := by
  rw [Matrix.mul_assoc]
  rfl

/-- Skew symmetry exchanges the two arguments with a minus sign. -/
theorem skew_pairing (S : AssemblyMatrix) (hS : S.transpose = -S)
    (x y : AssemblyVector) : x ⬝ᵥ S.mulVec y = -(y ⬝ᵥ S.mulVec x) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS,
    Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]

/-- The transverse alternating form vanishes on the root kernel.
Only nonzeroness of the root form is needed; rank two is used later. -/
theorem kernel_isotropic (S H : AssemblyMatrix)
    (hS : S.transpose = -S) (hH : H.transpose = -H) (hne : S ≠ 0)
    (hp : assemblyPfaffian S = 0) (hl : assemblyPfaffianLinear S H = 0)
    (p k : AssemblyVector) (hSp : S.mulVec p = 0) (hSk : S.mulVec k = 0) :
    p ⬝ᵥ H.mulVec k = 0 := by
  classical
  obtain ⟨i, j, hij⟩ : ∃ i j, S i j ≠ 0 := by
    contrapose! hne
    ext i j
    exact hne i j
  let R : AssemblyMatrix := fun a b ↦
    (![p, k, Pi.single i 1, Pi.single j 1] : Fin 4 → AssemblyVector) b a
  let S' := R.transpose * S * R
  let H' := R.transpose * H * R
  have hc (a b : Fin 4) : S' a b =
      (![p, k, Pi.single i 1, Pi.single j 1] : Fin 4 → AssemblyVector) a ⬝ᵥ
        S.mulVec (![p, k, Pi.single i 1, Pi.single j 1] b) :=
    congruence_entry S R a b
  have h0 (a : Fin 4) : S' 0 a = 0 := by
    rw [hc]
    simp only [Matrix.cons_val_zero]
    rw [skew_pairing S hS, hSp, dotProduct_zero, neg_zero]
  have h1 (a : Fin 4) : S' 1 a = 0 := by
    rw [hc]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [skew_pairing S hS, hSk, dotProduct_zero, neg_zero]
  have h23 : S' 2 3 = S i j := by
    rw [hc]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have h01 : H' 0 1 = p ⬝ᵥ H.mulVec k := congruence_entry H R 0 1
  have hm := (double_root_congruence S H R hS hH hp hl).2
  change assemblyPfaffianLinear S' H' = 0 at hm
  have he : assemblyPfaffianLinear S' H' = -(p ⬝ᵥ H.mulVec k) * S i j := by
    simp only [assemblyPfaffianLinear, assemblyPfaffian, Matrix.sub_apply,
      h0, h1, h23, h01]
    ring
  rw [he] at hm
  exact neg_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hij)

/-- Rank-nullity for the two-dimensional root kernel. -/
theorem kernel_finrank_two (S : AssemblyMatrix) (hr : S.rank = 2) :
    Module.finrank ℂ (LinearMap.ker S.mulVecLin) = 2 := by
  have hd := S.mulVecLin.finrank_range_add_finrank_ker
  change S.rank + Module.finrank ℂ (LinearMap.ker S.mulVecLin) =
    Module.finrank ℂ AssemblyVector at hd
  exact Nat.add_left_cancel (show 2 + Module.finrank ℂ (LinearMap.ker S.mulVecLin) =
    2 + 2 from by simpa only [hr, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] using hd)

/-- An independent kernel pair is a basis of the entire rank-two kernel. -/
theorem span_pair_eq_kernel (S : AssemblyMatrix) (hr : S.rank = 2)
    (p k : AssemblyVector) (hSp : S.mulVec p = 0) (hSk : S.mulVec k = 0)
    (hli : LinearIndependent ℂ ![p, k]) :
    Submodule.span ℂ ({p, k} : Set AssemblyVector) = LinearMap.ker S.mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    intro x hx
    rcases hx with rfl | hx
    · exact hSp
    · exact (Set.mem_singleton_iff.mp hx) ▸ hSk
  · rw [kernel_finrank_two S hr]
    rw [← Matrix.range_cons_cons_empty p k ![]]
    exact finrank_span_eq_card hli

/-- The transverse skew matrix maps the root kernel onto its dot annihilator. -/
theorem map_kernel_eq_annihilator (S H : AssemblyMatrix)
    (hS : S.transpose = -S) (hH : H.transpose = -H) (hr : S.rank = 2)
    (hp : assemblyPfaffian S = 0) (hl : assemblyPfaffianLinear S H = 0)
    (htrans : assemblyPfaffian H ≠ 0) :
    (LinearMap.ker S.mulVecLin).map H.mulVecLin =
      (1 : AssemblyMatrix).toBilin'.orthogonal (LinearMap.ker S.mulVecLin) := by
  have hne : S ≠ 0 := by
    intro hz
    simp only [hz, Matrix.rank_zero] at hr
    norm_num at hr
  have hdet : H.det ≠ 0 := by
    rw [UpperBound.Step1Pfaffian.det_eq_pf4_sq H hH]
    exact pow_ne_zero 2 htrans
  have hinj : Function.Injective H.mulVecLin :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det H).mpr (isUnit_iff_ne_zero.mpr hdet))
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro z ⟨y, hy, rfl⟩ x hx
    rw [Matrix.toBilin'_apply', Matrix.mulVecLin_apply, Matrix.one_mulVec]
    exact kernel_isotropic S H hS hH hne hp hl x y hx hy
  · calc
      _ = Module.finrank ℂ (LinearMap.ker S.mulVecLin) :=
        (Submodule.equivMapOfInjective H.mulVecLin hinj _).finrank_eq.symm
      _ = _ := by
        rw [LinearMap.BilinForm.finrank_orthogonal
          (Matrix.nondegenerate_of_det_ne_zero (by simp : (1 : AssemblyMatrix).det ≠ 0)).toBilin',
          kernel_finrank_two S hr]
        norm_num

/-- The dot annihilator of a pair, expressed as the intersection of two kernels. -/
theorem orthogonal_span_pair (p k : AssemblyVector) :
    (1 : AssemblyMatrix).toBilin'.orthogonal (Submodule.span ℂ {p, k}) =
      LinearMap.ker (dotProductEquiv ℂ (Fin 4) p) ⊓
        LinearMap.ker (dotProductEquiv ℂ (Fin 4) k) := by
  ext z
  change z ∈ (Submodule.span ℂ {p, k}).orthogonalBilin (1 : AssemblyMatrix).toBilin' ↔ _
  rw [Submodule.mem_orthogonalBilin_span]
  change (∀ ⦃x⦄, x ∈ ({p, k} : Set AssemblyVector) →
    (1 : AssemblyMatrix).toBilin' x z = 0) ↔ p ⬝ᵥ z = 0 ∧ k ⬝ᵥ z = 0
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq, Matrix.toBilin'_apply', Matrix.one_mulVec]

/-- For any basis of the rank-two root kernel, its two transverse images span
exactly the common dot-product annihilator of that basis. -/
theorem span_transverse_images (S H : AssemblyMatrix)
    (hS : S.transpose = -S) (hH : H.transpose = -H) (hr : S.rank = 2)
    (hp : assemblyPfaffian S = 0) (hl : assemblyPfaffianLinear S H = 0)
    (htrans : assemblyPfaffian H ≠ 0) (p k : AssemblyVector)
    (hSp : S.mulVec p = 0) (hSk : S.mulVec k = 0)
    (hli : LinearIndependent ℂ ![p, k]) :
    Submodule.span ℂ ({H.mulVec p, H.mulVec k} : Set AssemblyVector) =
      LinearMap.ker (dotProductEquiv ℂ (Fin 4) p) ⊓
        LinearMap.ker (dotProductEquiv ℂ (Fin 4) k) := by
  have hm := map_kernel_eq_annihilator S H hS hH hr hp hl htrans
  rw [← span_pair_eq_kernel S hr p k hSp hSk hli, Submodule.map_span,
    orthogonal_span_pair] at hm
  simpa only [Set.image_insert_eq, Set.image_singleton, Matrix.mulVecLin_apply] using hm

/-- Fixed-coordinate form using the project's existing kernel-pair predicate. -/
theorem assembly_span_transverse_images (B D : AssemblyMatrix) (p k : AssemblyVector)
    (hpair : AssemblyKernelPair B p k)
    (hl : assemblyPfaffianLinear (assemblySkew B) (assemblySkew D) = 0)
    (htrans : assemblyPfaffian (assemblySkew D) ≠ 0) :
    Submodule.span ℂ ({(assemblySkew D).mulVec p, (assemblySkew D).mulVec k} :
      Set AssemblyVector) =
      LinearMap.ker (dotProductEquiv ℂ (Fin 4) p) ⊓
        LinearMap.ker (dotProductEquiv ℂ (Fin 4) k) := by
  apply span_transverse_images (assemblySkew B) (assemblySkew D)
    (by simp [assemblySkew, Matrix.transpose_sub])
    (by simp [assemblySkew, Matrix.transpose_sub]) hpair.1 hpair.2.1 hl htrans
    p k hpair.2.2.1 hpair.2.2.2.1 hpair.2.2.2.2

/-- Equivalently, every common annihilator has an explicit two-term expression. -/
theorem assembly_annihilator_iff (B D : AssemblyMatrix) (p k : AssemblyVector)
    (hpair : AssemblyKernelPair B p k)
    (hl : assemblyPfaffianLinear (assemblySkew B) (assemblySkew D) = 0)
    (htrans : assemblyPfaffian (assemblySkew D) ≠ 0) (z : AssemblyVector) :
    (p ⬝ᵥ z = 0 ∧ k ⬝ᵥ z = 0) ↔
      ∃ a b : ℂ, a • (assemblySkew D).mulVec p + b • (assemblySkew D).mulVec k = z := by
  rw [← Submodule.mem_span_pair, assembly_span_transverse_images B D p k hpair hl htrans]
  rfl

/-- Invertible congruence transports all four rank/Pfaffian root conditions. -/
theorem rank_pfaffian_conditions_congruence (S H R : AssemblyMatrix)
    (hS : S.transpose = -S) (hH : H.transpose = -H) (hR : R.det ≠ 0)
    (hr : S.rank = 2) (hp : assemblyPfaffian S = 0)
    (hl : assemblyPfaffianLinear S H = 0) (htrans : assemblyPfaffian H ≠ 0) :
    (R.transpose * S * R).rank = 2 ∧
      assemblyPfaffian (R.transpose * S * R) = 0 ∧
      assemblyPfaffianLinear (R.transpose * S * R) (R.transpose * H * R) = 0 ∧
      assemblyPfaffian (R.transpose * H * R) ≠ 0 := by
  obtain ⟨hp', hl'⟩ := double_root_congruence S H R hS hH hp hl
  refine ⟨?_, hp', hl', ?_⟩
  · rw [Matrix.rank_mul_eq_left_of_det_ne_zero R (R.transpose * S) hR,
      Matrix.rank_mul_eq_right_of_det_ne_zero R.transpose S
        (by simpa only [Matrix.det_transpose] using hR)]
    exact hr
  · intro hz
    have he := pfaffian_congruence_sq H R hH
    rw [hz, zero_pow two_ne_zero] at he
    exact mul_ne_zero (pow_ne_zero 2 hR) (pow_ne_zero 2 htrans) he.symm

/-- The weighted slice skew form becomes ordinary skew in the spectral frame. -/
theorem assembly_skew_congruence (ω A R : AssemblyMatrix) (hω : ω.transpose = ω) :
    assemblySkew (R.transpose * ω * A * R) =
      R.transpose * assemblySkewFor ω A * R := by
  simp only [assemblySkew, assemblySkewFor, Matrix.transpose_mul,
    Matrix.transpose_transpose, hω, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

/-- No spectral hypotheses beyond invertibility are needed for this transport.
In particular this applies to every resolvent frame `R` of §4.1. -/
theorem spectral_frame_conditions (ω A D : AssemblyMatrix) (R : AssemblyMatrixˣ)
    (hω : ω.transpose = ω) (hr : (assemblySkewFor ω A).rank = 2)
    (hp : assemblyPfaffian (assemblySkewFor ω A) = 0)
    (hl : assemblyPfaffianLinear (assemblySkewFor ω A) (assemblySkewFor ω D) = 0)
    (htrans : assemblyPfaffian (assemblySkewFor ω D) ≠ 0) :
    let B := R.val.transpose * ω * A * R.val
    let E := R.val.transpose * ω * D * R.val
    (assemblySkew B).rank = 2 ∧ assemblyPfaffian (assemblySkew B) = 0 ∧
      assemblyPfaffianLinear (assemblySkew B) (assemblySkew E) = 0 ∧
      assemblyPfaffian (assemblySkew E) ≠ 0 := by
  dsimp only
  rw [assembly_skew_congruence ω A R.val hω, assembly_skew_congruence ω D R.val hω]
  exact rank_pfaffian_conditions_congruence _ _ _
    (UpperBound.Step1Pfaffian.Ω_transpose ω A hω)
    (UpperBound.Step1Pfaffian.Ω_transpose ω D hω)
    (Matrix.det_ne_zero_of_left_inverse R.inv_val) hr hp hl htrans

end Maxrank444.DoubleRootAnnihilator
