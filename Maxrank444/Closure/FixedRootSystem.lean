module

public import Maxrank444.Closure.FixedSymmetrizerChart
public import Maxrank444.Closure.FixedCommutingChart

/-!
# Normalized fixed-root equations

The equations in §6 of `docs/research/step1_omega_pfaffian.md` are imposed
on the actual slice coefficients. Two adjugate rows normalize the root
modulo `I,M`; eight further rows annihilate a chosen kernel frame.
See also `step1_audit_partB.md`, §6, for uniqueness on the kernel plane.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step1Closure.FixedRootSystem

open scoped BigOperators Matrix

@[elab_as_elim]
private lemma fin2_rec {motive : Fin 2 → Prop} (h0 : motive 0) (h1 : motive 1) : ∀ i, motive i := by
  rintro ⟨_ | _ | n, hn⟩; exacts [h0, h1, by omega]

@[elab_as_elim]
private lemma fin4_rec {motive : Fin 4 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2)
    (h3 : motive 3) : ∀ i, motive i := by
  rintro ⟨_ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, by omega]

abbrev Row := Fin 2 ⊕ (Fin 4 × Fin 2)
abbrev Polynomial := FixedSymmetrizerChart.Polynomial

section Equations

variable {R : Type*} [CommRing R]

/-- The last two coordinates in a frame ordered as `I,M,A,D`. -/
def rootIndex (i : Fin 2) : Fin 4 := i.natAdd 2

/-- No division occurs in the normalized equations. -/
def system (T : Fin 4 → Matrix (Fin 4) (Fin 4) R)
    (E : Matrix (Fin 4) (Fin 4) R) (K : Matrix (Fin 4) (Fin 2) R) :
    Matrix Row (Fin 4) R := fun r k ↦
  match r with
  | Sum.inl i => E.adjugate (rootIndex i) k
  | Sum.inr ij => ∑ l, T k ij.1 l * K l ij.2

/-- Root coordinate one and transverse coordinate zero, with denominators cleared. -/
def target (E : Matrix (Fin 4) (Fin 4) R) : Row → R :=
  Sum.elim (fun i ↦ if i = 0 then E.det else 0) (fun _ ↦ 0)

theorem system_normalization (T : Fin 4 → Matrix (Fin 4) (Fin 4) R)
    (E : Matrix (Fin 4) (Fin 4) R) (K : Matrix (Fin 4) (Fin 2) R)
    (b : Fin 4 → R) (i : Fin 2) :
    (system T E K).mulVec b (Sum.inl i) = E.adjugate.mulVec b (rootIndex i) := rfl

theorem system_annihilation (T : Fin 4 → Matrix (Fin 4) (Fin 4) R)
    (E : Matrix (Fin 4) (Fin 4) R) (K : Matrix (Fin 4) (Fin 2) R)
    (b : Fin 4 → R) (i : Fin 4) (j : Fin 2) :
    (system T E K).mulVec b (Sum.inr (i,j)) =
      ((∑ k, b k • T k) * K) i j := by
  simp only [system, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  ext l
  congr 1
  ext k
  ring

theorem map_system {S : Type*} [CommRing S] (f : R →+* S)
    (T : Fin 4 → Matrix (Fin 4) (Fin 4) R)
    (E : Matrix (Fin 4) (Fin 4) R) (K : Matrix (Fin 4) (Fin 2) R) :
    (system T E K).map f = system (fun k ↦ (T k).map f) (E.map f) (K.map f) := by
  ext r k
  cases r with
  | inl i => exact congrFun (congrFun (f.map_adjugate E) (rootIndex i)) k
  | inr ij => simp [system, map_sum, map_mul]

theorem map_target {S : Type*} [CommRing S] (f : R →+* S)
    (E : Matrix (Fin 4) (Fin 4) R) :
    (fun r ↦ f (target E r)) = target (E.map f) := by
  funext r
  cases r with
  | inl i =>
    by_cases hi : i = 0 <;> simp [target, hi, RingHom.map_det]
  | inr ij => exact map_zero f

end Equations

/-- The matrix assembled from a coefficient-frame combination. -/
theorem combination_frame (T : Tensor3 ℂ 4 4 4) (E : AssemblyMatrix)
    (p : AssemblyVector) :
    assemblyCombination T (E.mulVec p) = ∑ j, p j • assemblyCombination T (E.col j) := by
  ext i l
  simp only [assemblyCombination, Matrix.mulVec, dotProduct, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, Matrix.col_apply]
  rw [Finset.sum_comm]
  congr 1
  ext j
  congr 1
  ext k
  ring

/-- Normalization extracts exactly the last two frame coordinates. -/
theorem normalization_coordinates (T : Tensor3 ℂ 4 4 4) (E : AssemblyMatrix)
    (K : Matrix (Fin 4) (Fin 2) ℂ) (p : AssemblyVector) (i : Fin 2) :
    (system T E K).mulVec (E.mulVec p) (Sum.inl i) = E.det * p (rootIndex i) := by
  rw [system_normalization, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

/-- The homogeneous normalization leaves only an affine combination of `I,M`. -/
theorem homogeneous_affine (T : Tensor3 ℂ 4 4 4) (E : AssemblyMatrix)
    (K : Matrix (Fin 4) (Fin 2) ℂ) (M : AssemblyMatrix)
    (hE : IsUnit E) (hI : assemblyCombination T (E.col 0) = 1)
    (hM : assemblyCombination T (E.col 1) = M) (p : AssemblyVector)
    (h : (system T E K).mulVec (E.mulVec p) = 0) :
    assemblyCombination T (E.mulVec p) = p 0 • 1 + p 1 • M := by
  have hd : E.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det E).mp hE).ne_zero
  have hp (i : Fin 2) : p (rootIndex i) = 0 :=
    (mul_eq_zero.mp ((normalization_coordinates T E K p i).symm.trans
      (congrFun h (Sum.inl i)))).resolve_left hd
  have hp₂ : p 2 = 0 := hp 0
  have hp₃ : p 3 = 0 := hp 1
  rw [combination_frame]
  simp [Fin.sum_univ_succ, hp₂, hp₃, hI, hM]

/-- The eight matrix rows really kill the whole plane, not only its frame. -/
theorem homogeneous_kills_span (T : Tensor3 ℂ 4 4 4) (E : AssemblyMatrix)
    (K : Matrix (Fin 4) (Fin 2) ℂ) (b : AssemblyVector)
    (h : (system T E K).mulVec b = 0) :
    Submodule.span ℂ (Set.range K.col) ≤
      LinearMap.ker (assemblyCombination T b).mulVecLin := by
  apply Submodule.span_le.mpr
  rintro x ⟨j, rfl⟩
  apply funext
  intro i
  exact (system_annihilation T E K b i j).symm.trans (congrFun h (Sum.inr (i,j)))

/-- Cyclicity and an independent kernel frame give full column rank of the
actual ten-by-four system. This is the one-witness pivot certificate. -/
theorem system_injective (T : Tensor3 ℂ 4 4 4) (E : AssemblyMatrix)
    (K : Matrix (Fin 4) (Fin 2) ℂ) (M : AssemblyMatrix)
    (hE : IsUnit E) (hI : assemblyCombination T (E.col 0) = 1)
    (hM : assemblyCombination T (E.col 1) = M) (hc : AssemblyCyclic M)
    (hK : LinearIndependent ℂ K.col) : Function.Injective (system T E K).mulVec := by
  have hz (b : AssemblyVector) (hb : (system T E K).mulVec b = 0) : b = 0 := by
    obtain ⟨p, rfl⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hE) b
    have ha := homogeneous_affine T E K M hE hI hM p hb
    have hplane : Module.finrank ℂ (Submodule.span ℂ (Set.range K.col)) = 2 := by
      simpa only [Fintype.card_fin] using finrank_span_eq_card hK
    have hp := FixedLiftRationalSelection.affineRestriction_zero M hc
      (Submodule.span ℂ (Set.range K.col)) hplane (p 0) (p 1)
      (fun x hx ↦ by
        have hk := homogeneous_kills_span T E K (E.mulVec p) hb hx
        simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply, ha,
          Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hk)
    have hp₂ : p 2 = 0 := by
      have hh := congrFun hb (Sum.inl 0)
      rw [normalization_coordinates] at hh
      exact (mul_eq_zero.mp hh).resolve_left
        ((Matrix.isUnit_iff_isUnit_det E).mp hE).ne_zero
    have hp₃ : p 3 = 0 := by
      have hh := congrFun hb (Sum.inl 1)
      rw [normalization_coordinates] at hh
      exact (mul_eq_zero.mp hh).resolve_left
        ((Matrix.isUnit_iff_isUnit_det E).mp hE).ne_zero
    have hpz : p = 0 := by
      ext i
      cases i using fin4_rec
      · exact hp.1
      · exact hp.2
      · exact hp₂
      · exact hp₃
    simp only [hpz, Matrix.mulVec_zero]
  intro b d hbd
  exact sub_eq_zero.mp (hz (b - d) (by rw [Matrix.mulVec_sub, hbd, sub_self]))

/-- Every normalized affine lift satisfies the entire overdetermined system. -/
theorem system_consistent_at (T : Tensor3 ℂ 4 4 4) (E : AssemblyMatrix)
    (K : Matrix (Fin 4) (Fin 2) ℂ) (α β : ℂ)
    (hkill : assemblyCombination T (E.mulVec ![α, β, 1, 0]) * K = 0) :
    (system T E K).mulVec (E.mulVec ![α, β, 1, 0]) = target E := by
  funext r
  cases r with
  | inl i =>
    rw [normalization_coordinates]
    cases i using fin2_rec <;> simp [target, rootIndex]
  | inr ij =>
    exact (system_annihilation T E K _ ij.1 ij.2).trans
      (congrFun (congrFun hkill ij.1) ij.2)

/-- Constant coefficients of the original slices, viewed on the polynomial chart. -/
def polynomialSlices (T : Tensor3 ℂ 4 4 4) :
    Fin 4 → Matrix (Fin 4) (Fin 4) Polynomial :=
  fun k ↦ (T k).map MvPolynomial.C

theorem eval_system (T : Tensor3 ℂ 4 4 4)
    (E : Matrix (Fin 4) (Fin 4) Polynomial)
    (K : Matrix (Fin 4) (Fin 2) Polynomial) (z : FixedSymmetrizerChart.Coordinate → ℂ) :
    (system (polynomialSlices T) E K).map (MvPolynomial.eval z) =
      system T (E.map (MvPolynomial.eval z)) (K.map (MvPolynomial.eval z)) := by
  rw [map_system]
  congr 1
  funext k
  ext i j
  exact MvPolynomial.eval_C _

/-- A normalized root frame and its kernel chart supply the concrete system
required by `rankTwoLiftFamily_of_chart_system`. Only the mathematical local
lift certificates remain in the hypotheses; consistency and the one-point
injectivity condition are proved here. -/
theorem rankTwoLiftFamily_of_normalized_root_chart
    (T : Tensor3 ℂ 4 4 4) (r : Polynomial)
    (E : Matrix (Fin 4) (Fin 4) Polynomial)
    (K : Matrix (Fin 4) (Fin 2) Polynomial)
    (hnonempty : ∃ c s : AssemblyVector,
      let ev := MvPolynomial.eval (Sum.elim c s)
      AssemblyCyclic (assemblyCombination T c) ∧ ev r ≠ 0 ∧
        IsUnit (E.map ev) ∧
        assemblyCombination T ((E.map ev).col 0) = 1 ∧
        assemblyCombination T ((E.map ev).col 1) = assemblyCombination T c ∧
        LinearIndependent ℂ (K.map ev).col)
    (hlift : ∀ c s : AssemblyVector, AssemblyCyclic (assemblyCombination T c) →
      MvPolynomial.eval (Sum.elim c s) r ≠ 0 →
      let ev := MvPolynomial.eval (Sum.elim c s)
      ∃ α β : ℂ,
        assemblyCombination T ((E.map ev).mulVec ![α, β, 1, 0]) * K.map ev = 0 ∧
        InvariantLiftAt T c ((E.map ev).mulVec ![α, β, 1, 0])) :
    RankTwoLiftFamily T := by
  apply FixedSymmetrizerChart.rankTwoLiftFamily_of_chart_system T r
    (system (polynomialSlices T) E K) (target E)
  · obtain ⟨c, s, hc, hr, hE, hI, hM, hK⟩ := hnonempty
    exact ⟨c, s, hc, hr, (eval_system T E K (Sum.elim c s)).symm ▸
      system_injective T _ _ _ hE hI hM hc hK⟩
  · intro c s hc hr
    obtain ⟨α, β, hkill, hInv⟩ := hlift c s hc hr
    refine ⟨(E.map (MvPolynomial.eval (Sum.elim c s))).mulVec ![α, β, 1, 0], ?_, hInv⟩
    rw [eval_system, map_target]
    exact system_consistent_at T _ _ α β hkill

section KernelChart

variable {R : Type*} [CommRing R]

/-- A denominator-free kernel frame on the `S 0 1 ≠ 0` skew chart. -/
def skewKernel (S : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 4) (Fin 2) R :=
  !![S 1 2, S 1 3; -S 0 2, -S 0 3; S 0 1, 0; 0, S 0 1]

theorem map_skewKernel {F : Type*} [CommRing F] (f : R →+* F)
    (S : Matrix (Fin 4) (Fin 4) R) :
    (skewKernel S).map f = skewKernel (S.map f) := by
  ext i j
  simp only [Matrix.map_apply]
  cases i using fin4_rec <;> cases j using fin2_rec <;> simp [skewKernel]

end KernelChart

/-- The Pfaffian relation is precisely the remaining kernel equation. -/
theorem skew_mul_kernel (S : AssemblyMatrix) (hs : S.transpose = -S)
    (hp : assemblyPfaffian S = 0) : S * skewKernel S = 0 := by
  have h (i j : Fin 4) : S j i = -S i j := congrFun (congrFun hs i) j
  have hd (i : Fin 4) : S i i = 0 := CharZero.eq_neg_self_iff.mp (h i i)
  unfold assemblyPfaffian at hp
  ext i j
  simp only [Matrix.mul_apply]
  cases i using fin4_rec <;> cases j using fin2_rec <;>
    simp [skewKernel, Fin.sum_univ_succ, hd,
      h 0 1, h 0 2, h 0 3, h 1 2, h 1 3, h 2 3] <;>
    first | ring1 | linear_combination (norm := ring1) hp |
      linear_combination (norm := ring1) -hp

/-- The free coordinates exhibit independence without a rank calculation. -/
theorem skewKernel_independent (S : AssemblyMatrix) (hp : S 0 1 ≠ 0) :
    LinearIndependent ℂ (skewKernel S).col := by
  apply Matrix.mulVec_injective_iff.mp
  intro a b hab
  funext j
  have hh := congrFun hab (j.natAdd 2)
  have hm : S 0 1 * a j = S 0 1 * b j := by
    cases j using fin2_rec <;>
      simpa [skewKernel, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using hh
  exact mul_left_cancel₀ hp hm

/-- The chart spans the entire skew kernel; its two free coordinates give
the inverse parametrization explicitly. -/
theorem skewKernel_span (S : AssemblyMatrix) (hs : S.transpose = -S)
    (hpf : assemblyPfaffian S = 0) (hp : S 0 1 ≠ 0) :
    Submodule.span ℂ (Set.range (skewKernel S).col) = LinearMap.ker S.mulVecLin := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨j, rfl⟩
    exact funext fun i ↦ congrFun (congrFun (skew_mul_kernel S hs hpf) i) j
  · intro x hx
    have h (i j : Fin 4) : S j i = -S i j := congrFun (congrFun hs i) j
    have hd (i : Fin 4) : S i i = 0 := CharZero.eq_neg_self_iff.mp (h i i)
    have hx₀ := congrFun hx 0
    have hx₁ := congrFun hx 1
    simp [Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, hd, h 0 1] at hx₀ hx₁
    apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
    refine ⟨![x 2 / S 0 1, x 3 / S 0 1], ?_⟩
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply]
    cases i using fin4_rec <;>
      simp [skewKernel, Fin.sum_univ_succ] <;>
      field_simp [hp] <;>
      first | linear_combination (norm := ring1) -hx₀ |
        linear_combination (norm := ring1) hx₁

/-- Both dimensions of the kernel chart are certified by the explicit frame. -/
theorem skew_rank_two (S : AssemblyMatrix) (hs : S.transpose = -S)
    (hpf : assemblyPfaffian S = 0) (hp : S 0 1 ≠ 0) : S.rank = 2 := by
  have hk : Module.finrank ℂ (LinearMap.ker S.mulVecLin) = 2 := by
    rw [← skewKernel_span S hs hpf hp]
    simpa only [Fintype.card_fin] using finrank_span_eq_card (skewKernel_independent S hp)
  have hn := S.mulVecLin.finrank_range_add_finrank_ker
  change S.rank + Module.finrank ℂ (LinearMap.ker S.mulVecLin) =
    Module.finrank ℂ AssemblyVector at hn
  simp only [hk, Module.finrank_pi, Fintype.card_fin] at hn
  omega

/-- Frame coordinates of the affine correction in equation (7). -/
theorem affine_frame_combination (T : Tensor3 ℂ 4 4 4) (E M A : AssemblyMatrix)
    (hI : assemblyCombination T (E.col 0) = 1)
    (hM : assemblyCombination T (E.col 1) = M)
    (hA : assemblyCombination T (E.col 2) = A) (α β : ℂ) :
    assemblyCombination T (E.mulVec ![-α, -β, 1, 0]) = A - (α • 1 + β • M) := by
  rw [combination_frame]
  simp [Fin.sum_univ_succ, hI, hM, hA, neg_smul]
  abel

/-- Equation (7) implies consistency of the concrete normalized system;
there is no separate solvability assumption about its ten rows. -/
theorem system_consistent_of_affineLift (T : Tensor3 ℂ 4 4 4)
    (E M A S : AssemblyMatrix)
    (hI : assemblyCombination T (E.col 0) = 1)
    (hM : assemblyCombination T (E.col 1) = M)
    (hA : assemblyCombination T (E.col 2) = A)
    (hs : S.transpose = -S) (hpf : assemblyPfaffian S = 0)
    (hlift : AffineLift M A (LinearMap.ker S.mulVecLin)) :
    ∃ α β : ℂ,
      (system T E (skewKernel S)).mulVec (E.mulVec ![-α, -β, 1, 0]) = target E := by
  obtain ⟨α, β, hab⟩ := hlift
  refine ⟨α, β, system_consistent_at T E (skewKernel S) (-α) (-β) ?_⟩
  rw [affine_frame_combination T E M A hI hM hA]
  ext i j
  exact congrFun (hab ((skewKernel S).col j)
    (funext fun k ↦ congrFun (congrFun (skew_mul_kernel S hs hpf) k) j)) i

/-- Two tested self-adjointness equations detect commutation exactly. -/
theorem commute_of_two_selfadjoint (M A ω : AssemblyMatrix) (hω : IsUnit ω)
    (hA : ω * A = A.transpose * ω)
    (hMA : (ω * M) * A = A.transpose * (ω * M)) : Commute A M := by
  change A * M = M * A
  apply hω.mul_left_cancel
  calc
    ω * (A * M) = (A.transpose * ω) * M := by rw [← Matrix.mul_assoc, hA]
    _ = (ω * M) * A := by simpa only [Matrix.mul_assoc] using hMA.symm
    _ = ω * (M * A) := Matrix.mul_assoc _ _ _

/-- A noncommuting root cannot have zero skew at both of these form
coordinates. The second form may be singular, as permitted by the chart. -/
theorem noncommuting_skew_test (M A ω : AssemblyMatrix) (hω : IsUnit ω)
    (hcomm : ¬ Commute A M) :
    assemblySkewFor ω A ≠ 0 ∨ assemblySkewFor (ω * M) A ≠ 0 := by
  by_contra! hz
  exact hcomm (commute_of_two_selfadjoint M A ω hω
    (sub_eq_zero.mp hz.1) (sub_eq_zero.mp hz.2))

section RootFormula

variable {R : Type*} [CommRing R]

open UpperBound.Step1Pfaffian

/-- The homogeneous double-root formula needs no square-root choice. -/
def rootMatrix (S H : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 4) (Fin 4) R :=
  (2 * pf4 H) • S - pf4Polar S H • H

/-- Clearing the denominator `2 Pf(H)` gives a zero of the quadratic. -/
theorem rootMatrix_pfaffian (S H : Matrix (Fin 4) (Fin 4) R)
    (hdisc : pf4Polar S H ^ 2 - 4 * pf4 S * pf4 H = 0) :
    pf4 (rootMatrix S H) = 0 := by
  rw [rootMatrix, sub_eq_add_neg, ← neg_smul]
  rw [pf4_linear_combination]
  linear_combination (norm := ring1) -pf4 H * hdisc

/-- The polar equation at the recovered root also vanishes. -/
theorem rootMatrix_polar (S H : Matrix (Fin 4) (Fin 4) R) :
    pf4Polar (rootMatrix S H) H = 0 := by
  simp only [rootMatrix, pf4Polar, pf4, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem map_rootMatrix {F : Type*} [CommRing F] (f : R →+* F)
    (S H : Matrix (Fin 4) (Fin 4) R) :
    (rootMatrix S H).map f = rootMatrix (S.map f) (H.map f) := by
  ext i j
  simp [rootMatrix, pf4, pf4Polar, Matrix.map_apply, map_ofNat, map_mul,
    map_sub, map_add]

end RootFormula

/-- The annihilator condition of an invariant lift implies that its kernel
is contained in the kernel of every admissible skew form. -/
theorem invariantLift_kernel_le (T : Tensor3 ℂ 4 4 4) (c b : AssemblyVector)
    (hb : InvariantLiftAt T c b) (ω : AssemblyMatrix) (hω : AssemblyCyclicData T c ω) :
    LinearMap.ker (assemblyCombination T b).mulVecLin ≤
      LinearMap.ker (assemblySkewFor ω (assemblyCombination T b)).mulVecLin := by
  intro x hx
  change (assemblyCombination T b).mulVec x = 0 at hx
  have hrow : Matrix.vecMul x (ω * assemblyCombination T b) = 0 := by
    funext i
    simpa only [Matrix.dotProduct_mulVec, dotProduct_single_one, Pi.zero_apply] using
      hb.2.2.2 ω hω x hx (Pi.single i 1)
  have ht₀ : (ω * assemblyCombination T b).transpose.mulVec x = 0 := by
    rw [Matrix.mulVec_transpose]
    exact hrow
  have ht : (assemblyCombination T b).transpose.mulVec (ω.mulVec x) = 0 := by
    simpa only [Matrix.transpose_mul, hω.2.1, ← Matrix.mulVec_mulVec] using ht₀
  change (assemblySkewFor ω (assemblyCombination T b)).mulVec x = 0
  rw [assemblySkewFor, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hx,
    Matrix.mulVec_zero, ← Matrix.mulVec_mulVec, ht, sub_self]

/-- Every invariant lift is a Pfaffian root, independently of a chosen
representative or normalization of that root. -/
theorem invariantLift_pfaffian (T : Tensor3 ℂ 4 4 4) (c b : AssemblyVector)
    (hb : InvariantLiftAt T c b) (ω : AssemblyMatrix) (hω : AssemblyCyclicData T c ω) :
    assemblyPfaffian (assemblySkewFor ω (assemblyCombination T b)) = 0 := by
  have hd : (assemblyCombination T b).det = 0 := by
    by_contra hdet
    have hr := Matrix.rank_of_det_ne_zero hdet
    rw [hb.1] at hr
    norm_num at hr
  obtain ⟨x, hx, hBx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have hSdet : (assemblySkewFor ω (assemblyCombination T b)).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp
      ⟨x, hx, invariantLift_kernel_le T c b hb ω hω hBx⟩
  have hs : (assemblySkewFor ω (assemblyCombination T b)).transpose =
      -assemblySkewFor ω (assemblyCombination T b) :=
    UpperBound.Step1Pfaffian.Ω_transpose _ _ hω.2.1
  have hp := (UpperBound.Step1Pfaffian.det_eq_pf4_sq _ hs).symm.trans hSdet
  exact mul_self_eq_zero.mp (by
    simpa only [pow_two, assemblyPfaffian, UpperBound.Step1Pfaffian.pf4] using hp)

/-- Nonzero scalar normalization preserves every part of the lift certificate. -/
theorem invariantLift_smul (T : Tensor3 ℂ 4 4 4) (c b : AssemblyVector)
    (hb : InvariantLiftAt T c b) (μ : ℂ) (hμ : μ ≠ 0) :
    InvariantLiftAt T c (μ • b) := by
  have he : assemblyCombination T (μ • b) = μ • assemblyCombination T b := by
    simp [assemblyCombination, Finset.smul_sum, smul_smul]
  have hker (x : AssemblyVector) :
      (assemblyCombination T (μ • b)).mulVec x = 0 →
        (assemblyCombination T b).mulVec x = 0 := by
    rw [he, Matrix.smul_mulVec]
    exact fun hx ↦ (smul_eq_zero.mp hx).resolve_left hμ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [he, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hμ)]
    exact hb.1
  · intro x hx
    rw [he, Matrix.smul_mulVec, hb.2.1 x (hker x hx), smul_zero]
  · intro x
    obtain ⟨y, hy⟩ := hb.2.2.1 x
    exact ⟨y, by simp only [he, Matrix.smul_mulVec, Matrix.mulVec_smul, hy]⟩
  · intro ω hω x hx y
    simp only [he, Matrix.mul_smul, Matrix.smul_mulVec, dotProduct_smul,
      hb.2.2.2 ω hω x (hker x hx) y, smul_zero]

/-- The coefficient frame makes quotient invariance an explicit identity. -/
theorem frame_skew (T : Tensor3 ℂ 4 4 4) (E : AssemblyMatrix)
    (c p : AssemblyVector) (ω : AssemblyMatrix) (hω : AssemblyCyclicData T c ω)
    (hI : assemblyCombination T (E.col 0) = 1)
    (hM : assemblyCombination T (E.col 1) = assemblyCombination T c) :
    assemblySkewFor ω (assemblyCombination T (E.mulVec p)) =
      p 2 • assemblySkewFor ω (assemblyCombination T (E.col 2)) +
      p 3 • assemblySkewFor ω (assemblyCombination T (E.col 3)) := by
  have he : assemblyCombination T (E.mulVec p) =
      (p 2 • assemblyCombination T (E.col 2) + p 3 • assemblyCombination T (E.col 3)) +
      (p 0 • 1 + p 1 • assemblyCombination T c) := by
    rw [combination_frame]
    simp [Fin.sum_univ_succ, hI, hM]
    abel
  change UpperBound.Step1Pfaffian.Ω ω _ = _
  rw [he, UpperBound.Step1Pfaffian.Ω_add_affine ω _ _ hω.2.2.2,
    UpperBound.Step1Pfaffian.Ω_add, UpperBound.Step1Pfaffian.Ω_smul,
    UpperBound.Step1Pfaffian.Ω_smul]
  rfl

/-- An arbitrary invariant lift lies on the fixed root line in the quotient.
This derives the transverse normalization from the original lift certificate. -/
theorem invariantLift_transverse_zero (T : Tensor3 ℂ 4 4 4) (E : AssemblyMatrix)
    (c p : AssemblyVector) (ω : AssemblyMatrix) (hω : AssemblyCyclicData T c ω)
    (hI : assemblyCombination T (E.col 0) = 1)
    (hM : assemblyCombination T (E.col 1) = assemblyCombination T c)
    (hroot : assemblyPfaffian (assemblySkewFor ω (assemblyCombination T (E.col 2))) = 0)
    (hpolar : UpperBound.Step1Pfaffian.pf4Polar
      (assemblySkewFor ω (assemblyCombination T (E.col 2)))
      (assemblySkewFor ω (assemblyCombination T (E.col 3))) = 0)
    (htrans : assemblyPfaffian (assemblySkewFor ω (assemblyCombination T (E.col 3))) ≠ 0)
    (hb : InvariantLiftAt T c (E.mulVec p)) : p 3 = 0 := by
  have hp := invariantLift_pfaffian T c (E.mulVec p) hb ω hω
  rw [frame_skew T E c p ω hω hI hM] at hp
  change UpperBound.Step1Pfaffian.pf4 _ = 0 at hp
  rw [UpperBound.Step1Pfaffian.pf4_linear_combination] at hp
  change UpperBound.Step1Pfaffian.pf4 _ = 0 at hroot
  change UpperBound.Step1Pfaffian.pf4 _ ≠ 0 at htrans
  have hz : UpperBound.Step1Pfaffian.pf4
      (assemblySkewFor ω (assemblyCombination T (E.col 3))) * (p 3) ^ 2 = 0 := by
    simpa only [hroot, hpolar, zero_mul, zero_add] using hp
  exact mul_self_eq_zero.mp (by
    simpa only [pow_two] using (mul_eq_zero.mp hz).resolve_left htrans)

/-- A rank-two lift on the root line has a nonzero root coordinate. -/
theorem invariantLift_root_coordinate_ne_zero (T : Tensor3 ℂ 4 4 4)
    (E : AssemblyMatrix) (c p : AssemblyVector)
    (hc : AssemblyCyclic (assemblyCombination T c))
    (hI : assemblyCombination T (E.col 0) = 1)
    (hM : assemblyCombination T (E.col 1) = assemblyCombination T c)
    (hb : InvariantLiftAt T c (E.mulVec p)) (hp₃ : p 3 = 0) : p 2 ≠ 0 := by
  intro hp₂
  apply FixedCommutingChart.rankTwo_ne_affine _ _ hc hb.1 (p 0) (p 1)
  rw [combination_frame]
  simp [Fin.sum_univ_succ, hI, hM, hp₂, hp₃]

/-- Translation between the two mixed-coefficient conventions in the project. -/
theorem polar_eq_neg_pfaffianLinear (S H : AssemblyMatrix) :
    UpperBound.Step1Pfaffian.pf4Polar S H = -assemblyPfaffianLinear S H := by
  simp only [UpperBound.Step1Pfaffian.pf4Polar, assemblyPfaffianLinear,
    assemblyPfaffian, Matrix.sub_apply]
  ring

/-- In the nonzero-skew chart, an arbitrary pointwise invariant lift can be
normalized and then kills exactly the chosen root kernel. No compatibility
between the original existential lift and the root was assumed. -/
theorem normalized_invariantLift_at (T : Tensor3 ℂ 4 4 4) (E : AssemblyMatrix)
    (c : AssemblyVector) (ω : AssemblyMatrix) (hω : AssemblyCyclicData T c ω)
    (hE : IsUnit E) (hI : assemblyCombination T (E.col 0) = 1)
    (hM : assemblyCombination T (E.col 1) = assemblyCombination T c)
    (hroot : assemblyPfaffian (assemblySkewFor ω (assemblyCombination T (E.col 2))) = 0)
    (hlinear : assemblyPfaffianLinear
      (assemblySkewFor ω (assemblyCombination T (E.col 2)))
      (assemblySkewFor ω (assemblyCombination T (E.col 3))) = 0)
    (htrans : assemblyPfaffian (assemblySkewFor ω (assemblyCombination T (E.col 3))) ≠ 0)
    (hpivot : assemblySkewFor ω (assemblyCombination T (E.col 2)) 0 1 ≠ 0)
    (hlift : ∃ b, InvariantLiftAt T c b) :
    ∃ α β : ℂ,
      assemblyCombination T (E.mulVec ![α, β, 1, 0]) *
        skewKernel (assemblySkewFor ω (assemblyCombination T (E.col 2))) = 0 ∧
      InvariantLiftAt T c (E.mulVec ![α, β, 1, 0]) := by
  obtain ⟨b, hb⟩ := hlift
  obtain ⟨p, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hE b
  have hpolar : UpperBound.Step1Pfaffian.pf4Polar
      (assemblySkewFor ω (assemblyCombination T (E.col 2)))
      (assemblySkewFor ω (assemblyCombination T (E.col 3))) = 0 := by
    rw [polar_eq_neg_pfaffianLinear, hlinear, neg_zero]
  have hp₃ := invariantLift_transverse_zero T E c p ω hω hI hM hroot hpolar htrans hb
  have hp₂ := invariantLift_root_coordinate_ne_zero T E c p hω.1 hI hM hb hp₃
  have hn : (p 2)⁻¹ • p = ![p 0 / p 2, p 1 / p 2, 1, 0] := by
    ext i
    cases i using fin4_rec <;> simp [hp₃, hp₂, div_eq_mul_inv, mul_comm]
  let b' := E.mulVec ![p 0 / p 2, p 1 / p 2, 1, 0]
  have hb' : InvariantLiftAt T c b' := by
    have hh := invariantLift_smul T c (E.mulVec p) hb (p 2)⁻¹ (inv_ne_zero hp₂)
    rw [← Matrix.mulVec_smul, hn] at hh
    exact hh
  let S := assemblySkewFor ω (assemblyCombination T (E.col 2))
  have hS : assemblySkewFor ω (assemblyCombination T b') = S := by
    simpa [b', S] using
      frame_skew T E c ![p 0 / p 2, p 1 / p 2, 1, 0] ω hω hI hM
  have hs : S.transpose = -S := UpperBound.Step1Pfaffian.Ω_transpose _ _ hω.2.1
  have hle : LinearMap.ker (assemblyCombination T b').mulVecLin ≤
      LinearMap.ker S.mulVecLin := by
    rw [← hS]
    exact invariantLift_kernel_le T c b' hb' ω hω
  have hker : LinearMap.ker (assemblyCombination T b').mulVecLin =
      LinearMap.ker S.mulVecLin := Submodule.eq_of_le_of_finrank_eq hle
        ((FixedCommutingChart.rankTwo_kernel_finrank _ hb'.1).trans
          (FixedCommutingChart.rankTwo_kernel_finrank S
            (skew_rank_two S hs hroot hpivot)).symm)
  refine ⟨p 0 / p 2, p 1 / p 2, ?_, hb'⟩
  ext i j
  have hx : (skewKernel S).col j ∈ LinearMap.ker S.mulVecLin :=
    funext fun k ↦ congrFun (congrFun (skew_mul_kernel S hs hroot) k) j
  rw [← hker] at hx
  exact congrFun hx i

/-- Complete rational selection on a polynomial fixed-root chart. The input
lift is merely pointwise and existential. Normalization, consistency,
injectivity, a common denominator, and freezing the form coordinates are
all conclusions of the checked constructions above.

The remaining global step is to extract such a nonempty chart from the two
`AssemblyGeneral` hypotheses, or to enter the commuting-root alternative.
The pivot `0,1` specifies this particular kernel chart.
-/
theorem rankTwoLiftFamily_of_fixed_root_chart
    (T : Tensor3 ℂ 4 4 4) (x : AssemblyVector) (r : Polynomial)
    (E S : Matrix (Fin 4) (Fin 4) Polynomial)
    (hnonempty : ∃ c s : AssemblyVector, MvPolynomial.eval (Sum.elim c s) r ≠ 0)
    (hchart : ∀ c s : AssemblyVector, MvPolynomial.eval (Sum.elim c s) r ≠ 0 →
      let ev := MvPolynomial.eval (Sum.elim c s)
      let F := E.map ev
      let ω := FixedSymmetrizerChart.chart T x c s
      let A := assemblyCombination T (F.col 2)
      let D := assemblyCombination T (F.col 3)
      AssemblyCyclicData T c ω ∧ IsUnit F ∧
        assemblyCombination T (F.col 0) = 1 ∧
        assemblyCombination T (F.col 1) = assemblyCombination T c ∧
        assemblyPfaffian (assemblySkewFor ω A) = 0 ∧
        assemblyPfaffianLinear (assemblySkewFor ω A) (assemblySkewFor ω D) = 0 ∧
        assemblyPfaffian (assemblySkewFor ω D) ≠ 0 ∧
        S.map ev = assemblySkewFor ω A ∧ assemblySkewFor ω A 0 1 ≠ 0 ∧
        ∃ b, InvariantLiftAt T c b) : RankTwoLiftFamily T := by
  apply rankTwoLiftFamily_of_normalized_root_chart T r E (skewKernel S)
  · obtain ⟨c, s, hr⟩ := hnonempty
    obtain ⟨hc, hE, hI, hM, _, _, _, hS, hpivot, _⟩ := hchart c s hr
    refine ⟨c, s, hc.1, hr, hE, hI, hM, ?_⟩
    rw [map_skewKernel, hS]
    exact skewKernel_independent _ hpivot
  · intro c s _ hr
    obtain ⟨hc, hE, hI, hM, hroot, hlinear, htrans, hS, hpivot, hlift⟩ := hchart c s hr
    dsimp only
    rw [map_skewKernel, hS]
    exact normalized_invariantLift_at T _ c _ hc hE hI hM hroot hlinear htrans hpivot hlift

end Maxrank444.Step1Closure.FixedRootSystem

namespace Maxrank444.Step1Closure.FixedRootSystem

open scoped BigOperators Matrix

/-- Nonempty polynomial basic opens in these affine coordinates intersect. -/
theorem joint_basicOpen (p q : Polynomial)
    (hp : ∃ c s : AssemblyVector, MvPolynomial.eval (Sum.elim c s) p ≠ 0)
    (hq : ∃ c s : AssemblyVector, MvPolynomial.eval (Sum.elim c s) q ≠ 0) :
    ∃ c s : AssemblyVector,
      MvPolynomial.eval (Sum.elim c s) p ≠ 0 ∧
      MvPolynomial.eval (Sum.elim c s) q ≠ 0 := by
  obtain ⟨c₀, s₀, hp⟩ := hp
  obtain ⟨c₁, s₁, hq⟩ := hq
  let z₀ := Sum.elim c₀ s₀
  let z₁ := Sum.elim c₁ s₁
  let line (t : ℂ) : FixedSymmetrizerChart.Coordinate → ℂ :=
    fun i ↦ (1 - t) * z₀ i + t * z₁ i
  let L : Polynomial →+* _root_.Polynomial ℂ := MvPolynomial.eval₂Hom
    _root_.Polynomial.C (fun i ↦ (1 - _root_.Polynomial.X) *
      _root_.Polynomial.C (z₀ i) + _root_.Polynomial.X * _root_.Polynomial.C (z₁ i))
  have he (f : Polynomial) (t : ℂ) : (L f).eval t = MvPolynomial.eval (line t) f := by
    induction f using MvPolynomial.induction_on with
    | C a => simp [L]
    | add f g hf hg => simp only [map_add, _root_.Polynomial.eval_add, hf, hg]
    | mul_X f i hf =>
      simp only [map_mul, _root_.Polynomial.eval_mul, hf, MvPolynomial.eval_X]
      dsimp only [L]
      rw [MvPolynomial.eval₂Hom_X']
      simp only [_root_.Polynomial.eval_add, _root_.Polynomial.eval_mul,
        _root_.Polynomial.eval_sub, _root_.Polynomial.eval_one,
        _root_.Polynomial.eval_X, _root_.Polynomial.eval_C]
      rfl
  have hpL : L p ≠ 0 := by
    intro hz
    have hh := congrArg (fun f : _root_.Polynomial ℂ ↦ f.eval 0) hz
    rw [he] at hh
    exact hp (by simpa [line, z₀] using hh)
  have hqL : L q ≠ 0 := by
    intro hz
    have hh := congrArg (fun f : _root_.Polynomial ℂ ↦ f.eval 1) hz
    rw [he] at hh
    exact hq (by simpa [line, z₁] using hh)
  by_contra! hz
  apply mul_ne_zero hpL hqL
  apply _root_.Polynomial.zero_of_eval_zero
  intro t
  rw [_root_.Polynomial.eval_mul, he, he]
  have hh := hz (fun i ↦ line t (Sum.inl i)) (fun j ↦ line t (Sum.inr j))
  have helim : Sum.elim (fun i ↦ line t (Sum.inl i))
      (fun j ↦ line t (Sum.inr j)) = line t := by
    funext i
    cases i <;> rfl
  rw [helim] at hh
  by_cases hpz : MvPolynomial.eval (line t) p = 0
  · rw [hpz, zero_mul]
  · rw [hh hpz, mul_zero]

section JointCharts

open FixedSymmetrizerChart

/-- Pull back an original basic open using a specified generator at its
witness. This is the fixed-generator version of `general_chart`. -/
theorem chart_from_point (T : Tensor3 ℂ 4 4 4) (x c₀ : AssemblyVector)
    (ω₀ : AssemblyMatrix) (hc₀ : AssemblyCyclicData T c₀ ω₀)
    (hx : AssemblyCyclicVector (assemblyCombination T c₀) x)
    (q : MvPolynomial (Fin 4 ⊕ (Fin 4 × Fin 4)) ℂ)
    (hq₀ : MvPolynomial.eval (Sum.elim c₀ (fun ij ↦ ω₀ ij.1 ij.2)) q ≠ 0) :
    ∃ r : Polynomial,
      (∃ c s : AssemblyVector, MvPolynomial.eval (Sum.elim c s) r ≠ 0) ∧
      ∀ c s : AssemblyVector, MvPolynomial.eval (Sum.elim c s) r ≠ 0 →
        AssemblyCyclicData T c (chart T x c s) ∧
        MvPolynomial.eval (Sum.elim c (fun ij ↦ chart T x c s ij.1 ij.2)) q ≠ 0 := by
  obtain ⟨k, p, hp⟩ := polynomial_pullback T x q
  let r := denominator T x * ((numerator T x).det * p)
  have hd₀ : MvPolynomial.eval (Sum.elim c₀ (ω₀.mulVec x)) (denominator T x) ≠ 0 :=
    (eval_denominator T x c₀ (ω₀.mulVec x)).trans_ne
      ((Matrix.isUnit_iff_isUnit_det _).mp (frame_isUnit _ _ hx)).ne_zero
  have hchart₀ := chart_at T c₀ ω₀ x hx hc₀.2.2.2
  have hN₀ : MvPolynomial.eval (Sum.elim c₀ (ω₀.mulVec x)) (numerator T x).det ≠ 0 := by
    rw [eval_det_numerator T x c₀ (ω₀.mulVec x) hd₀, hchart₀]
    exact mul_ne_zero (pow_ne_zero _ hd₀) hc₀.2.2.1
  have hp₀ : MvPolynomial.eval (Sum.elim c₀ (ω₀.mulVec x)) p ≠ 0 := by
    rw [hp c₀ (ω₀.mulVec x) hd₀, hchart₀]
    exact mul_ne_zero (pow_ne_zero _ hd₀) hq₀
  refine ⟨r, ⟨c₀, ω₀.mulVec x, ?_⟩, fun c s hr ↦ ?_⟩
  · simpa only [r, map_mul, mul_ne_zero_iff] using And.intro hd₀ (And.intro hN₀ hp₀)
  · have hf : MvPolynomial.eval (Sum.elim c s) (denominator T x) ≠ 0 ∧
        MvPolynomial.eval (Sum.elim c s) (numerator T x).det ≠ 0 ∧
        MvPolynomial.eval (Sum.elim c s) p ≠ 0 := by
      simpa only [r, map_mul, mul_ne_zero_iff] using hr
    exact ⟨chart_cyclicData T x c s hf.1 hf.2.1,
      (mul_ne_zero_iff.mp ((hp c s hf.1) ▸ hf.2.2)).2⟩

/-- Any generator which is cyclic somewhere can be used for a given general
property. The affine-line argument supplies an actual overlap witness. -/
theorem general_chart_fixed_generator (T : Tensor3 ℂ 4 4 4)
    (P : AssemblyVector → AssemblyMatrix → Prop) (h : AssemblyGeneral T P)
    (x : AssemblyVector) (hx : ∃ c, AssemblyCyclicVector (assemblyCombination T c) x) :
    ∃ r : Polynomial,
      (∃ c s : AssemblyVector, MvPolynomial.eval (Sum.elim c s) r ≠ 0) ∧
      ∀ c s : AssemblyVector, MvPolynomial.eval (Sum.elim c s) r ≠ 0 →
        AssemblyCyclicData T c (chart T x c s) ∧ P c (chart T x c s) := by
  obtain ⟨q, hnonempty, hq⟩ := h
  have htest : AssemblyGeneral T (fun c ω ↦
      MvPolynomial.eval (Sum.elim c (fun ij ↦ ω ij.1 ij.2)) q ≠ 0) :=
    ⟨q, hnonempty, fun _ _ _ hnonzero ↦ hnonzero⟩
  obtain ⟨y, p, hp, hpoint⟩ := general_chart T _ htest
  have hd : ∃ c s : AssemblyVector,
      MvPolynomial.eval (Sum.elim c s) (denominator T x) ≠ 0 := by
    obtain ⟨c, hx⟩ := hx
    exact ⟨c, 0, (eval_denominator T x c 0).trans_ne
      ((Matrix.isUnit_iff_isUnit_det _).mp (frame_isUnit _ _ hx)).ne_zero⟩
  obtain ⟨c, s, hp, hd⟩ := joint_basicOpen p (denominator T x) hp hd
  have hdata := hpoint c s hp
  have hV : IsUnit (frame (assemblyCombination T c) x) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr ((eval_denominator T x c s) ▸ hd))
  have hx' : AssemblyCyclicVector (assemblyCombination T c) x :=
    Matrix.linearIndependent_col_iff_isUnit.mpr hV
  obtain ⟨r, hr, hrpoint⟩ := chart_from_point T x c (chart T y c s) hdata.1 hx' q hdata.2
  refine ⟨r, hr, fun c s hr ↦ ?_⟩
  have hc := hrpoint c s hr
  exact ⟨hc.1, hq c (chart T x c s) hc.1 hc.2⟩

/-- Two general properties hold together on one nonempty polynomial chart.
Their originally supplied witnesses need not coincide. -/
theorem general_joint_chart (T : Tensor3 ℂ 4 4 4)
    (P Q : AssemblyVector → AssemblyMatrix → Prop)
    (hP : AssemblyGeneral T P) (hQ : AssemblyGeneral T Q) :
    ∃ (x : AssemblyVector) (r : Polynomial),
      (∃ c s : AssemblyVector, MvPolynomial.eval (Sum.elim c s) r ≠ 0) ∧
      ∀ c s : AssemblyVector, MvPolynomial.eval (Sum.elim c s) r ≠ 0 →
        AssemblyCyclicData T c (chart T x c s) ∧
          P c (chart T x c s) ∧ Q c (chart T x c s) := by
  obtain ⟨x, hx⟩ : ∃ x : AssemblyVector,
      ∃ c, AssemblyCyclicVector (assemblyCombination T c) x := by
    obtain ⟨_, ⟨c, _, hc, _⟩, _⟩ := hP
    obtain ⟨x, hx⟩ := hc.1
    exact ⟨x, c, hx⟩
  obtain ⟨p, hp, hpchart⟩ := general_chart_fixed_generator T P hP x hx
  obtain ⟨q, hq, hqchart⟩ := general_chart_fixed_generator T Q hQ x hx
  obtain ⟨c₀, s₀, hp₀, hq₀⟩ := joint_basicOpen p q hp hq
  refine ⟨x, p * q, ⟨c₀, s₀, ?_⟩, fun c s hr ↦ ?_⟩
  · rw [map_mul]
    exact mul_ne_zero hp₀ hq₀
  · have hh : MvPolynomial.eval (Sum.elim c s) p ≠ 0 ∧
        MvPolynomial.eval (Sum.elim c s) q ≠ 0 := by
      simpa only [map_mul, mul_ne_zero_iff] using hr
    exact ⟨(hpchart c s hh.1).1, (hpchart c s hh.1).2, (hqchart c s hh.2).2⟩

/-- The two hypotheses of fixed-root selection have an exact joint chart. -/
theorem fixedRoot_lift_joint_chart (T : Tensor3 ℂ 4 4 4)
    (hfixed : AssemblyGeneral T (FixedDoubleRoot T))
    (hlift : AssemblyGeneral T (fun c _ ↦ ∃ b, InvariantLiftAt T c b)) :
    ∃ (x : AssemblyVector) (r : Polynomial),
      (∃ c s : AssemblyVector, MvPolynomial.eval (Sum.elim c s) r ≠ 0) ∧
      ∀ c s : AssemblyVector, MvPolynomial.eval (Sum.elim c s) r ≠ 0 →
        AssemblyCyclicData T c (chart T x c s) ∧
          FixedDoubleRoot T c (chart T x c s) ∧ ∃ b, InvariantLiftAt T c b :=
  general_joint_chart T _ _ hfixed hlift

end JointCharts

end Maxrank444.Step1Closure.FixedRootSystem
