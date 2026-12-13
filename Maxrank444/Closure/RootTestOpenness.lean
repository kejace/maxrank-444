module

public import Maxrank444.Closure.NormalizedRootBridge
public import Maxrank444.Closure.PfaffianDiscriminantStrata
public import Maxrank444.Closure.FixedRootPivot
public import Maxrank444.Closure.FixedRootPolynomialFrame

/-!
# From one good Pfaffian test to a general good test

The coefficient test at a rank-two double root is equivalent to failure of
an affine lift on its kernel. Polynomial kernel frames therefore turn the
test into a full-column-rank condition, without choosing resolvent eigenvalues.
Splitting by the discriminant then proves the unrestricted point-to-general
implication, including the simple-root branch.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.RootTestOpenness

open scoped BigOperators Matrix
open Step1Closure UpperBound.Step1Pfaffian DoubleRootAnnihilator
open Step1Closure.NormalizedSpectralInputs

/-- Failure of the normalized, actual-transverse-direction test gives an
affine lift. All spectral elimination used here has already been proved. -/
theorem affineLift_of_failed_test (M ω A D : AssemblyMatrix)
    (hcyc : AssemblyCyclic M) (hω : ω.transpose = ω) (hdet : ω.det ≠ 0)
    (hself : ω * M = M.transpose * ω)
    (hr : (assemblySkewFor ω A).rank = 2)
    (hp : assemblyPfaffian (assemblySkewFor ω A) = 0)
    (hl : assemblyPfaffianLinear (assemblySkewFor ω A) (assemblySkewFor ω D) = 0)
    (ht : assemblyPfaffian (assemblySkewFor ω D) ≠ 0)
    (hno : ¬ AssemblyCoefficientTest M ω A D) :
    AffineLift M A (LinearMap.ker (assemblySkewFor ω A).mulVecLin) :=
  affineLift_of_normalized M ω A _ hcyc hω hdet hself (kernel_finrank_two _ hr)
    (fun _ hx ↦ hx) (normalized_of_coefficientVanishes M ω A _
      (coefficientVanishes_of_failed_test M ω A D _ hcyc hω hdet hself
        (kernel_finrank_two _ hr) (fun _ hx ↦ hx) hr hp hl ht hno))

private theorem recover_kernel (ω A : AssemblyMatrix) (R : AssemblyMatrixˣ)
    (p : AssemblyVector) (hω : ω.transpose = ω)
    (hp : (assemblySkew (R.val.transpose * ω * A * R.val)).mulVec p = 0) :
    (assemblySkewFor ω A).mulVec (R.val.mulVec p) = 0 := by
  have hRt : IsUnit R.val.transpose :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (by simpa only [Matrix.det_transpose] using
        (Matrix.isUnit_iff_isUnit_det _).mp R.isUnit)
  apply Matrix.mulVec_injective_of_isUnit hRt
  rw [Matrix.mulVec_zero]
  simpa only [assembly_skew_congruence ω A R.val hω,
    ← Matrix.mulVec_mulVec] using hp

/-- A successful coefficient witness excludes an affine lift on the kernel. -/
theorem no_affineLift_of_test (M ω A D : AssemblyMatrix)
    (hω : ω.transpose = ω)
    (hp : assemblyPfaffian (assemblySkewFor ω A) = 0)
    (hl : assemblyPfaffianLinear (assemblySkewFor ω A) (assemblySkewFor ω D) = 0)
    (htest : AssemblyCoefficientTest M ω A D) :
    ¬ AffineLift M A (LinearMap.ker (assemblySkewFor ω A).mulVecLin) := by
  obtain ⟨R, d, e, p, k, hR, hnorm, hpair, hb⟩ := htest
  intro hlift
  have hv := coefficientVanishes_of_affineLift M ω A _ hlift
  have hh := (double_root_congruence (assemblySkewFor ω A) (assemblySkewFor ω D)
    R.val (Ω_transpose _ _ hω) (Ω_transpose _ _ hω) hp hl).2
  have hh' : assemblyPfaffianLinear
      (assemblySkew (R.val.transpose * ω * A * R.val))
      (assemblySkew (R.val.transpose * ω * D * R.val)) = 0 := by
    simpa only [assembly_skew_congruence _ _ _ hω] using hh
  have hs : (assemblySkew (R.val.transpose * ω * D * R.val)).transpose =
      -assemblySkew (R.val.transpose * ω * D * R.val) := by
    simp [assemblySkew, Matrix.transpose_sub]
  have hne : assemblySkew (R.val.transpose * ω * A * R.val) ≠ 0 := by
    intro hz
    have hr := hpair.1
    rw [hz, Matrix.rank_zero] at hr
    norm_num at hr
  apply hb
  rw [NormalizedCoefficientPlane.doubleCoefficient_eq]
  apply hv R d e hR p k hnorm.1
    (recover_kernel ω A R p hω hpair.2.2.1)
    (recover_kernel ω A R k hω hpair.2.2.2.1)
    hpair.2.2.1 hpair.2.2.2.1 (assemblySkew (R.val.transpose * ω * D * R.val))
  · exact CharZero.eq_neg_self_iff.mp (skew_pairing _ hs p p)
  · exact kernel_isotropic _ _ (by simp [assemblySkew, Matrix.transpose_sub]) hs
      hne hpair.2.1 hh' k p hpair.2.2.2.1 hpair.2.2.1

/-- On the transverse rank-two double-root stratum the good test has an
intrinsic description, with no spectral witnesses in its right-hand side. -/
theorem coefficientTest_iff_no_affineLift (M ω A D : AssemblyMatrix)
    (hcyc : AssemblyCyclic M) (hω : ω.transpose = ω) (hdet : ω.det ≠ 0)
    (hself : ω * M = M.transpose * ω)
    (hr : (assemblySkewFor ω A).rank = 2)
    (hp : assemblyPfaffian (assemblySkewFor ω A) = 0)
    (hl : assemblyPfaffianLinear (assemblySkewFor ω A) (assemblySkewFor ω D) = 0)
    (ht : assemblyPfaffian (assemblySkewFor ω D) ≠ 0) :
    AssemblyCoefficientTest M ω A D ↔
      ¬ AffineLift M A (LinearMap.ker (assemblySkewFor ω A).mulVecLin) :=
  ⟨no_affineLift_of_test M ω A D hω hp hl,
    fun hn ↦ Classical.byContradiction fun hf ↦
      hn (affineLift_of_failed_test M ω A D hcyc hω hdet hself hr hp hl ht hf)⟩

/-- Columns of the affine restriction system, including its target.
The eight rows are the two kernel columns, each with four coordinates. -/
def restrictionColumns {R : Type*} [CommRing R]
    (M A : Matrix (Fin 4) (Fin 4) R) (K : Matrix (Fin 4) (Fin 2) R) :
    Matrix (Fin 4 × Fin 2) (Fin 3) R :=
  fun ij j ↦ ![K ij.1 ij.2, (M * K) ij.1 ij.2, (A * K) ij.1 ij.2] j

/-- Cyclicity makes the two affine columns independent. Failure of the
affine lift makes the third column independent as well. -/
theorem restrictionColumns_injective (M A : AssemblyMatrix)
    (K : Matrix (Fin 4) (Fin 2) ℂ) (L : Submodule ℂ AssemblyVector)
    (hc : AssemblyCyclic M) (hdim : Module.finrank ℂ L = 2)
    (hspan : Submodule.span ℂ (Set.range K.col) = L)
    (hno : ¬ AffineLift M A L) : Function.Injective (restrictionColumns M A K).mulVec := by
  apply Matrix.mulVec_injective_iff.mpr
  apply Fintype.linearIndependent_iff.mpr
  intro f hf
  let B := f 0 • (1 : AssemblyMatrix) + f 1 • M + f 2 • A
  have hBL : L ≤ LinearMap.ker B.mulVecLin := by
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro x ⟨j, rfl⟩
    ext i
    have hi := congrFun hf (i, j)
    simpa [B, restrictionColumns, Fin.sum_univ_succ, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mul_apply,
      Matrix.mulVec, dotProduct, add_assoc] using hi
  by_cases h₂ : f 2 = 0
  · have hz := FixedLiftRationalSelection.affineRestriction_zero M hc L hdim (f 0) (f 1)
      (fun x hx ↦ by
        simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply,
          B, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          h₂, zero_smul, add_zero] using hBL hx)
    intro i
    fin_cases i
    · exact hz.1
    · exact hz.2
    · exact h₂
  · exfalso
    apply hno
    refine ⟨-(f 0) / f 2, -(f 1) / f 2, ?_⟩
    intro x hx
    ext i
    have hh := congrFun (hBL hx) i
    simp only [B, Matrix.mulVecLin_apply, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hh
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply]
    field_simp [h₂]
    linear_combination hh

theorem map_restrictionColumns {R F : Type*} [CommRing R] [CommRing F]
    (f : R →+* F) (M A : Matrix (Fin 4) (Fin 4) R)
    (K : Matrix (Fin 4) (Fin 2) R) :
    (restrictionColumns M A K).map f =
      restrictionColumns (M.map f) (A.map f) (K.map f) := by
  ext ij j
  fin_cases j <;> simp [restrictionColumns, Matrix.mul_apply]

/-- Full rank of the augmented restriction system excludes every affine lift. -/
theorem no_affineLift_of_restrictionColumns (M A : AssemblyMatrix)
    (K : Matrix (Fin 4) (Fin 2) ℂ) (L : Submodule ℂ AssemblyVector)
    (hK : ∀ j, K.col j ∈ L)
    (hinj : Function.Injective (restrictionColumns M A K).mulVec) :
    ¬ AffineLift M A L := by
  rintro ⟨α, β, h⟩
  let v : Fin 3 → ℂ := ![-α, -β, 1]
  have hv : (restrictionColumns M A K).mulVec v = 0 := by
    ext ij
    have hh := congrFun (h (K.col ij.2) (hK ij.2)) ij.1
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply] at hh
    simp [restrictionColumns, v, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      Matrix.mul_apply] at hh ⊢
    linear_combination hh
  have hz := congrFun (hinj (hv.trans (Matrix.mulVec_zero _).symm)) 2
  norm_num [v] at hz

/-- A point of full column rank extends to a basic open defined by one
nonzero maximal minor. The polynomial is in the original parameter space. -/
theorem exists_injective_open {σ m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n (MvPolynomial σ ℂ)) (x₀ : σ → ℂ)
    (hA : Function.Injective (A.map (MvPolynomial.eval x₀)).mulVec) :
    ∃ q : MvPolynomial σ ℂ, MvPolynomial.eval x₀ q ≠ 0 ∧
      ∀ x, MvPolynomial.eval x q ≠ 0 →
        Function.Injective (A.map (MvPolynomial.eval x)).mulVec := by
  obtain ⟨rows, hrows⟩ := FixedLiftRationalSelection.exists_pivot_of_injective
    (A.map (MvPolynomial.eval x₀)) hA
  refine ⟨(A.submatrix rows id).det, ?_, ?_⟩
  · exact ((MvPolynomial.eval x₀).map_det_submatrix A rows id).trans_ne hrows
  · intro x hx v w hvw
    have hdet : ((A.map (MvPolynomial.eval x)).submatrix rows id).det ≠ 0 :=
      ((MvPolynomial.eval x).map_det_submatrix A rows id) ▸ hx
    apply Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
    exact funext fun i ↦ congrFun hvw (rows i)

open Step3Closure.MovingSelection (Coeff coordinates evaluate)
open Step1Closure.PfaffianDiscriminantStrata

/-- The slice combination with polynomial coefficient entries. -/
def polynomialCombination (T : Tensor3 ℂ 4 4 4) (a : Fin 4 → Coeff) :
    Matrix (Fin 4) (Fin 4) Coeff :=
  ∑ i, a i • (T i).map MvPolynomial.C

theorem eval_polynomialCombination (T : Tensor3 ℂ 4 4 4) (a : Fin 4 → Coeff)
    (c : AssemblyVector) (ω : AssemblyMatrix) :
    (polynomialCombination T a).map (MvPolynomial.eval (coordinates c ω)) =
      assemblyCombination T (fun i ↦ evaluate (a i) c ω) := by
  ext i j
  simp [polynomialCombination, assemblyCombination, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, evaluate]

def cyclicPolynomial (T : Tensor3 ℂ 4 4 4) : Matrix (Fin 4) (Fin 4) Coeff :=
  polynomialCombination T (fun i ↦ MvPolynomial.X (Sum.inl i))

theorem eval_cyclicPolynomial (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector)
    (ω : AssemblyMatrix) :
    (cyclicPolynomial T).map (MvPolynomial.eval (coordinates c ω)) =
      assemblyCombination T c := by
  simpa only [cyclicPolynomial, evaluate, MvPolynomial.eval_X, coordinates,
    Sum.elim_inl] using
    eval_polynomialCombination T (fun i ↦ MvPolynomial.X (Sum.inl i)) c ω

/-- The transverse radical representative, with its denominator cleared. -/
def radicalPolynomial (T : Tensor3 ℂ 4 4 4) (a d : AssemblyVector) : Fin 4 → Coeff :=
  fun i ↦ (2 * pfaffianPolynomial (assemblyCombination T d)) * MvPolynomial.C (a i) +
    mixedPolynomial (assemblyCombination T a) (assemblyCombination T d) * MvPolynomial.C (d i)

theorem eval_radicalPolynomial (T : Tensor3 ℂ 4 4 4) (a d c : AssemblyVector)
    (ω : AssemblyMatrix) :
    (fun i ↦ evaluate (radicalPolynomial T a d i) c ω) =
      (2 * assemblyPfaffian (assemblySkewFor ω (assemblyCombination T d))) • a +
      assemblyPfaffianLinear (assemblySkewFor ω (assemblyCombination T a))
        (assemblySkewFor ω (assemblyCombination T d)) • d := by
  ext i
  simp [radicalPolynomial, evaluate, eval_pfaffianPolynomial, eval_mixedPolynomial]

/-- A polynomial root and kernel frame on a double-root basic open need
only pass the affine obstruction at one point. This produces exactly the
twenty-variable polynomial required by `AssemblyGeneral`. -/
theorem general_good_of_polynomial_root (T : Tensor3 ℂ 4 4 4)
    (r : Coeff) (a : Fin 4 → Coeff) (d : AssemblyVector)
    (K : Matrix (Fin 4) (Fin 2) Coeff) (c₀ : AssemblyVector) (ω₀ : AssemblyMatrix)
    (hc₀ : AssemblyCyclicData T c₀ ω₀) (hr₀ : evaluate r c₀ ω₀ ≠ 0)
    (hchart : ∀ c ω, AssemblyCyclicData T c ω → evaluate r c ω ≠ 0 →
      let b := fun i ↦ evaluate (a i) c ω
      let S := assemblySkewFor ω (assemblyCombination T b)
      let H := assemblySkewFor ω (assemblyCombination T d)
      LinearIndependent ℂ ![1, assemblyCombination T c,
        assemblyCombination T b, assemblyCombination T d] ∧
      S.rank = 2 ∧ assemblyPfaffian S = 0 ∧ assemblyPfaffian H ≠ 0 ∧
      assemblyPfaffianLinear S H = 0 ∧
      Submodule.span ℂ (Set.range (K.map (MvPolynomial.eval (coordinates c ω))).col) =
        LinearMap.ker S.mulVecLin)
    (hno₀ : ¬ AffineLift (assemblyCombination T c₀)
      (assemblyCombination T (fun i ↦ evaluate (a i) c₀ ω₀))
      (LinearMap.ker (assemblySkewFor ω₀
        (assemblyCombination T (fun i ↦ evaluate (a i) c₀ ω₀))).mulVecLin)) :
    AssemblyGeneral T (AssemblyGoodPfaffian T) := by
  let F := restrictionColumns (cyclicPolynomial T) (polynomialCombination T a) K
  have hF (c : AssemblyVector) (ω : AssemblyMatrix) :
      F.map (MvPolynomial.eval (coordinates c ω)) =
        restrictionColumns (assemblyCombination T c)
          (assemblyCombination T (fun i ↦ evaluate (a i) c ω))
          (K.map (MvPolynomial.eval (coordinates c ω))) := by
    dsimp only [F]
    rw [map_restrictionColumns, eval_cyclicPolynomial, eval_polynomialCombination]
  obtain ⟨_, hR₀, _, _, _, hspan₀⟩ := hchart c₀ ω₀ hc₀ hr₀
  have hinj₀ : Function.Injective (F.map (MvPolynomial.eval (coordinates c₀ ω₀))).mulVec := by
    rw [hF]
    exact restrictionColumns_injective _ _ _ _ hc₀.1 (kernel_finrank_two _ hR₀) hspan₀ hno₀
  obtain ⟨q, hq₀, hq⟩ := exists_injective_open F (coordinates c₀ ω₀) hinj₀
  refine ⟨r * q, ⟨c₀, ω₀, hc₀, ?_⟩, ?_⟩
  · simpa only [evaluate, coordinates, map_mul] using mul_ne_zero hr₀ hq₀
  intro c ω hc hn
  have hn' : evaluate r c ω ≠ 0 ∧ evaluate q c ω ≠ 0 := by
    simpa only [evaluate, coordinates, map_mul, mul_ne_zero_iff] using hn
  obtain ⟨hli, hR, hp, ht, hl, hspan⟩ := hchart c ω hc hn'.1
  refine ⟨(fun i ↦ evaluate (a i) c ω), d, hli, hR, hp, ht, Or.inr ⟨hl, ?_⟩⟩
  apply (coefficientTest_iff_no_affineLift _ _ _ _ hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
    hR hp hl ht).mpr
  apply no_affineLift_of_restrictionColumns _ _ (K.map (MvPolynomial.eval (coordinates c ω)))
  · intro j
    rw [← hspan]
    exact Submodule.subset_span ⟨j, rfl⟩
  · rw [← hF]
    exact hq (coordinates c ω) hn'.2

private theorem no_affineLift_smul (M A : AssemblyMatrix)
    (L : Submodule ℂ AssemblyVector) (t : ℂ) (ht : t ≠ 0)
    (hno : ¬ AffineLift M A L) : ¬ AffineLift M (t • A) L := by
  rintro ⟨α, β, h⟩
  apply hno
  refine ⟨t⁻¹ * α, t⁻¹ * β, ?_⟩
  intro x hx
  have hh := congrArg (fun v : AssemblyVector ↦ t⁻¹ • v) (h x hx)
  simpa only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ ht,
    one_smul, smul_zero] using hh

private theorem ker_skew_smul (ω A : AssemblyMatrix) (t : ℂ) (ht : t ≠ 0) :
    LinearMap.ker (assemblySkewFor ω (t • A)).mulVecLin =
      LinearMap.ker (assemblySkewFor ω A).mulVecLin := by
  change LinearMap.ker (Ω ω (t • A)).mulVecLin = _
  rw [Ω_smul]
  ext x
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.smul_mulVec,
    smul_eq_zero, ht, false_or]
  rfl

private theorem pivotKernel_span (S : AssemblyMatrix) (e : Equiv.Perm (Fin 4))
    (hs : S.transpose = -S) (hp : assemblyPfaffian S = 0)
    (hne : S (e 0) (e 1) ≠ 0) :
    Submodule.span ℂ (Set.range (FixedRootPivot.pivotKernel S e).col) =
      LinearMap.ker S.mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro x ⟨j, rfl⟩
    exact funext fun i ↦ congrFun
      (congrFun (FixedRootPivot.skew_mul_pivotKernel S hs hp e) i) j
  · rw [finrank_span_eq_card (FixedRootPivot.pivotKernel_independent S e hne),
      kernel_finrank_two S (FixedRootPivot.skew_rank_two_of_pivot S hs hp e hne)]
    rfl

def formPolynomial : Matrix (Fin 4) (Fin 4) Coeff :=
  fun i j ↦ MvPolynomial.X (Sum.inr (i, j))

theorem eval_skewPolynomial (A : Matrix (Fin 4) (Fin 4) Coeff)
    (c : AssemblyVector) (ω : AssemblyMatrix) :
    (Ω formPolynomial A).map (MvPolynomial.eval (coordinates c ω)) =
      assemblySkewFor ω (A.map (MvPolynomial.eval (coordinates c ω))) := by
  ext i j
  simp [Ω, formPolynomial, assemblySkewFor, Matrix.mul_apply, coordinates]

private theorem radical_conditions (T : Tensor3 ℂ 4 4 4) (c a d : AssemblyVector)
    (ω : AssemblyMatrix)
    (hli : LinearIndependent ℂ ![1, assemblyCombination T c,
      assemblyCombination T a, assemblyCombination T d])
    (ht : assemblyPfaffian (assemblySkewFor ω (assemblyCombination T d)) ≠ 0)
    (hdisc : assemblyPfaffianLinear (assemblySkewFor ω (assemblyCombination T a))
      (assemblySkewFor ω (assemblyCombination T d)) ^ 2 -
      4 * assemblyPfaffian (assemblySkewFor ω (assemblyCombination T a)) *
        assemblyPfaffian (assemblySkewFor ω (assemblyCombination T d)) = 0) :
    let b := fun i ↦ evaluate (radicalPolynomial T a d i) c ω
    LinearIndependent ℂ ![1, assemblyCombination T c,
      assemblyCombination T b, assemblyCombination T d] ∧
    assemblyPfaffian (assemblySkewFor ω (assemblyCombination T b)) = 0 ∧
    assemblyPfaffianLinear (assemblySkewFor ω (assemblyCombination T b))
      (assemblySkewFor ω (assemblyCombination T d)) = 0 := by
  have hpf (S : AssemblyMatrix) : pf4 S = assemblyPfaffian S := rfl
  have hd : pf4Polar (assemblySkewFor ω (assemblyCombination T a))
      (assemblySkewFor ω (assemblyCombination T d)) ^ 2 -
      4 * pf4 (assemblySkewFor ω (assemblyCombination T a)) *
        pf4 (assemblySkewFor ω (assemblyCombination T d)) = 0 := by
    simpa only [FixedRootSystem.polar_eq_neg_pfaffianLinear, neg_sq, hpf] using hdisc
  have h := FixedRootPolynomialFrame.radical_conditions T c a d ω 1 one_ne_zero hli ht hd
  dsimp only
  rw [eval_radicalPolynomial]
  simpa only [one_smul, FixedRootSystem.polar_eq_neg_pfaffianLinear,
    neg_smul, sub_neg_eq_add, hpf] using h

/-- One successful double-root test on a discriminant-zero basic open gives
the general good test. This applies to both fixed and moving double roots:
the radical is recovered polynomially using the transverse direction `d`. -/
theorem general_good_of_double_root_open (T : Tensor3 ℂ 4 4 4)
    (r : Coeff) (a d c₀ : AssemblyVector) (ω₀ : AssemblyMatrix)
    (hc₀ : AssemblyCyclicData T c₀ ω₀) (hr₀ : evaluate r c₀ ω₀ ≠ 0)
    (hframe : ∀ c ω, AssemblyCyclicData T c ω → evaluate r c ω ≠ 0 →
      LinearIndependent ℂ ![1, assemblyCombination T c,
        assemblyCombination T a, assemblyCombination T d] ∧
      assemblyPfaffian (assemblySkewFor ω (assemblyCombination T d)) ≠ 0 ∧
      assemblyPfaffianLinear (assemblySkewFor ω (assemblyCombination T a))
          (assemblySkewFor ω (assemblyCombination T d)) ^ 2 -
        4 * assemblyPfaffian (assemblySkewFor ω (assemblyCombination T a)) *
          assemblyPfaffian (assemblySkewFor ω (assemblyCombination T d)) = 0)
    (hR₀ : (assemblySkewFor ω₀ (assemblyCombination T a)).rank = 2)
    (hp₀ : assemblyPfaffian (assemblySkewFor ω₀ (assemblyCombination T a)) = 0)
    (hl₀ : assemblyPfaffianLinear (assemblySkewFor ω₀ (assemblyCombination T a))
      (assemblySkewFor ω₀ (assemblyCombination T d)) = 0)
    (htest₀ : AssemblyCoefficientTest (assemblyCombination T c₀) ω₀
      (assemblyCombination T a) (assemblyCombination T d)) :
    AssemblyGeneral T (AssemblyGoodPfaffian T) := by
  let b := radicalPolynomial T a d
  let S := Ω formPolynomial (polynomialCombination T b)
  have hS (c : AssemblyVector) (ω : AssemblyMatrix) :
      S.map (MvPolynomial.eval (coordinates c ω)) =
        assemblySkewFor ω (assemblyCombination T (fun i ↦ evaluate (b i) c ω)) := by
    dsimp only [S]
    rw [eval_skewPolynomial, eval_polynomialCombination]
  let t := 2 * assemblyPfaffian (assemblySkewFor ω₀ (assemblyCombination T d))
  have ht : t ≠ 0 := mul_ne_zero (by norm_num) (hframe c₀ ω₀ hc₀ hr₀).2.1
  have hA₀ : assemblyCombination T (fun i ↦ evaluate (b i) c₀ ω₀) =
      t • assemblyCombination T a := by
    dsimp only [b]
    rw [eval_radicalPolynomial, hl₀, zero_smul, add_zero]
    exact (HyperplanePersistence.combinationLinear T).map_smul t a
  have hn₀ : ¬ AffineLift (assemblyCombination T c₀)
      (assemblyCombination T (fun i ↦ evaluate (b i) c₀ ω₀))
      (LinearMap.ker (assemblySkewFor ω₀
        (assemblyCombination T (fun i ↦ evaluate (b i) c₀ ω₀))).mulVecLin) := by
    rw [hA₀, ker_skew_smul ω₀ (assemblyCombination T a) t ht]
    exact no_affineLift_smul _ _ _ t ht
      (no_affineLift_of_test _ _ _ _ hc₀.2.1 hp₀ hl₀ htest₀)
  have hR : (S.map (MvPolynomial.eval (coordinates c₀ ω₀))).rank = 2 := by
    rw [hS, hA₀]
    change (Ω ω₀ (t • assemblyCombination T a)).rank = 2
    rw [Ω_smul, Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero ht)]
    exact hR₀
  have hs₀ : (S.map (MvPolynomial.eval (coordinates c₀ ω₀))).transpose =
      -(S.map (MvPolynomial.eval (coordinates c₀ ω₀))) := by
    rw [hS]
    exact Ω_transpose _ _ hc₀.2.1
  have hne₀ : S.map (MvPolynomial.eval (coordinates c₀ ω₀)) ≠ 0 := by
    intro hz
    rw [hz, Matrix.rank_zero] at hR
    norm_num at hR
  obtain ⟨e, he⟩ := FixedRootPivot.exists_pivot _ hs₀ hne₀
  have hq₀ : evaluate (r * S (e 0) (e 1)) c₀ ω₀ ≠ 0 := by
    simp only [evaluate, map_mul]
    exact mul_ne_zero hr₀ he
  refine general_good_of_polynomial_root T (r * S (e 0) (e 1)) b d
    (FixedRootPivot.pivotKernel S e) c₀ ω₀ hc₀ hq₀ ?_ hn₀
  intro c ω hc hq
  have hq' : evaluate r c ω ≠ 0 ∧ evaluate (S (e 0) (e 1)) c ω ≠ 0 := by
    simpa only [evaluate, map_mul, mul_ne_zero_iff] using hq
  obtain ⟨hli, hD, hdisc⟩ := hframe c ω hc hq'.1
  obtain ⟨hli', hp, hl⟩ := radical_conditions T c a d ω hli hD hdisc
  have hs : (assemblySkewFor ω
      (assemblyCombination T (fun i ↦ evaluate (b i) c ω))).transpose =
      -assemblySkewFor ω (assemblyCombination T (fun i ↦ evaluate (b i) c ω)) :=
    Ω_transpose _ _ hc.2.1
  have hentry : assemblySkewFor ω
      (assemblyCombination T (fun i ↦ evaluate (b i) c ω)) (e 0) (e 1) ≠ 0 := by
    rw [← hS]
    exact hq'.2
  refine ⟨hli', FixedRootPivot.skew_rank_two_of_pivot _ hs hp e hentry,
    hp, hD, hl, ?_⟩
  rw [FixedRootPivot.map_pivotKernel, hS]
  exact pivotKernel_span _ e hs hp hentry

private def frameColumns {R : Type*} [CommRing R]
    (M A D : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 4 × Fin 4) (Fin 4) R :=
  fun ij k ↦ ![(1 : Matrix (Fin 4) (Fin 4) R) ij.1 ij.2,
    M ij.1 ij.2, A ij.1 ij.2, D ij.1 ij.2] k

private theorem map_frameColumns {R F : Type*} [CommRing R] [CommRing F]
    (f : R →+* F) (M A D : Matrix (Fin 4) (Fin 4) R) :
    (frameColumns M A D).map f = frameColumns (M.map f) (A.map f) (D.map f) := by
  ext ij k
  fin_cases k <;> simp [frameColumns, Matrix.one_apply]

private theorem frameColumns_injective_iff (M A D : AssemblyMatrix) :
    Function.Injective (frameColumns M A D).mulVec ↔ LinearIndependent ℂ ![1, M, A, D] := by
  have hv (k : Fin 4) (ij : Fin 4 × Fin 4) :
      (frameColumns M A D).col k ij =
        (![1, M, A, D] : Fin 4 → AssemblyMatrix) k ij.1 ij.2 := by
    fin_cases k <;> rfl
  rw [Matrix.mulVec_injective_iff]
  constructor
  · intro h
    apply Fintype.linearIndependent_iff.mpr
    intro f hf
    apply Fintype.linearIndependent_iff.mp h f
    ext ij
    have hh := congrFun (congrFun hf ij.1) ij.2
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.zero_apply, hv] using hh
  · intro h
    apply Fintype.linearIndependent_iff.mpr
    intro f hf
    apply Fintype.linearIndependent_iff.mp h f
    ext i j
    have hh := congrFun hf (i, j)
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.zero_apply, hv] using hh

/-- A single independent complementary frame extends to an explicit basic
open. No standing exclusion or normalization of the tensor is required. -/
theorem frame_open_of_point (T : Tensor3 ℂ 4 4 4) (a d c₀ : AssemblyVector)
    (ω₀ : AssemblyMatrix)
    (hli₀ : LinearIndependent ℂ ![1, assemblyCombination T c₀,
      assemblyCombination T a, assemblyCombination T d])
    (hD₀ : assemblyPfaffian (assemblySkewFor ω₀ (assemblyCombination T d)) ≠ 0) :
    ∃ r : Coeff, evaluate r c₀ ω₀ ≠ 0 ∧
      ∀ c ω, evaluate r c ω ≠ 0 →
        LinearIndependent ℂ ![1, assemblyCombination T c,
          assemblyCombination T a, assemblyCombination T d] ∧
        assemblyPfaffian (assemblySkewFor ω (assemblyCombination T d)) ≠ 0 := by
  let F := frameColumns (cyclicPolynomial T)
    ((assemblyCombination T a).map MvPolynomial.C)
    ((assemblyCombination T d).map MvPolynomial.C)
  have hF (c : AssemblyVector) (ω : AssemblyMatrix) :
      F.map (MvPolynomial.eval (coordinates c ω)) =
        frameColumns (assemblyCombination T c) (assemblyCombination T a)
          (assemblyCombination T d) := by
    have hconst (B : AssemblyMatrix) :
        (B.map MvPolynomial.C).map (MvPolynomial.eval (coordinates c ω)) = B := by
      ext i j
      exact MvPolynomial.eval_C _
    dsimp only [F]
    rw [map_frameColumns, eval_cyclicPolynomial, hconst, hconst]
  have hinj₀ : Function.Injective (F.map (MvPolynomial.eval (coordinates c₀ ω₀))).mulVec := by
    rw [hF]
    exact (frameColumns_injective_iff _ _ _).mpr hli₀
  obtain ⟨q, hq₀, hq⟩ := exists_injective_open F (coordinates c₀ ω₀) hinj₀
  refine ⟨q * pfaffianPolynomial (assemblyCombination T d), ?_, ?_⟩
  · simpa only [evaluate, map_mul, eval_pfaffianPolynomial] using mul_ne_zero hq₀ hD₀
  · intro c ω hr
    have hr' : evaluate q c ω ≠ 0 ∧
        assemblyPfaffian (assemblySkewFor ω (assemblyCombination T d)) ≠ 0 := by
      simpa only [evaluate, map_mul, mul_ne_zero_iff, eval_pfaffianPolynomial] using hr
    refine ⟨(frameColumns_injective_iff _ _ _).mp ?_, hr'.2⟩
    rw [← hF]
    exact hq (coordinates c ω) hr'.1

/-- One good cyclic/symmetrizer point suffices for the general good test.
If the discriminant is nonzero anywhere on the complementary-frame open,
simple roots suffice. Otherwise the polynomial transverse radical and an
augmented restriction minor propagate the successful double-root test. -/
theorem assemblyGeneral_of_goodPfaffian (T : Tensor3 ℂ 4 4 4)
    (c₀ : AssemblyVector) (ω₀ : AssemblyMatrix)
    (hc₀ : AssemblyCyclicData T c₀ ω₀) (hgood : AssemblyGoodPfaffian T c₀ ω₀) :
    AssemblyGeneral T (AssemblyGoodPfaffian T) := by
  obtain ⟨a, d, hli₀, hR₀, hp₀, hD₀, hbranch⟩ := hgood
  obtain ⟨r, hr₀, hframe⟩ := frame_open_of_point T a d c₀ ω₀ hli₀ hD₀
  let Δ := discriminantPolynomial (assemblyCombination T a) (assemblyCombination T d)
  by_cases hΔ : ∃ c ω, AssemblyCyclicData T c ω ∧ evaluate (r * Δ) c ω ≠ 0
  · refine ⟨r * Δ, ?_, ?_⟩
    · simpa only [evaluate, coordinates] using hΔ
    · intro c ω hc hn
      have hn' : evaluate r c ω ≠ 0 ∧ evaluate Δ c ω ≠ 0 := by
        simpa only [evaluate, coordinates, map_mul, mul_ne_zero_iff] using hn
      obtain ⟨hli, hD⟩ := hframe c ω hn'.1
      have hdisc : assemblyPfaffianLinear (assemblySkewFor ω (assemblyCombination T a))
          (assemblySkewFor ω (assemblyCombination T d)) ^ 2 -
          4 * assemblyPfaffian (assemblySkewFor ω (assemblyCombination T a)) *
            assemblyPfaffian (assemblySkewFor ω (assemblyCombination T d)) ≠ 0 := by
        simpa only [Δ, eval_discriminantPolynomial] using hn'.2
      obtain ⟨b, e, hf, hr, hp, ht, hl⟩ :=
        simpleRoot_of_discriminant T c a d ω hc.2.1 hli hD hdisc
      exact ⟨b, e, hf, hr, hp, ht, Or.inl hl⟩
  · have hdisc (c : AssemblyVector) (ω : AssemblyMatrix)
        (hc : AssemblyCyclicData T c ω) (hr : evaluate r c ω ≠ 0) :
        assemblyPfaffianLinear (assemblySkewFor ω (assemblyCombination T a))
            (assemblySkewFor ω (assemblyCombination T d)) ^ 2 -
          4 * assemblyPfaffian (assemblySkewFor ω (assemblyCombination T a)) *
            assemblyPfaffian (assemblySkewFor ω (assemblyCombination T d)) = 0 := by
      have hz : evaluate Δ c ω = 0 := by
        by_contra hn
        apply hΔ
        refine ⟨c, ω, hc, ?_⟩
        simpa only [evaluate, map_mul] using mul_ne_zero hr hn
      simpa only [Δ, eval_discriminantPolynomial] using hz
    have hl₀ : assemblyPfaffianLinear (assemblySkewFor ω₀ (assemblyCombination T a))
        (assemblySkewFor ω₀ (assemblyCombination T d)) = 0 := by
      apply sq_eq_zero_iff.mp
      simpa only [hp₀, mul_zero, zero_mul, sub_zero] using hdisc c₀ ω₀ hc₀ hr₀
    refine general_good_of_double_root_open T r a d c₀ ω₀ hc₀ hr₀
      (fun c ω hc hr ↦ ⟨(hframe c ω hr).1, (hframe c ω hr).2, hdisc c ω hc hr⟩)
      hR₀ hp₀ hl₀ ?_
    rcases hbranch with hn | ⟨_, ht⟩
    · exact (hn hl₀).elim
    · exact ht

/-- Exact existential interface for the point-to-general reduction. -/
theorem assemblyGeneral_iff_exists_goodPfaffian (T : Tensor3 ℂ 4 4 4) :
    AssemblyGeneral T (AssemblyGoodPfaffian T) ↔
      ∃ c ω, AssemblyCyclicData T c ω ∧ AssemblyGoodPfaffian T c ω := by
  constructor
  · rintro ⟨q, ⟨c, ω, hc, hq⟩, h⟩
    exact ⟨c, ω, hc, h c ω hc hq⟩
  · rintro ⟨c, ω, hc, hg⟩
    exact assemblyGeneral_of_goodPfaffian T c ω hc hg

end Maxrank444.RootTestOpenness
