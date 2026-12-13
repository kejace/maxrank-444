module

public import Maxrank444.Closure.RankOneCollision

/-!
# Transport of the Step 1 coefficient witness

Recover the intrinsic parameters from an admissible frame. Normalized frames
for the same parameters differ only by a permutation, which preserves the
double coefficient. See §§2–3 of `docs/research/step2_c2c3_proof.md`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444

open scoped BigOperators
open Step2Closure

namespace CoefficientWitnessTransport

/-- The Gram matrix recovers the unique vector with all four pairings equal to one. -/
theorem recover_normalization (ω : AssemblyMatrix) (R : AssemblyMatrixˣ)
    (d : AssemblyVector) (hGram : R.val.transpose * ω * R.val = Matrix.diagonal d)
    (hd : ∀ i, d i ≠ 0) :
    R.val.transpose.mulVec (ω.mulVec (R.val.mulVec (fun i ↦ (d i)⁻¹))) =
      fun _ ↦ 1 := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hGram]
  funext i
  rw [Matrix.mulVec_diagonal]
  exact mul_inv_cancel₀ (hd i)

/-- The normalization of the point gives intrinsic pairing exactly one. -/
theorem recovered_pairing (ω : AssemblyMatrix) (u : AssemblyVector)
    (R : AssemblyMatrixˣ) (p : AssemblyVector)
    (hnorm : R.val.transpose.mulVec (ω.mulVec u) = fun _ ↦ 1)
    (hω : ω.transpose = ω) (hp : AssemblyNormalizedPoint p) :
    u ⬝ᵥ ω.mulVec (R.val.mulVec p) = 1 := by
  have he : u ⬝ᵥ ω.mulVec (R.val.mulVec p) =
      (R.val.transpose.mulVec (ω.mulVec u)) ⬝ᵥ p := by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
      Matrix.dotProduct_mulVec u ω, ← Matrix.mulVec_transpose, hω]
  rw [he, hnorm]
  simpa [dotProduct] using hp.2

/-- A congruence kernel vector gives a vector in the original skew kernel. -/
theorem recover_kernel (ω A : AssemblyMatrix) (R : AssemblyMatrixˣ)
    (p : AssemblyVector) (hω : ω.transpose = ω)
    (hp : (assemblySkew (R.val.transpose * ω * A * R.val)).mulVec p = 0) :
    (assemblySkewFor ω A).mulVec (R.val.mulVec p) = 0 := by
  have hRt : IsUnit R.val.transpose := (Matrix.isUnit_iff_isUnit_det _).mpr
    (by simpa only [Matrix.det_transpose] using
      (Matrix.isUnit_iff_isUnit_det _).mp R.isUnit)
  apply Matrix.mulVec_injective_of_isUnit hRt
  rw [Matrix.mulVec_zero]
  simpa only [step2_skew_congruence ω A R.val hω,
    ← Matrix.mulVec_mulVec] using hp

/-- Every admissible coefficient witness belongs to the specified intrinsic kernel plane. -/
theorem recover_parameters (T : Tensor3 ℂ 4 4 4) (c a δ : AssemblyVector)
    (ω : AssemblyMatrix) (b : Fin 2 → AssemblyVector) (h : RootData T c a δ ω b)
    (R : AssemblyMatrixˣ) (d e p k : AssemblyVector)
    (hC2 : AssemblyC2Coordinates (assemblyCombination T c) ω R d e)
    (hp : AssemblyNormalizedPoint p)
    (hk : AssemblyKernelPair (R.val.transpose * ω * assemblyCombination T a * R.val) p k) :
    ∃ t : Parameters 2,
      Coordinates (assemblyCombination T c) ω (parameterU t) (parameterX b t) R d e p := by
  let u := R.val.mulVec (fun i ↦ (d i)⁻¹)
  have hnorm : R.val.transpose.mulVec (ω.mulVec u) = fun _ ↦ 1 :=
    recover_normalization ω R d hC2.1 hC2.2.2.1
  have hpair : u ⬝ᵥ ω.mulVec (R.val.mulVec p) = 1 :=
    recovered_pairing ω u R p hnorm h.cyclicData.2.1 hp
  obtain ⟨s, hs⟩ := h.spansKernel (R.val.mulVec p)
    (recover_kernel ω (assemblyCombination T a) R p h.cyclicData.2.1 hk.2.2.1)
  refine ⟨Sum.elim u s, hC2, hp, ?_, ?_, hnorm⟩
  · change u ⬝ᵥ ω.mulVec (vector b s) ≠ 0
    rw [hs, hpair]
    exact one_ne_zero
  · change R.val.mulVec p = (u ⬝ᵥ ω.mulVec (vector b s))⁻¹ • vector b s
    rw [hs, hpair, inv_one, one_smul]

/-- The normalized congruence is an eigenbasis of the intrinsic secular operator. -/
theorem normalized_eigenbasis (M ω : AssemblyMatrix) (u : AssemblyVector)
    (R : AssemblyMatrixˣ) (d e : AssemblyVector) (hdet : ω.det ≠ 0)
    (hC2 : AssemblyC2Coordinates M ω R d e)
    (hnorm : R.val.transpose.mulVec (ω.mulVec u) = fun _ ↦ 1) :
    secularMatrix M ω u * R.val =
      R.val * Matrix.diagonal (fun i ↦ e i / d i) := by
  have houter : R.val.transpose * ω * Matrix.vecMulVec u (ω.mulVec u) * R.val =
      assemblyOnes := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_transpose, hnorm]
    ext i j
    exact one_mul 1
  have hF : R.val.transpose * ω * secularMatrix M ω u * R.val =
      Matrix.diagonal e := by
    rw [secularMatrix, Matrix.mul_sub, Matrix.sub_mul, hC2.2.1, houter]
    abel
  have hdiag : Matrix.diagonal d * Matrix.diagonal (fun i ↦ e i / d i) =
      Matrix.diagonal e := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_div_cancel₀ (e i) (hC2.2.2.1 i)
  have hRt : IsUnit R.val.transpose := (Matrix.isUnit_iff_isUnit_det _).mpr
    (by simpa only [Matrix.det_transpose] using
      (Matrix.isUnit_iff_isUnit_det _).mp R.isUnit)
  apply (hRt.mul ((Matrix.isUnit_iff_isUnit_det ω).mpr
    (isUnit_iff_ne_zero.mpr hdet))).mul_left_cancel
  simpa only [← Matrix.mul_assoc, hC2.1, hdiag] using hF

/-- A transition between simple diagonal spectra, with column sums one, is a permutation. -/
theorem diagonal_transition (W : AssemblyMatrix) (μ ν : AssemblyVector)
    (hμ : Function.Injective μ) (hν : Function.Injective ν)
    (hinter : Matrix.diagonal μ * W = W * Matrix.diagonal ν)
    (hsum : ∀ j, ∑ i, W i j = 1) :
    ∃ π : Equiv.Perm (Fin 4), ∀ i j, W i j = if i = π j then 1 else 0 := by
  classical
  have hvalue (i j : Fin 4) (hij : W i j ≠ 0) : μ i = ν j := by
    have he := congrFun (congrFun hinter i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at he
    exact mul_right_cancel₀ hij (by simpa only [mul_comm] using he)
  have hex (j : Fin 4) : ∃ i, W i j ≠ 0 := by
    by_contra hn
    push Not at hn
    have he := hsum j
    simp only [hn, Finset.sum_const_zero] at he
    exact zero_ne_one he
  choose g hg using hex
  have hgInjective : Function.Injective g := by
    intro j l he
    apply hν
    rw [← hvalue (g j) j (hg j), ← hvalue (g l) l (hg l), he]
  let π : Equiv.Perm (Fin 4) := Equiv.ofBijective g
    ⟨hgInjective, (Finite.injective_iff_surjective).mp hgInjective⟩
  have hoff (i j : Fin 4) (hi : i ≠ g j) : W i j = 0 := by
    by_contra hn
    exact hi (hμ ((hvalue i j hn).trans (hvalue (g j) j (hg j)).symm))
  have hone (j : Fin 4) : W (g j) j = 1 := by
    rw [← hsum j]
    exact (Finset.sum_eq_single (g j) (fun i _ hi ↦ hoff i j hi)
      (fun hn ↦ False.elim (hn (Finset.mem_univ _)))).symm
  refine ⟨π, fun i j ↦ ?_⟩
  change W i j = if i = g j then 1 else 0
  split_ifs with hi
  · simpa only [hi] using hone j
  · exact hoff i j hi

/-- With the column normalization imposed, two resolvent frames only permute columns. -/
theorem normalized_frames_permute (M ω : AssemblyMatrix) (u x : AssemblyVector)
    (R S : AssemblyMatrixˣ) (d e d' e' p p' : AssemblyVector) (hdet : ω.det ≠ 0)
    (hR : Coordinates M ω u x R d e p) (hS : Coordinates M ω u x S d' e' p') :
    ∃ π : Equiv.Perm (Fin 4), S.val = R.val.submatrix id π ∧ p' = p ∘ π := by
  let W : AssemblyMatrix := R.inv * S.val
  have hRW : R.val * W = S.val := by
    change R.val * (R.inv * S.val) = S.val
    rw [← Matrix.mul_assoc, R.val_inv, Matrix.one_mul]
  have hFR := normalized_eigenbasis M ω u R d e hdet hR.1 hR.2.2.2.2
  have hFS := normalized_eigenbasis M ω u S d' e' hdet hS.1 hS.2.2.2.2
  have hinter : Matrix.diagonal (fun i ↦ e i / d i) * W =
      W * Matrix.diagonal (fun i ↦ e' i / d' i) := by
    apply R.isUnit.mul_left_cancel
    calc
      R.val * (Matrix.diagonal (fun i ↦ e i / d i) * W) =
          (secularMatrix M ω u * R.val) * W := by rw [← Matrix.mul_assoc, ← hFR]
      _ = secularMatrix M ω u * S.val := by rw [Matrix.mul_assoc, hRW]
      _ = R.val * (W * Matrix.diagonal (fun i ↦ e' i / d' i)) := by
        rw [hFS, ← Matrix.mul_assoc, hRW]
  have hnormW : W.transpose.mulVec (fun _ ↦ 1) = fun _ ↦ 1 := by
    calc
      _ = W.transpose.mulVec (R.val.transpose.mulVec (ω.mulVec u)) := by
        rw [hR.2.2.2.2]
      _ = (R.val * W).transpose.mulVec (ω.mulVec u) := by
        conv_rhs => rw [Matrix.transpose_mul]
        exact Matrix.mulVec_mulVec _ _ _
      _ = _ := by rw [hRW]; exact hS.2.2.2.2
  obtain ⟨π, hπ⟩ := diagonal_transition W _ _ hR.1.2.2.2.1 hS.1.2.2.2.1 hinter
    (fun j ↦ by simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one]
      using congrFun hnormW j)
  have hSval : S.val = R.val.submatrix id π := by
    rw [← hRW]
    ext i j
    simp [Matrix.mul_apply, hπ]
  refine ⟨π, hSval, ?_⟩
  have himage : S.val.mulVec (p ∘ π) = R.val.mulVec p := by
    rw [hSval, Matrix.submatrix_mulVec_equiv]
    simp [Function.comp_def]
  apply Matrix.mulVec_injective_of_isUnit S.isUnit
  rw [himage, hS.2.2.2.1, hR.2.2.2.1]

/-- Simultaneous permutation of matrix indices commutes with its action on vectors. -/
theorem permuted_mulVec (A : AssemblyMatrix) (p : AssemblyVector)
    (π : Equiv.Perm (Fin 4)) :
    (A.submatrix π π).mulVec (p ∘ π) = (A.mulVec p) ∘ π := by
  rw [Matrix.submatrix_mulVec_equiv]
  simp [Function.comp_def]

theorem permuted_vecMul (A : AssemblyMatrix) (p : AssemblyVector)
    (π : Equiv.Perm (Fin 4)) :
    Matrix.vecMul (p ∘ π) (A.submatrix π π) = (Matrix.vecMul p A) ∘ π := by
  rw [Matrix.submatrix_vecMul_equiv]
  simp [Function.comp_def]

theorem permuted_skew (A : AssemblyMatrix) (π : Equiv.Perm (Fin 4)) :
    assemblySkew (A.submatrix π π) = (assemblySkew A).submatrix π π := rfl

/-- The diagonal subtraction defining the residual is compatible with permutations. -/
theorem permuted_residual (A : AssemblyMatrix) (p : AssemblyVector)
    (π : Equiv.Perm (Fin 4)) :
    assemblyResidual (A.submatrix π π) (p ∘ π) =
      (assemblyResidual A p).submatrix π π := by
  unfold assemblyResidual
  rw [permuted_vecMul]
  change A.submatrix π π - Matrix.diagonal (fun i ↦ (Matrix.vecMul p A) (π i) / p (π i)) =
    A.submatrix π π - (Matrix.diagonal (fun i ↦ (Matrix.vecMul p A) i / p i)).submatrix π π
  rw [Matrix.submatrix_diagonal_equiv]
  rfl

/-- The coefficient itself, including its sign, is unchanged by a frame permutation. -/
theorem permuted_doubleCoefficient (A D : AssemblyMatrix) (p k : AssemblyVector)
    (π : Equiv.Perm (Fin 4)) :
    assemblyDoubleCoefficient (A.submatrix π π) (D.submatrix π π) (p ∘ π) (k ∘ π) =
      assemblyDoubleCoefficient A D p k := by
  unfold assemblyDoubleCoefficient
  rw [permuted_residual, permuted_skew, ← Matrix.submatrix_diagonal_equiv p π,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, permuted_mulVec]
  exact comp_equiv_dotProduct_comp_equiv k _ π

theorem skew_transpose (A : AssemblyMatrix) :
    (assemblySkew A).transpose = -assemblySkew A := by
  simp only [assemblySkew, Matrix.transpose_sub, Matrix.transpose_transpose]
  abel

/-- The square suffices to transport vanishing of the Pfaffian without a sign choice. -/
theorem permuted_pfaffian_sq (S : AssemblyMatrix) (π : Equiv.Perm (Fin 4))
    (hS : S.transpose = -S) :
    assemblyPfaffian (S.submatrix π π) ^ 2 = assemblyPfaffian S ^ 2 := by
  have hperm : (S.submatrix π π).transpose = -(S.submatrix π π) := by
    rw [Matrix.transpose_submatrix, hS]
    rfl
  calc
    _ = (S.submatrix π π).det :=
      (UpperBound.Step1Pfaffian.det_eq_pf4_sq _ hperm).symm
    _ = S.det := Matrix.det_submatrix_equiv_self π S
    _ = _ := UpperBound.Step1Pfaffian.det_eq_pf4_sq S hS

/-- Both kernel vectors and their independence survive the same permutation. -/
theorem permuted_kernelPair (A : AssemblyMatrix) (p k : AssemblyVector)
    (π : Equiv.Perm (Fin 4)) (hk : AssemblyKernelPair A p k) :
    AssemblyKernelPair (A.submatrix π π) (p ∘ π) (k ∘ π) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [permuted_skew, Matrix.rank_submatrix]
    exact hk.1
  · apply sq_eq_zero_iff.mp
    rw [permuted_skew, permuted_pfaffian_sq _ π (skew_transpose A), hk.2.1]
    exact zero_pow two_ne_zero
  · rw [permuted_skew, permuted_mulVec, hk.2.2.1]
    rfl
  · rw [permuted_skew, permuted_mulVec, hk.2.2.2.1]
    rfl
  · have hlin := hk.2.2.2.2.map' (LinearEquiv.funCongrLeft ℂ ℂ π).toLinearMap
      (LinearEquiv.ker _)
    convert hlin using 1
    ext i j
    fin_cases i <;> rfl

/-- Permuting the columns of a frame permutes the two indices of a congruence. -/
theorem permuted_congruence (ω A R : AssemblyMatrix) (π : Equiv.Perm (Fin 4)) :
    (R.submatrix id π).transpose * ω * A * R.submatrix id π =
      (R.transpose * ω * A * R).submatrix π π := rfl

/-- The transverse Pfaffian stays nonzero in every invertible frame. -/
theorem transverse_congruence (ω D : AssemblyMatrix) (R : AssemblyMatrixˣ)
    (hω : ω.transpose = ω) (hD : assemblyPfaffian (assemblySkewFor ω D) ≠ 0) :
    assemblyPfaffian (assemblySkew (R.val.transpose * ω * D * R.val)) ≠ 0 := by
  have hskew : (assemblySkewFor ω D).transpose = -assemblySkewFor ω D := by
    simp [assemblySkewFor, Matrix.transpose_mul, hω]
  have hR : R.val.det ≠ 0 := Matrix.det_ne_zero_of_left_inverse R.inv_val
  have hsquare := step2_pfaffian_congruence_sq (assemblySkewFor ω D) R.val hskew
  rw [step2_skew_congruence ω D R.val hω]
  intro hz
  apply mul_ne_zero (pow_ne_zero 2 hR) (pow_ne_zero 2 hD)
  rw [← hsquare, hz, zero_pow two_ne_zero]

/-- A successful witness works in every normalized frame over its recovered parameters. -/
theorem coefficient_at_of_witness (M ω A D : AssemblyMatrix) (u x : AssemblyVector)
    (R : AssemblyMatrixˣ) (d e p k : AssemblyVector)
    (hω : ω.transpose = ω) (hdet : ω.det ≠ 0)
    (htrans : assemblyPfaffian (assemblySkewFor ω D) ≠ 0)
    (hR : Coordinates M ω u x R d e p)
    (hk : AssemblyKernelPair (R.val.transpose * ω * A * R.val) p k)
    (hcoef : assemblyDoubleCoefficient (R.val.transpose * ω * A * R.val)
      (R.val.transpose * ω * D * R.val) p k ≠ 0) :
    CoefficientAt M ω A D u x := by
  classical
  intro S d' e' p' hS
  obtain ⟨π, hSval, hp'⟩ := normalized_frames_permute M ω u x R S d e d' e' p p'
    hdet hR hS
  have hA : S.val.transpose * ω * A * S.val =
      (R.val.transpose * ω * A * R.val).submatrix π π := by
    rw [hSval]
    exact permuted_congruence ω A R.val π
  have hD : S.val.transpose * ω * D * S.val =
      (R.val.transpose * ω * D * R.val).submatrix π π := by
    rw [hSval]
    exact permuted_congruence ω D R.val π
  have hpair : AssemblyKernelPair (S.val.transpose * ω * A * S.val) p' (k ∘ π) := by
    rw [hA, hp']
    exact permuted_kernelPair _ p k π hk
  have hcoef' : assemblyDoubleCoefficient (S.val.transpose * ω * A * S.val)
      (S.val.transpose * ω * D * S.val) p' (k ∘ π) ≠ 0 := by
    rw [hA, hD, hp', permuted_doubleCoefficient]
    exact hcoef
  refine ⟨k ∘ π, hpair, transverse_congruence ω D S hω htrans, ?_⟩
  by_cases hl : assemblyPfaffianLinear (assemblySkew (S.val.transpose * ω * A * S.val))
      (assemblySkew (S.val.transpose * ω * D * S.val)) = 0
  · exact Or.inr ⟨hl, hcoef'⟩
  · exact Or.inl hl

end CoefficientWitnessTransport

/-- Recover intrinsic parameters from Step 1's witness and transport to every
normalized resolvent frame. No genericity or additional gap hypothesis is used. -/
theorem gap_step2CoefficientWitnessTransport : Gap_Step2CoefficientWitnessTransport := by
  intro T c a δ ω b h htest
  obtain ⟨R, d, e, p, k, hC2, hp, hk, hcoef⟩ := htest
  obtain ⟨t, ht⟩ := CoefficientWitnessTransport.recover_parameters
    T c a δ ω b h R d e p k hC2 hp hk
  refine ⟨t, ⟨R, d, e, p, ht⟩, ?_⟩
  exact CoefficientWitnessTransport.coefficient_at_of_witness
    (assemblyCombination T c) ω (assemblyCombination T a) (assemblyCombination T δ)
    (parameterU t) (parameterX b t) R d e p k h.cyclicData.2.1 h.cyclicData.2.2.1
    h.transverse ht hk hcoef

end Maxrank444
