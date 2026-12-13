module

public import Maxrank444.Closure.CoefficientExteriorReduction
public import Maxrank444.Closure.C2SpectralOpen

/-!
# Annihilator contraction in the coefficient lemma

The contraction identity is linear in the perturbing vector.  The principal
spectral open therefore suffices to test it, without a limiting argument or
an assumption that the quartic algebra is reduced.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step1Closure.CoefficientContraction

open scoped BigOperators Matrix
open Step2Closure CoefficientExteriorReduction
open UpperBound.Step1Pfaffian

/-- A polynomial vanishing on a nonempty principal open vanishes everywhere. -/
theorem polynomial_zero_on_open {σ : Type*} {P : (σ → ℂ) → Prop}
    (hP : PolynomialOpen P) (q : MvPolynomial σ ℂ)
    (hq : ∀ t, P t → MvPolynomial.eval t q = 0) : q = 0 := by
  classical
  obtain ⟨p, hp, hP⟩ := hP
  have hpq : p * q = 0 := by
    apply MvPolynomial.funext
    intro t
    by_cases ht : MvPolynomial.eval t p = 0
    · simp [ht]
    · simp [hq t (hP t ht)]
  exact (mul_eq_zero.mp hpq).resolve_left hp

/-- Density of the admissible perturbing vectors, in the form needed for
contraction. The family of tested vectors can be any nonzero linear family. -/
theorem linear_zero_of_spectral (M ω : AssemblyMatrix)
    (hcyc : AssemblyCyclic M) (hω : ω.transpose = ω) (hdet : ω.det ≠ 0)
    (hself : ω * M = M.transpose * ω) {n : ℕ} (b : Fin n → AssemblyVector)
    (hb : ∃ s, vector b s ≠ 0) (L : Module.Dual ℂ AssemblyVector)
    (hL : ∀ t : Parameters n,
      SpectralAt M ω (parameterU t) (parameterX b t) → L (parameterU t) = 0) :
    L = 0 := by
  classical
  let q : MvPolynomial (Fin 4 ⊕ Fin n) ℂ :=
    ∑ i : Fin 4, MvPolynomial.C (L (Pi.single i 1)) * MvPolynomial.X (Sum.inl i)
  have heval (t : Parameters n) : MvPolynomial.eval t q = L (parameterU t) := by
    simp only [q, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    conv_rhs => rw [pi_eq_sum_univ' (parameterU t)]
    simp [map_sum, parameterU, mul_comm]
  have hq : q = 0 := polynomial_zero_on_open
    (gap_step2C2SpectralOpen M ω hcyc hω hdet hself n b hb) q
    (fun t ht ↦ (heval t).trans (hL t ht))
  apply LinearMap.ext
  intro u
  have he := heval (Sum.elim u 0)
  simpa [hq, parameterU] using he.symm

/-- Rescaling the tested vector cannot create a spectral chart that was
absent for the original vector. -/
theorem spectralAt_of_smul_right (M ω : AssemblyMatrix) (u x : AssemblyVector)
    (a : ℂ) (h : SpectralAt M ω u (a • x)) : SpectralAt M ω u x := by
  have hk : krylov (secularMatrix M ω u) (a • x) =
      a • krylov (secularMatrix M ω u) x := by
    ext i j
    simp [krylov, Matrix.mulVec_smul]
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, ?_⟩
  · intro hz
    apply h.2.2.2.1
    rw [hk, Matrix.det_smul, hz, mul_zero]
  · intro hz
    apply h.2.2.2.2
    simp [Matrix.mulVec_smul, dotProduct_smul, hz]

/-- The perturbing vector is dense even with the nonzero vector of the plane
fixed in advance. -/
theorem linear_zero_of_spectral_fixed (M ω : AssemblyMatrix)
    (hcyc : AssemblyCyclic M) (hω : ω.transpose = ω) (hdet : ω.det ≠ 0)
    (hself : ω * M = M.transpose * ω) (x : AssemblyVector) (hx : x ≠ 0)
    (L : Module.Dual ℂ AssemblyVector)
    (hL : ∀ u, SpectralAt M ω u x → L u = 0) : L = 0 := by
  apply linear_zero_of_spectral M ω hcyc hω hdet hself (fun _ : Fin 1 ↦ x)
    ⟨fun _ ↦ 1, by simpa [vector] using hx⟩ L
  intro t ht
  apply hL
  apply spectralAt_of_smul_right M ω _ x (t (Sum.inr 0))
  simpa [parameterX, vector] using ht

/-- The diagonal form of identity (8). The diagonal spectral terms cancel
because the exterior tensor is skew. No division by a spectral difference
occurs in this calculation. -/
theorem frame_boundary_diagonal (C Q : AssemblyMatrix) (d e : AssemblyVector)
    (hC : Matrix.diagonal d * C = Matrix.diagonal e + assemblyOnes)
    (hQ : Q.transpose = -Q) (i : Fin 4) :
    d i * (C * Q - Q * C.transpose) i i = 2 * ∑ j, Q j i := by
  have hskew (j k : Fin 4) : Q k j = -Q j k :=
    congrFun (congrFun hQ j) k
  have hzero : Q i i = 0 := CharZero.eq_neg_self_iff.mp (hskew i i)
  have hentry (j : Fin 4) : d i * C i j = (Matrix.diagonal e) i j + 1 := by
    simpa [Matrix.diagonal_mul, assemblyOnes] using congrFun (congrFun hC i) j
  calc
    d i * (C * Q - Q * C.transpose) i i =
        ∑ j, 2 * (((Matrix.diagonal e) i j + 1) * Q j i) := by
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hskew i j, ← hentry j]
      ring
    _ = 2 * ∑ j, Q j i := by
      simp [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        Matrix.diagonal_apply, hzero]

/-- Combining (5) and (8) in a spectral frame gives the scalar contraction
of the exterior preimage. -/
theorem frame_coefficient_eq_contraction (C Q A : AssemblyMatrix)
    (d e p k : AssemblyVector) (Z : AssemblyMatrix)
    (hC : Matrix.diagonal d * C = Matrix.diagonal e + assemblyOnes)
    (hQ : Q.transpose = -Q)
    (hboundary : C * Q - Q * C.transpose =
      symmetricMatrix p (A.mulVec k) - symmetricMatrix k (A.mulVec p))
    (hp : ∀ i, p i ≠ 0)
    (hpk : (assemblySkew (Matrix.diagonal d * A)).mulVec p = 0)
    (hkk : (assemblySkew (Matrix.diagonal d * A)).mulVec k = 0) :
    bCoefficient (Matrix.diagonal d * A) Z p k =
      ∑ j, (Q.mulVec (Z.mulVec p)) j := by
  have hentry (i : Fin 4) :
      ((Matrix.diagonal d * A).mulVec k) i * p i -
        ((Matrix.diagonal d * A).mulVec p) i * k i = ∑ j, Q j i := by
    have hh := congrFun (congrFun hboundary i) i
    have hd := frame_boundary_diagonal C Q d e hC hQ i
    simp only [Matrix.sub_apply] at hd
    simp only [symmetricMatrix, Matrix.sub_apply, Matrix.add_apply,
      Matrix.vecMulVec_apply] at hh
    simp only [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
    linear_combination hd / 2 - d i * hh / 2
  rw [bCoefficient_sum _ _ _ _ hp,
    vecMul_eq_of_skew_kernel _ _ hpk, vecMul_eq_of_skew_kernel _ _ hkk]
  simp_rw [hentry]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_comm

/-- `CoefficientVanishes` tests every annihilating covector in each admissible
frame. A rank-one matrix realizes the desired value of `Zp`. -/
theorem coefficient_contraction_in_frame (M ω A : AssemblyMatrix)
    (K : Submodule ℂ AssemblyVector) (R : AssemblyMatrixˣ)
    (d e p k : AssemblyVector) (Q : AssemblyMatrix)
    (hω : ω.transpose = ω) (hR : AssemblyC2Coordinates M ω R d e)
    (hK : ∀ x ∈ K, (assemblySkewFor ω A).mulVec x = 0)
    (hb : CoefficientVanishes M ω A K)
    (hp : ∀ i, p i ≠ 0) (hpK : R.val.mulVec p ∈ K) (hkK : R.val.mulVec k ∈ K)
    (hQ : Q.transpose = -Q)
    (hboundary : (R.inv * M * R.val) * Q - Q * (R.inv * M * R.val).transpose =
      symmetricMatrix p ((R.inv * A * R.val).mulVec k) -
        symmetricMatrix k ((R.inv * A * R.val).mulVec p))
    (z : AssemblyVector) (hpz : p ⬝ᵥ z = 0) (hkz : k ⬝ᵥ z = 0) :
    ∑ j, (Q.mulVec z) j = 0 := by
  let B := R.val.transpose * ω * A * R.val
  have hB : Matrix.diagonal d * (R.inv * A * R.val) = B := by
    rw [← hR.1]
    simp only [B, Matrix.mul_assoc, ← Matrix.mul_assoc R.val R.inv,
      R.val_inv, Matrix.one_mul]
  have hC : Matrix.diagonal d * (R.inv * M * R.val) =
      Matrix.diagonal e + assemblyOnes := by
    rw [← hR.1]
    simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc R.val R.inv,
      R.val_inv, Matrix.one_mul] using hR.2.1
  have hker (v : AssemblyVector) (hv : R.val.mulVec v ∈ K) :
      (assemblySkew B).mulVec v = 0 := by
    rw [show assemblySkew B = R.val.transpose * assemblySkewFor ω A * R.val from
      skew_congruence ω A R.val hω]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hK _ hv, Matrix.mulVec_zero]
  let Z : AssemblyMatrix := Matrix.vecMulVec z (Pi.single 0 (p 0)⁻¹)
  have hZ : Z.mulVec p = z := by
    simp [Z, Matrix.vecMulVec_mulVec, single_dotProduct, hp 0]
  have hcoef : bCoefficient B Z p k = 0 :=
    hb R d e hR p k hp hpK hkK (hker p hpK) (hker k hkK) Z
      (by simpa only [hZ] using hpz) (by simpa only [hZ] using hkz)
  have he := frame_coefficient_eq_contraction (R.inv * M * R.val) Q
    (R.inv * A * R.val) d e p k Z hC hQ hboundary hp
    (by simpa only [hB] using hker p hpK)
    (by simpa only [hB] using hker k hkK)
  rw [hB, hZ] at he
  exact he.symm.trans hcoef

/-- Exterior boundary commutes with an arbitrary change of vector coordinates. -/
theorem boundary_frame (R : AssemblyMatrixˣ) (M P : AssemblyMatrix) :
    (R.inv * M * R.val) * (R.inv * P * R.inv.transpose) -
        (R.inv * P * R.inv.transpose) * (R.inv * M * R.val).transpose =
      R.inv * (M * P - P * M.transpose) * R.inv.transpose := by
  have ht : R.inv.transpose * R.val.transpose = 1 := by
    rw [← Matrix.transpose_mul, R.val_inv, Matrix.transpose_one]
  simp only [Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc R.val R.inv, R.val_inv,
    ← Matrix.mul_assoc R.inv.transpose R.val.transpose, ht, Matrix.one_mul]

/-- The symmetric tensor convention is compatible with congruence. -/
theorem symmetric_frame (U : AssemblyMatrix) (v w : AssemblyVector) :
    U * symmetricMatrix v w * U.transpose =
      symmetricMatrix (U.mulVec v) (U.mulVec w) := by
  simp only [symmetricMatrix, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

/-- Skewness is preserved by exterior coordinate transport. -/
theorem skew_frame (U P : AssemblyMatrix) (hP : P.transpose = -P) :
    (U * P * U.transpose).transpose = -(U * P * U.transpose) := by
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hP,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

/-- The scalar contraction in the original coordinates, at every admissible
perturbing vector. This is the contraction bridge from the coefficient test. -/
theorem coefficient_scalar_contraction (M ω A P : AssemblyMatrix)
    (K : Submodule ℂ AssemblyVector) (x y : AssemblyVector)
    (hω : ω.transpose = ω) (hdet : ω.det ≠ 0)
    (hself : ω * M = M.transpose * ω)
    (hK : ∀ v ∈ K, (assemblySkewFor ω A).mulVec v = 0)
    (hb : CoefficientVanishes M ω A K) (hx : x ∈ K) (hy : y ∈ K)
    (hP : P.transpose = -P)
    (hboundary : M * P - P * M.transpose =
      symmetricMatrix x (A.mulVec y) - symmetricMatrix y (A.mulVec x))
    (z : AssemblyVector) (hz : ∀ v ∈ K, z ⬝ᵥ v = 0)
    (u : AssemblyVector) (hu : SpectralAt M ω u x) :
    u ⬝ᵥ ω.mulVec (P.mulVec z) = 0 := by
  obtain ⟨R, d, e, p, hR⟩ := gap_step2C2ResolventFrame M ω hω hdet hself u x hu
  let a := R.inv.mulVec x
  let k := R.inv.mulVec y
  let Q := R.inv * P * R.inv.transpose
  let t := R.val.transpose.mulVec z
  have hRa : R.val.mulVec a = x := by
    simp only [a, Matrix.mulVec_mulVec, R.val_inv, Matrix.one_mulVec]
  have hRk : R.val.mulVec k = y := by
    simp only [k, Matrix.mulVec_mulVec, R.val_inv, Matrix.one_mulVec]
  have hpa : p = (u ⬝ᵥ ω.mulVec x)⁻¹ • a := by
    apply Matrix.mulVec_injective_of_isUnit R.isUnit
    rw [Matrix.mulVec_smul, hRa]
    exact hR.2.2.2.1
  have ha (i : Fin 4) : a i ≠ 0 := by
    intro hi
    apply hR.2.1.1 i
    simp only [hpa, Pi.smul_apply, hi, smul_zero]
  have hAp : (R.inv * A * R.val).mulVec a = R.inv.mulVec (A.mulVec x) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hRa]
  have hAk : (R.inv * A * R.val).mulVec k = R.inv.mulVec (A.mulVec y) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hRk]
  have hbound : (R.inv * M * R.val) * Q - Q * (R.inv * M * R.val).transpose =
      symmetricMatrix a ((R.inv * A * R.val).mulVec k) -
        symmetricMatrix k ((R.inv * A * R.val).mulVec a) := by
    rw [hAp, hAk]
    change (R.inv * M * R.val) * (R.inv * P * R.inv.transpose) -
      (R.inv * P * R.inv.transpose) * (R.inv * M * R.val).transpose = _
    rw [boundary_frame, hboundary, Matrix.mul_sub, Matrix.sub_mul,
      symmetric_frame, symmetric_frame]
  have hat : a ⬝ᵥ t = 0 := by
    rw [Matrix.dotProduct_transpose_mulVec, hRa]
    exact hz x hx
  have hkt : k ⬝ᵥ t = 0 := by
    rw [Matrix.dotProduct_transpose_mulVec, hRk]
    exact hz y hy
  have hc := coefficient_contraction_in_frame M ω A K R d e a k Q hω hR.1 hK hb
    ha (by simpa only [hRa] using hx) (by simpa only [hRk] using hy)
    (skew_frame R.inv P hP) hbound t hat hkt
  have ht : R.inv.transpose * R.val.transpose = 1 := by
    rw [← Matrix.transpose_mul, R.val_inv, Matrix.transpose_one]
  have hQt : Q.mulVec t = R.inv.mulVec (P.mulVec z) := by
    simp only [Q, t, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      ht, Matrix.mul_one]
  have he : (∑ j, (Q.mulVec t) j) = u ⬝ᵥ ω.mulVec (P.mulVec z) := by
    rw [hQt]
    rw [show (∑ j, (R.inv.mulVec (P.mulVec z)) j) =
      (fun _ ↦ (1 : ℂ)) ⬝ᵥ R.inv.mulVec (P.mulVec z) by simp [dotProduct]]
    rw [← hR.2.2.2.2, dotProduct_comm, Matrix.dotProduct_transpose_mulVec,
      Matrix.mulVec_mulVec, R.val_inv, Matrix.one_mulVec]
    rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec, hω]
  exact he.symm.trans hc

/-- The missing annihilator contraction: coefficient vanishing and an exact
exterior preimage force contraction by every covector annihilating the plane
to vanish. Density uses the already proved C2 principal spectral open. -/
theorem coefficient_annihilator_contraction (M ω A P : AssemblyMatrix)
    (K : Submodule ℂ AssemblyVector) (x y : AssemblyVector)
    (hcyc : AssemblyCyclic M) (hω : ω.transpose = ω) (hdet : ω.det ≠ 0)
    (hself : ω * M = M.transpose * ω)
    (hK : ∀ v ∈ K, (assemblySkewFor ω A).mulVec v = 0)
    (hb : CoefficientVanishes M ω A K) (hx : x ∈ K) (hx0 : x ≠ 0) (hy : y ∈ K)
    (hP : P.transpose = -P)
    (hboundary : M * P - P * M.transpose =
      symmetricMatrix x (A.mulVec y) - symmetricMatrix y (A.mulVec x))
    (f : Module.Dual ℂ AssemblyVector) (hf : f ∈ K.dualAnnihilator) :
    P.mulVec ((dotProductEquiv ℂ (Fin 4)).symm f) = 0 := by
  let z := (dotProductEquiv ℂ (Fin 4)).symm f
  have hz (v : AssemblyVector) (hv : v ∈ K) : z ⬝ᵥ v = 0 := by
    have he := LinearMap.congr_fun ((dotProductEquiv ℂ (Fin 4)).apply_symm_apply f) v
    exact he.trans ((Submodule.mem_dualAnnihilator f).mp hf v hv)
  have hL := linear_zero_of_spectral_fixed M ω hcyc hω hdet hself x hx0
    (dotProductEquiv ℂ (Fin 4) (ω.mulVec (P.mulVec z)))
    (fun u hu ↦ by
      change ω.mulVec (P.mulVec z) ⬝ᵥ u = 0
      rw [dotProduct_comm]
      exact coefficient_scalar_contraction M ω A P K x y hω hdet hself hK hb
        hx hy hP hboundary z hz u hu)
  have hv : ω.mulVec (P.mulVec z) = 0 := by
    apply (dotProductEquiv ℂ (Fin 4)).injective
    simpa only [map_zero] using hL
  apply Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det ω).mpr (isUnit_iff_ne_zero.mpr hdet))
  simpa only [Matrix.mulVec_zero] using hv

/-- The matrix unit of a vector-space equivalence, with its inverse explicit. -/
def vectorEquivUnit (E : AssemblyVector ≃ₗ[ℂ] AssemblyVector) : AssemblyMatrixˣ where
  val := LinearMap.toMatrix' E.toLinearMap
  inv := LinearMap.toMatrix' E.symm.toLinearMap
  val_inv := by
    apply Matrix.ext_of_mulVec_single
    intro j
    simp only [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, Matrix.one_mulVec]
  inv_val := by
    apply Matrix.ext_of_mulVec_single
    intro j
    simp only [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, Matrix.one_mulVec]

/-- Transport the exact cyclic exterior preimage to the original coordinates.
Only the already supplied product balance is used here. -/
theorem balanced_skew_preimage (M A : AssemblyMatrix) (K : Submodule ℂ AssemblyVector)
    (h : CyclicProductBalanced M A K) (x : AssemblyVector) (hx : x ∈ K)
    (y : AssemblyVector) (hy : y ∈ K) :
    ∃ P : AssemblyMatrix, P.transpose = -P ∧
      M * P - P * M.transpose =
        symmetricMatrix x (A.mulVec y) - symmetricMatrix y (A.mulVec x) := by
  open UpperBound.Step2Cyclic in
    obtain ⟨m, hm, hd, e, hM, q, hq, _⟩ :=
      cyclicProductBalanced_preimage M A K h x hx y hy
    let E := e.trans (coordinatesEquiv m hm hd)
    let U := vectorEquivUnit E
    have hU (v : AssemblyVector) : U.val.mulVec v = coordinates m hm (e v) :=
      LinearMap.toMatrix'_mulVec E.toLinearMap v
    have hMU : U.val * M = companion m * U.val := by
      apply Matrix.ext_of_mulVec_single
      intro j
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hU, hU]
      apply encode_injective m hm hd
      simp only [encode_coordinates m hm hd, companion_represents_Lz m hm hd,
        Lz, hM]
    have hMC : U.inv * companion m * U.val = M := by
      rw [Matrix.mul_assoc, ← hMU, ← Matrix.mul_assoc, U.inv_val, Matrix.one_mul]
    have hq' : companion m * exteriorMatrix q - exteriorMatrix q * (companion m).transpose =
        symmetricMatrix (U.val.mulVec x) (U.val.mulVec (A.mulVec y)) -
          symmetricMatrix (U.val.mulVec y) (U.val.mulVec (A.mulVec x)) := by
      rw [← exteriorBoundary_eq]
      simpa only [hU] using hq
    refine ⟨U.inv * exteriorMatrix q * U.inv.transpose,
      skew_frame U.inv (exteriorMatrix q) (exteriorMatrix_transpose q), ?_⟩
    rw [← hMC, boundary_frame, hq', Matrix.mul_sub, Matrix.sub_mul,
      symmetric_frame, symmetric_frame]
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc U.inv U.val,
      U.inv_val, Matrix.one_mul, Matrix.one_mulVec]

/-- Intrinsic support of a skew matrix whose annihilator contractions vanish. -/
theorem skew_matrix_supported_on_plane (K : Submodule ℂ AssemblyVector)
    (b : Module.Basis (Fin 2) ℂ K) (P : AssemblyMatrix) (hP : P.transpose = -P)
    (hkill : ∀ f ∈ K.dualAnnihilator,
      P.mulVec ((dotProductEquiv ℂ (Fin 4)).symm f) = 0) :
    ∃ β : ℂ, P = β •
      (Matrix.vecMulVec (b 0 : AssemblyVector) (b 1 : AssemblyVector) -
        Matrix.vecMulVec (b 1 : AssemblyVector) (b 0 : AssemblyVector)) := by
  let F : Module.Dual ℂ AssemblyVector →ₗ[ℂ] AssemblyVector :=
    (Matrix.toLin' P).comp (dotProductEquiv ℂ (Fin 4)).symm.toLinearMap
  have hskew (f g : Module.Dual ℂ AssemblyVector) : f (F g) = -g (F f) := by
    let v := (dotProductEquiv ℂ (Fin 4)).symm f
    let w := (dotProductEquiv ℂ (Fin 4)).symm g
    have hf : dotProductEquiv ℂ (Fin 4) v = f := LinearEquiv.apply_symm_apply _ f
    have hg : dotProductEquiv ℂ (Fin 4) w = g := LinearEquiv.apply_symm_apply _ g
    change f (P.mulVec w) = -g (P.mulVec v)
    rw [← hf, ← hg]
    change v ⬝ᵥ P.mulVec w = -(w ⬝ᵥ P.mulVec v)
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP,
      Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  obtain ⟨β, hβ⟩ := contraction_supported_on_plane K b F hskew hkill
  refine ⟨β, ?_⟩
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro z
  have he := hβ (dotProductEquiv ℂ (Fin 4) z)
  rw [← contractionMap_wedge] at he
  simpa [F, contractionMap, exteriorMatrix_wedge] using he

/-- The final exterior argument in arbitrary original coordinates. The scalar
obtained from the basis pair acts uniformly on the whole plane. -/
theorem planeRelation_of_contracted_skew_preimage (M A : AssemblyMatrix)
    (K : Submodule ℂ AssemblyVector) (b : Module.Basis (Fin 2) ℂ K)
    (P : AssemblyMatrix) (hP : P.transpose = -P)
    (hboundary : M * P - P * M.transpose =
      symmetricMatrix (b 0) (A.mulVec (b 1)) -
        symmetricMatrix (b 1) (A.mulVec (b 0)))
    (hkill : ∀ f ∈ K.dualAnnihilator,
      P.mulVec ((dotProductEquiv ℂ (Fin 4)).symm f) = 0) :
    PlaneSymmetricRelation M A K := by
  obtain ⟨β, hβ⟩ := skew_matrix_supported_on_plane K b P hP hkill
  have hwedge (v w : AssemblyVector) :
      M * (Matrix.vecMulVec v w - Matrix.vecMulVec w v) -
          (Matrix.vecMulVec v w - Matrix.vecMulVec w v) * M.transpose =
        symmetricMatrix (M.mulVec v) w - symmetricMatrix v (M.mulVec w) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_vecMulVec,
      Matrix.vecMulVec_mul, Matrix.vecMul_transpose, symmetricMatrix]
    abel
  rw [hβ, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, hwedge] at hboundary
  have heq : symmetricMatrix (b 0) ((A - (-β) • M).mulVec (b 1)) =
      symmetricMatrix (b 1) ((A - (-β) • M).mulVec (b 0)) := by
    ext i j
    have he := congrArg (fun H : AssemblyMatrix ↦ H i j) hboundary
    simp only [symmetricMatrix, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] at he ⊢
    linear_combination -he
  obtain ⟨f, hf⟩ := (b.coord 0).exists_extend
  obtain ⟨g, hg⟩ := (b.coord 1).exists_extend
  have hfp : f (b 0) = 1 := by simpa using LinearMap.congr_fun hf (b 0)
  have hfk : f (b 1) = 0 := by simpa using LinearMap.congr_fun hf (b 1)
  have hgp : g (b 0) = 0 := by simpa using LinearMap.congr_fun hg (b 0)
  have hgk : g (b 1) = 1 := by simpa using LinearMap.congr_fun hg (b 1)
  obtain ⟨α, hu, hv⟩ := scalar_pair_of_symmetricRelation (b 0) (b 1) _ _
    f g hfp hfk hgp hgk (symmetricRelation_of_matrix_eq _ _ _ _ heq)
  have hlin : (Matrix.toLin' (A - (-β) • M)).comp K.subtype = α • K.subtype := by
    apply b.ext
    intro i
    fin_cases i
    · exact hv
    · exact hu
  refine ⟨-β, fun x hx y hy f' g' ↦ ?_⟩
  have hxD : (A - (-β) • M).mulVec x = α • x := LinearMap.congr_fun hlin ⟨x, hx⟩
  have hyD : (A - (-β) • M).mulVec y = α • y := LinearMap.congr_fun hlin ⟨y, hy⟩
  rw [hxD, hyD]
  simp only [map_smul, smul_eq_mul]
  ring

/-- The exterior half of the coefficient elimination, with no remaining gap
hypotheses. The product-balance premise is exactly the one in the target. -/
theorem gap_coefficientExteriorReduction : Gap_CoefficientExteriorReduction := by
  intro M ω A K hcyc hω hdet hself hdim hK hb hbal
  let b := Module.finBasisOfFinrankEq ℂ K hdim
  have hx0 : (b 0 : AssemblyVector) ≠ 0 := by
    intro hz
    exact b.ne_zero 0 (Subtype.ext hz)
  obtain ⟨P, hP, hboundary⟩ := balanced_skew_preimage M A K hbal
    (b 0) (b 0).property (b 1) (b 1).property
  apply planeRelation_of_contracted_skew_preimage M A K b P hP hboundary
  intro f hf
  exact coefficient_annihilator_contraction M ω A P K (b 0) (b 1)
    hcyc hω hdet hself hK hb (b 0).property hx0 (b 1).property hP hboundary f hf

end Maxrank444.Step1Closure.CoefficientContraction
