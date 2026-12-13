module

public import Maxrank444.Main
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.LaurentSeries

/-!
# Exact rank-one absorption

Algebraic recovery and finite specialization in §6.2 of
`docs/research/step3_final_closure.md`. The residuals and the normalization are those
of `Maxrank444.Main`. Only the simple and double formal lifting problems remain as gaps.
-/

@[expose] public section

noncomputable section

namespace Maxrank444

open scoped BigOperators

/-- Diagonal subtraction gives the prescribed left kernel. -/
theorem assemblyResidual_vecMul (A : AssemblyMatrix) (p : AssemblyVector)
    (hp : ∀ i, p i ≠ 0) : Matrix.vecMul p (assemblyResidual A p) = 0 := by
  ext i
  simp only [assemblyResidual, Matrix.vecMul_sub, Pi.sub_apply, Matrix.vecMul_diagonal,
    Pi.zero_apply]
  field_simp [hp i]
  ring

/-- The same subtraction turns the right action on `p` into the skew action. -/
theorem assemblyResidual_mulVec (A : AssemblyMatrix) (p : AssemblyVector)
    (hp : ∀ i, p i ≠ 0) :
    (assemblyResidual A p).mulVec p = (assemblySkew A).mulVec p := by
  ext i
  simp only [assemblyResidual, assemblySkew, Matrix.sub_mulVec, Pi.sub_apply,
    Matrix.mulVec_diagonal, Matrix.mulVec_transpose]
  field_simp [hp i]

/-- Both kernel identities for `H` use the affine normalization. -/
theorem assemblyH_kernels (p : AssemblyVector) (hp : AssemblyNormalizedPoint p) :
    Matrix.vecMul p (assemblyH p) = 0 ∧ (assemblyH p).mulVec p = 0 := by
  constructor
  · ext i
    simp only [assemblyH, Matrix.vecMul_sub, Pi.sub_apply, Matrix.vecMul_diagonal]
    simp [Matrix.vecMul, dotProduct, assemblyOnes, hp.1 i, hp.2]
  · ext i
    simp only [assemblyH, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal]
    simp [Matrix.mulVec, dotProduct, assemblyOnes, hp.1 i, hp.2]

/-- The two residual slices in (11). -/
def absorptionL₁ (A D : AssemblyMatrix) (p : AssemblyVector) (η : ℂ) : AssemblyMatrix :=
  assemblyResidual A p - η • assemblyResidual D p

def absorptionL₂ (D : AssemblyMatrix) (p : AssemblyVector) (ε : ℂ) : AssemblyMatrix :=
  assemblyH p + ε • assemblyResidual D p

/-- Equation (11), before imposing the spectral open conditions. -/
def AbsorptionEquations (A D : AssemblyMatrix) (p z : AssemblyVector) (η ε : ℂ) : Prop :=
  AssemblyNormalizedPoint p ∧
    (1 + ε • (Matrix.diagonal p * assemblyResidual D p)).mulVec z =
      ε • (Matrix.diagonal p * assemblySkew D).mulVec p ∧
    (assemblySkew A - η • assemblySkew D).mulVec p -
      (absorptionL₁ A D p η).mulVec z = 0

/-- The middle equation forces the required zero coordinate sum. -/
theorem absorption_sum_z (A D : AssemblyMatrix) (p z : AssemblyVector) (η ε : ℂ)
    (h : AbsorptionEquations A D p z η ε) : ∑ i, z i = 0 := by
  have hn (v : AssemblyVector) : p ⬝ᵥ (assemblyResidual D p).mulVec v = 0 := by
    rw [Matrix.dotProduct_mulVec, assemblyResidual_vecMul D p h.1.1]
    simp
  have hs : p ⬝ᵥ (assemblySkew D).mulVec p = 0 := by
    rw [← assemblyResidual_mulVec D p h.1.1]
    exact hn p
  have heq := congrArg (fun v : AssemblyVector ↦ ∑ i, v i) h.2.1
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec_diagonal, Finset.sum_add_distrib, ← Finset.mul_sum] at heq
  change (∑ i, z i) + ε * (p ⬝ᵥ (assemblyResidual D p).mulVec z) =
    ε * (p ⬝ᵥ (assemblySkew D).mulVec p) at heq
  simpa [hn, hs] using heq

/-- Equation (11) gives both common kernels and the displayed identity `L₁(p-z)=G`. -/
theorem absorption_kernels (A D : AssemblyMatrix) (p z : AssemblyVector) (η ε : ℂ)
    (h : AbsorptionEquations A D p z η ε) :
    Matrix.vecMul p (absorptionL₁ A D p η) = 0 ∧
      Matrix.vecMul p (absorptionL₂ D p ε) = 0 ∧
      (absorptionL₁ A D p η).mulVec (p - z) = 0 ∧
      (absorptionL₂ D p ε).mulVec (p - z) = 0 := by
  have hH := assemblyH_kernels p h.1
  have hz := absorption_sum_z A D p z η ε h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [absorptionL₁, Matrix.vecMul_sub, Matrix.vecMul_smul,
      assemblyResidual_vecMul _ p h.1.1]
  · simp [absorptionL₂, Matrix.vecMul_add, Matrix.vecMul_smul, hH.1,
      assemblyResidual_vecMul D p h.1.1]
  · have hid : (absorptionL₁ A D p η).mulVec (p - z) =
        (assemblySkew A - η • assemblySkew D).mulVec p -
          (absorptionL₁ A D p η).mulVec z := by
      rw [Matrix.mulVec_sub]
      simp only [absorptionL₁, Matrix.sub_mulVec, Matrix.smul_mulVec,
        assemblyResidual_mulVec _ p h.1.1]
    exact hid.trans h.2.2
  · have hHz : (assemblyH p).mulVec z = fun i ↦ z i / p i := by
      ext i
      simp only [assemblyH, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal]
      simp [assemblyOnes, Matrix.mulVec, dotProduct, hz, div_eq_mul_inv, mul_comm]
    rw [absorptionL₂, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub,
      hH.2, hHz, zero_sub, Matrix.mulVec_sub, assemblyResidual_mulVec D p h.1.1]
    ext i
    have hm := congrFun h.2.1 i
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at hm
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply,
      smul_eq_mul]
    field_simp [h.1.1 i]
    linear_combination -hm

/-- The lift from the first three coordinates to `ker pᵀ`. -/
def absorptionU (p : AssemblyVector) : Matrix (Fin 4) (Fin 3) ℂ :=
  fun i j ↦ if i = 3 then -(p j.castSucc / p 3) else if i = j.castSucc then 1 else 0

/-- Projection along `p-z` onto the coordinate-sum-zero hyperplane. -/
def absorptionProjection (p z : AssemblyVector) : AssemblyMatrix :=
  (1 : AssemblyMatrix) - Matrix.of (fun i _ ↦ p i - z i)

def absorptionQ (p z : AssemblyVector) : Matrix (Fin 3) (Fin 4) ℂ :=
  assemblyP * absorptionProjection p z

/-- Recover any matrix with the two specified kernels from its three-dimensional quotient. -/
theorem absorption_factor (L : AssemblyMatrix) (p z : AssemblyVector)
    (hp : p 3 ≠ 0) (hs : ∑ i, (p i - z i) = 1)
    (hl : Matrix.vecMul p L = 0) (hr : L.mulVec (p - z) = 0) :
    L = absorptionU p * (assemblyP * L * assemblyE) * absorptionQ p z := by
  have hu : absorptionU p * assemblyP * L = L := by
    ext i j
    have hk := congrFun hl j
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at hk
    fin_cases i <;>
      simp [absorptionU, assemblyP, Matrix.mul_apply, Fin.sum_univ_succ]
    field_simp [hp]
    linear_combination -hk
  have he : assemblyE * assemblyP * absorptionProjection p z =
      absorptionProjection p z := by
    ext i j
    have hs' := hs
    simp [Fin.sum_univ_succ] at hs'
    fin_cases i <;>
      simp [assemblyE, assemblyP, absorptionProjection, Matrix.mul_apply,
        Matrix.one_apply, Fin.sum_univ_succ]
    fin_cases j <;> norm_num <;> linear_combination hs'
  have hL : L * absorptionProjection p z = L := by
    rw [absorptionProjection, Matrix.mul_sub, Matrix.mul_one]
    suffices L * Matrix.of (fun i _ ↦ p i - z i) = 0 by rw [this, sub_zero]
    ext i j
    exact congrFun hr i
  symm
  calc
    absorptionU p * (assemblyP * L * assemblyE) * absorptionQ p z =
        (absorptionU p * assemblyP * L) *
          (assemblyE * assemblyP * absorptionProjection p z) := by
      simp only [absorptionQ, Matrix.mul_assoc]
    _ = L := by rw [hu, he, hL]

/-- A simple complex spectrum supplies an exact eigenbasis on the quotient. -/
theorem absorption_eigenbasis (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.charpoly.Separable) :
    ∃ (S : (Matrix (Fin 3) (Fin 3) ℂ)ˣ) (d : Fin 3 → ℂ),
      A = S.val * Matrix.diagonal d * S.inv := by
  classical
  have hc : Fintype.card (A.charpoly.rootSet ℂ) = Fintype.card (Fin 3) := by
    rw [Polynomial.card_rootSet_eq_natDegree hA (IsAlgClosed.splits _)]
    simp
  let e : Fin 3 ≃ A.charpoly.rootSet ℂ := (Fintype.equivOfCardEq hc).symm
  let d : Fin 3 → ℂ := fun i ↦ (e i).val
  have hd : Function.Injective d := Subtype.val_injective.comp e.injective
  have he (i : Fin 3) : Module.End.HasEigenvalue A.toLin' (d i) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    simpa [d, Polynomial.IsRoot, Polynomial.aeval_def] using
      Polynomial.aeval_eq_zero_of_mem_rootSet (e i).property
  choose v hv using fun i ↦ (he i).exists_hasEigenvector
  let b := basisOfPiSpaceOfLinearIndependent
    (Module.End.eigenvectors_linearIndependent' A.toLin' d hd v hv)
  let b₀ := Pi.basisFun ℂ (Fin 3)
  let S := b₀.toMatrix b
  let V := b.toMatrix b₀
  have hSV : S * V = 1 := b₀.toMatrix_mul_toMatrix_flip b
  have hVS : V * S = 1 := b.toMatrix_mul_toMatrix_flip b₀
  refine ⟨⟨S, V, hSV, hVS⟩, d, ?_⟩
  change A = S * Matrix.diagonal d * V
  have hAS : A * S = S * Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal]
    have hij := congrFun (hv j).apply_eq_smul i
    simpa [S, b₀, b, Module.Basis.toMatrix_apply, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm] using hij
  calc
    A = A * (S * V) := by rw [hSV, Matrix.mul_one]
    _ = S * Matrix.diagonal d * V := by rw [← Matrix.mul_assoc, hAS]

def absorptionC₁ (A D : AssemblyMatrix) (p : AssemblyVector) (η : ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ := assemblyP * absorptionL₁ A D p η * assemblyE

def absorptionC₂ (D : AssemblyMatrix) (p : AssemblyVector) (ε : ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ := assemblyP * absorptionL₂ D p ε * assemblyE

/-- The three common factors are exactly `U_p C₂ S` and `S⁻¹ Q_z`. -/
theorem absorption_pair_factors (A D : AssemblyMatrix) (p z : AssemblyVector) (η ε : ℂ)
    (h : AbsorptionEquations A D p z η ε)
    (hC : (absorptionC₂ D p ε).det ≠ 0)
    (S : (Matrix (Fin 3) (Fin 3) ℂ)ˣ) (d : Fin 3 → ℂ)
    (hd : (absorptionC₂ D p ε)⁻¹ * absorptionC₁ A D p η =
      S.val * Matrix.diagonal d * S.inv) :
    let X := absorptionU p * absorptionC₂ D p ε * S.val
    let Y := S.inv * absorptionQ p z
    absorptionL₁ A D p η = X * Matrix.diagonal d * Y ∧
      absorptionL₂ D p ε = X * Matrix.diagonal (fun _ : Fin 3 ↦ (1 : ℂ)) * Y := by
  have hk := absorption_kernels A D p z η ε h
  have hs : ∑ i, (p i - z i) = 1 := by
    rw [Finset.sum_sub_distrib, h.1.2, absorption_sum_z A D p z η ε h, sub_zero]
  have h₁ := absorption_factor (absorptionL₁ A D p η) p z (h.1.1 3) hs hk.1 hk.2.2.1
  have h₂ := absorption_factor (absorptionL₂ D p ε) p z (h.1.1 3) hs hk.2.1 hk.2.2.2
  have hC₁ : absorptionC₁ A D p η =
      absorptionC₂ D p ε * S.val * Matrix.diagonal d * S.inv := by
    calc
      absorptionC₁ A D p η = absorptionC₂ D p ε *
          ((absorptionC₂ D p ε)⁻¹ * absorptionC₁ A D p η) :=
        (Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hC)).symm
      _ = _ := by rw [hd]; simp only [Matrix.mul_assoc]
  constructor
  · rw [show assemblyP * absorptionL₁ A D p η * assemblyE =
        absorptionC₁ A D p η from rfl, hC₁] at h₁
    simpa only [Matrix.mul_assoc] using h₁
  · change absorptionL₂ D p ε =
      (absorptionU p * absorptionC₂ D p ε * S.val) *
        Matrix.diagonal (fun _ : Fin 3 ↦ (1 : ℂ)) * (S.inv * absorptionQ p z)
    rw [Matrix.diagonal_one, Matrix.mul_one, Matrix.mul_assoc _ S.val,
      ← Matrix.mul_assoc S.val S.inv, S.val_inv, Matrix.one_mul]
    exact h₂

/-- Four diagonal units, the all-ones matrix, and the three common residual factors.
The third-mode coefficients of the residual terms are `0,0,d_j+η/ε,1/ε`. -/
theorem hasRankLe_eight_of_absorption_factors (T : Tensor3 ℂ 4 4 4)
    (d₀ d₁ p : AssemblyVector) (η ε : ℂ) (hε : ε ≠ 0)
    (h₀ : T 0 = Matrix.diagonal d₀) (h₁ : T 1 = Matrix.diagonal d₁ + assemblyOnes)
    (X : Matrix (Fin 4) (Fin 3) ℂ) (Y : Matrix (Fin 3) (Fin 4) ℂ) (d : Fin 3 → ℂ)
    (hL₁ : absorptionL₁ (T 2) (T 3) p η = X * Matrix.diagonal d * Y)
    (hL₂ : absorptionL₂ (T 3) p ε = X * Matrix.diagonal (fun _ : Fin 3 ↦ (1 : ℂ)) * Y) :
    HasRankLe T 8 := by
  let a : Fin 4 → AssemblyVector :=
    ![d₀, d₁,
      fun i ↦ Matrix.vecMul p (T 2) i / p i - (η / ε) * (p i)⁻¹,
      fun i ↦ Matrix.vecMul p (T 3) i / p i - ε⁻¹ * (p i)⁻¹]
  let b : Fin 4 → ℂ := ![0, 1, η / ε, ε⁻¹]
  let c : Fin 4 → Fin 3 → ℂ := ![0, 0, fun j ↦ d j + η / ε, fun _ ↦ ε⁻¹]
  have hlin : X * Matrix.diagonal (fun j ↦ d j + η / ε) * Y =
      absorptionL₁ (T 2) (T 3) p η + (η / ε) • absorptionL₂ (T 3) p ε := by
    have hd : Matrix.diagonal (fun j ↦ d j + η / ε) =
        Matrix.diagonal d + (η / ε) • Matrix.diagonal (fun _ : Fin 3 ↦ (1 : ℂ)) := by
      ext i j
      simp only [Matrix.diagonal_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [hd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← hL₁, ← hL₂]
  have hconst : X * Matrix.diagonal (fun _ ↦ ε⁻¹) * Y =
      ε⁻¹ • absorptionL₂ (T 3) p ε := by
    rw [show Matrix.diagonal (fun _ : Fin 3 ↦ ε⁻¹) =
        ε⁻¹ • Matrix.diagonal (fun _ : Fin 3 ↦ (1 : ℂ)) by
      ext i j
      simp [Matrix.diagonal_apply, Matrix.one_apply]]
    rw [Matrix.mul_smul, Matrix.smul_mul, ← hL₂]
  have hsplit : T = (fun k ↦ Matrix.diagonal (a k)) +
      rankOne (fun _ ↦ 1) (fun _ ↦ 1) b +
      (fun k ↦ X * Matrix.diagonal (c k) * Y) := by
    funext k
    fin_cases k
    · ext i j
      simp [a, b, c, rankOne, h₀]
    · ext i j
      simp [a, b, c, rankOne, h₁, assemblyOnes]
    · change T 2 = Matrix.diagonal (a 2) +
        (rankOne (fun _ ↦ 1) (fun _ ↦ 1) b) 2 +
        X * Matrix.diagonal (fun j ↦ d j + η / ε) * Y
      rw [hlin]
      ext i j
      simp only [a, b, Matrix.cons_val, rankOne, Matrix.of_apply, absorptionL₁, absorptionL₂,
        assemblyResidual, assemblyH, assemblyOnes, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, one_mul]
      split_ifs <;> field_simp [hε] <;> ring
    · change T 3 = Matrix.diagonal (a 3) +
        (rankOne (fun _ ↦ 1) (fun _ ↦ 1) b) 3 +
        X * Matrix.diagonal (fun _ ↦ ε⁻¹) * Y
      rw [hconst]
      ext i j
      simp only [a, b, Matrix.cons_val, rankOne, Matrix.of_apply, absorptionL₂, assemblyResidual,
        assemblyH, assemblyOnes, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.diagonal_apply, smul_eq_mul, one_mul]
      split_ifs <;> field_simp [hε] <;> ring
  rw [hsplit]
  exact hasRankLe_add
    (hasRankLe_add (hasRankLe_of_diag a) (hasRankLe_rankOne _ _ b))
    (hasRankLe_mul_right Y (hasRankLe_mul_left X (hasRankLe_of_diag c)))

/-- The algebraic end game, with the spectral open condition stated as separability. -/
theorem hasRankLe_eight_of_absorption_point (T : Tensor3 ℂ 4 4 4)
    (d₀ d₁ p z : AssemblyVector) (η ε : ℂ)
    (h₀ : T 0 = Matrix.diagonal d₀) (h₁ : T 1 = Matrix.diagonal d₁ + assemblyOnes)
    (h : AbsorptionEquations (T 2) (T 3) p z η ε) (hε : ε ≠ 0)
    (hC : (absorptionC₂ (T 3) p ε).det ≠ 0)
    (hs : ((absorptionC₂ (T 3) p ε)⁻¹ * absorptionC₁ (T 2) (T 3) p η).charpoly.Separable) :
    HasRankLe T 8 := by
  obtain ⟨S, d, hd⟩ := absorption_eigenbasis _ hs
  have hf := absorption_pair_factors (T 2) (T 3) p z η ε h hC S d hd
  exact hasRankLe_eight_of_absorption_factors T d₀ d₁ p η ε hε h₀ h₁ _ _ d hf.1 hf.2

/-- The polynomial occurring in the discriminant condition (12). -/
def absorptionPencil (C₁ C₂ : Matrix (Fin 3) (Fin 3) ℂ) : Polynomial ℂ :=
  ((Polynomial.X : Polynomial ℂ) • Polynomial.C.mapMatrix C₂ -
    Polynomial.C.mapMatrix C₁).det

/-- The discriminant in (12) implies the separability used by the eigenbasis construction. -/
theorem absorption_separable_of_discr (C₁ C₂ : Matrix (Fin 3) (Fin 3) ℂ)
    (hC : C₂.det ≠ 0) (hd : (absorptionPencil C₁ C₂).discr ≠ 0) :
    (C₂⁻¹ * C₁).charpoly.Separable := by
  have hpoly : absorptionPencil C₁ C₂ =
      Polynomial.C C₂.det * (C₂⁻¹ * C₁).charpoly := by
    apply Polynomial.funext
    intro t
    have hev : (Polynomial.evalRingHom t).mapMatrix
        ((Polynomial.X : Polynomial ℂ) • Polynomial.C.mapMatrix C₂ -
          Polynomial.C.mapMatrix C₁) = t • C₂ - C₁ := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    rw [absorptionPencil, ← Polynomial.coe_evalRingHom, RingHom.map_det, hev]
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Matrix.eval_charpoly, ← Matrix.det_mul]
    have hscalar : Matrix.scalar (Fin 3) t = t • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
      ext i j
      by_cases hij : i = j <;>
        simp [Matrix.scalar_apply, hij]
    rw [hscalar, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
      Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hC)]
  have hn : (absorptionPencil C₁ C₂).natDegree = 3 := by
    rw [hpoly, Polynomial.natDegree_C_mul hC, Matrix.charpoly_natDegree_eq_dim]
    rfl
  have hpos : 0 < (absorptionPencil C₁ C₂).degree := by
    rw [← Polynomial.natDegree_pos_iff_degree_pos, hn]
    decide
  have hne : absorptionPencil C₁ C₂ ≠ 0 := by
    intro he
    simp [he] at hn
  have hres : (absorptionPencil C₁ C₂).resultant
      (absorptionPencil C₁ C₂).derivative ≠ 0 := by
    rw [Polynomial.natDegree_derivative, Polynomial.resultant_deriv hpos]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (Polynomial.leadingCoeff_ne_zero.mpr hne)) hd
  have hs : (absorptionPencil C₁ C₂).Separable := by
    by_contra h
    exact hres (Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hne, h⟩)
  rw [hpoly] at hs
  exact hs.of_mul_right

/-- Undo arbitrary invertible left and right changes using the rank transport API. -/
theorem absorption_undo_changes (T : Tensor3 ℂ 4 4 4) (P Q : AssemblyMatrixˣ)
    (h : HasRankLe (fun k ↦ P.val * T k * Q.val) 8) : HasRankLe T 8 := by
  have hb := hasRankLe_mul_right Q.inv (hasRankLe_mul_left P.inv h)
  convert hb using 1
  funext k
  calc
    T k = (P.inv * P.val) * T k * (Q.val * Q.inv) := by
      rw [P.inv_val, Q.val_inv, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Equations (11) and the two open conditions (12) imply ordinary exact rank at most eight.
The nonzero coordinates, including `p₄`, are part of `AbsorptionEquations`. -/
theorem hasRankLe_eight_of_absorption_open (T : Tensor3 ℂ 4 4 4)
    (d₀ d₁ p z : AssemblyVector) (η ε : ℂ)
    (h₀ : T 0 = Matrix.diagonal d₀) (h₁ : T 1 = Matrix.diagonal d₁ + assemblyOnes)
    (h : AbsorptionEquations (T 2) (T 3) p z η ε) (hε : ε ≠ 0)
    (hC : (absorptionC₂ (T 3) p ε).det ≠ 0)
    (hd : (absorptionPencil (absorptionC₁ (T 2) (T 3) p η)
      (absorptionC₂ (T 3) p ε)).discr ≠ 0) : HasRankLe T 8 :=
  hasRankLe_eight_of_absorption_point T d₀ d₁ p z η ε h₀ h₁ h hε hC
    (absorption_separable_of_discr _ _ hC hd)

/-- An extension-field point proves properness and gives an exact complex specialization.
This uses the weak Nullstellensatz, never evaluation of an infinite series. -/
theorem absorption_finite_specialization {σ K : Type*} [Finite σ] [Field K] [Algebra ℂ K]
    (F : Set (MvPolynomial σ ℂ)) (x : σ → K)
    (hx : ∀ f ∈ F, MvPolynomial.aeval x f = 0) :
    Ideal.span F ≠ ⊤ ∧ ∃ y : σ → ℂ, ∀ f ∈ F, MvPolynomial.aeval y f = 0 := by
  have hker : Ideal.span F ≤ RingHom.ker (MvPolynomial.aeval x).toRingHom := by
    apply Ideal.span_le.mpr
    intro f hf
    exact hx f hf
  have hproper : Ideal.span F ≠ ⊤ := by
    intro ht
    have hm : (1 : MvPolynomial σ ℂ) ∈ RingHom.ker (MvPolynomial.aeval x).toRingHom :=
      hker (ht.symm ▸ Submodule.mem_top)
    change MvPolynomial.aeval x (1 : MvPolynomial σ ℂ) = 0 at hm
    exact (one_ne_zero : (1 : K) ≠ 0) (by simpa only [map_one] using hm)
  refine ⟨hproper, ?_⟩
  obtain ⟨M, hM, hFM⟩ := Ideal.exists_le_maximal (Ideal.span F) hproper
  obtain ⟨y, hy⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ hM
  refine ⟨y, fun f hf ↦ ?_⟩
  have hm : f ∈ M := hFM (Ideal.subset_span hf)
  rw [hy, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hm
  exact hm

namespace AbsorptionPolynomial

/-- Reciprocal coordinates clear all divisions; `v` records the inverse quotient matrix. -/
inductive Variable
  | p (i : Fin 4) | z (i : Fin 4) | q (i : Fin 4)
  | v (ij : Fin 3 × Fin 3) | eta | epsilon | inverseOpen
  deriving DecidableEq, Fintype

abbrev Ring := MvPolynomial Variable ℂ

def p : Fin 4 → Ring := fun i ↦ MvPolynomial.X (.p i)
def z : Fin 4 → Ring := fun i ↦ MvPolynomial.X (.z i)
def q : Fin 4 → Ring := fun i ↦ MvPolynomial.X (.q i)
def v : Matrix (Fin 3) (Fin 3) Ring := fun i j ↦ MvPolynomial.X (.v (i, j))
def eta : Ring := MvPolynomial.X .eta
def epsilon : Ring := MvPolynomial.X .epsilon

def residual (A : AssemblyMatrix) : Matrix (Fin 4) (Fin 4) Ring :=
  MvPolynomial.C.mapMatrix A -
    Matrix.diagonal (fun i ↦ Matrix.vecMul p (MvPolynomial.C.mapMatrix A) i * q i)

def h : Matrix (Fin 4) (Fin 4) Ring :=
  Matrix.diagonal q - MvPolynomial.C.mapMatrix assemblyOnes

def l₁ (A D : AssemblyMatrix) : Matrix (Fin 4) (Fin 4) Ring :=
  residual A - eta • residual D

def l₂ (D : AssemblyMatrix) : Matrix (Fin 4) (Fin 4) Ring := h + epsilon • residual D

def c₁ (A D : AssemblyMatrix) : Matrix (Fin 3) (Fin 3) Ring :=
  assemblyP.map MvPolynomial.C * l₁ A D * assemblyE.map MvPolynomial.C

def c₂ (D : AssemblyMatrix) : Matrix (Fin 3) (Fin 3) Ring :=
  assemblyP.map MvPolynomial.C * l₂ D * assemblyE.map MvPolynomial.C

def middle (D : AssemblyMatrix) : Fin 4 → Ring :=
  (1 + epsilon • (Matrix.diagonal p * residual D)).mulVec z -
    epsilon • (Matrix.diagonal p * MvPolynomial.C.mapMatrix (assemblySkew D)).mulVec p

def closing (A D : AssemblyMatrix) : Fin 4 → Ring :=
  (MvPolynomial.C.mapMatrix (assemblySkew A) -
    eta • MvPolynomial.C.mapMatrix (assemblySkew D)).mulVec p - (l₁ A D).mulVec z

/-- A polynomial version of the spectral open condition: the quotient is monic of degree 3,
so its derivative resultant is nonzero exactly when its three roots are distinct. -/
def openProduct (A D : AssemblyMatrix) : Ring :=
  epsilon * (∏ i, p i) * (c₂ D).det *
    (v * c₁ A D).charpoly.resultant (v * c₁ A D).charpoly.derivative

inductive Equation
  | normalized | reciprocal (i : Fin 4) | middle (i : Fin 4) | closing (i : Fin 4)
  | matrixInverse (ij : Fin 3 × Fin 3) | openCondition
  deriving DecidableEq, Fintype

/-- The finite Rabinowitsch-augmented system (11)+(12), with all reciprocals explicit.
The extra matrix-inverse equations replace division by `det C₂`; no new existence
assumption is introduced by this presentation. -/
def generator (A D : AssemblyMatrix) : Equation → Ring
  | .normalized => (∑ i, p i) - 1
  | .reciprocal i => p i * q i - 1
  | .middle i => middle D i
  | .closing i => closing A D i
  | .matrixInverse ij => (c₂ D * v - 1) ij.1 ij.2
  | .openCondition => MvPolynomial.X .inverseOpen * openProduct A D - 1

def ideal (A D : AssemblyMatrix) : Ideal Ring := Ideal.span (Set.range (generator A D))

/-- The augmented ideal is proper whenever its equations have an extension-field solution. -/
theorem specialize {K : Type*} [Field K] [Algebra ℂ K] (A D : AssemblyMatrix)
    (x : Variable → K) (hx : ∀ e, MvPolynomial.aeval x (generator A D e) = 0) :
    ideal A D ≠ ⊤ ∧ ∃ y : Variable → ℂ,
      ∀ e, MvPolynomial.aeval y (generator A D e) = 0 := by
  obtain ⟨hp, y, hy⟩ := absorption_finite_specialization
    (Set.range (generator A D)) x (by rintro f ⟨e, rfl⟩; exact hx e)
  exact ⟨hp, y, fun e ↦ hy _ ⟨e, rfl⟩⟩

private theorem eval_residual (y : Variable → ℂ) (M : AssemblyMatrix)
    (hq : ∀ i, y (.q i) = (y (.p i))⁻¹) :
    (MvPolynomial.eval y).mapMatrix (residual M) =
      assemblyResidual M (fun i ↦ y (.p i)) := by
  let f : Ring →+* ℂ := MvPolynomial.eval y
  have hconstant : f.mapMatrix (MvPolynomial.C.mapMatrix M) = M := by
    ext i j
    simp [f]
  have hmp : f ∘ p = fun i ↦ y (.p i) := by
    funext i
    simp only [Function.comp_apply, f, p, MvPolynomial.eval_X]
  have hq_eval (i : Fin 4) : f (q i) = (y (.p i))⁻¹ := by
    simpa only [f, q, MvPolynomial.eval_X] using hq i
  have hdiag : f.mapMatrix
      (Matrix.diagonal (fun i ↦ Matrix.vecMul p (MvPolynomial.C.mapMatrix M) i * q i)) =
      Matrix.diagonal (fun i ↦ Matrix.vecMul (fun j ↦ y (.p j)) M i / y (.p i)) := by
    change (Matrix.diagonal _).map f = _
    rw [Matrix.diagonal_map (map_zero f)]
    apply congrArg Matrix.diagonal
    funext i
    rw [map_mul, f.map_vecMul]
    change Matrix.vecMul (f ∘ p) (f.mapMatrix (MvPolynomial.C.mapMatrix M)) i *
      f (q i) = _
    rw [hconstant, hmp, hq_eval, div_eq_mul_inv]
  change f.mapMatrix (residual M) = _
  rw [residual, map_sub, hconstant, hdiag]
  rfl

private theorem map_charpoly_resultant (f : Ring →+* ℂ)
    (M : Matrix (Fin 3) (Fin 3) Ring) :
    f (M.charpoly.resultant M.charpoly.derivative) =
      (f.mapMatrix M).charpoly.resultant (f.mapMatrix M).charpoly.derivative := by
  have hdeg : M.charpoly.natDegree = 3 := by
    simpa only [Fintype.card_fin] using Matrix.charpoly_natDegree_eq_dim M
  have hdeg' : (f.mapMatrix M).charpoly.natDegree = 3 := by
    simpa only [Fintype.card_fin] using Matrix.charpoly_natDegree_eq_dim (f.mapMatrix M)
  have hderiv : M.charpoly.derivative.natDegree = 2 := by
    rw [Polynomial.natDegree_derivative, hdeg]
  have hderiv' : (f.mapMatrix M).charpoly.derivative.natDegree = 2 := by
    rw [Polynomial.natDegree_derivative, hdeg']
  have hr := Polynomial.resultant_map_map M.charpoly M.charpoly.derivative
    M.charpoly.natDegree M.charpoly.derivative.natDegree f
  rw [← Polynomial.derivative_map, ← Matrix.charpoly_map] at hr
  rw [hdeg, hderiv] at hr
  rw [hdeg, hderiv, hdeg', hderiv']
  exact hr.symm

/-- Decode a complex zero of the finite system into an exact absorption point. -/
theorem decode (A D : AssemblyMatrix) (y : Variable → ℂ)
    (hy : ∀ e, MvPolynomial.aeval y (generator A D e) = 0) :
    ∃ (p₀ z₀ : AssemblyVector) (η ε : ℂ),
      AbsorptionEquations A D p₀ z₀ η ε ∧ ε ≠ 0 ∧
        (absorptionC₂ D p₀ ε).det ≠ 0 ∧
        ((absorptionC₂ D p₀ ε)⁻¹ * absorptionC₁ A D p₀ η).charpoly.Separable := by
  let f : Ring →+* ℂ := MvPolynomial.eval y
  let p₀ : AssemblyVector := fun i ↦ y (.p i)
  let z₀ : AssemblyVector := fun i ↦ y (.z i)
  let η := y .eta
  let ε := y .epsilon
  have heq (e) : f (generator A D e) = 0 := hy e
  have hrec (i : Fin 4) : p₀ i * y (.q i) = 1 := by
    have hi := heq (.reciprocal i)
    simpa [generator, f, p, q, p₀, sub_eq_zero] using hi
  have hp (i : Fin 4) : p₀ i ≠ 0 := by
    intro hi
    have := hrec i
    simp [hi] at this
  have hq (i : Fin 4) : y (.q i) = (p₀ i)⁻¹ := by
    calc
      y (.q i) = (p₀ i)⁻¹ * (p₀ i * y (.q i)) := by simp [hp i]
      _ = (p₀ i)⁻¹ := by rw [hrec, mul_one]
  have hmp : f ∘ p = p₀ := by ext i; simp [f, p, p₀]
  have hmz : f ∘ z = z₀ := by ext i; simp [f, z, z₀]
  have hq_eval (i : Fin 4) : f (q i) = (p₀ i)⁻¹ := by
    simpa only [f, q, MvPolynomial.eval_X] using hq i
  have hη : f eta = η := by simp [f, eta, η]
  have hε : f epsilon = ε := by simp [f, epsilon, ε]
  have hconstant {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
      (M.map MvPolynomial.C).map f = M := by
    ext i j
    simp [f]
  have hconstantSquare {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
      f.mapMatrix (MvPolynomial.C.mapMatrix M) = M := hconstant M
  have hsmul {n : ℕ} (a : Ring) (M : Matrix (Fin n) (Fin n) Ring) :
      f.mapMatrix (a • M) = f a • f.mapMatrix M := by
    ext i j
    simp [RingHom.mapMatrix_apply, smul_eq_mul]
  have hres (M : AssemblyMatrix) : f.mapMatrix (residual M) = assemblyResidual M p₀ :=
    eval_residual y M hq
  have hmapq : f.mapMatrix (Matrix.diagonal q) =
      Matrix.diagonal (fun i ↦ (p₀ i)⁻¹) := by
    change (Matrix.diagonal q).map f = _
    rw [Matrix.diagonal_map (map_zero f)]
    exact congrArg Matrix.diagonal (funext hq_eval)
  have hH : f.mapMatrix h = assemblyH p₀ := by
    rw [h, map_sub, hmapq, hconstantSquare]
    rfl
  have hL₁ : f.mapMatrix (l₁ A D) = absorptionL₁ A D p₀ η := by
    rw [l₁, map_sub, hsmul, hres, hres, hη]
    rfl
  have hL₂ : f.mapMatrix (l₂ D) = absorptionL₂ D p₀ ε := by
    rw [l₂, map_add, hsmul, hH, hres, hε]
    rfl
  have hC₁ : f.mapMatrix (c₁ A D) = absorptionC₁ A D p₀ η := by
    change (c₁ A D).map f = _
    rw [c₁, Matrix.map_mul, Matrix.map_mul, hconstant, hconstant]
    exact congrArg (fun M ↦ assemblyP * M * assemblyE) hL₁
  have hC₂ : f.mapMatrix (c₂ D) = absorptionC₂ D p₀ ε := by
    change (c₂ D).map f = _
    rw [c₂, Matrix.map_mul, Matrix.map_mul, hconstant, hconstant]
    exact congrArg (fun M ↦ assemblyP * M * assemblyE) hL₂
  have hdiag : f.mapMatrix (Matrix.diagonal p) = Matrix.diagonal p₀ := by
    change (Matrix.diagonal p).map f = _
    rw [Matrix.diagonal_map (map_zero f)]
    exact congrArg Matrix.diagonal hmp
  have hmid : (1 + ε • (Matrix.diagonal p₀ * assemblyResidual D p₀)).mulVec z₀ =
      ε • (Matrix.diagonal p₀ * assemblySkew D).mulVec p₀ := by
    ext i
    have hi := heq (.middle i)
    change f (middle D i) = 0 at hi
    simp only [middle, Pi.sub_apply, map_sub, Pi.smul_apply, smul_eq_mul,
      map_mul, f.map_mulVec, ← RingHom.mapMatrix_apply, map_add, map_one,
      hsmul, hdiag, hres, hconstantSquare, hmp, hmz] at hi
    simpa only [hε, Pi.smul_apply, smul_eq_mul, sub_eq_zero] using hi
  have hclose : (assemblySkew A - η • assemblySkew D).mulVec p₀ -
      (absorptionL₁ A D p₀ η).mulVec z₀ = 0 := by
    ext i
    have hi := heq (.closing i)
    change f (closing A D i) = 0 at hi
    simp only [closing, Pi.sub_apply, map_sub, f.map_mulVec,
      ← RingHom.mapMatrix_apply, map_sub, hL₁, hsmul, hconstantSquare, hmp, hmz] at hi
    simpa only [hη, Pi.sub_apply, Pi.zero_apply] using hi
  have hnorm : ∑ i, p₀ i = 1 := by
    have hi := heq .normalized
    simpa [generator, f, p, p₀, sub_eq_zero] using hi
  have hVi : absorptionC₂ D p₀ ε * f.mapMatrix v = 1 := by
    ext i j
    have hi := heq (.matrixInverse (i, j))
    change f ((c₂ D * v - 1) i j) = 0 at hi
    have hh : f.mapMatrix (c₂ D * v - 1) =
        absorptionC₂ D p₀ ε * f.mapMatrix v - 1 := by rw [map_sub, map_mul, map_one, hC₂]
    have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M i j) hh
    change f ((c₂ D * v - 1) i j) = _ at hij
    exact sub_eq_zero.mp (hij.symm.trans hi)
  have hopen : f (openProduct A D) ≠ 0 := by
    have hi := heq .openCondition
    simp only [generator, map_sub, map_mul, map_one] at hi
    intro hz
    simp [hz] at hi
  have hresultant : f ((v * c₁ A D).charpoly.resultant
      (v * c₁ A D).charpoly.derivative) =
      (f.mapMatrix v * absorptionC₁ A D p₀ η).charpoly.resultant
        (f.mapMatrix v * absorptionC₁ A D p₀ η).charpoly.derivative := by
    have hr := map_charpoly_resultant f (v * c₁ A D)
    rw [map_mul, hC₁] at hr
    exact hr
  have ho : ε ≠ 0 ∧ (absorptionC₂ D p₀ ε).det ≠ 0 ∧
      (f.mapMatrix v * absorptionC₁ A D p₀ η).charpoly.resultant
        (f.mapMatrix v * absorptionC₁ A D p₀ η).charpoly.derivative ≠ 0 := by
    rw [openProduct, map_mul, map_mul, map_mul, hresultant, f.map_det, hC₂, hε] at hopen
    have h₁ := mul_ne_zero_iff.mp hopen
    have h₂ := mul_ne_zero_iff.mp h₁.1
    have h₃ := mul_ne_zero_iff.mp h₂.1
    exact ⟨h₃.1, h₂.2, h₁.2⟩
  have hv : f.mapMatrix v = (absorptionC₂ D p₀ ε)⁻¹ := by
    have hh := congrArg (fun M ↦ (absorptionC₂ D p₀ ε)⁻¹ * M) hVi
    rwa [Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr ho.2.1),
      Matrix.mul_one] at hh
  refine ⟨p₀, z₀, η, ε, ⟨⟨hp, hnorm⟩, hmid, hclose⟩, ho.1, ho.2.1, ?_⟩
  rw [hv] at ho
  exact (Polynomial.isUnit_resultant_iff_isCoprime (Matrix.charpoly_monic _)).mp
    (isUnit_iff_ne_zero.mpr ho.2.2)

end AbsorptionPolynomial

/-- A solution by formal power series, with reciprocals in the Laurent-series field.
The parameter is exactly `s^order`; its inverse is an algebraic coordinate in `point`.
No convergence or numerical specialization is part of this interface. -/
structure AbsorptionFormalPoint (A D : AssemblyMatrix) (p₀ : AssemblyVector) (order : ℕ) where
  point : AbsorptionPolynomial.Variable → LaurentSeries ℂ
  pSeries : Fin 4 → PowerSeries ℂ
  zSeries : Fin 4 → PowerSeries ℂ
  etaSeries : PowerSeries ℂ
  p_constant : ∀ i, PowerSeries.constantCoeff (pSeries i) = p₀ i
  z_constant : ∀ i, PowerSeries.constantCoeff (zSeries i) = 0
  eta_constant : PowerSeries.constantCoeff etaSeries = 0
  point_p : ∀ i, point (.p i) = (pSeries i : LaurentSeries ℂ)
  point_z : ∀ i, point (.z i) = (zSeries i : LaurentSeries ℂ)
  point_eta : point .eta = (etaSeries : LaurentSeries ℂ)
  point_epsilon : point .epsilon = ((PowerSeries.X ^ order : PowerSeries ℂ) : LaurentSeries ℂ)
  equations : ∀ e, MvPolynomial.aeval point (AbsorptionPolynomial.generator A D e) = 0

/-- The base-point assumptions common to the simple and double formal lifting problems. -/
def AbsorptionBaseData (A D : AssemblyMatrix) (p₀ k : AssemblyVector) : Prop :=
  AssemblyNormalizedPoint p₀ ∧ AssemblyKernelPair A p₀ k ∧
    assemblyPfaffian (assemblySkew D) ≠ 0 ∧ AssemblyQuotientSimple A p₀

/-- The remaining simple-root coefficient recursion, with `ε=s`. -/
def Gap_AbsorptionSimpleFormalLift : Prop :=
  ∀ (A D : AssemblyMatrix) (p₀ k : AssemblyVector), AbsorptionBaseData A D p₀ k →
    assemblyPfaffianLinear (assemblySkew A) (assemblySkew D) ≠ 0 →
    Nonempty (AbsorptionFormalPoint A D p₀ 1)

/-- The remaining double-root coefficient recursion, with `ε=s²` and `η=sζ`. -/
def Gap_AbsorptionDoubleFormalLift : Prop :=
  ∀ (A D : AssemblyMatrix) (p₀ k : AssemblyVector), AbsorptionBaseData A D p₀ k →
    assemblyPfaffianLinear (assemblySkew A) (assemblySkew D) = 0 →
    assemblyDoubleCoefficient A D p₀ k ≠ 0 →
    ∃ (ζ : PowerSeries ℂ) (F : AbsorptionFormalPoint A D p₀ 2),
      F.etaSeries = PowerSeries.X * ζ

/-- Only the two formal lifting problems remain: specialization and exact factor recovery
are proved above, including all nonzero denominator requirements. -/
theorem gap_rankOneAbsorption_of_formal_lifts
    (hsimple : Gap_AbsorptionSimpleFormalLift) (hdouble : Gap_AbsorptionDoubleFormalLift) :
    Gap_RankOneAbsorption := by
  intro T hT
  obtain ⟨d₀, d₁, p₀, k, h₀, h₁, hp, hker, hD, hroot, hquot⟩ := hT
  have hbase : AbsorptionBaseData (T 2) (T 3) p₀ k := ⟨hp, hker, hD, hquot⟩
  have hx : ∃ x : AbsorptionPolynomial.Variable → LaurentSeries ℂ,
      ∀ e, MvPolynomial.aeval x (AbsorptionPolynomial.generator (T 2) (T 3) e) = 0 := by
    rcases hroot with hs | ⟨hz, hb⟩
    · obtain ⟨F⟩ := hsimple (T 2) (T 3) p₀ k hbase hs
      exact ⟨F.point, F.equations⟩
    · obtain ⟨_, F, _⟩ := hdouble (T 2) (T 3) p₀ k hbase hz hb
      exact ⟨F.point, F.equations⟩
  obtain ⟨x, hx⟩ := hx
  obtain ⟨_, y, hy⟩ := AbsorptionPolynomial.specialize (T 2) (T 3) x hx
  obtain ⟨p, z, η, ε, heq, hε, hC, hsep⟩ := AbsorptionPolynomial.decode (T 2) (T 3) y hy
  exact hasRankLe_eight_of_absorption_point T d₀ d₁ p z η ε h₀ h₁ heq hε hC hsep

end Maxrank444
