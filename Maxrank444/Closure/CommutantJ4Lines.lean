module

public import Maxrank444.Closure.HyperplanePairReduction
public import Maxrank444.Closure.CommutantPairCorrections
public import Maxrank444.Closure.Step3Noncyclic

/-!
# Length-four genuine corrections force a common eigenline

The length-four argument in §2.3 of `docs/research/step1_omega_pfaffian.md`.
The bottom-left vanishing is an input, supplied by the spectral exclusion.
Generality of genuine corrections is essential: a single genuine pair does
not suffice to choose one common orientation throughout the slice space.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step1Closure.CommutantJ4Lines

open scoped BigOperators Matrix
open CommutantPairCorrections HyperplanePairReduction

/-- Scalar translation does not change the commutant. -/
theorem commute_j4_of_shift (H : AssemblyMatrix) (θ : ℂ)
    (hH : (step3J4 + θ • 1) * H = H * (step3J4 + θ • 1)) :
    step3J4 * H = H * step3J4 := by
  simpa only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, add_left_inj] using hH

/-- The commutant preserves the first coordinate line. -/
theorem commutant_column (H : AssemblyMatrix) (hH : step3J4 * H = H * step3J4) :
    ∀ i : Fin 4, i ≠ 0 → H i 0 = 0 := by
  intro i hi
  fin_cases i
  · exact (hi rfl).elim
  · simpa [step3J4, Matrix.mul_apply, Fin.sum_univ_succ] using
      congrArg (fun B : AssemblyMatrix ↦ B 0 0) hH
  · simpa [step3J4, Matrix.mul_apply, Fin.sum_univ_succ] using
      congrArg (fun B : AssemblyMatrix ↦ B 1 0) hH
  · simpa [step3J4, Matrix.mul_apply, Fin.sum_univ_succ] using
      congrArg (fun B : AssemblyMatrix ↦ B 2 0) hH

/-- The commutant preserves the last coordinate row line. -/
theorem commutant_row (H : AssemblyMatrix) (hH : step3J4 * H = H * step3J4) :
    ∀ j : Fin 4, j ≠ 3 → H 3 j = 0 := by
  intro j hj
  fin_cases j
  · simpa [step3J4, Matrix.mul_apply, Fin.sum_univ_succ] using
      congrArg (fun B : AssemblyMatrix ↦ B 3 1) hH.symm
  · simpa [step3J4, Matrix.mul_apply, Fin.sum_univ_succ] using
      congrArg (fun B : AssemblyMatrix ↦ B 3 2) hH.symm
  · simpa [step3J4, Matrix.mul_apply, Fin.sum_univ_succ] using
      congrArg (fun B : AssemblyMatrix ↦ B 3 3) hH.symm
  · exact (hj rfl).elim

/-- For an actual sum, vanishing of the bottom-left entry forces one of
the two fixed coordinate eigenlines. This assertion is pointwise only. -/
theorem genuine_coordinate_lines (A : AssemblyMatrix) (θ : ℂ)
    (hg : Genuine (step3J4 + θ • 1) A) (hz : A 3 0 = 0) :
    (∀ i : Fin 4, i ≠ 0 → A i 0 = 0) ∨
      (∀ j : Fin 4, j ≠ 3 → A 3 j = 0) := by
  obtain ⟨H, u, v, hH, hA⟩ := hg
  have hc := commutant_column H (commute_j4_of_shift H θ hH)
  have hr := commutant_row H (commute_j4_of_shift H θ hH)
  have huv : u 3 * v 0 = 0 := by
    simpa [hA, Matrix.vecMulVec_apply, hc 3 (by decide)] using hz
  rcases mul_eq_zero.mp huv with hu | hv
  · exact Or.inr (fun j hj ↦ by simp [hA, Matrix.vecMulVec_apply, hr j hj, hu])
  · exact Or.inl (fun i hi ↦ by simp [hA, Matrix.vecMulVec_apply, hc i hi, hv])

/-- Genuine corrections transport through the same fixed frame as `M`. -/
theorem genuine_conjugate (P : AssemblyMatrixˣ) (M A : AssemblyMatrix)
    (hg : Genuine M A) : Genuine (conjugate P M) (conjugate P A) := by
  obtain ⟨H, u, v, hH, hA⟩ := hg
  refine ⟨conjugate P H, P.inv.mulVec u, Matrix.vecMul v P.val, ?_, ?_⟩
  · simpa only [conjugate_mul] using congrArg (conjugate P) hH
  · rw [hA, map_add]
    change conjugate P H + (P.inv * Matrix.vecMulVec u v * P.val) = _
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]

/-- The slice combinations in the fixed Jordan frame, retaining linearity. -/
def frameCombination (T : Tensor3 ℂ 4 4 4) (P : AssemblyMatrixˣ) :
    AssemblyVector →ₗ[ℂ] AssemblyMatrix :=
  (conjugate P).comp (HyperplanePersistence.combinationLinear T)

/-- Coefficients whose matrices preserve the first column line. -/
def rightCoefficients (T : Tensor3 ℂ 4 4 4) (P : AssemblyMatrixˣ) :
    Submodule ℂ AssemblyVector where
  carrier := {a | ∀ i : Fin 4, i ≠ 0 → frameCombination T P a i 0 = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb i hi
    simp only [map_add, Matrix.add_apply, ha i hi, hb i hi, add_zero]
  smul_mem' := by
    intro s a ha i hi
    simp only [map_smul, Matrix.smul_apply, ha i hi, smul_zero]

/-- Coefficients whose matrices preserve the last row line. -/
def leftCoefficients (T : Tensor3 ℂ 4 4 4) (P : AssemblyMatrixˣ) :
    Submodule ℂ AssemblyVector where
  carrier := {a | ∀ j : Fin 4, j ≠ 3 → frameCombination T P a 3 j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb j hj
    simp only [map_add, Matrix.add_apply, ha j hj, hb j hj, add_zero]
  smul_mem' := by
    intro s a ha j hj
    simp only [map_smul, Matrix.smul_apply, ha j hj, smul_zero]

/-- The two linear conditions cover every genuine member. -/
theorem genuine_mem_union (T : Tensor3 ℂ 4 4 4) (P : AssemblyMatrixˣ)
    (c a : AssemblyVector) (θ : ℂ)
    (hM : conjugate P (assemblyCombination T c) = step3J4 + θ • 1)
    (hz : frameCombination T P a 3 0 = 0)
    (hg : Genuine (assemblyCombination T c) (assemblyCombination T a)) :
    a ∈ rightCoefficients T P ∨ a ∈ leftCoefficients T P := by
  have hg' := genuine_conjugate P _ _ hg
  rw [hM] at hg'
  exact genuine_coordinate_lines _ θ hg' hz

/-- Avoiding any two proper coefficient subspaces is enough generality.
The orientation is chosen for the whole slice space, not just a frame. -/
theorem one_orientation_of_general (T : Tensor3 ℂ 4 4 4) (P : AssemblyMatrixˣ)
    (c : AssemblyVector) (θ : ℂ)
    (hM : conjugate P (assemblyCombination T c) = step3J4 + θ • 1)
    (hz : ∀ a, frameCombination T P a 3 0 = 0)
    (hgeneral : ∀ K L : Submodule ℂ AssemblyVector, K ≠ ⊤ → L ≠ ⊤ →
      ∃ a, a ∉ K ∧ a ∉ L ∧ Genuine (assemblyCombination T c) (assemblyCombination T a)) :
    rightCoefficients T P = ⊤ ∨ leftCoefficients T P = ⊤ := by
  by_cases hR : rightCoefficients T P = ⊤
  · exact Or.inl hR
  by_cases hL : leftCoefficients T P = ⊤
  · exact Or.inr hL
  obtain ⟨a, haR, haL, hga⟩ := hgeneral _ _ hR hL
  exact (genuine_mem_union T P c a θ hM (hz a) hga).elim
    (fun h ↦ (haR h).elim) (fun h ↦ (haL h).elim)

/-- Transport of the right coordinate eigenline to the original frame. -/
theorem right_eigenvector_of_frame (P : AssemblyMatrixˣ) (A : AssemblyMatrix)
    (h : ∀ i : Fin 4, i ≠ 0 → conjugate P A i 0 = 0) :
    A.mulVec (P.val.mulVec (Pi.single 0 1)) =
      conjugate P A 0 0 • P.val.mulVec (Pi.single 0 1) := by
  have he : (conjugate P A).mulVec (Pi.single 0 1) =
      conjugate P A 0 0 • Pi.single 0 1 := by
    ext i
    by_cases hi : i = 0
    · subst i
      simp
    · simp [Matrix.col_apply, hi, h i hi]
  have hA : P.val * conjugate P A = A * P.val := by
    change P.val * (P.inv * A * P.val) = _
    simp only [← Matrix.mul_assoc, P.val_inv, Matrix.one_mul]
  rw [Matrix.mulVec_mulVec, ← hA, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul]

/-- Transport of the left coordinate eigenline to the original frame. -/
theorem left_eigenvector_of_frame (P : AssemblyMatrixˣ) (A : AssemblyMatrix)
    (h : ∀ j : Fin 4, j ≠ 3 → conjugate P A 3 j = 0) :
    Matrix.vecMul (Matrix.vecMul (Pi.single 3 1) P.inv) A =
      conjugate P A 3 3 • Matrix.vecMul (Pi.single 3 1) P.inv := by
  have he : Matrix.vecMul (Pi.single 3 1) (conjugate P A) =
      conjugate P A 3 3 • Pi.single 3 1 := by
    ext j
    by_cases hj : j = 3
    · subst j
      simp [Matrix.single_vecMul]
    · simp [Matrix.single_vecMul, hj, h j hj]
  have hA : conjugate P A * P.inv = P.inv * A := by
    change (P.inv * A * P.val) * P.inv = _
    simp only [Matrix.mul_assoc, P.val_inv, Matrix.mul_one]
  rw [Matrix.vecMul_vecMul, ← hA, ← Matrix.vecMul_vecMul, he, Matrix.smul_vecMul]

/-- A dense set of genuine points can avoid two prescribed proper linear
conditions simultaneously. Avoiding just one condition would be insufficient. -/
theorem genuine_avoid_two_of_dense (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector)
    (hdense : Dense {a | Genuine (assemblyCombination T c) (assemblyCombination T a)})
    (K L : Submodule ℂ AssemblyVector) (hK : K ≠ ⊤) (hL : L ≠ ⊤) :
    ∃ a, a ∉ K ∧ a ∉ L ∧ Genuine (assemblyCombination T c) (assemblyCombination T a) := by
  let F : Bool → Submodule ℂ AssemblyVector := fun b ↦ cond b K L
  have hF : ∀ b, F b ≠ ⊤ := by
    intro b
    cases b
    · exact hL
    · exact hK
  obtain ⟨a, ha⟩ := Submodule.exists_forall_notMem_of_forall_ne_top F hF
  have hopen : IsOpen ((K : Set AssemblyVector) ∪ (L : Set AssemblyVector))ᶜ :=
    (K.isClosed_of_finiteDimensional.union L.isClosed_of_finiteDimensional).isOpen_compl
  have hne : (((K : Set AssemblyVector) ∪ (L : Set AssemblyVector))ᶜ).Nonempty :=
    ⟨a, fun hm ↦ hm.elim (ha true) (ha false)⟩
  obtain ⟨b, hb, hgb⟩ := hdense.inter_open_nonempty _ hopen hne
  exact ⟨b, fun h ↦ hb (Or.inl h), fun h ↦ hb (Or.inr h), hgb⟩

/-- Finitely many proper exceptional coefficient spaces can be avoided along
with both candidate eigenline conditions. No closedness of genuine sums is used. -/
theorem genuine_avoid_two_of_finite_exceptions {ι : Type*} [Finite ι]
    (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector)
    (E : ι → Submodule ℂ AssemblyVector) (hE : ∀ i, E i ≠ ⊤)
    (hg : ∀ a, (∀ i, a ∉ E i) →
      Genuine (assemblyCombination T c) (assemblyCombination T a))
    (K L : Submodule ℂ AssemblyVector) (hK : K ≠ ⊤) (hL : L ≠ ⊤) :
    ∃ a, a ∉ K ∧ a ∉ L ∧ Genuine (assemblyCombination T c) (assemblyCombination T a) := by
  let F : Sum ι Bool → Submodule ℂ AssemblyVector :=
    Sum.elim E (fun b ↦ cond b K L)
  have hF : ∀ i, F i ≠ ⊤ := by
    rintro (i | b)
    · exact hE i
    · cases b
      · exact hL
      · exact hK
  obtain ⟨a, ha⟩ := Submodule.exists_forall_notMem_of_forall_ne_top F hF
  exact ⟨a, ha (Sum.inr true), ha (Sum.inr false),
    hg a (fun i ↦ ha (Sum.inl i))⟩

/-- The transported first coordinate vector is nonzero. -/
theorem right_coordinate_ne_zero (P : AssemblyMatrixˣ) :
    P.val.mulVec (Pi.single 0 1) ≠ (0 : AssemblyVector) := by
  intro h
  have hh := congrArg (fun v : AssemblyVector ↦ P.inv.mulVec v) h
  simp only [Matrix.mulVec_mulVec, P.inv_val, Matrix.one_mulVec, Matrix.mulVec_zero] at hh
  simpa using congrFun hh 0

/-- The transported last coordinate row is nonzero. -/
theorem left_coordinate_ne_zero (P : AssemblyMatrixˣ) :
    Matrix.vecMul (Pi.single 3 1) P.inv ≠ (0 : AssemblyVector) := by
  intro h
  have hh := congrArg (fun v : AssemblyVector ↦ Matrix.vecMul v P.val) h
  simp only [Matrix.vecMul_vecMul, P.inv_val, Matrix.vecMul_one, Matrix.zero_vecMul] at hh
  simpa using congrFun hh 3

/-- Either orientation gives an actual common eigenline of all original
slices, including the change back from Jordan coordinates. -/
theorem common_eigenline_of_orientation (T : Tensor3 ℂ 4 4 4) (P : AssemblyMatrixˣ)
    (ho : rightCoefficients T P = ⊤ ∨ leftCoefficients T P = ⊤) :
    (∃ v d : AssemblyVector, v ≠ 0 ∧ ∀ k, (T k).mulVec v = d k • v) ∨
      (∃ v d : AssemblyVector, v ≠ 0 ∧ ∀ k, Matrix.vecMul v (T k) = d k • v) := by
  rcases ho with hR | hL
  · refine Or.inl ⟨P.val.mulVec (Pi.single 0 1), fun k ↦ conjugate P (T k) 0 0,
      right_coordinate_ne_zero P, ?_⟩
    intro k
    apply right_eigenvector_of_frame
    have ha : Pi.single k 1 ∈ rightCoefficients T P := by
      rw [hR]
      exact Submodule.mem_top
    change ∀ i : Fin 4, i ≠ 0 →
      conjugate P (assemblyCombination T (Pi.single k 1)) i 0 = 0 at ha
    simpa [assemblyCombination] using ha
  · refine Or.inr ⟨Matrix.vecMul (Pi.single 3 1) P.inv, fun k ↦ conjugate P (T k) 3 3,
      left_coordinate_ne_zero P, ?_⟩
    intro k
    apply left_eigenvector_of_frame
    have ha : Pi.single k 1 ∈ leftCoefficients T P := by
      rw [hL]
      exact Submodule.mem_top
    change ∀ j : Fin 4, j ≠ 3 →
      conjugate P (assemblyCombination T (Pi.single k 1)) 3 j = 0 at ha
    simpa [assemblyCombination] using ha

/-- The length-four general genuine branch has a rank-at-most-one slice
in one of the other two tensor modes. -/
theorem smallSlice_of_general (T : Tensor3 ℂ 4 4 4) (P : AssemblyMatrixˣ)
    (c : AssemblyVector) (θ : ℂ)
    (hM : conjugate P (assemblyCombination T c) = step3J4 + θ • 1)
    (hz : ∀ a, frameCombination T P a 3 0 = 0)
    (hgeneral : ∀ K L : Submodule ℂ AssemblyVector, K ≠ ⊤ → L ≠ ⊤ →
      ∃ a, a ∉ K ∧ a ∉ L ∧ Genuine (assemblyCombination T c) (assemblyCombination T a)) :
    AssemblySmallSlice T := by
  rcases common_eigenline_of_orientation T P
    (one_orientation_of_general T P c θ hM hz hgeneral) with
    ⟨v, d, hv, h⟩ | ⟨v, d, hv, h⟩
  · exact smallSlice_of_right_eigenvector T v hv d h
  · exact smallSlice_of_left_eigenvector T v hv d h

/-- Length four is excluded under standing when general genuine members can
avoid both proper eigenline conditions. -/
theorem not_standing_of_general (T : Tensor3 ℂ 4 4 4) (P : AssemblyMatrixˣ)
    (c : AssemblyVector) (θ : ℂ)
    (hM : conjugate P (assemblyCombination T c) = step3J4 + θ • 1)
    (hz : ∀ a, frameCombination T P a 3 0 = 0)
    (hgeneral : ∀ K L : Submodule ℂ AssemblyVector, K ≠ ⊤ → L ≠ ⊤ →
      ∃ a, a ∉ K ∧ a ∉ L ∧ Genuine (assemblyCombination T c) (assemblyCombination T a)) :
    ¬ AssemblyStanding T := by
  intro hT
  exact hT.2.1 (smallSlice_of_general T P c θ hM hz hgeneral)

/-- Dense actual sums suffice for the general-member argument. There is no
claim that an individual boundary member admits a genuine decomposition. -/
theorem not_standing_of_dense_genuine (T : Tensor3 ℂ 4 4 4) (P : AssemblyMatrixˣ)
    (c : AssemblyVector) (θ : ℂ)
    (hM : conjugate P (assemblyCombination T c) = step3J4 + θ • 1)
    (hz : ∀ a, frameCombination T P a 3 0 = 0)
    (hdense : Dense {a | Genuine (assemblyCombination T c) (assemblyCombination T a)}) :
    ¬ AssemblyStanding T :=
  not_standing_of_general T P c θ hM hz (genuine_avoid_two_of_dense T c hdense)

/-- The finite-exception version is entirely algebraic: generality is
expressed by actual decompositions outside finitely many proper subspaces. -/
theorem not_standing_of_finite_exceptions {ι : Type*} [Finite ι]
    (T : Tensor3 ℂ 4 4 4) (P : AssemblyMatrixˣ) (c : AssemblyVector) (θ : ℂ)
    (hM : conjugate P (assemblyCombination T c) = step3J4 + θ • 1)
    (hz : ∀ a, frameCombination T P a 3 0 = 0)
    (E : ι → Submodule ℂ AssemblyVector) (hE : ∀ i, E i ≠ ⊤)
    (hg : ∀ a, (∀ i, a ∉ E i) →
      Genuine (assemblyCombination T c) (assemblyCombination T a)) :
    ¬ AssemblyStanding T :=
  not_standing_of_general T P c θ hM hz
    (genuine_avoid_two_of_finite_exceptions T c E hE hg)

/-- Exceptional families may instead be given as matrix spaces. The relevant
properness condition is that none contains the entire slice space. -/
theorem not_standing_of_finite_matrix_exceptions {ι : Type*} [Finite ι]
    (T : Tensor3 ℂ 4 4 4) (P : AssemblyMatrixˣ) (c : AssemblyVector) (θ : ℂ)
    (hM : conjugate P (assemblyCombination T c) = step3J4 + θ • 1)
    (hz : ∀ a, frameCombination T P a 3 0 = 0)
    (E : ι → Submodule ℂ AssemblyMatrix)
    (hE : ∀ i, ∃ a, assemblyCombination T a ∉ E i)
    (hg : ∀ a, (∀ i, assemblyCombination T a ∉ E i) →
      Genuine (assemblyCombination T c) (assemblyCombination T a)) :
    ¬ AssemblyStanding T := by
  let F : ι → Submodule ℂ AssemblyVector := fun i ↦
    (E i).comap (HyperplanePersistence.combinationLinear T)
  have hF : ∀ i, F i ≠ ⊤ := by
    intro i he
    obtain ⟨a, ha⟩ := hE i
    have hm : a ∈ F i := by
      rw [he]
      exact Submodule.mem_top
    exact ha hm
  exact not_standing_of_finite_exceptions T P c θ hM hz F hF hg

end Maxrank444.Step1Closure.CommutantJ4Lines
