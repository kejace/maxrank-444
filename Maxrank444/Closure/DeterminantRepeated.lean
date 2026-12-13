module

public import Maxrank444.Closure.DeterminantFactors

/-!
# A repeated irreducible determinant factor

The generic separability argument of §2 of `docs/research/step3_final_closure.md`:
square-free determinant factors would specialize to a simple-spectrum member,
contrary to the standing exclusion of diagonalizable regular pencils.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.DeterminantRepeated

open scoped BigOperators Polynomial
open DeterminantFactors

/-- Universal translation followed by passage to the coefficient fraction field. -/
def fieldPencil : Coefficients →+* Polynomial GenericField :=
  (Polynomial.mapRingHom (algebraMap Coefficients GenericField)).comp genericPencil

theorem fieldPencil_apply (P : Coefficients) :
    fieldPencil P = genericFieldFactor P := rfl

/-- Separability and coprimality of the irreducible factors combine without
choosing a splitting field or any numerical eigenvalues. -/
theorem generic_separable_of_squarefree (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (P : Coefficients) (hP : P ∣ step3DeterminantPolynomial T) (hs : Squarefree P) :
    (genericFieldFactor P).Separable := by
  suffices ∀ P : Coefficients, P ∣ step3DeterminantPolynomial T → Squarefree P →
      (fieldPencil P).Separable from this P hP hs
  intro P
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => intro _ hs; exact (hs.ne_zero rfl).elim
  | unit u hu =>
    intro _ _
    exact Polynomial.separable_one.of_dvd (hu.map fieldPencil).dvd
  | mul a i ha hi ih =>
    intro hdiv hs
    simpa only [map_mul, fieldPencil_apply] using
      (generic_factor_separable T hT i ((dvd_mul_right i a).trans hdiv) hi).mul
        (ih ((dvd_mul_left a i).trans hdiv) hs.of_mul_right)
        (generic_factor_coprime T hT i a ((dvd_mul_right i a).trans hdiv) hi
          (fun hd ↦ hi.not_isUnit (hs i (mul_dvd_mul_left i hd))))

/-- A characteristic polynomial has fixed degree, as does its derivative in
characteristic zero, so its resultant commutes with coefficient specialization. -/
theorem generic_resultant_map {K : Type*} [Field K] [CharZero K]
    (T : Tensor3 ℂ 4 4 4) (φ : Coefficients →+* K) :
    φ ((genericMatrix T).charpoly.resultant (genericMatrix T).charpoly.derivative) =
      ((genericMatrix T).map φ).charpoly.resultant
        ((genericMatrix T).map φ).charpoly.derivative := by
  have h := Polynomial.resultant_map_map (genericMatrix T).charpoly
    (genericMatrix T).charpoly.derivative (genericMatrix T).charpoly.natDegree
    (genericMatrix T).charpoly.derivative.natDegree φ
  rw [← Polynomial.derivative_map, ← Matrix.charpoly_map] at h
  simpa only [Polynomial.natDegree_derivative, Matrix.charpoly_natDegree_eq_dim] using h.symm

/-- A square-free determinant supplies a simple-spectrum complex member. The
second coefficient stays nonzero, so the identity and this member can be placed
in an invertible slice frame. -/
theorem exists_simple_spectrum (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (hs : Squarefree (step3DeterminantPolynomial T)) :
    ∃ c : AssemblyVector, c 1 ≠ 0 ∧ (assemblyCombination T c).charpoly.Separable := by
  have hsep := generic_separable_of_squarefree T hT
    (step3DeterminantPolynomial T) dvd_rfl hs
  change ((genericPencil (step3DeterminantPolynomial T)).map
    (algebraMap Coefficients GenericField)).Separable at hsep
  rw [generic_determinant_charpoly T hT, ← Matrix.charpoly_map] at hsep
  let R := (genericMatrix T).charpoly.resultant (genericMatrix T).charpoly.derivative
  have hfield : algebraMap Coefficients GenericField R ≠ 0 := by
    dsimp only [R]
    rw [generic_resultant_map]
    exact Polynomial.resultant_ne_zero _ _ hsep
  have hR : R ≠ 0 := fun hz ↦ hfield (by rw [hz, map_zero])
  obtain ⟨c, hc⟩ : ∃ c : AssemblyVector,
      MvPolynomial.eval c (R * MvPolynomial.X 1) ≠ 0 := by
    by_contra! h
    apply mul_ne_zero hR (MvPolynomial.X_ne_zero (1 : Fin 4))
    exact MvPolynomial.funext fun c ↦ by simpa using h c
  simp only [map_mul, MvPolynomial.eval_X] at hc
  refine ⟨c, right_ne_zero_of_mul hc, ?_⟩
  apply (Polynomial.isUnit_resultant_iff_isCoprime
    (Matrix.charpoly_monic (assemblyCombination T c))).mp
  apply isUnit_iff_ne_zero.mpr
  have he := generic_resultant_map T (MvPolynomial.eval c)
  rw [generic_matrix_eval] at he
  rw [← he]
  exact left_ne_zero_of_mul hc

/-- Simple spectrum provides an actual diagonalizing matrix and its inverse. -/
theorem diagonal_form_of_separable (A : AssemblyMatrix) (hA : A.charpoly.Separable) :
    ∃ (S : AssemblyMatrix) (d : AssemblyVector),
      IsUnit S.det ∧ A = S * Matrix.diagonal d * S⁻¹ := by
  classical
  have hc : Fintype.card (A.charpoly.rootSet ℂ) = Fintype.card (Fin 4) := by
    rw [Polynomial.card_rootSet_eq_natDegree hA (IsAlgClosed.splits _)]
    simp
  let e : Fin 4 ≃ A.charpoly.rootSet ℂ := (Fintype.equivOfCardEq hc).symm
  let d : AssemblyVector := fun i ↦ (e i).val
  have hd : Function.Injective d := Subtype.val_injective.comp e.injective
  have he (i : Fin 4) : Module.End.HasEigenvalue A.toLin' (d i) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    simpa [d, Polynomial.IsRoot, Polynomial.aeval_def] using
      Polynomial.aeval_eq_zero_of_mem_rootSet (e i).property
  choose v hv using fun i ↦ (he i).exists_hasEigenvector
  let b := basisOfPiSpaceOfLinearIndependent
    (Module.End.eigenvectors_linearIndependent' A.toLin' d hd v hv)
  have hb (i : Fin 4) : A.toLin' (b i) = d i • b i := by
    simpa [b] using (hv i).apply_eq_smul
  let b₀ := Pi.basisFun ℂ (Fin 4)
  let S := b₀.toMatrix b
  let V := b.toMatrix b₀
  have hSV : S * V = 1 := b₀.toMatrix_mul_toMatrix_flip b
  refine ⟨S, d, Matrix.isUnit_det_of_right_inverse hSV, ?_⟩
  have hAS : A * S = S * Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal]
    have hij := congrFun (hb j) i
    simpa [S, b₀, Module.Basis.toMatrix_apply, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm] using hij
  calc
    A = A * (S * V) := by rw [hSV, Matrix.mul_one]
    _ = S * Matrix.diagonal d * S⁻¹ := by
      rw [← Matrix.mul_assoc, hAS, Matrix.inv_eq_right_inv hSV]

/-- Replace row one of the identity slice frame by a vector whose coefficient
there is nonzero. The determinant is exactly that coefficient. -/
theorem coefficient_frame (c : AssemblyVector) (hc : c 1 ≠ 0) :
    ∃ F : AssemblyMatrixˣ, F.val 0 = (1 : AssemblyMatrix) 0 ∧ F.val 1 = c := by
  classical
  let F : AssemblyMatrix := Matrix.updateRow 1 1 c
  have hsum : (∑ k, c k • (1 : AssemblyMatrix) k) = c := by
    ext i
    simp [Matrix.one_apply]
  have hdet : F.det = c 1 := by
    simpa only [hsum, Matrix.det_one, smul_eq_mul, mul_one] using
      Matrix.det_updateRow_sum (1 : AssemblyMatrix) 1 c
  obtain ⟨Fu, hFu⟩ := (Matrix.isUnit_iff_isUnit_det F).mpr
    (isUnit_iff_ne_zero.mpr (hdet ▸ hc))
  refine ⟨Fu, ?_, ?_⟩
  · rw [hFu]
    exact Matrix.updateRow_ne (by decide : (0 : Fin 4) ≠ 1)
  · rw [hFu]
    exact Matrix.updateRow_self

/-- The simple-spectrum member gives precisely the excluded pencil, including
the inverse change of slice coordinates in `AssemblyReducesTo`. -/
theorem pencil_of_separable_member (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (c : AssemblyVector) (hc : c 1 ≠ 0)
    (hsep : (assemblyCombination T c).charpoly.Separable) :
    AssemblyDiagonalizablePencil T := by
  classical
  obtain ⟨S, d, hS, hd⟩ := diagonal_form_of_separable (assemblyCombination T c) hsep
  obtain ⟨F, h0, h1⟩ := coefficient_frame c hc
  let U : Tensor3 ℂ 4 4 4 := fun k ↦ ∑ l, F.val k l • T l
  have hU0 : U 0 = 1 := by
    change (∑ l, F.val 0 l • T l) = 1
    rw [h0]
    simp [Matrix.one_apply, hT]
  have hU1 : U 1 = S * Matrix.diagonal d * S⁻¹ := by
    change (∑ l, F.val 1 l • T l) = _
    rw [h1]
    exact hd
  have hback : (fun k ↦ ∑ l, F.inv k l • U l) = T := by
    funext k
    change (∑ l, F.inv k l • (∑ j, F.val l j • T j)) = T k
    calc
      _ = ∑ j, (F.inv * F.val) k j • T j := by
        simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
        exact Finset.sum_comm
      _ = T k := by rw [F.inv_val]; simp [Matrix.one_apply]
  refine ⟨U, ⟨1, 1, F⁻¹, 0, ?_⟩, hU0, S, d, hS, hU1⟩
  have hFinv : (F⁻¹).val = F.inv := rfl
  simpa only [assemblyPermute, Matrix.cons_val_zero, Units.val_one, hFinv,
    Matrix.one_mul, Matrix.mul_one] using hback.symm

/-- The standing diagonalizable-pair exclusion rules out a square-free
homogeneous determinant. Cyclicity is not needed for this step. -/
theorem determinant_not_squarefree (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T) :
    ¬ Squarefree (step3DeterminantPolynomial T) := by
  intro hs
  obtain ⟨c, hc, hsep⟩ := exists_simple_spectrum T hT.1 hs
  exact hT.2.2 (pencil_of_separable_member T hT.1 c hc hsep)

/-- An irreducible squared divisor exists under the standing exclusions. -/
theorem exists_repeated_irreducible (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T) :
    ∃ G : Coefficients, Irreducible G ∧ G ^ 2 ∣ step3DeterminantPolynomial T := by
  by_contra h
  apply determinant_not_squarefree T hT
  apply (squarefree_iff_no_irreducibles (determinant_ne_zero T hT.1)).mpr
  intro G hG hd
  exact h ⟨G, hG, by simpa only [pow_two] using hd⟩

/-- The repeated-factor conclusion with the cyclicity hypothesis of
`Gap_Step3DeterminantFactors`, ready for the remaining degree classification. -/
theorem exists_repeated_irreducible_of_cyclic (T : Tensor3 ℂ 4 4 4)
    (hT : AssemblyStanding T) (_hcyc : ∃ c, AssemblyCyclic (assemblyCombination T c)) :
    ∃ G : Coefficients, Irreducible G ∧ G ^ 2 ∣ step3DeterminantPolynomial T :=
  exists_repeated_irreducible T hT

end Maxrank444.DeterminantRepeated
