module

public import Maxrank444.Closure.MovingLiftColumns
public import Maxrank444.Closure.FixedQuadraticSelection
public import Maxrank444.Closure.MovingTangent

/-!
# Selecting the lifted root in the moving quadratic case

The same-root alternative is excluded by the determinant tangent identity.
Centering at the lifted eigenvalue then gives the existential root hypothesis
of `FixedQuadraticIncidence.general_quadric_of_general_exists_root`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.MovingQuadraticSelection

open MovingQuotient MovingLiftColumns
open scoped BigOperators

private theorem jordan_square_kernel (δ : ℂ) (hδ : δ ≠ 0) (x : AssemblyVector)
    (hx : ((FixedQuadratic.jordan δ) ^ 2).mulVec x = 0) :
    x ∈ Submodule.span ℂ {(Pi.single 0 1 : AssemblyVector), Pi.single 1 1} := by
  have h3 := congrFun hx 3
  have h2 := congrFun hx 2
  simp [pow_two, FixedQuadratic.jordan,
    Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h3 h2
  have hx3 : x 3 = 0 := h3.resolve_left hδ
  have hx2 : x 2 = 0 := by
    simpa [hx3, hδ] using h2
  refine Submodule.mem_span_pair.mpr ⟨x 0, x 1, ?_⟩
  ext i
  fin_cases i <;> simp [hx2, hx3]

/-- Multiplication in a normalized block transports back to the original frame. -/
theorem normalized_action (B : AssemblyMatrix) (δ : ℂ) (P : AssemblyMatrixˣ)
    (hP : P.inv * B * P.val = FixedQuadratic.jordan δ) (x : AssemblyVector) :
    B.mulVec (P.val.mulVec x) = P.val.mulVec ((FixedQuadratic.jordan δ).mulVec x) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hP]
  simp only [← Matrix.mul_assoc, P.val_inv, Matrix.one_mul]

/-- The squared kernel is the transported length-two block. -/
theorem normalized_square_kernel (B : AssemblyMatrix) (δ : ℂ) (hδ : δ ≠ 0)
    (P : AssemblyMatrixˣ) (hP : P.inv * B * P.val = FixedQuadratic.jordan δ)
    (x : AssemblyVector) (hx : (B ^ 2).mulVec x = 0) :
    x ∈ Submodule.span ℂ {P.val.mulVec (Pi.single 0 1),
      P.val.mulVec (Pi.single 1 1)} := by
  obtain ⟨y, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr P.isUnit x
  have hy : ((FixedQuadratic.jordan δ) ^ 2).mulVec y = 0 := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr P.isUnit
    simpa only [pow_two, ← Matrix.mulVec_mulVec, normalized_action B δ P hP,
      Matrix.mulVec_zero] using hx
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp (jordan_square_kernel δ hδ y hy)
  refine Submodule.mem_span_pair.mpr ⟨a, b, ?_⟩
  rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_add, hab]

variable {T : Tensor3 ℂ 4 4 4} {c : AssemblyVector} {ω : AssemblyMatrix}
  {D : Step3RestrictedData T c ω}

/-- On the distinct-double-root open, the lifted root differs from the
root of the originally recorded eigen-hyperplane. -/
theorem lifted_root_ne (Q : AssemblyMatrix) (hT : AssemblyStanding T)
    (hQ : Step3Quadratic T Q) (hcyc : AssemblyCyclic (assemblyCombination T c))
    (hn : MvPolynomial.eval c (FixedQuadraticDistinct.distinctPolynomial Q) ≠ 0)
    {C : RestrictedModel D} (S : MovingCharacter C) : eigenvalue S ≠ D.θ := by
  intro heq
  obtain ⟨μ, hμ, hchar⟩ := FixedQuadraticDistinct.distinct_double_roots T Q hT.1 hQ c hn D.θ
    (FixedQuadraticDistinct.charpoly_root_of_eigenrow _ D.θ D.ρ D.rho_ne D.eigenrow)
  obtain ⟨P, hP, hk, _⟩ :=
    FixedQuadraticJordan.restricted_data_normalization D hcyc μ hμ hchar
  let B := assemblyCombination T c - D.θ • 1
  let f := P.val.mulVec (Pi.single 0 1)
  let u := P.val.mulVec (Pi.single 1 1)
  have hδ : μ - D.θ ≠ 0 := sub_ne_zero.mpr hμ.symm
  have hf : f ≠ 0 := by
    intro hz
    have hh := (Matrix.mulVec_injective_iff_isUnit.mpr P.isUnit)
      (hz.trans (Matrix.mulVec_zero P.val).symm)
    exact (by simp : (Pi.single 0 1 : AssemblyVector) ≠ 0) hh
  have hBf : B.mulVec f = 0 := by
    rw [normalized_action B (μ - D.θ) P hP]
    have hz : (FixedQuadratic.jordan (μ - D.θ)).mulVec (Pi.single 0 1) = 0 := by
      ext i
      fin_cases i <;> simp [FixedQuadratic.jordan, Matrix.mulVec, dotProduct,
        Pi.single_apply]
    rw [hz, Matrix.mulVec_zero]
  have he : B.mulVec (vector S) = 0 := by
    simpa only [heq, sub_self, zero_smul] using
      shift_eigenvector _ D.θ (eigenvalue S) (vector S) (vector_spec S).2
  obtain ⟨a, ha⟩ := kernel_eq_smul C (vector S) f (vector_spec S).1 he hBf
  have hinc : ∀ w, (assemblyCombination T w).mulVec (vector S) ∈
      Submodule.span ℂ {vector S, u} := by
    intro w
    have hx := same_root_column S hT.1 heq w
    change (B ^ 2).mulVec ((assemblyCombination T w).mulVec (vector S)) = 0 at hx
    have hs := normalized_square_kernel B (μ - D.θ) hδ P hP _ hx
    change (assemblyCombination T w).mulVec (vector S) ∈ Submodule.span ℂ {f, u} at hs
    obtain ⟨r, s, hrs⟩ := Submodule.mem_span_pair.mp hs
    exact Submodule.mem_span_pair.mpr ⟨r * a, s, by simpa [ha, smul_smul] using hrs⟩
  have hρu : D.ρ ⬝ᵥ u ≠ 0 := by
    intro hz
    obtain ⟨y, hy⟩ := (hk u).mpr hz
    have hy' : FixedQuadratic.hyperplane.mulVec y = (Pi.single 1 1 : AssemblyVector) := by
      apply Matrix.mulVec_injective_iff_isUnit.mpr P.isUnit
      simpa only [Matrix.mulVec_mulVec] using hy
    have hh := FixedQuadraticJordan.hyperplane_range (Pi.single 1 1) |>.mp ⟨y, hy'⟩
    simp at hh
  have hr : B.rank = 3 := by
    rw [← FixedQuadraticTransport.inFrame_rank P B]
    change (P.inv * B * P.val).rank = 3
    rw [hP]
    exact FixedQuadratic.jordan_rank _ hδ
  let b := c - D.θ • Pi.single 0 1
  have hb : assemblyCombination T b = B :=
    FixedQuadraticTransport.shifted_combination T hT.1 c D.θ
  have hρB : Matrix.vecMul D.ρ (assemblyCombination T b) = 0 := by
    rw [hb, Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one, D.eigenrow, sub_self]
  have hBe : (assemblyCombination T b).mulVec (vector S) = 0 := hb.symm ▸ he
  exact MovingQuadratic.same_root_excluded T hT (vector S) u D.ρ (vector_spec S).1
    (MovingTangent.null_vectors_orthogonal T Q hT.1 hQ b (hb.symm ▸ hr)
      _ _ (vector_spec S).1 D.rho_ne hBe hρB) hρu hinc
    (MovingTangent.null_pairing_zero T Q hQ b (hb.symm ▸ hr)
      _ _ (vector_spec S).1 D.rho_ne hBe hρB)

/-- Center at the lifted eigenvalue, so its own eigenvector becomes the null
vector and the recorded root supplies the other nonzero eigencolumn. -/
theorem selected_root_of_character (Q : AssemblyMatrix) (hT : AssemblyStanding T)
    (hQ : Step3Quadratic T Q) (hcyc : AssemblyCyclic (assemblyCombination T c))
    (hn : MvPolynomial.eval c (FixedQuadraticDistinct.distinctPolynomial Q) ≠ 0)
    {C : RestrictedModel D} (S : MovingCharacter C) :
    ∃ ν : ℂ, (assemblyCombination T c - ν • 1).det = 0 ∧
      ∃ (e f : AssemblyVector) (δ : ℂ), e ≠ 0 ∧ f ≠ 0 ∧ δ ≠ 0 ∧
        (assemblyCombination T (c - ν • Pi.single 0 1)).mulVec e = 0 ∧
        (assemblyCombination T (c - ν • Pi.single 0 1)).mulVec f = δ • f ∧
        ∀ d, (assemblyCombination T d).mulVec e ∈ Submodule.span ℂ {e, f} := by
  have hν := lifted_root_ne Q hT hQ hcyc hn S
  have hdet : (assemblyCombination T c - D.θ • 1).det = 0 := by
    apply Matrix.exists_vecMul_eq_zero_iff.mp
    refine ⟨D.ρ, D.rho_ne, ?_⟩
    rw [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one, D.eigenrow, sub_self]
  obtain ⟨f, hf, hBf⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hMf : (assemblyCombination T c).mulVec f = D.θ • f := by
    simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      sub_eq_zero] using hBf
  have he : (assemblyCombination T c - eigenvalue S • 1).mulVec (vector S) = 0 := by
    simpa only [sub_self, zero_smul] using
      shift_eigenvector _ (eigenvalue S) (eigenvalue S) (vector S) (vector_spec S).2
  refine ⟨eigenvalue S, Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨vector S, (vector_spec S).1, he⟩, vector S, f, D.θ - eigenvalue S,
    (vector_spec S).1, hf, sub_ne_zero.mpr hν.symm, ?_, ?_, ?_⟩
  · rw [FixedQuadraticTransport.shifted_combination T hT.1]
    exact he
  · rw [FixedQuadraticTransport.shifted_combination T hT.1]
    exact shift_eigenvector _ _ _ f hMf
  · exact distinct_root_column S hT.1 hν f hf hMf

/-- The existential selected-root hypothesis for quadratic incidence descent.
The selected root is the lifted character eigenvalue, rather than `D.θ`. -/
theorem general_selected_root (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : AssemblyStanding T) (hQ : Step3Quadratic T Q) (hm : Step3MovingInput T) :
    Step3GeneralOn Set.univ (fun c ↦ ∃ ν : ℂ,
      (assemblyCombination T c - ν • 1).det = 0 ∧
        ∃ (e f : AssemblyVector) (δ : ℂ), e ≠ 0 ∧ f ≠ 0 ∧ δ ≠ 0 ∧
          (assemblyCombination T (c - ν • Pi.single 0 1)).mulVec e = 0 ∧
          (assemblyCombination T (c - ν • Pi.single 0 1)).mulVec f = δ • f ∧
          ∀ d, (assemblyCombination T d).mulVec e ∈ Submodule.span ℂ {e, f}) := by
  obtain ⟨p, hp, hg⟩ := FixedQuadraticSelection.project_with_test T _
    (MovingQuotient.character_of_movingInput T hm) _
    (FixedQuadraticDistinct.distinctPolynomial_ne_zero T Q hT.1 hQ)
  refine ⟨p, hp, ?_⟩
  intro c hc hn
  obtain ⟨htest, ω, hdata, D, C, ⟨S⟩⟩ := hg c hc hn
  exact selected_root_of_character Q hT hQ hdata.1 htest S

end Maxrank444.MovingQuadraticSelection
