module

public import Maxrank444.Closure.RepeatedLineZeroZ

/-!
# Spectral closure from the projective no-common-zero condition

The multiaffine argument of §3.2 of `docs/research/step3_final_closure.md`
supplies a separable affine determinant. Its infinity determinant is retained
as an explicit nonvanishing condition during specialization. The geometric
no-common-zero assertion is an input throughout.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.LineZeroSpectral

open scoped BigOperators Polynomial
open Polynomial

@[elab_as_elim]
private lemma fin2_rec {motive : Fin 2 → Prop} (h0 : motive 0) (h1 : motive 1) : ∀ i, motive i := by
  rintro ⟨_ | _ | n, hn⟩; exacts [h0, h1, by omega]

@[elab_as_elim]
private lemma fin4_rec {motive : Fin 4 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2)
    (h3 : motive 3) : ∀ i, motive i := by
  rintro ⟨_ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, by omega]

def parameters (a g : Step3Matrix2) : Fin 4 × Fin 2 → ℂ :=
  fun ij ↦ ![a 0, a 1, g 0, g 1] ij.1 ij.2

theorem parameters_freeA (a g : Step3Matrix2) :
    RepeatedLineZeroZ.freeA (parameters a g) = a := by
  ext i j
  cases i using fin2_rec <;> rfl

theorem parameters_freeG (a g : Step3Matrix2) :
    RepeatedLineZeroZ.freeG (parameters a g) = g := by
  ext i j
  cases i using fin2_rec <;> rfl

/-- The symbolic member at the missing point of the affine chart. -/
def infinityMatrix (P : Fin 3 → Step3Matrix2) (h r : Fin 3 → Step3Vector2) :
    Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4 × Fin 2) ℂ) :=
  !![MvPolynomial.X (0, 0), MvPolynomial.C (P 0 0 0),
      MvPolynomial.C (P 1 0 0), MvPolynomial.C (P 2 0 0);
     MvPolynomial.X (1, 0), MvPolynomial.C (P 0 1 0),
      MvPolynomial.C (P 1 1 0), MvPolynomial.C (P 2 1 0);
     1, MvPolynomial.X (2, 0), MvPolynomial.X (3, 0), MvPolynomial.C (h 2 0);
     0, MvPolynomial.C (r 0 0), MvPolynomial.C (r 1 0), MvPolynomial.C (r 2 0)]

theorem infinityMatrix_eval (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2) (u : Fin 4 × Fin 2 → ℂ) :
    (MvPolynomial.eval u).mapMatrix (infinityMatrix P h r) =
      step3RepeatedResidual P h r (RepeatedLineZeroZ.freeA u)
        (RepeatedLineZeroZ.freeG u) ![1, 0] := by
  ext i j
  cases i using fin4_rec <;> cases j using fin4_rec <;>
    simp [infinityMatrix, step3RepeatedResidual, RepeatedLineZeroZ.freeA,
      RepeatedLineZeroZ.freeG, dotProduct, Fin.sum_univ_succ]

theorem infinityDet_eval (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2) (u : Fin 4 × Fin 2 → ℂ) :
    MvPolynomial.eval u (infinityMatrix P h r).det =
      (step3RepeatedResidual P h r (RepeatedLineZeroZ.freeA u)
        (RepeatedLineZeroZ.freeG u) ![1, 0]).det := by
  rw [RingHom.map_det, infinityMatrix_eval]

/-- The projective hypothesis makes the infinity condition a proper hypersurface. -/
theorem infinityDet_ne_zero (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2)
    (hcommon : ∀ w : Step3Vector2, w ≠ 0 → ∃ a g : Step3Matrix2,
      (step3RepeatedResidual P h r a g w).det ≠ 0) :
    (infinityMatrix P h r).det ≠ 0 := by
  have hw : (![1, 0] : Step3Vector2) ≠ 0 := by
    intro he
    simpa using congrFun he 0
  obtain ⟨a, g, hag⟩ := hcommon ![1, 0] hw
  intro he
  apply hag
  have hv := infinityDet_eval P h r (parameters a g)
  simpa [he, parameters_freeA, parameters_freeG] using hv.symm

theorem residual_linear (P : Fin 3 → Step3Matrix2)
    (h r : Fin 3 → Step3Vector2) (a g : Step3Matrix2) (ξ η : ℂ) :
    step3RepeatedResidual P h r a g ![ξ, η] =
      ξ • step3RepeatedResidual P h r a g ![1, 0] +
        η • step3RepeatedResidual P h r a g ![0, 1] := by
  ext i j
  cases i using fin4_rec <;> cases j using fin4_rec <;>
    simp [step3RepeatedResidual, dotProduct, Fin.sum_univ_succ] <;> ring

/-- The adjugate transport identity used also in `RepeatedTwoNonzeroZ`. -/
theorem adjugate_eval (N M : AssemblyMatrix) (x : ℂ) :
    N.det * (N.adjugate * M).charpoly.eval x = (x • N - N.det • M).det := by
  rw [Matrix.eval_charpoly, ← Matrix.det_mul]
  apply congrArg Matrix.det
  rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.mul_sub,
    Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc N N.adjugate M,
    Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul]

/-- A nonzero change of scale in the affine variable preserves separability. -/
theorem separable_comp_scale (f : ℂ[X]) (hf : f.Separable) (c : ℂ) (hc : c ≠ 0) :
    (f.comp (C c * X)).Separable := by
  change IsCoprime _ _
  rw [derivative_comp, derivative_C_mul_X]
  exact (isCoprime_mul_unit_left_right
    ((isUnit_iff_ne_zero.mpr hc).map C) _ _).mpr
      (IsCoprime.map hf (compRingHom (C c * X)))

/-- Explicit transport from the affine determinant to the characteristic
polynomial, with its only denominator `N.det` recorded as nonzero. -/
theorem charpoly_eq_scaled (N M : AssemblyMatrix) (hN : N.det ≠ 0)
    (f : ℂ[X]) (heval : ∀ z : ℂ, f.eval z = (z • N + M).det) :
    (N.adjugate * M).charpoly =
      C (N.det ^ 3) * f.comp (C (-N.det⁻¹) * X) := by
  apply Polynomial.funext
  intro x
  apply mul_left_cancel₀ hN
  rw [adjugate_eval]
  simp only [eval_mul, eval_C, eval_comp, eval_X]
  rw [heval]
  have hm : x • N - N.det • M =
      (-N.det) • ((-N.det⁻¹ * x) • N + M) := by
    simp [smul_add, smul_smul, ← mul_assoc, hN, sub_eq_add_neg]
  rw [hm, Matrix.det_smul]
  simp only [Fintype.card_fin]
  ring

theorem adjugate_separable (N M : AssemblyMatrix) (hN : N.det ≠ 0)
    (f : ℂ[X]) (hf : f.Separable)
    (heval : ∀ z : ℂ, f.eval z = (z • N + M).det) :
    (N.adjugate * M).charpoly.Separable := by
  rw [charpoly_eq_scaled N M hN f heval]
  exact Separable.unit_mul
    (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero 3 hN)))
    (separable_comp_scale f hf _ (neg_ne_zero.mpr (inv_ne_zero hN)))

/-- Swapping the two pencil coordinates makes the infinity member regular. -/
def swapBasis : Step3Matrix2ˣ :=
  Units.mkOfMulEqOne !![0, 1; 1, 0] !![0, 1; 1, 0] (by
    ext i j
    cases i using fin2_rec <;> cases j using fin2_rec <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_succ])

theorem swapBasis_zero : swapBasis.val 0 = ![0, 1] := rfl

theorem swapBasis_one : swapBasis.val 1 = ![1, 0] := rfl

/-- Exact spectral closure of the multiaffine no-common-zero argument.
No row relation or geometric normal-form condition is needed beyond the
stated projective hypothesis. The infinity determinant is excluded from zero
during the same specialization that makes the affine determinant separable. -/
theorem spectral (P : Fin 3 → Step3Matrix2) (h r : Fin 3 → Step3Vector2)
    (hcommon : ∀ w : Step3Vector2, w ≠ 0 → ∃ a g : Step3Matrix2,
      (step3RepeatedResidual P h r a g w).det ≠ 0) :
    Step3RepeatedSpectral P h r := by
  have haffine : ∀ z : ℂ, ∃ a g : Step3Matrix2,
      (step3RepeatedResidual P h r a g ![z, 1]).det ≠ 0 := by
    intro z
    apply hcommon ![z, 1]
    intro he
    simpa using congrFun he 1
  obtain ⟨u, hu, hs⟩ := RepeatedLineZeroZ.exists_residual_separable P h r
    haffine (infinityMatrix P h r).det (infinityDet_ne_zero P h r hcommon)
  have hN : (step3RepeatedResidual P h r (RepeatedLineZeroZ.freeA u)
      (RepeatedLineZeroZ.freeG u) ![1, 0]).det ≠ 0 := by
    rw [← infinityDet_eval]
    exact hu
  have hsep := adjugate_separable
    (step3RepeatedResidual P h r (RepeatedLineZeroZ.freeA u)
      (RepeatedLineZeroZ.freeG u) ![1, 0])
    (step3RepeatedResidual P h r (RepeatedLineZeroZ.freeA u)
      (RepeatedLineZeroZ.freeG u) ![0, 1]) hN _ hs (fun z ↦ by
        rw [RepeatedLineZeroZ.residual_specialization_eval, residual_linear, one_smul])
  exact ⟨RepeatedLineZeroZ.freeA u, RepeatedLineZeroZ.freeG u, swapBasis,
    by simpa only [swapBasis_one] using hN,
    by simpa only [swapBasis_one, swapBasis_zero] using hsep⟩

/-- The conditional spectral witness yields the exact eight-term rank bound. -/
theorem hasRankLe_eight (P : Fin 3 → Step3Matrix2) (h r : Fin 3 → Step3Vector2)
    (hcommon : ∀ w : Step3Vector2, w ≠ 0 → ∃ a g : Step3Matrix2,
      (step3RepeatedResidual P h r a g w).det ≠ 0) :
    HasRankLe (step3RepeatedTensor P h r) 8 :=
  step3Repeated_hasRankLe_eight P h r (spectral P h r hcommon)

end Maxrank444.LineZeroSpectral
