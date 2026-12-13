module

public import Maxrank444.Closure.C3MomentPoles
public import Maxrank444.Closure.C3RankTwoTerminal

@[expose] public section

namespace Maxrank444.C3MomentQuotient
open Polynomial UpperBound.Step2Cyclic C3MomentExpansion C3MomentNormSymmetry
open C3RankTwoTerminal C3MomentPoles

variable (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)

noncomputable def denominator (x a d : D m) : R :=
  scalarNumerator m (frobeniusPair m hm (x * a * d))

noncomputable def numerator (x a d : D m) (β γ : ℂ) : R :=
  let l := frobeniusPair m hm (x * a * d)
  B m hm x a d β γ (scalarNumerator m (translateFunctional m l (AdjoinRoot.root m)))
    (scalarNumerator m (translateFunctional m l (AdjoinRoot.root m ^ 2)))

include hd in
/-- The nonsingular norm chart suffices to recover a single global linear
    quotient. Its undivided identity holds even where the pairing vanishes. -/
theorem linear_quotient (x : (D m)ˣ) (a d : D m) (had : a * d ≠ 0) (β γ : ℂ)
    (P : C3MomentIntegrality.Mat)
    (h : ∀ s : Fin 4 → ℂ, MvPolynomial.eval s (N m) ≠ 0 →
      (MvPolynomial.eval s (denominator m hm x.val a d) • (MvPolynomial.eval s).mapMatrix P +
        (MvPolynomial.eval s (N m) * MvPolynomial.eval s (numerator m hm x.val a d β γ)) •
          (1 : AssemblyMatrix)).det = 0) :
    ∃ L : D m →ₗ[ℂ] ℂ, ∀ u : D m,
      MvPolynomial.eval (coordinates m hm u) (numerator m hm x.val a d β γ) =
        MvPolynomial.eval (coordinates m hm u) (denominator m hm x.val a d) * L u := by
  let l := frobeniusPair m hm (x.val * a * d)
  have hg : x.val * a * d ≠ 0 := by
    rw [mul_assoc]
    intro hz
    apply had
    simpa only [← mul_assoc, x.inv_val, one_mul, mul_zero] using
      congrArg (fun z : D m ↦ x.inv * z) hz
  obtain ⟨y, hy⟩ := frobenius_form_nonzero m hm hd _ hg
  have hl : l ≠ 0 := fun hz ↦ hy (congrArg (fun f : D m →ₗ[ℂ] ℂ ↦ f y) hz)
  have hom := C3MomentNormBound.scalarNumerator_homogeneous m
  obtain ⟨L, he⟩ := C3MomentIntegrality.linear_ratio (N m) (denominator m hm x.val a d)
    (numerator m hm x.val a d β γ) 1 P (C3LeadingSquare.universalMultiplier_det_ne_zero m)
    (numerator_ne_zero m hm hd l hl) (hom l)
    (B_homogeneous m hm x.val a d β γ _ _ (hom _) (hom _))
    (fun s hs ↦ by simpa only [pow_one] using h s hs)
    (fun p hp hn j _ ht ↦ pole_control m hm hd l hl x.val a d β γ p hp hn j ht)
  exact ⟨L.comp (coordinatesEquiv m hm hd).toLinearMap, fun u ↦ he (coordinates m hm u)⟩

end Maxrank444.C3MomentQuotient
