module

public import Maxrank444.Closure.C3ZeroSupport
public import Maxrank444.Closure.C3TranslatedCoefficients
public import Maxrank444.Closure.C3TranslatedPersistence
public import Maxrank444.Closure.C3SupportTranslate
public import Maxrank444.Closure.C3ScalarTranslate

@[expose] public section

namespace Maxrank444.C3EigenvectorProduct
open Polynomial UpperBound.Step2Cyclic Step2Closure C3Persistence.CyclicAlgebra
open C3AffineRankOne C2SpectralOpen.CyclicWitness C3ZeroProductPairings
open C3SupportTranslate C3TranslatedCoefficients

/-- Translate the supporting eigenvalue to zero, keeping the Frobenius form
and transporting the higher-coefficient conclusion back to the original basis. -/
theorem coefficients_zero (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (A : D m →ₗ[ℂ] D m) (x : (D m)ˣ) (a d : D m)
    (hG : cyclicDifference (companion m) (matrix m hm hd A) (coordinates m hm x.val) =
      Matrix.vecMulVec (coordinates m hm a) (frobeniusRow m hm d))
    (had : a * d ≠ 0) (hxa : φ m hm (x.val * a) = 0) (hxd : φ m hm (x.val * d) = 0)
    (hp : PersistentCollision (companion m) (frobeniusMatrix m)
      (matrix m hm hd A) (coordinates m hm x.val))
    (r : ℂ) (hr : m.IsRoot r) (hz : Lz m (x.val * a * d) = r • (x.val * a * d)) :
    coefficients m hm hd A x.val 2 = 0 ∧ coefficients m hm hd A x.val 3 = 0 := by
  let n := C3SupportTranslate.translate m r
  let hn := translate_monic m hm r
  let hdn := translate_quartic m hd r
  let e := translateEquiv m r
  let y := Units.map e.toMonoidHom x
  let B := e.toLinearEquiv.conj A
  have hB (w : D m) : e (A w) = B (e w) := by
    change e (A w) = e (A (e.symm (e w)))
    rw [e.symm_apply_apply]
  have hp' := C3TranslatedPersistence.persistentCollision_translate m n hm hn hd hdn e r
    (translateEquiv_root m r) (φ_translate m hm hd r) A B hB x.val
    ((C3ScalarTranslate.persistentCollision_sub_scalar _ _ _ _ r).mpr hp)
  have hg : cyclicDifference (companion n) (matrix n hn hdn B) (coordinates n hn y.val) =
      Matrix.vecMulVec (coordinates n hn (e a)) (frobeniusRow n hn (e d)) := by
    have hg₀ := hG
    simp only [frobeniusRow, ← frobeniusMatrix_mulVec] at hg₀ ⊢
    exact cyclicDifference_rank_one_transport m hm hd n hn hdn e (pairing_translate m hm hd r)
      A x a d hg₀
  have hz' : Lz n (y.val * e a * e d) = 0 := by
    change Lz n (e x.val * e a * e d) = 0
    rw [← map_mul, ← map_mul]
    exact zero_support m r _ hz
  obtain ⟨h₂, h₃⟩ := C3ZeroSupport.coefficients_zero n hn hdn B y (e a) (e d) hg
    (by rw [← map_mul]; exact (map_ne_zero_iff e e.injective).mpr had)
    ((pairing_translate m hm hd r x.val a).trans hxa)
    ((pairing_translate m hm hd r x.val d).trans hxd) hp'
    ((translate_eval_zero m r).trans hr) hz'
  exact higher_coefficients_of_translation m hm hd n hn hdn e r (translateEquiv_root m r) A x h₂ h₃

end Maxrank444.C3EigenvectorProduct
