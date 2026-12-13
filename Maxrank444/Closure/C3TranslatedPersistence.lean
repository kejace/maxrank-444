module

public import Maxrank444.Closure.C3CompanionTransport

/-!
# Persistence in translated companion coordinates

The algebra equivalence, its root formula, and preservation of the Frobenius
functional are inputs. Only the change of coordinates is constructed here.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3TranslatedPersistence

open Polynomial Step2Closure UpperBound.Step2Cyclic
open C3Persistence.CyclicAlgebra C2SpectralOpen.CyclicWitness

variable (m n : ℂ[X]) (hm : m.Monic) (hn : n.Monic)
  (hdm : m.natDegree = 4) (hdn : n.natDegree = 4)
  (e : D m ≃ₐ[ℂ] D n)

/-- The supplied algebra equivalence in the two power bases. -/
def coordinateChange : AssemblyVector ≃ₗ[ℂ] AssemblyVector :=
  ((coordinatesEquiv m hm hdm).symm.trans e.toLinearEquiv).trans
    (coordinatesEquiv n hn hdn)

/-- Its matrix is invertible, with inverse given by the inverse linear map. -/
def coordinateMatrix : AssemblyMatrixˣ where
  val := LinearMap.toMatrix' (coordinateChange m n hm hn hdm hdn e).toLinearMap
  inv := LinearMap.toMatrix' (coordinateChange m n hm hn hdm hdn e).symm.toLinearMap
  val_inv := by
    apply Matrix.ext_iff_mulVec.mpr
    simp only [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, Matrix.one_mulVec,
      implies_true]
  inv_val := by
    apply Matrix.ext_iff_mulVec.mpr
    simp only [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, Matrix.one_mulVec,
      implies_true]

/-- The coordinate matrix applies the given algebra equivalence. -/
theorem coordinateMatrix_apply (v : AssemblyVector) :
    (coordinateMatrix m n hm hn hdm hdn e).val.mulVec v =
      coordinates n hn (e (encode m v)) :=
  LinearMap.toMatrix'_mulVec _ _

/-- Decoding the transported coordinates recovers the transported element. -/
theorem encode_coordinateMatrix (v : AssemblyVector) :
    encode n ((coordinateMatrix m n hm hn hdm hdn e).val.mulVec v) =
      e (encode m v) := by
  rw [coordinateMatrix_apply, encode_coordinates n hn hdn]

/-- In particular the fixed vector has precisely the requested coordinates. -/
theorem coordinateMatrix_coordinates (x : D m) :
    (coordinateMatrix m n hm hn hdm hdn e).val.mulVec (coordinates m hm x) =
      coordinates n hn (e x) := by
  rw [coordinateMatrix_apply, encode_coordinates m hm hdm]

/-- The root formula intertwines the shifted companion with the new companion. -/
theorem companion_intertwine (r : ℂ)
    (hroot : e (AdjoinRoot.root m) = AdjoinRoot.root n + algebraMap ℂ (D n) r) :
    (coordinateMatrix m n hm hn hdm hdn e).val * (companion m - r • 1) =
      companion n * (coordinateMatrix m n hm hn hdm hdn e).val := by
  refine Matrix.ext_iff_mulVec.mpr (fun v ↦ (encode_injective n hn hdn) ?_)
  simp only [← Matrix.mulVec_mulVec, encode_coordinateMatrix,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    encode_sub, encode_smul, companion_represents_Lz m hm hdm,
    companion_represents_Lz n hn hdn, Lz, map_sub, map_smul, map_mul,
    hroot, add_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    add_sub_cancel_right]

/-- Preservation of the top coefficient preserves the full Frobenius pairing. -/
theorem pairing_transport
    (hφ : ∀ w : D m, φ n hn (e w) = φ m hm w) (v w : AssemblyVector) :
    (coordinateMatrix m n hm hn hdm hdn e).val.mulVec v ⬝ᵥ
        (frobeniusMatrix n).mulVec
          ((coordinateMatrix m n hm hn hdm hdn e).val.mulVec w) =
      v ⬝ᵥ (frobeniusMatrix m).mulVec w := by
  rw [pairing_coordinates_matrix n hn hdn, pairing_coordinates_matrix m hm hdm,
    encode_coordinateMatrix, encode_coordinateMatrix]
  simpa only [pairing, map_mul] using hφ (encode m v * encode m w)

/-- The Frobenius forms are congruent in the supplied coordinate change. -/
theorem frobeniusMatrix_congruence
    (hφ : ∀ w : D m, φ n hn (e w) = φ m hm w) :
    frobeniusMatrix m =
      (coordinateMatrix m n hm hn hdm hdn e).val.transpose * frobeniusMatrix n *
        (coordinateMatrix m n hm hn hdm hdn e).val := by
  refine Matrix.ext (fun i j ↦ ?_)
  have hpair := pairing_transport m n hm hn hdm hdn e hφ
    (Pi.single i 1) (Pi.single j 1)
  rw [← Matrix.vecMul_transpose (coordinateMatrix m n hm hn hdm hdn e).val
      (Pi.single i 1), ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hpair
  simpa only [single_one_dotProduct, Matrix.mulVec_single_one, Matrix.col_apply]
    using hpair.symm

/-- Transport of the algebra endomorphism gives its matrix intertwiner. -/
theorem operator_intertwine (A : D m →ₗ[ℂ] D m) (A' : D n →ₗ[ℂ] D n)
    (hA : ∀ w, e (A w) = A' (e w)) :
    (coordinateMatrix m n hm hn hdm hdn e).val * matrix m hm hdm A =
      matrix n hn hdn A' * (coordinateMatrix m n hm hn hdm hdn e).val := by
  refine Matrix.ext_iff_mulVec.mpr (fun v ↦ (encode_injective n hn hdn) ?_)
  simpa only [← Matrix.mulVec_mulVec, encode_coordinateMatrix, encode_matrix]
    using hA (encode m v)

/-- Persistence for the shifted old companion transports to the new companion.
No separability or unit hypothesis on the fixed algebra element is required. -/
theorem persistentCollision_translate (r : ℂ)
    (hroot : e (AdjoinRoot.root m) = AdjoinRoot.root n + algebraMap ℂ (D n) r)
    (hφ : ∀ w : D m, φ n hn (e w) = φ m hm w)
    (A : D m →ₗ[ℂ] D m) (A' : D n →ₗ[ℂ] D n)
    (hA : ∀ w, e (A w) = A' (e w)) (x : D m)
    (hp : PersistentCollision (companion m - r • 1) (frobeniusMatrix m)
      (matrix m hm hdm A) (coordinates m hm x)) :
    PersistentCollision (companion n) (frobeniusMatrix n)
      (matrix n hn hdn A') (coordinates n hn (e x)) := by
  simpa only [coordinateMatrix_coordinates] using
    (C3CompanionTransport.persistentCollision_transport
      (companion m - r • 1) (frobeniusMatrix m) (matrix m hm hdm A)
      (companion n) (frobeniusMatrix n) (matrix n hn hdn A')
      (coordinateMatrix m n hm hn hdm hdn e)
      (companion_intertwine m n hm hn hdm hdn e r hroot)
      (frobeniusMatrix_congruence m n hm hn hdm hdn e hφ)
      (operator_intertwine m n hm hn hdm hdn e A A' hA)
      (coordinates m hm x)).mpr hp

end Maxrank444.C3TranslatedPersistence
