module

public import Maxrank444.Closure.C3SupportOpen
public import Maxrank444.Closure.C3SupportShift
public import Maxrank444.Closure.C3RankOneFactors

@[expose] public section

namespace Maxrank444.C3SupportTerminal
open Polynomial UpperBound.Step2Cyclic Step2Closure C3Persistence.CyclicAlgebra
open C3AffineRankOne C2SpectralOpen.CyclicWitness C3ZeroProductPairings
open C3DegreeOneAssembly

variable (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)

include hd in
/-- On the normalized chart, it suffices to find a zero of the quotient cubic
for every unit. The chart supplies all other admissibility conditions. -/
theorem terminal (x : (D m)ˣ) (a d : D m) (e : ℂ[X]) (γ : ℂ)
    (he : m = X * e) (hγ : γ ≠ 0) (had : a * d ≠ 0)
    (hz : Lz m (x.val * a * d) = 0)
    (hxa : φ m hm (x.val * a) = 0) (hxd : φ m hm (x.val * d) = 0)
    (hαδ : γ * φ m hm (AdjoinRoot.root m * x.val * a) *
      φ m hm (AdjoinRoot.root m * x.val * d) = 0)
    (hzero : ∀ u : (D m)ˣ,
      (quotientOperator (companion m) (frobeniusMatrix m)
        (γ • Matrix.vecMulVec (coordinates m hm (AdjoinRoot.mk m e))
          ((frobeniusMatrix m).mulVec (coordinates m hm (AdjoinRoot.mk m e))) +
          Matrix.vecMulVec (coordinates m hm a) ((frobeniusMatrix m).mulVec (coordinates m hm d)))
        (coordinates m hm u.val) (coordinates m hm x.val)).charpoly.divX.IsRoot 0) : False := by
  obtain ⟨P, hP, hu, ha, hs⟩ := C3SupportOpen.exists_support_open m hm hd x
  have hg : x.val * a * d ≠ 0 := by
    rw [mul_assoc]
    exact fun h ↦ had (x.isUnit.mul_left_cancel (h.trans (mul_zero _).symm))
  have hM (w : D m) : (companion m).mulVec (coordinates m hm w) =
      coordinates m hm (Lz m w) := by
    apply (coordinatesEquiv m hm hd).symm.injective
    change encode m _ = encode m _
    rw [companion_represents_Lz m hm hd, encode_coordinates m hm hd, encode_coordinates m hm hd]
  have hdx : pairing m hm d x.val = 0 := by rw [pairing_symm]; exact hxd
  rw [mul_assoc γ] at hαδ
  have hprod := (mul_eq_zero.mp hαδ).resolve_left hγ
  simp only [mul_assoc] at hprod
  apply normalized_support_contradiction m hm hd (coordinatesEquiv m hm hd) (companion m)
    (frobeniusMatrix m) (C3RankOneFactors.frobeniusMatrix_transpose m)
    (frobeniusMatrix_selfAdjoint m) hM (row_pairing m hm hd) x a d e γ he hγ hg hz hxa hdx
    hprod P hP ha hs
  intro u h
  obtain ⟨v, rfl⟩ := hu u h
  exact hzero v

open C3MultiplierContribution in
include hd in
theorem unshift_support (u x : (D m)ˣ) (a d : D m) (ε : AssemblyVector)
    (b₀ b₁ β γ : ℂ) (hxa : φ m hm (x.val * a) = 0) (hxd : φ m hm (x.val * d) = 0)
    (hbase : γ • Matrix.vecMulVec ε ((frobeniusMatrix m).mulVec ε) =
      cubicMultiplier (companion m) b₀ b₁ β γ)
    (hr : (pencil m hm u x a (frobeniusRow m hm d) β γ 1).charpoly.divX.IsRoot
      (kappa (companion m) (coordinates m hm x.val) (frobeniusRow m hm u.val) b₁ β γ)) :
    (quotientOperator (companion m) (frobeniusMatrix m)
      (γ • Matrix.vecMulVec ε ((frobeniusMatrix m).mulVec ε) +
        Matrix.vecMulVec (coordinates m hm a) ((frobeniusMatrix m).mulVec (coordinates m hm d)))
      (coordinates m hm u.val) (coordinates m hm x.val)).charpoly.divX.IsRoot 0 := by
  let ω := frobeniusMatrix m
  have hω := C3RankOneFactors.frobeniusMatrix_transpose m
  have hrow (z : D m) (hz : φ m hm (x.val * z) = 0) :
      ω.mulVec (coordinates m hm z) ⬝ᵥ coordinates m hm x.val = 0 := by
    rw [row_pairing m hm hd, pairing_symm]; exact hz
  have hk := C3RigidityTranspose.rank_one_skew_kernel ω _ _ _ _ hω
    (C3DegreeOneOrientation.support_base_selfAdjoint ω ε γ hω) (hrow a hxa) (hrow d hxd)
  have hu : (krylov (matrixF m hm u.val) (coordinates m hm u.val)).det ≠ 0 := by
    simpa only [one_smul] using C3RescaledKrylov.rescaled_krylov_det m hm hd u 1 one_ne_zero
  have hs : (krylov (secularMatrix (companion m) ω (coordinates m hm u.val))
      (coordinates m hm u.val)).det ≠ 0 := by
    simpa only [ω, secularMatrix, frobeniusMatrix_mulVec, matrixF] using hu
  have hne : ω.mulVec (coordinates m hm u.val) ≠ 0 := by
    simpa only [ω, frobeniusMatrix_mulVec, frobeniusRow] using
      C3RankOneCollision.unit_row_ne_zero m hm hd u
  have hT := actual_quotient_left_kernel _ _ _ _ _ hω (frobeniusMatrix_selfAdjoint m) hs hk
  simp only [frobeniusRow, ← frobeniusMatrix_mulVec] at hr
  refine C3SupportRoot.unshift_root _ hne _ _ hT
    (pencil_left_kernel m hm hd u x a _ hu hxa β γ 1) _ ?_ hr
  rw [hbase]
  exact C3SupportShift.shift_on_kernel m hm u x a _ b₀ b₁ β γ hs (hrow d hxd)

end Maxrank444.C3SupportTerminal
