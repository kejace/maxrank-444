module

public import Maxrank444.Closure.ExceptionalSimpleAssembly

@[expose] public section

namespace Maxrank444.Step1Closure
open Polynomial HyperplanePairReduction

/-- A root where the derivative also vanishes occurs at least twice. -/
theorem square_dvd_of_derivative_zero (p : ℂ[X]) (θ : ℂ) (hr : p.IsRoot θ)
    (hd : p.derivative.eval θ = 0) : (X - C θ) ^ 2 ∣ p := by
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr hr
  have hq : q.IsRoot θ := by
    simpa [IsRoot, derivative_mul] using hd
  rw [sq]
  exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr hq)

/-- Exceptional containment at a cyclic member forces a multiple eigenvalue. -/
theorem exceptional_multiple (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (c : AssemblyVector) (hc : AssemblyCyclic (assemblyCombination T c))
    (θ : ℂ) (ρ : AssemblyVector) (hρ : ρ ≠ 0)
    (he : Matrix.vecMul ρ (assemblyCombination T c) = θ • ρ)
    (hh : ∀ a, assemblyCombination T a ∈ exceptionalSpace (assemblyCombination T c) ρ) :
    (X - C θ) ^ 2 ∣ (assemblyCombination T c).charpoly := by
  apply square_dvd_of_derivative_zero _ θ
    (FixedQuadraticDistinct.charpoly_root_of_eigenrow _ θ ρ hρ he)
  by_contra hn
  exact ExceptionalSimpleAssembly.not_contained T hT c hc θ ρ hρ he hn hh

end Maxrank444.Step1Closure
