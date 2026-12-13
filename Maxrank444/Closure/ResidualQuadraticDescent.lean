module

public import Maxrank444.Closure.MovingSimpleAlternative
public import Maxrank444.Closure.ResidualQuadraticPair
public import Maxrank444.Closure.ExceptionalSimpleAssembly
public import Maxrank444.Closure.FixedQuadraticTransport
public import Maxrank444.Closure.RepeatedInvariantExclusion

@[expose] public section

namespace Maxrank444.ResidualQuadraticDescent
open MovingQuotient MovingLiftColumns MovingLinearSelection

/-- Both selected eigenvalues are simple after translation to the residual quadric. -/
def simplePair (T : Tensor3 ℂ 4 4 4) (b : AssemblyVector) : Prop :=
  (assemblyCombination T b).charpoly.derivative.eval 0 ≠ 0 ∧
    ∃ (e f : AssemblyVector) (δ : ℂ), e ≠ 0 ∧ f ≠ 0 ∧ δ ≠ 0 ∧
      (assemblyCombination T b).mulVec e = 0 ∧
      (assemblyCombination T b).mulVec f = δ • f ∧
      (assemblyCombination T b).charpoly.derivative.eval δ ≠ 0 ∧
      ∀ d, (assemblyCombination T d).mulVec e ∈ Submodule.span ℂ {e, f}

theorem centered_pair {T : Tensor3 ℂ 4 4 4} {c : AssemblyVector} {ω : AssemblyMatrix}
    {D : Step3RestrictedData T c ω} {C : RestrictedModel D} (S : MovingCharacter C)
    (hT : AssemblyStanding T) (ell : AssemblyVector →ₗ[ℂ] ℂ) (hf : Step3RepeatedFactor T ell)
    (havoid : ∀ lam, NormalizedLinearEigenvalue T lam → ¬ simpleLinearData T lam c)
    (hs : (assemblyCombination T c).charpoly.derivative.eval (eigenvalue S) ≠ 0) :
    simplePair T (c - eigenvalue S • Pi.single 0 1) := by
  have hd := MovingSimpleAlternative.distinct_of_simple S hs
  have ht := (MovingSimpleAlternative.residual_pair S hT ell hf havoid hs).1
  obtain ⟨f, hf₀, hMf⟩ := MovingRepeatedOrbit.exists_hyperplane_eigenvector D
  have hr := FixedQuadraticDistinct.charpoly_root_of_eigenrow _ D.θ D.ρ D.rho_ne D.eigenrow
  have hz := (ExceptionalSimpleAssembly.shift_simple _ (eigenvalue S) _
    (MovingRepeatedOrbit.eigenvalue_isRoot S) hs).2
  rw [sub_self] at hz
  unfold simplePair
  rw [FixedQuadraticTransport.shifted_combination T hT.1]
  refine ⟨hz, vector S, f, D.θ - eigenvalue S, (vector_spec S).1, hf₀, sub_ne_zero.mpr hd,
    ?_, ?_, (ExceptionalSimpleAssembly.shift_simple _ (eigenvalue S) _ hr ht).2,
    distinct_root_column S hT.1 hd.symm f hf₀ hMf⟩
  · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, (vector_spec S).2, sub_self]
  · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hMf, sub_smul]

/-- A simple zero cannot lie on the repeated factor. -/
theorem on_quadric (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hell : ell (Pi.single 0 1) = 1)
    (Q : AssemblyMatrix)
    (hdet : ∀ c, (assemblyCombination T c).det = ell c ^ 2 * (c ⬝ᵥ Q.mulVec c))
    (b : AssemblyVector) (hb : simplePair T b) : b ⬝ᵥ Q.mulVec b = 0 := by
  obtain ⟨hs, e, _, _, he, _, _, hk, _⟩ := hb
  have hn : ell b ≠ 0 := by
    intro hz
    have hm := (FixedRepeated.repeated_root T hT ell ⟨hell, Q, hdet⟩ b).2
    rw [hz] at hm
    exact hs hm
  have hzero : (assemblyCombination T b).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨e, he, hk⟩
  rw [hdet] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero 2 hn)

theorem not_general (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hell : ell (Pi.single 0 1) = 1)
    (Q : AssemblyMatrix) (hQ : Q.transpose = Q) (h00 : Q 0 0 = 1) (hr : 2 < Q.rank)
    (hdet : ∀ c, (assemblyCombination T c).det = ell c ^ 2 * (c ⬝ᵥ Q.mulVec c)) :
    ¬ Step3GeneralOn {b | b ⬝ᵥ Q.mulVec b = 0} (simplePair T) := by
  rintro ⟨p, hp, hg⟩
  apply RepeatedInvariantExclusion.repeated_invariant_excluded T hT ell ⟨hell, Q, hdet⟩
  apply ResidualQuadraticPair.invariantPlane T Q hT.1 hQ h00 hr ell hell hdet
  · exact ⟨p, hp, fun b hb hpb ↦ (hg b hb hpb).1⟩
  · refine ⟨p, hp, ?_⟩
    intro b hb hpb
    obtain ⟨_, e, f, δ, he, hf, hd, hMe, hMf, hs, hspan⟩ := hg b hb hpb
    exact ⟨e, f, δ, he, hf, hd, hMe, hMf, hspan, hs⟩

end Maxrank444.ResidualQuadraticDescent
