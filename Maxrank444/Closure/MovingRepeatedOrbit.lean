module

public import Maxrank444.Closure.MovingLiftColumns
public import Maxrank444.Closure.MovingRepeated
public import Maxrank444.Closure.FixedRepeatedChoice
public import Maxrank444.Closure.FixedQuadraticSelection
public import Maxrank444.Closure.FixedRepeatedSpectrum

/-!
# Small orbits of moving characters on repeated components

The column inclusions in `MovingLiftColumns` give an orbit of dimension at
most two for every moving character. Cyclicity bounds the square kernel
when the character selects the recorded hyperplane root; otherwise the
orbit lies in the span of two eigenvectors.

The descent statements below leave only the selection of a repeated value
on a nonempty coefficient open as a hypothesis. In particular, they do not
assert the exclusion of a general simple character eigenvalue.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.MovingRepeatedOrbit

open MovingQuotient MovingLiftColumns

/-- A scalar shift of a cyclic four-dimensional matrix has square kernel
of dimension at most two. This uses rank subadditivity for a product,
without choosing a Jordan frame. -/
theorem cyclic_square_kernel_finrank_le_two (M : AssemblyMatrix)
    (hM : AssemblyCyclic M) (θ : ℂ) :
    Module.finrank ℂ (LinearMap.ker ((M - θ • 1) ^ 2).mulVecLin) ≤ 2 := by
  have hr := FixedRepeatedDescent.cyclic_shift_rank_ge_three M hM θ
  have hm := Matrix.rank_mul_ge (M - θ • 1) (M - θ • 1)
  rw [← pow_two] at hm
  have hd := ((M - θ • 1) ^ 2).mulVecLin.finrank_range_add_finrank_ker
  change ((M - θ • 1) ^ 2).rank +
    Module.finrank ℂ (LinearMap.ker ((M - θ • 1) ^ 2).mulVecLin) =
      Module.finrank ℂ AssemblyVector at hd
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd hm
  omega

variable {T : Tensor3 ℂ 4 4 4} {c : AssemblyVector} {ω : AssemblyMatrix}
  {D : Step3RestrictedData T c ω}

/-- The recorded left eigenrow supplies a nonzero right eigenvector at the
same root. No normalization of either eigenvector is required. -/
theorem exists_hyperplane_eigenvector (D : Step3RestrictedData T c ω) :
    ∃ eθ : AssemblyVector, eθ ≠ 0 ∧
      (assemblyCombination T c).mulVec eθ = D.θ • eθ := by
  have hdet : (assemblyCombination T c - D.θ • 1).det = 0 := by
    apply Matrix.exists_vecMul_eq_zero_iff.mp
    refine ⟨D.ρ, D.rho_ne, ?_⟩
    rw [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one,
      D.eigenrow, sub_self]
  obtain ⟨eθ, hne, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨eθ, hne, ?_⟩
  simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    sub_eq_zero] using he

/-- The same-root orbit is contained in a square kernel of dimension at
most two, including Jordan blocks of lengths three and four. -/
theorem same_root_orbit_finrank_le_two {C : RestrictedModel D} (S : MovingCharacter C)
    (hT : T 0 = 1) (hcyc : AssemblyCyclic (assemblyCombination T c))
    (hν : eigenvalue S = D.θ) :
    Module.finrank ℂ (step3Orbit T (vector S)) ≤ 2 :=
  (Submodule.finrank_mono (same_root_orbit S hT hν)).trans
    (cyclic_square_kernel_finrank_le_two _ hcyc D.θ)

/-- At a different root, the two-vector column inclusion bounds the orbit.
This conclusion does not need cyclicity beyond the restricted model. -/
theorem distinct_root_orbit_finrank_le_two {C : RestrictedModel D}
    (S : MovingCharacter C) (hT : T 0 = 1) (hν : eigenvalue S ≠ D.θ) :
    Module.finrank ℂ (step3Orbit T (vector S)) ≤ 2 := by
  obtain ⟨eθ, hne, he⟩ := exists_hyperplane_eigenvector D
  exact MovingRepeated.orbit_finrank_le_two_of_pair T (vector S) eθ
    (distinct_root_column S hT hν eθ hne he)

/-- Every moving character has a nonzero lifted eigenvector with orbit of
dimension at most two, independently of which root it selects. -/
theorem orbit_finrank_le_two {C : RestrictedModel D} (S : MovingCharacter C)
    (hT : T 0 = 1) (hcyc : AssemblyCyclic (assemblyCombination T c)) :
    Module.finrank ℂ (step3Orbit T (vector S)) ≤ 2 := by
  by_cases hν : eigenvalue S = D.θ
  · exact same_root_orbit_finrank_le_two S hT hcyc hν
  · exact distinct_root_orbit_finrank_le_two S hT hν

/-- The lifted eigenvalue is a root of the actual characteristic polynomial,
via the quotient character and the cyclic modulus identity. -/
theorem eigenvalue_isRoot {C : RestrictedModel D} (S : MovingCharacter C) :
    (assemblyCombination T c).charpoly.IsRoot (eigenvalue S) := by
  rw [← C.modulus_eq_charpoly]
  change Polynomial.eval (eigenvalue S) _ = 0
  rw [Polynomial.eval_mul]
  have hr : C.q.eval (eigenvalue S) = 0 :=
    cofactor_character_root D.θ C.q S.ρ
  rw [hr, mul_zero]

/-- Identifying the selected eigenvalue with a repeated-factor value gives
the exact right alternative consumed by finite repeated-factor descent. -/
theorem rightAlternative_of_repeated_value {C : RestrictedModel D}
    (S : MovingCharacter C) (hT : T 0 = 1)
    (hcyc : AssemblyCyclic (assemblyCombination T c))
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hν : eigenvalue S = ell c) :
    FixedRepeatedDescent.rightAlternative T ell c := by
  refine ⟨vector S, (vector_spec S).1, ?_, orbit_finrank_le_two S hT hcyc⟩
  rw [← hν]
  exact (vector_spec S).2

/-- A general family of characters selecting possibly varying repeated
factors already gives the plane input. Finite choice fixes the factor. -/
theorem planeInput_of_general_repeated_characters (T : Tensor3 ℂ 4 4 4)
    (hT : AssemblyStanding T)
    (h : AssemblyGeneral T (fun c ω ↦ ∃ D : Step3RestrictedData T c ω,
      ∃ C : RestrictedModel D, ∃ S : MovingCharacter C,
        ∃ ell : AssemblyVector →ₗ[ℂ] ℂ,
          Step3RepeatedFactor T ell ∧ eigenvalue S = ell c)) :
    Step3PlaneInput T := by
  apply FixedRepeatedChoice.planeInput_of_assemblyGeneral_choice T hT
  obtain ⟨q, hq, h⟩ := h
  refine ⟨q, hq, ?_⟩
  intro c ω hdata hn
  obtain ⟨D, C, S, ell, hf, he⟩ := h c ω hdata hn
  exact ⟨ell, hf, Or.inl (rightAlternative_of_repeated_value S hT.1 hdata.1 ell he)⟩

/-- Intersect the actual moving-character family with a prescribed nonempty
coefficient chart. All selected eigenvalues on that chart may be values of
different repeated factors. No global choice of character or factor is used. -/
theorem planeInput_of_movingInput_of_repeated_values (T : Tensor3 ℂ 4 4 4)
    (hT : AssemblyStanding T) (hm : Step3MovingInput T)
    (p : MvPolynomial (Fin 4) ℂ) (hp : p ≠ 0)
    (hvalues : ∀ c ω, AssemblyCyclicData T c ω → MvPolynomial.eval c p ≠ 0 →
      ∀ (D : Step3RestrictedData T c ω) (C : RestrictedModel D) (S : MovingCharacter C),
        ∃ ell : AssemblyVector →ₗ[ℂ] ℂ,
          Step3RepeatedFactor T ell ∧ eigenvalue S = ell c) :
    Step3PlaneInput T := by
  obtain ⟨q, hq, h⟩ := FixedQuadraticSelection.project_with_test T _
    (character_of_movingInput T hm) p hp
  apply FixedRepeatedChoice.planeInput_of_general_cyclic_choice T hT
  refine ⟨q, hq, ?_⟩
  intro c hc hn
  obtain ⟨htest, ω, hdata, D, C, ⟨S⟩⟩ := h c hc hn
  obtain ⟨ell, hf, he⟩ := hvalues c ω hdata htest D C S
  exact ⟨hdata.1, ell, hf,
    Or.inl (rightAlternative_of_repeated_value S hT.1 hdata.1 ell he)⟩

/-- Conditional closure of the existing moving repeated gap: the sole
additional input is that on a nonempty coefficient chart every character
eigenvalue is a value of some repeated factor. -/
theorem gap_step3MovingRepeated_of_repeated_values
    (hvalues : ∀ (T : Tensor3 ℂ 4 4 4) (ell : AssemblyVector →ₗ[ℂ] ℂ),
      AssemblyStanding T → Step3RepeatedFactor T ell → Step3MovingInput T →
        ∃ p : MvPolynomial (Fin 4) ℂ, p ≠ 0 ∧
          ∀ c ω, AssemblyCyclicData T c ω → MvPolynomial.eval c p ≠ 0 →
            ∀ (D : Step3RestrictedData T c ω) (C : RestrictedModel D)
              (S : MovingCharacter C),
              ∃ ell' : AssemblyVector →ₗ[ℂ] ℂ,
                Step3RepeatedFactor T ell' ∧ eigenvalue S = ell' c) :
    Gap_Step3MovingRepeated := by
  intro T ell hT hf hm
  obtain ⟨p, hp, h⟩ := hvalues T ell hT hf hm
  exact planeInput_of_movingInput_of_repeated_values T hT hm p hp h

/-- Generic spectral classification turns exclusion of simple character
eigenvalues into the repeated-value hypothesis. The discriminant open is
intersected with the supplied open, retaining a nonempty moving family. -/
theorem planeInput_of_movingInput_of_no_simple (T : Tensor3 ℂ 4 4 4)
    (hT : AssemblyStanding T) (ell : AssemblyVector →ₗ[ℂ] ℂ)
    (hf : Step3RepeatedFactor T ell) (hm : Step3MovingInput T)
    (p : MvPolynomial (Fin 4) ℂ) (hp : p ≠ 0)
    (hno : ∀ c ω, AssemblyCyclicData T c ω → MvPolynomial.eval c p ≠ 0 →
      ∀ (D : Step3RestrictedData T c ω) (C : RestrictedModel D) (S : MovingCharacter C),
        (Polynomial.X - Polynomial.C (eigenvalue S)) ^ 2 ∣
          (assemblyCombination T c).charpoly) :
    Step3PlaneInput T := by
  obtain ⟨q, ⟨c₀, _, hq₀⟩, hq⟩ :=
    FixedRepeatedSpectrum.general_spectral_classification T hT.1 ell hf
  have hqne : q ≠ 0 := fun hz ↦ hq₀ (by rw [hz, map_zero])
  apply planeInput_of_movingInput_of_repeated_values T hT hm (p * q)
    (mul_ne_zero hp hqne)
  intro c ω hdata hn D C S
  have hn' : MvPolynomial.eval c p ≠ 0 ∧ MvPolynomial.eval c q ≠ 0 := by
    simpa only [map_mul, mul_ne_zero_iff] using hn
  rcases hq c (Set.mem_univ _) hn'.2 (eigenvalue S) (eigenvalue_isRoot S) with
    hvalue | hsimple
  · exact hvalue
  · exact (hsimple (hno c ω hdata hn'.1 D C S)).elim

/-- The existing moving repeated gap follows conditionally only on the
exclusion of general simple selected eigenvalues. The hypothesis is not
proved here; every orbit bound and repeated-factor descent is unconditional. -/
theorem gap_step3MovingRepeated_of_no_general_simple
    (hno : ∀ (T : Tensor3 ℂ 4 4 4) (ell : AssemblyVector →ₗ[ℂ] ℂ),
      AssemblyStanding T → Step3RepeatedFactor T ell → Step3MovingInput T →
        ∃ p : MvPolynomial (Fin 4) ℂ, p ≠ 0 ∧
          ∀ c ω, AssemblyCyclicData T c ω → MvPolynomial.eval c p ≠ 0 →
            ∀ (D : Step3RestrictedData T c ω) (C : RestrictedModel D)
              (S : MovingCharacter C),
              (Polynomial.X - Polynomial.C (eigenvalue S)) ^ 2 ∣
                (assemblyCombination T c).charpoly) :
    Gap_Step3MovingRepeated := by
  intro T ell hT hf hm
  obtain ⟨p, hp, h⟩ := hno T ell hT hf hm
  exact planeInput_of_movingInput_of_no_simple T hT ell hf hm p hp h

end Maxrank444.MovingRepeatedOrbit
