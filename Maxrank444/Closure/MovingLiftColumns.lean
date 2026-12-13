module

public import Maxrank444.Closure.MovingQuotient

/-!
# Column lifts of the moving character

The two column conclusions of equation (3) in
`docs/research/step3_final_closure.md`. All vectors and operators below
come from the restricted cyclic quotient model.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.MovingLiftColumns

open MovingQuotient
open scoped BigOperators

variable {T : Tensor3 ℂ 4 4 4} {c : AssemblyVector} {ω : AssemblyMatrix}
  {D : Step3RestrictedData T c ω}

/-- Multiplication by the hyperplane generator is the shifted matrix. -/
theorem shift_coordinates (C : RestrictedModel D) (x : AssemblyVector) :
    C.e (((assemblyCombination T c) - D.θ • 1).mulVec x) =
      rootDifference D.θ C.q * C.e x := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    map_sub, map_smul, C.intertwines]
  have hg : rootDifference D.θ C.q = AdjoinRoot.root _ - algebraMap ℂ _ D.θ := by
    simp [rootDifference, map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
      AdjoinRoot.algebraMap_eq]
  simpa only [hg, Algebra.smul_def] using
    (sub_mul (AdjoinRoot.root ((Polynomial.X - Polynomial.C D.θ) * C.q))
      (algebraMap ℂ _ D.θ) (C.e x)).symm

/-- An induced eigen-identity lifts after multiplication by `g`. -/
theorem induced_eigen_lift {R : Type*} [CommRing R] [Algebra ℂ R]
    (g : R) (A : R →ₗ[ℂ] R) (k : Quotient g) (d : ℂ)
    (h : induced g A k = d • k) :
    g * A (embedding g k) = d • embedding g k := by
  simpa only [induced_apply, embedding_projection, map_smul] using
    congrArg (embedding g) h

/-- The actual lifted socle vector. -/
abbrev vector {C : RestrictedModel D} (S : MovingCharacter C) : AssemblyVector :=
  C.e.symm (embedding (rootDifference D.θ C.q) S.k)

/-- The root selected by the quotient character. -/
abbrev eigenvalue {C : RestrictedModel D} (S : MovingCharacter C) : ℂ :=
  S.ρ (projection (rootDifference D.θ C.q) (AdjoinRoot.root _))

/-- The column used below is nonzero and has the selected eigenvalue. -/
theorem vector_spec {C : RestrictedModel D} (S : MovingCharacter C) :
    vector S ≠ 0 ∧ (assemblyCombination T c).mulVec (vector S) =
      eigenvalue S • vector S :=
  S.lifted_eigenvector

/-- A quotient eigen-identity gives a column identity in the original coordinates. -/
theorem shift_of_induced {C : RestrictedModel D} (S : MovingCharacter C)
    (A : AssemblyMatrix) (d : ℂ)
    (h : induced (rootDifference D.θ C.q) (C.operator A) S.k = d • S.k) :
    ((assemblyCombination T c) - D.θ • 1).mulVec (A.mulVec (vector S)) =
      d • vector S := by
  apply C.e.injective
  rw [shift_coordinates, map_smul]
  simpa only [vector, LinearEquiv.apply_symm_apply, RestrictedModel.operator,
    LinearEquiv.conj_apply_apply, Matrix.toLin'_apply] using
    induced_eigen_lift (rootDifference D.θ C.q) (C.operator A) S.k d h

/-- Independence of the four matrix members gives a coefficient basis. -/
theorem coefficient_frame (hT : T 0 = 1) :
    LinearIndependent ℂ ![Pi.single 0 1, c, D.a, D.b] := by
  let f : AssemblyVector →ₗ[ℂ] AssemblyMatrix :=
    { toFun := assemblyCombination T
      map_add' := fun x y ↦ by simp [assemblyCombination, add_smul, Finset.sum_add_distrib]
      map_smul' := fun s x ↦ by simp [assemblyCombination, mul_smul, Finset.smul_sum] }
  apply LinearIndependent.of_comp f
  convert D.frame using 1
  funext i
  change assemblyCombination T (![Pi.single 0 1, c, D.a, D.b] i) = _
  fin_cases i <;> simp [assemblyCombination, hT]

/-- The shifted action on an eigenvector is scalar subtraction. -/
theorem shift_eigenvector (M : AssemblyMatrix) (θ ν : ℂ) (v : AssemblyVector)
    (hv : M.mulVec v = ν • v) :
    (M - θ • 1).mulVec v = (ν - θ) • v := by
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv, sub_smul]

/-- The kernel of `z - θ` is a line, including at repeated roots. -/
theorem generator_kernel_finrank (C : RestrictedModel D) :
    Module.finrank ℂ (LinearMap.mulLeft ℂ (rootDifference D.θ C.q)).ker = 1 := by
  let _ := C.e.finiteDimensional
  have hd := (LinearMap.mulLeft ℂ (rootDifference D.θ C.q)).finrank_range_add_finrank_ker
  rw [← embedding_range, LinearMap.finrank_range_of_inj (embedding_injective _),
    cofactorQuotient_finrank D.θ C.q C.degree, ← C.e.finrank_eq] at hd
  simp [AssemblyVector] at hd
  omega

/-- Every slice combination is a combination of the recorded four members. -/
theorem slice_frame (hT : T 0 = 1) (w : AssemblyVector) :
    ∃ z : Fin 4 → ℂ,
      assemblyCombination T w = z 0 • 1 + z 1 • assemblyCombination T c +
        z 2 • assemblyCombination T D.a + z 3 • assemblyCombination T D.b := by
  classical
  let b := basisOfPiSpaceOfLinearIndependent (coefficient_frame (D := D) hT)
  let f : AssemblyVector →ₗ[ℂ] AssemblyMatrix :=
    { toFun := assemblyCombination T
      map_add' := fun x y ↦ by simp [assemblyCombination, add_smul, Finset.sum_add_distrib]
      map_smul' := fun s x ↦ by simp [assemblyCombination, mul_smul, Finset.smul_sum] }
  have he := congrArg f (b.sum_repr w)
  simp only [map_sum, map_smul] at he
  change (∑ i, b.repr w i • assemblyCombination T (b i)) = assemblyCombination T w at he
  have hb (i : Fin 4) : b i = ![Pi.single 0 1, c, D.a, D.b] i := by
    simp only [b, coe_basisOfPiSpaceOfLinearIndependent]
  refine ⟨b.repr w, ?_⟩
  simpa [hb, Fin.sum_univ_succ, assemblyCombination, hT, add_assoc] using he.symm

/-- A column killed by the shifted matrix lies in the generator kernel. -/
theorem kernel_coordinates (C : RestrictedModel D) (x : AssemblyVector)
    (hx : ((assemblyCombination T c) - D.θ • 1).mulVec x = 0) :
    C.e x ∈ (LinearMap.mulLeft ℂ (rootDifference D.θ C.q)).ker := by
  simpa only [LinearMap.mem_ker, LinearMap.mulLeft_apply, ← shift_coordinates,
    map_zero] using congrArg C.e hx

/-- Every column killed by the shift is proportional to any nonzero such column. -/
theorem kernel_eq_smul (C : RestrictedModel D) (eθ y : AssemblyVector)
    (hne : eθ ≠ 0)
    (he : ((assemblyCombination T c) - D.θ • 1).mulVec eθ = 0)
    (hy : ((assemblyCombination T c) - D.θ • 1).mulVec y = 0) :
    ∃ a : ℂ, y = a • eθ := by
  have hline := eq_span_singleton_of_mem_of_finrank_eq_one
    (generator_kernel_finrank C) (kernel_coordinates C eθ he)
    (fun hz ↦ hne (C.e.injective (hz.trans (map_zero _).symm)))
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
    (hline ▸ kernel_coordinates C y hy)
  refine ⟨a, C.e.injective ?_⟩
  simpa only [map_smul] using ha.symm

/-- Away from the selected eigenvalue, subtract the explicit eigenvector part. -/
theorem correction_killed (M : AssemblyMatrix) (θ ν d : ℂ) (v y : AssemblyVector)
    (hv : M.mulVec v = ν • v) (hy : (M - θ • 1).mulVec y = d • v)
    (hν : ν ≠ θ) :
    (M - θ • 1).mulVec (y - (d / (ν - θ)) • v) = 0 := by
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, hy, shift_eigenvector M θ ν v hv,
    smul_smul, div_mul_cancel₀ _ (sub_ne_zero.mpr hν), sub_self]

/-- Every slice sends the lifted vector into the inverse image of its own line
under `M - θ I`. -/
theorem slice_shift_scalar {C : RestrictedModel D} (S : MovingCharacter C)
    (hT : T 0 = 1) (w : AssemblyVector) :
    ∃ d : ℂ, ((assemblyCombination T c) - D.θ • 1).mulVec
      ((assemblyCombination T w).mulVec (vector S)) = d • vector S := by
  obtain ⟨z, hz⟩ := slice_frame (D := D) hT w
  obtain ⟨da, ha⟩ : ∃ d : ℂ, ((assemblyCombination T c) - D.θ • 1).mulVec
      ((assemblyCombination T D.a).mulVec (vector S)) = d • vector S :=
    ⟨_, shift_of_induced S _ _ S.a_eigen.1⟩
  obtain ⟨db, hb⟩ : ∃ d : ℂ, ((assemblyCombination T c) - D.θ • 1).mulVec
      ((assemblyCombination T D.b).mulVec (vector S)) = d • vector S :=
    ⟨_, shift_of_induced S _ _ S.b_eigen.1⟩
  have hv := shift_eigenvector _ D.θ (eigenvalue S) (vector S) S.lifted_eigenvector.2
  refine ⟨z 0 * (eigenvalue S - D.θ) +
    z 1 * (eigenvalue S * (eigenvalue S - D.θ)) + z 2 * da + z 3 * db, ?_⟩
  rw [hz]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_smul, (vector_spec S).2, ha, hb, hv,
    smul_smul, add_smul, mul_assoc]

/-- The distinct-root column lies in the plane of the two eigenlines. -/
theorem column_span_of_shift_scalar {C : RestrictedModel D} (S : MovingCharacter C)
    (hν : eigenvalue S ≠ D.θ) (eθ : AssemblyVector) (hne : eθ ≠ 0)
    (he : (assemblyCombination T c).mulVec eθ = D.θ • eθ)
    (y : AssemblyVector) (d : ℂ)
    (hy : ((assemblyCombination T c) - D.θ • 1).mulVec y = d • vector S) :
    y ∈ Submodule.span ℂ {vector S, eθ} := by
  obtain ⟨a, ha⟩ := kernel_eq_smul C eθ
    (y - (d / (eigenvalue S - D.θ)) • vector S) hne
    (by simpa only [sub_self, zero_smul] using
      shift_eigenvector _ D.θ D.θ eθ he)
    (correction_killed _ D.θ (eigenvalue S) d (vector S) y
      S.lifted_eigenvector.2 hy hν)
  refine Submodule.mem_span_pair.mpr ⟨d / (eigenvalue S - D.θ), a, ?_⟩
  simpa only [add_comm] using (sub_eq_iff_eq_add.mp ha).symm

/-- The first column conclusion of (3), for every slice combination. -/
theorem same_root_column {C : RestrictedModel D} (S : MovingCharacter C)
    (hT : T 0 = 1) (hν : eigenvalue S = D.θ) (w : AssemblyVector) :
    (assemblyCombination T w).mulVec (vector S) ∈
      LinearMap.ker (((assemblyCombination T c - D.θ • 1) ^ 2).mulVecLin) := by
  obtain ⟨d, hd⟩ := slice_shift_scalar S hT w
  change ((assemblyCombination T c - D.θ • 1) ^ 2).mulVec
    ((assemblyCombination T w).mulVec (vector S)) = 0
  simp only [pow_two, ← Matrix.mulVec_mulVec, hd, Matrix.mulVec_smul,
    shift_eigenvector _ D.θ (eigenvalue S) (vector S) S.lifted_eigenvector.2,
    hν, sub_self, zero_smul, smul_zero]

/-- The second column conclusion of (3), with any nonzero `θ` eigenvector. -/
theorem distinct_root_column {C : RestrictedModel D} (S : MovingCharacter C)
    (hT : T 0 = 1) (hν : eigenvalue S ≠ D.θ) (eθ : AssemblyVector)
    (hne : eθ ≠ 0) (he : (assemblyCombination T c).mulVec eθ = D.θ • eθ)
    (w : AssemblyVector) :
    (assemblyCombination T w).mulVec (vector S) ∈ Submodule.span ℂ {vector S, eθ} := by
  obtain ⟨d, hd⟩ := slice_shift_scalar S hT w
  exact column_span_of_shift_scalar S hν eθ hne he _ d hd

/-- The first containment in (3), expressed as containment of the slice orbit. -/
theorem same_root_orbit {C : RestrictedModel D} (S : MovingCharacter C)
    (hT : T 0 = 1) (hν : eigenvalue S = D.θ) :
    step3Orbit T (vector S) ≤
      LinearMap.ker (((assemblyCombination T c - D.θ • 1) ^ 2).mulVecLin) := by
  exact Submodule.span_le.mpr (Set.range_subset_iff.mpr (same_root_column S hT hν))

/-- The second column containment in (3), for any nonzero `θ` eigenvector. -/
theorem distinct_root_orbit {C : RestrictedModel D} (S : MovingCharacter C)
    (hT : T 0 = 1) (hν : eigenvalue S ≠ D.θ) (eθ : AssemblyVector)
    (hne : eθ ≠ 0) (he : (assemblyCombination T c).mulVec eθ = D.θ • eθ) :
    step3Orbit T (vector S) ≤ Submodule.span ℂ {vector S, eθ} := by
  exact Submodule.span_le.mpr
    (Set.range_subset_iff.mpr (distinct_root_column S hT hν eθ hne he))

end Maxrank444.MovingLiftColumns
