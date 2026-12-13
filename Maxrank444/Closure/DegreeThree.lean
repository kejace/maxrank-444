module

public import Maxrank444.Closure.DegreeTwo

/-!
# The degree-three regular quotient

We split a maximal cyclic submodule by correcting a fourth basis vector.
The cubic annihilating relation makes the corrected line invariant.
-/

@[expose] public section

namespace Maxrank444

open scoped BigOperators Polynomial

/-- A degree-three minimal polynomial supplies three independent successive iterates. -/
theorem exists_degreeThree_cyclic_vector (M : Matrix (Fin 4) (Fin 4) ℂ)
    (hM : (minpoly ℂ M).natDegree = 3) :
    ∃ w : Fin 4 → ℂ, LinearIndependent ℂ (fun i : Fin 3 ↦ (M.toLin' ^ i.val) w) := by
  classical
  let f := M.toLin'
  obtain ⟨v, hv⟩ := Module.exists_ker_toSpanSingleton_eq_annihilator
    (R := ℂ[X]) (M := Module.AEval' f)
  let w := (Module.AEval'.of f).symm v
  have hsep (p : ℂ[X]) (hp : (Polynomial.aeval f p) w = 0) :
      Polynomial.aeval f p = 0 := by
    have hpv : p ∈ LinearMap.ker (LinearMap.toSpanSingleton ℂ[X] _ v) := hp
    have hpall := Module.mem_annihilator.mp (hv ▸ hpv)
    apply LinearMap.ext
    intro z
    exact hpall ((Module.AEval'.of f) z)
  have hdeg : (minpoly ℂ f).natDegree = 3 := by simpa [f] using hM
  refine ⟨w, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let p : ℂ[X] := ∑ j : Fin 3, Polynomial.monomial j.val (c j)
  have hp : Polynomial.aeval f p = 0 := hsep p (by
    simpa [p, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one] using hc)
  have hpdeg : p.natDegree ≤ 2 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j _ ↦
      (Polynomial.natDegree_monomial_le _).trans (by omega))
  have hpzero : p = 0 := Polynomial.eq_zero_of_dvd_of_natDegree_lt
    (minpoly.dvd ℂ f hp) (by rw [hdeg]; omega)
  have hi := congrArg (fun q : ℂ[X] ↦ q.coeff i.val) hpzero
  simpa [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
    Fin.val_inj] using hi

/-- Extend a three-vector independent family to a basis in dimension four. -/
theorem exists_basis_extending_three (v : Fin 3 → Fin 4 → ℂ)
    (hv : LinearIndependent ℂ v) :
    ∃ b : Module.Basis (Fin 4) ℂ (Fin 4 → ℂ), ∀ j : Fin 3, b j.castSucc = v j := by
  classical
  have hlt : Submodule.span ℂ (Set.range v) < ⊤ :=
    Submodule.lt_top_of_finrank_lt_finrank (by
      rw [finrank_span_eq_card hv]
      simp)
  obtain ⟨z, hz⟩ : ∃ z, z ∉ Submodule.span ℂ (Set.range v) := by
    by_contra! h
    exact ne_of_lt hlt (Submodule.eq_top_iff'.mpr h)
  refine ⟨basisOfPiSpaceOfLinearIndependent (hv.finSnoc hz), ?_⟩
  intro j
  simp [coe_basisOfPiSpaceOfLinearIndependent]

/-- The degree-three minimal polynomial gives a cubic relation on every vector. -/
theorem exists_degreeThree_cubic_relation (M : Matrix (Fin 4) (Fin 4) ℂ)
    (hM : (minpoly ℂ M).natDegree = 3) :
    ∃ a : Fin 3 → ℂ, ∀ x : Fin 4 → ℂ,
      M.toLin' (M.toLin' (M.toLin' x)) =
        a 0 • x + a 1 • M.toLin' x + a 2 • M.toLin' (M.toLin' x) := by
  let f := M.toLin'
  let p := minpoly ℂ f
  have hd : p.natDegree = 3 := by simpa [p, f] using hM
  have hm : p.Monic := by simpa [p, f] using minpoly.monic (Matrix.isIntegral M)
  have hc : p.coeff 3 = 1 := by simpa [hd] using hm.coeff_natDegree
  have hp : p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X +
      Polynomial.C (p.coeff 2) * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow, hd]
    simp [Finset.sum_range_succ, hc]
  refine ⟨fun i ↦ -p.coeff i.val, ?_⟩
  intro x
  have h := congrArg (fun g : Module.End ℂ (Fin 4 → ℂ) ↦ g x) (minpoly.aeval ℂ f)
  change (Polynomial.aeval f p) x = 0 at h
  rw [hp] at h
  simp only [map_add, map_mul, map_one, Polynomial.aeval_C, Polynomial.aeval_X,
    LinearMap.add_apply, mul_apply_eq_comp, pow_succ, pow_zero,
    Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self] at h
  ext i
  have hi := congrFun h i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
  change f (f (f x)) i = -p.coeff 0 * x i + -p.coeff 1 * f x i +
    -p.coeff 2 * f (f x) i
  linear_combination hi

/-- Correcting the fourth vector splits an invariant line off a maximal cyclic block.
The coordinate condition certifies that the line complements the first three vectors. -/
theorem exists_degreeThree_invariant_line
    (f : Module.End ℂ (Fin 4 → ℂ)) (b : Module.Basis (Fin 4) ℂ (Fin 4 → ℂ))
    (a : Fin 3 → ℂ) (hb0 : f (b 0) = b 1) (hb1 : f (b 1) = b 2)
    (hcubic : ∀ x, f (f (f x)) = a 0 • x + a 1 • f x + a 2 • f (f x)) :
    ∃ (z : Fin 4 → ℂ) (lam : ℂ), b.coord 3 z = 1 ∧ f z = lam • z := by
  classical
  have hb2 : f (b 2) = a 0 • b 0 + a 1 • b 1 + a 2 • b 2 := by
    simpa only [hb0, hb1] using hcubic (b 0)
  let l := b.coord 2
  let α := l (f (b 3))
  let β := l (f (f (b 3)))
  -- This correction lies in the common kernel of l, l ∘ f, and l ∘ f².
  -- The cubic relation makes that kernel invariant.
  let z := b 3 - (β - a 2 * α) • b 0 - α • b 1
  have hz : b.coord 3 z = 1 := by
    simp [z, Module.Basis.coord_apply]
  have hz0 : l z = 0 := by
    simp [z, l, Module.Basis.coord_apply]
  have hz1 : l (f z) = 0 := by
    simp [z, hb0, hb1, l, α, Module.Basis.coord_apply]
  have hz2 : l (f (f z)) = 0 := by
    simp [z, hb0, hb1, hb2, map_sub, map_smul, map_add,
      l, α, β, Module.Basis.coord_apply]
    ring
  have hz3 : l (f (f (f z))) = 0 := by
    rw [hcubic]
    simp only [map_add, map_smul, hz0, hz1, hz2, smul_zero, add_zero]
  have expand (x : Fin 4 → ℂ) :
      x = b.repr x 0 • b 0 + b.repr x 1 • b 1 +
        b.repr x 2 • b 2 + b.repr x 3 • b 3 := by
    simpa only [Fin.sum_univ_four, add_assoc]
      using (b.sum_repr x).symm
  let c := b.repr (f z)
  have hc2 : c 2 = 0 := hz1
  have he1 := congrArg (fun x ↦ l (f x)) (expand (f z))
  have he2 := congrArg (fun x ↦ l (f (f x))) (expand (f z))
  change l (f (f z)) = _ at he1
  change l (f (f (f z))) = _ at he2
  simp only [hz2, map_add, map_smul, hb0, hb1] at he1
  simp only [hz3, map_add, map_smul, hb0, hb1] at he2
  change 0 = c 0 * l (b 1) + c 1 * l (b 2) +
    c 2 * l (f (b 2)) + c 3 * α at he1
  change 0 = c 0 * l (b 2) + c 1 * l (f (b 2)) +
    c 2 * l (f (f (b 2))) + c 3 * β at he2
  have hl0 : l (b 1) = 0 := by simp [l, Module.Basis.coord_apply]
  have hl1 : l (b 2) = 1 := by simp [l, Module.Basis.coord_apply]
  have hl2 : l (f (b 2)) = a 2 := by simp [hb2, l, Module.Basis.coord_apply]
  rw [hl0, hl1, hc2] at he1
  rw [hl1, hl2, hc2] at he2
  have hc1 : c 1 = -α * c 3 := by linear_combination -he1
  have hc0 : c 0 = -(β - a 2 * α) * c 3 := by
    linear_combination -he2 + a 2 * he1
  refine ⟨z, c 3, hz, ?_⟩
  apply b.repr.injective
  ext i
  change c i = _
  fin_cases i <;>
    simp [z, map_sub, map_smul, hc0, hc1, hc2, smul_eq_mul] <;> ring

/-- A maximal cyclic three-dimensional submodule has an invariant scalar complement. -/
theorem gap_regular443DegreeThreeBlock : Regular443DegreeThreeBlockGap := by
  classical
  intro M hM
  let f := M.toLin'
  obtain ⟨w, hw⟩ := exists_degreeThree_cyclic_vector M hM
  obtain ⟨b, hb⟩ := exists_basis_extending_three _ hw
  obtain ⟨a, ha⟩ := exists_degreeThree_cubic_relation M hM
  change ∀ x, f (f (f x)) = a 0 • x + a 1 • f x + a 2 • f (f x) at ha
  have hb0 : b 0 = w := by simpa using hb 0
  have hb1 : b 1 = f w := by simpa [f] using hb 1
  have hb2 : b 2 = f (f w) := by
    simpa [f, pow_succ, mul_apply_eq_comp] using hb 2
  have hfb0 : f (b 0) = b 1 := by rw [hb0, hb1]
  have hfb1 : f (b 1) = b 2 := by rw [hb1, hb2]
  obtain ⟨z, lam, hz, hfz⟩ := exists_degreeThree_invariant_line f b a hfb0 hfb1 ha
  have hli : LinearIndependent ℂ (fun i : Fin 3 ↦ b i.castSucc) :=
    b.linearIndependent.comp _ (Fin.castSucc_injective 3)
  have hker : Submodule.span ℂ (Set.range (fun i : Fin 3 ↦ b i.castSucc)) ≤
      LinearMap.ker (b.coord 3) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change b.coord 3 (b i.castSucc) = 0
    have hi : i.castSucc ≠ (3 : Fin 4) := Fin.castSucc_ne_last i
    simp [Module.Basis.coord_apply, hi]
  have hznot : z ∉ Submodule.span ℂ (Set.range (fun i : Fin 3 ↦ b i.castSucc)) := by
    intro h
    have hzero : b.coord 3 z = 0 := hker h
    exact one_ne_zero (hz.symm.trans hzero)
  let B := basisOfPiSpaceOfLinearIndependent (hli.finSnoc hznot)
  have hB (i : Fin 3) : B i.castSucc = b i.castSucc := by simp [B]
  have hB0 : B 0 = b 0 := hB 0
  have hB1 : B 1 = b 1 := hB 1
  have hB2 : B 2 = b 2 := hB 2
  have hB3 : B 3 = z := by
    change B (Fin.last 3) = z
    simp only [B, coe_basisOfPiSpaceOfLinearIndependent, Fin.snoc_last]
  have hF0 : f (B 0) = B 1 := by simpa only [hB0, hB1] using hfb0
  have hF1 : f (B 1) = B 2 := by simpa only [hB1, hB2] using hfb1
  have hF2 : f (B 2) = a 0 • B 0 + a 1 • B 1 + a 2 • B 2 := by
    simpa only [hF0, hF1] using ha (B 0)
  have hF3 : f (B 3) = lam • B 3 := by simpa only [hB3] using hfz
  have hc : LinearMap.toMatrix B B f = companionThreeScalar a lam := by
    ext i j
    fin_cases j <;> fin_cases i <;>
      simp [LinearMap.toMatrix_apply, hF0, hF1, hF2, hF3, companionThreeScalar]
  let b₀ := Pi.basisFun ℂ (Fin 4)
  refine ⟨b₀.toMatrix B, B.toMatrix b₀, a, lam, b₀.toMatrix_mul_toMatrix_flip B, ?_⟩
  rw [← hc, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
  exact (LinearMap.toMatrix'_toLin' M).symm

/-- Assemble the three minimal-polynomial cases of the regular pencil normal form. -/
theorem gap_regular443NormalForm : Regular443NormalFormGap :=
  gap_regular443NormalForm_of_minpoly_subgaps gap_regular443DegreeFourCyclic
    gap_regular443DegreeThreeBlock gap_regular443DegreeTwoBlock

end Maxrank444
