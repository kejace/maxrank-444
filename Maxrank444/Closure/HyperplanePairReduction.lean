module

public import Maxrank444.Closure.Step1Pfaffian
public import Maxrank444.Closure.CommutingCentralReduction
public import Maxrank444.Closure.HyperplanePersistence

/-!
# Genuine corrections and exceptional eigen-hyperplanes

Exact linear algebra for §2.2–2.3 of `docs/research/step1_omega_pfaffian.md`,
including the distinction between genuine corrections and boundary points
emphasized in `step1_audit_partA.md`.

The genuine branch and the reduction to one fixed exceptional family are proved
here. Excluding that family using the spectral argument of §2.3 remains necessary
to prove `Gap_HyperplanePairReduction`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step1Closure.HyperplanePairReduction

open scoped BigOperators Matrix

/-- Actual membership in the commutant plus the rank-one locus. -/
def Genuine (M A : AssemblyMatrix) : Prop :=
  ∃ (H : AssemblyMatrix) (u v : AssemblyVector),
    M * H = H * M ∧ A = H + Matrix.vecMulVec u v

/-- The rational symmetrizer chart realizes every prescribed value at its
cyclic generator, including values giving singular symmetrizers. -/
theorem form_mulVec_generator (M : AssemblyMatrix) (x r : AssemblyVector)
    (hx : AssemblyCyclicVector M x) :
    (CommutingCentralReduction.form M x r).mulVec x = r := by
  have he := Matrix.nonsing_inv_mul_cancel_right
    (CommutingCentralReduction.frame M x)
    (CommutingCentralReduction.frame M.transpose r)
    ((Matrix.isUnit_iff_isUnit_det _).mp
      (CommutingCentralReduction.frame_isUnit M x hx))
  have hc := congrArg (fun N : AssemblyMatrix ↦ N.col 0) he
  simpa only [CommutingCentralReduction.form, Matrix.col_mul_eq_mulVec_col,
    CommutingCentralReduction.frame_col, Fin.val_zero, pow_zero, Matrix.one_mulVec] using hc

/-- Every map commuting with a cyclic matrix is self-adjoint for every
symmetrizer of that matrix. No nonsingularity assumption is needed. -/
theorem commutant_selfadjoint (M H ω : AssemblyMatrix)
    (hcyc : AssemblyCyclic M) (hH : M * H = H * M)
    (hω : ω.transpose = ω) (hM : ω * M = M.transpose * ω) :
    ω * H = H.transpose * ω := by
  obtain ⟨x, hx⟩ := hcyc
  have hHM : (ω * H) * M = M.transpose * (ω * H) := by
    calc
      (ω * H) * M = ω * (H * M) := Matrix.mul_assoc _ _ _
      _ = ω * (M * H) := by rw [hH]
      _ = M.transpose * (ω * H) := by rw [← Matrix.mul_assoc, hM, Matrix.mul_assoc]
  have hs := (CommutingCentralReduction.form_symmetric_and_selfadjoint
    M x ((ω * H).mulVec x) (CommutingCentralReduction.frame_isUnit M x hx)).1
  rw [CommutingCentralReduction.form_at M (ω * H) x hx hHM] at hs
  simpa only [Matrix.transpose_mul, hω] using hs.symm

/-- A matrix which vanishes on a hyperplane is an actual outer product. -/
theorem outer_product_of_hyperplane_kernel (D : AssemblyMatrix)
    (E : Submodule ℂ AssemblyVector) (hdim : Module.finrank ℂ E = 3)
    (hD : ∀ z ∈ E, D.mulVec z = 0) :
    ∃ u v : AssemblyVector, D = Matrix.vecMulVec u v := by
  have hlt : E < ⊤ := Submodule.lt_top_of_finrank_lt_finrank (by simp [hdim])
  obtain ⟨f, hf, hEf⟩ := E.exists_le_ker_of_lt_top hlt
  have hker : E = f.ker := by
    apply Submodule.eq_of_le_of_finrank_eq hEf
    have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hf
    simp only [Module.finrank_pi, Fintype.card_fin] at hd
    omega
  obtain ⟨t, ht⟩ := LinearMap.surjective hf (1 : ℂ)
  let v := (dotProductEquiv ℂ (Fin 4)).symm f
  have hv (z : AssemblyVector) : v ⬝ᵥ z = f z :=
    DFunLike.congr_fun ((dotProductEquiv ℂ (Fin 4)).apply_symm_apply f) z
  have hDz (z : AssemblyVector) : D.mulVec z = f z • D.mulVec t := by
    have hz : z - f z • t ∈ E := by
      rw [hker]
      change f (z - f z • t) = 0
      simp [ht]
    have he := hD _ hz
    simpa only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_eq_zero] using he
  refine ⟨D.mulVec t, v, ?_⟩
  apply Matrix.ext_iff_mulVec.mpr
  intro z
  rw [Matrix.vecMulVec_mulVec, hv, hDz, op_smul_eq_smul]

/-- Testing every symmetrizer against a cyclic generator detects the entire
vector, rather than only its projection under a nonsingular form. -/
theorem zero_of_isotropic_generator (M D : AssemblyMatrix) (x y : AssemblyVector)
    (hx : AssemblyCyclicVector M x) (hDx : D.mulVec x = 0)
    (hiso : ∀ ω : AssemblyMatrix, ω.transpose = ω →
      ω * M = M.transpose * ω → x ⬝ᵥ (assemblySkewFor ω D).mulVec y = 0) :
    D.mulVec y = 0 := by
  apply dotProduct_eq_zero
  intro r
  rw [dotProduct_comm]
  let ω := CommutingCentralReduction.form M x r
  have hs := CommutingCentralReduction.form_symmetric_and_selfadjoint M x r
    (CommutingCentralReduction.frame_isUnit M x hx)
  have hleft : x ⬝ᵥ (ω * D).mulVec y = r ⬝ᵥ D.mulVec y := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hs.1]
    rw [form_mulVec_generator M x r hx]
  have hright : x ⬝ᵥ (D.transpose * ω).mulVec y = 0 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, hDx, zero_dotProduct]
  simpa only [assemblySkewFor, Matrix.sub_mulVec, dotProduct_sub,
    hleft, hright, sub_zero] using hiso ω hs.1 hs.2

/-- The unit-containing hyperplane argument of §2.2 in cyclic coordinates.
The correction is a genuine outer product, with no closure operation. -/
theorem genuine_of_cyclic_hyperplane (M A : AssemblyMatrix)
    (E : Submodule ℂ AssemblyVector) (hdim : Module.finrank ℂ E = 3)
    (hE : ∀ ω : AssemblyMatrix, ω.transpose = ω → ω * M = M.transpose * ω →
      ∀ x ∈ E, ∀ y ∈ E, x ⬝ᵥ (assemblySkewFor ω A).mulVec y = 0)
    (x : AssemblyVector) (hxE : x ∈ E) (hx : AssemblyCyclicVector M x) :
    Genuine M A := by
  obtain ⟨H, hH, hHx⟩ := step3_cyclic_polynomial_map hx (A.mulVec x)
  have hD : ∀ y ∈ E, (A - H).mulVec y = 0 := by
    intro y hy
    apply zero_of_isotropic_generator M (A - H) x y hx
    · simp only [Matrix.sub_mulVec, hHx, sub_self]
    · intro ω hω hM
      have hHω := commutant_selfadjoint M H ω ⟨x, hx⟩ hH.eq hω hM
      have hskew : assemblySkewFor ω (A - H) = assemblySkewFor ω A := by
        simp only [assemblySkewFor, Matrix.mul_sub, Matrix.transpose_sub,
          Matrix.sub_mul, hHω]
        abel
      rw [hskew]
      exact hE ω hω hM x hxE y hy
  obtain ⟨u, v, huv⟩ := outer_product_of_hyperplane_kernel (A - H) E hdim hD
  exact ⟨H, u, v, hH.eq, (sub_eq_iff_eq_add.mp huv).trans (add_comm _ _)⟩

/-- The linear exceptional family attached to the specified hyperplane.
When `ρ` is an eigenrow, these are the families (3) of §2.2. -/
def exceptionalSpace (M : AssemblyMatrix) (ρ : AssemblyVector) :
    Submodule ℂ AssemblyMatrix where
  carrier := {A | ∀ ω : AssemblyMatrix, ω.transpose = ω →
    ω * M = M.transpose * ω → ∀ x : AssemblyVector, ρ ⬝ᵥ x = 0 →
      ∀ y : AssemblyVector, ρ ⬝ᵥ y = 0 → x ⬝ᵥ (assemblySkewFor ω A).mulVec y = 0}
  zero_mem' := by simp [assemblySkewFor]
  add_mem' := by
    intro A B hA hB ω hω hM x hx y hy
    have he : assemblySkewFor ω (A + B) = assemblySkewFor ω A + assemblySkewFor ω B := by
      simp only [assemblySkewFor, Matrix.mul_add, Matrix.transpose_add, Matrix.add_mul]
      abel
    rw [he, Matrix.add_mulVec, dotProduct_add, hA ω hω hM x hx y hy,
      hB ω hω hM x hx y hy, add_zero]
  smul_mem' := by
    intro a A hA ω hω hM x hx y hy
    have he : assemblySkewFor ω (a • A) = a • assemblySkewFor ω A := by
      simp only [assemblySkewFor, Matrix.mul_smul, Matrix.transpose_smul,
        Matrix.smul_mul, smul_sub]
    rw [he, Matrix.smul_mulVec, dotProduct_smul, hA ω hω hM x hx y hy, smul_zero]

/-- Every nongenuine point of the hyperplane component belongs to an
exceptional family attached to a left eigenrow. -/
theorem genuine_or_exceptional (M A : AssemblyMatrix) (hM : AssemblyCyclic M)
    (hA : HyperplaneComponent M A) :
    Genuine M A ∨ ∃ (θ : ℂ) (ρ : AssemblyVector), ρ ≠ 0 ∧
      Matrix.vecMul ρ M = θ • ρ ∧ A ∈ exceptionalSpace M ρ := by
  obtain ⟨E, hdim, hE⟩ := hA
  by_cases hc : ∃ x ∈ E, AssemblyCyclicVector M x
  · obtain ⟨x, hxE, hx⟩ := hc
    exact Or.inl (genuine_of_cyclic_hyperplane M A E hdim hE x hxE hx)
  obtain ⟨x, hx⟩ := hM
  obtain ⟨θ, ρ, hρ, hρM, hρE⟩ := step3_noncyclic_subspace hx E
    (fun y hy hcy ↦ hc ⟨y, hy, hcy⟩)
  let f := dotProductEquiv ℂ (Fin 4) ρ
  have hf : f ≠ 0 := by simpa only [f, ne_eq, LinearEquiv.map_eq_zero_iff] using hρ
  have hker : E = f.ker := by
    apply Submodule.eq_of_le_of_finrank_eq
      (show E ≤ f.ker from fun y hy ↦ hρE y hy)
    have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hf
    simp only [Module.finrank_pi, Fintype.card_fin] at hd
    exact hdim.trans (Nat.add_right_cancel hd).symm
  refine Or.inr ⟨θ, ρ, hρ, hρM, ?_⟩
  intro ω hω hωM y hy z hz
  exact hE ω hω hωM y (by rw [hker]; exact hy) z (by rw [hker]; exact hz)

/-- Exceptional families depend only on the eigen-hyperplane, so a single
chosen eigenrow at each eigenvalue suffices for finite avoidance. -/
theorem exceptionalSpace_eq_of_eigenrows (M : AssemblyMatrix)
    (hM : AssemblyCyclic M) (ρ σ : AssemblyVector) (θ : ℂ)
    (hρ : ρ ≠ 0) (hσ : σ ≠ 0)
    (hρM : Matrix.vecMul ρ M = θ • ρ) (hσM : Matrix.vecMul σ M = θ • σ) :
    exceptionalSpace M ρ = exceptionalSpace M σ := by
  obtain ⟨x, hx⟩ := hM
  apply le_antisymm
  · intro A hA ω hω hωM y hy z hz
    exact hA ω hω hωM y (step3_eigenrow_kernel hx hρM hσM hσ hy)
      z (step3_eigenrow_kernel hx hρM hσM hσ hz)
  · intro A hA ω hω hωM y hy z hz
    exact hA ω hω hωM y (step3_eigenrow_kernel hx hσM hρM hρ hy)
      z (step3_eigenrow_kernel hx hσM hρM hρ hz)

/-- If no exceptional family contains the slice space, genuine points can
be chosen outside any prescribed proper coefficient subspace. This is the
finite-avoidance step, without an assumption that actual sums are closed. -/
theorem exists_genuine_outside_two (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector)
    (hcyc : AssemblyCyclic (assemblyCombination T c))
    (hspace : ∀ a, HyperplaneComponent (assemblyCombination T c) (assemblyCombination T a))
    (hboundary : ∀ (θ : ℂ) (ρ : AssemblyVector), ρ ≠ 0 →
      Matrix.vecMul ρ (assemblyCombination T c) = θ • ρ →
        ∃ a, assemblyCombination T a ∉ exceptionalSpace (assemblyCombination T c) ρ)
    (K L : Submodule ℂ AssemblyVector) (hK : K ≠ ⊤) (hL : L ≠ ⊤) :
    ∃ a, a ∉ K ∧ a ∉ L ∧ Genuine (assemblyCombination T c) (assemblyCombination T a) := by
  classical
  let M := assemblyCombination T c
  let f : Module.End ℂ AssemblyVector := M.vecMulLinear
  choose r hr using fun θ : f.Eigenvalues ↦
    Module.End.HasEigenvalue.exists_hasEigenvector (f := f) (μ := θ.val) θ.property
  let P (i : f.Eigenvalues) : Submodule ℂ AssemblyVector :=
    (exceptionalSpace M (r i)).comap (HyperplanePersistence.combinationLinear T)
  have hP (i : f.Eigenvalues) : P i ≠ ⊤ := by
    obtain ⟨a, ha⟩ := hboundary i.val (r i) (hr i).2 (hr i).apply_eq_smul
    intro he
    have hm : a ∈ P i := by rw [he]; exact Submodule.mem_top
    exact ha hm
  let W : Option (Option f.Eigenvalues) → Submodule ℂ AssemblyVector :=
    fun i ↦ match i with | none => K | some none => L | some (some j) => P j
  have hW : ∀ i, W i ≠ ⊤ := by
    rintro (_ | (_ | i))
    · exact hK
    · exact hL
    · exact hP i
  obtain ⟨a, ha⟩ := Submodule.exists_forall_notMem_of_forall_ne_top W hW
  refine ⟨a, ha none, ha (some none), ?_⟩
  rcases genuine_or_exceptional M (assemblyCombination T a) hcyc (hspace a) with
    hg | ⟨θ, ρ, hρ, hρM, hA⟩
  · exact hg
  have ht : f.HasEigenvector θ ρ := ⟨Module.End.mem_eigenspace_iff.mpr hρM, hρ⟩
  let i : f.Eigenvalues := ⟨θ, Module.End.hasEigenvalue_of_hasEigenvector ht⟩
  have he := exceptionalSpace_eq_of_eigenrows M hcyc ρ (r i) θ
    hρ (hr i).2 hρM (hr i).apply_eq_smul
  have hAi : assemblyCombination T a ∈ exceptionalSpace M (r i) := by
    rw [← he]
    exact hA
  exact False.elim (ha (some (some i)) hAi)

theorem exists_genuine_outside (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector)
    (hcyc : AssemblyCyclic (assemblyCombination T c))
    (hspace : ∀ a, HyperplaneComponent (assemblyCombination T c) (assemblyCombination T a))
    (hboundary : ∀ (θ : ℂ) (ρ : AssemblyVector), ρ ≠ 0 →
      Matrix.vecMul ρ (assemblyCombination T c) = θ • ρ →
        ∃ a, assemblyCombination T a ∉ exceptionalSpace (assemblyCombination T c) ρ)
    (K : Submodule ℂ AssemblyVector) (hK : K ≠ ⊤) :
    ∃ a, a ∉ K ∧ Genuine (assemblyCombination T c) (assemblyCombination T a) := by
  obtain ⟨a, ha, _, hg⟩ := exists_genuine_outside_two T c hcyc hspace hboundary K K hK hK
  exact ⟨a, ha, hg⟩

/-- Genuine points avoiding proper coefficient subspaces provide two
corrections completing `I,M`. This also applies to a dense set of actual sums. -/
theorem frame_of_genuine_avoidance (T : Tensor3 ℂ 4 4 4)
    (c : AssemblyVector) (hT : AssemblyStanding T)
    (hcyc : AssemblyCyclic (assemblyCombination T c))
    (hchoose : ∀ K : Submodule ℂ AssemblyVector, K ≠ ⊤ →
      ∃ a, a ∉ K ∧ Genuine (assemblyCombination T c) (assemblyCombination T a)) :
    ∃ a d, LinearIndependent ℂ ![1, assemblyCombination T c, assemblyCombination T a,
      assemblyCombination T d] ∧ Genuine (assemblyCombination T c) (assemblyCombination T a) ∧
      Genuine (assemblyCombination T c) (assemblyCombination T d) := by
  let e₀ : AssemblyVector := Pi.single 0 1
  have he₀ : HyperplanePersistence.combinationLinear T e₀ = 1 := by
    change assemblyCombination T (Pi.single 0 1) = 1
    simp [assemblyCombination, Pi.single_apply, hT.1]
  have hpair : LinearIndependent ℂ ![e₀, c] := by
    apply (LinearIndependent.pair_iff' (show e₀ ≠ 0 by
      intro h; have := congrFun h 0; simp [e₀] at this)).mpr
    intro t ht
    apply HyperplanePersistence.cyclic_not_scalar _ hcyc t
    rw [← ht]
    change HyperplanePersistence.combinationLinear T (t • e₀) = _
    rw [map_smul, he₀]
  have hK₂ : Submodule.span ℂ (Set.range ![e₀, c]) ≠ ⊤ :=
    ne_of_lt (Submodule.lt_top_of_finrank_lt_finrank
      (by rw [finrank_span_eq_card hpair]; simp))
  obtain ⟨a, ha, hga⟩ := hchoose _ hK₂
  let w : Fin 3 → AssemblyVector := Fin.snoc ![e₀, c] a
  have hw : LinearIndependent ℂ w := hpair.finSnoc ha
  have hK₃ : Submodule.span ℂ (Set.range w) ≠ ⊤ :=
    ne_of_lt (Submodule.lt_top_of_finrank_lt_finrank
      (by rw [finrank_span_eq_card hw]; simp))
  obtain ⟨d, hd, hgd⟩ := hchoose _ hK₃
  let z : Fin 4 → AssemblyVector := Fin.snoc w d
  have hz : LinearIndependent ℂ z := hw.finSnoc hd
  have hframe := hz.map' (HyperplanePersistence.combinationLinear T)
    (LinearMap.ker_eq_bot.mpr (HyperplanePersistence.combination_injective T hT))
  have heq : (fun i ↦ HyperplanePersistence.combinationLinear T (z i)) =
      ![1, assemblyCombination T c, assemblyCombination T a, assemblyCombination T d] := by
    funext i
    fin_cases i <;> simp [z, w, he₀, HyperplanePersistence.combinationLinear_apply]
  change LinearIndependent ℂ
    (fun i ↦ HyperplanePersistence.combinationLinear T (z i)) at hframe
  rw [heq] at hframe
  exact ⟨a, d, hframe, hga, hgd⟩

theorem commutantPair_of_genuine_avoidance (T : Tensor3 ℂ 4 4 4)
    (c : AssemblyVector) (hT : AssemblyStanding T)
    (hcyc : AssemblyCyclic (assemblyCombination T c))
    (hchoose : ∀ K : Submodule ℂ AssemblyVector, K ≠ ⊤ →
      ∃ a, a ∉ K ∧ Genuine (assemblyCombination T c) (assemblyCombination T a)) :
    CommutantPair T := by
  obtain ⟨a, d, hframe, hga, hgd⟩ := frame_of_genuine_avoidance T c hT hcyc hchoose
  obtain ⟨H, u, v, hH, hA⟩ := hga
  obtain ⟨J, x, y, hJ, hD⟩ := hgd
  exact ⟨c, a, d, H, J, u, v, x, y, hcyc, hframe, hH, hJ, hA, hD⟩

/-- Outside the finitely many exceptional families, the genuine pair
required by `Gap_HyperplanePairReduction` can be chosen exactly. -/
theorem commutantPair_of_no_exceptional_containment (T : Tensor3 ℂ 4 4 4)
    (c : AssemblyVector) (hT : AssemblyStanding T)
    (hcyc : AssemblyCyclic (assemblyCombination T c))
    (hspace : ∀ a, HyperplaneComponent (assemblyCombination T c) (assemblyCombination T a))
    (hboundary : ∀ (θ : ℂ) (ρ : AssemblyVector), ρ ≠ 0 →
      Matrix.vecMul ρ (assemblyCombination T c) = θ • ρ →
        ∃ a, assemblyCombination T a ∉ exceptionalSpace (assemblyCombination T c) ρ) :
    CommutantPair T :=
  commutantPair_of_genuine_avoidance T c hT hcyc
    (exists_genuine_outside T c hcyc hspace hboundary)

/-- A dense family of actual corrections suffices; there is no assertion that
the boundary points themselves admit genuine corrections. -/
theorem commutantPair_of_dense_genuine (T : Tensor3 ℂ 4 4 4)
    (c : AssemblyVector) (hT : AssemblyStanding T)
    (hcyc : AssemblyCyclic (assemblyCombination T c))
    (hdense : Dense {a | Genuine (assemblyCombination T c) (assemblyCombination T a)}) :
    CommutantPair T := by
  apply commutantPair_of_genuine_avoidance T c hT hcyc
  intro K hK
  obtain ⟨a, ha⟩ : ∃ a, a ∉ K := by
    by_contra! h
    exact hK (Submodule.eq_top_iff'.mpr h)
  obtain ⟨b, hbK, hbG⟩ := hdense.inter_open_nonempty (K : Set AssemblyVector)ᶜ
    K.isClosed_of_finiteDimensional.isOpen_compl ⟨a, ha⟩
  exact ⟨b, hbK, hbG⟩

/-- The complete remaining alternative for the requested pair reduction.
The second branch is a single fixed exceptional eigen-hyperplane containing
every slice combination, rather than a pointwise choice of hyperplanes. -/
theorem commutantPair_or_fixed_exceptional (T : Tensor3 ℂ 4 4 4)
    (hT : AssemblyStanding T) (hspace : HyperplaneSpace T) :
    CommutantPair T ∨ ∃ (c : AssemblyVector) (θ : ℂ) (ρ : AssemblyVector),
      AssemblyCyclic (assemblyCombination T c) ∧ ρ ≠ 0 ∧
      Matrix.vecMul ρ (assemblyCombination T c) = θ • ρ ∧
      ∀ a, assemblyCombination T a ∈ exceptionalSpace (assemblyCombination T c) ρ := by
  classical
  obtain ⟨c, hcyc, hc⟩ := hspace
  by_cases hb : ∀ (θ : ℂ) (ρ : AssemblyVector), ρ ≠ 0 →
      Matrix.vecMul ρ (assemblyCombination T c) = θ • ρ →
        ∃ a, assemblyCombination T a ∉ exceptionalSpace (assemblyCombination T c) ρ
  · exact Or.inl (commutantPair_of_no_exceptional_containment T c hT hcyc hc hb)
  push Not at hb
  obtain ⟨θ, ρ, hρ, hρM, hA⟩ := hb
  exact Or.inr ⟨c, θ, ρ, hcyc, hρ, hρM, hA⟩

end Maxrank444.Step1Closure.HyperplanePairReduction
