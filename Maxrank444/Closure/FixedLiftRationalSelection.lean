module

public import Maxrank444.Closure.Step1Pfaffian

/-!
# Pivot certificates for fixed-root rational lift selection

The common-denominator construction in §6 of `step1_omega_pfaffian.md` uses
Cramer's rule on a selected square minor. All specialization identities below
are identities over the polynomial ring, so no numerical rank test is involved.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step1Closure.FixedLiftRationalSelection

open scoped BigOperators Matrix

abbrev Coeff := MvPolynomial (Fin 4) ℂ

variable {m n : Type*} [Fintype n] [DecidableEq n]

/-- The denominator is the selected square pivot minor. -/
def pivotDenominator (A : Matrix m n Coeff) (rows : n → m) : Coeff :=
  (A.submatrix rows id).det

/-- Each numerator is a replacement-column minor, with one common denominator. -/
def pivotNumerator (A : Matrix m n Coeff) (v : m → Coeff) (rows : n → m) :
    n → Coeff :=
  (A.submatrix rows id).cramer (v ∘ rows)

/-- The rational solution on the selected basic open. -/
def pivotSolution (A : Matrix m n Coeff) (v : m → Coeff) (rows : n → m)
    (c : AssemblyVector) : n → ℂ :=
  fun i ↦ MvPolynomial.eval c (pivotNumerator A v rows i) /
    MvPolynomial.eval c (pivotDenominator A rows)

theorem eval_pivotDenominator (A : Matrix m n Coeff) (rows : n → m)
    (c : AssemblyVector) :
    MvPolynomial.eval c (pivotDenominator A rows) =
      ((A.map (MvPolynomial.eval c)).submatrix rows id).det := by
  exact (MvPolynomial.eval c).map_det_submatrix A rows id

theorem eval_pivotNumerator (A : Matrix m n Coeff) (v : m → Coeff)
    (rows : n → m) (c : AssemblyVector) (i : n) :
    MvPolynomial.eval c (pivotNumerator A v rows i) =
      ((A.map (MvPolynomial.eval c)).submatrix rows id).cramer
        (fun j ↦ MvPolynomial.eval c (v (rows j))) i := by
  simp only [pivotNumerator, Matrix.cramer_apply, RingHom.map_det,
    RingHom.mapMatrix_apply, Matrix.map_updateCol, Matrix.submatrix_map,
    Function.comp_def]

/-- The polynomial identity behind recovery of any consistent solution. -/
theorem cramer_mulVec (A : Matrix n n ℂ) (x : n → ℂ) :
    A.cramer (A.mulVec x) = A.det • x := by
  simp only [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
    Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- No choice remains once the pivot equations have been normalized. -/
theorem cramer_div_eq (A : Matrix n n ℂ) (v x : n → ℂ)
    (hdet : A.det ≠ 0) (hx : A.mulVec x = v) :
    (fun i ↦ A.cramer v i / A.det) = x :=
  funext fun i ↦ calc
    A.cramer v i / A.det = (A.det * x i) / A.det :=
      congrArg (fun z : n → ℂ ↦ z i / A.det)
        ((congrArg A.cramer hx.symm).trans (cramer_mulVec A x))
    _ = x i := mul_div_cancel_left₀ (x i) hdet

/-- For an overdetermined system, the selected minor recovers every solution
of the full system, not merely of the pivot rows. -/
theorem pivotSolution_eq_of_solution (A : Matrix m n Coeff) (v : m → Coeff)
    (rows : n → m) (c : AssemblyVector)
    (hdet : MvPolynomial.eval c (pivotDenominator A rows) ≠ 0)
    (x : n → ℂ)
    (hx : (A.map (MvPolynomial.eval c)).mulVec x = fun j ↦ MvPolynomial.eval c (v j)) :
    pivotSolution A v rows c = x := by
  unfold pivotSolution
  simpa only [eval_pivotNumerator, eval_pivotDenominator] using
    cramer_div_eq ((A.map (MvPolynomial.eval c)).submatrix rows id)
      (fun j ↦ MvPolynomial.eval c (v (rows j))) x
      (by simpa only [eval_pivotDenominator] using hdet)
      (funext fun i ↦ congrFun hx (rows i))

/-- A consistent overdetermined system is solved on its pivot basic open. -/
theorem pivotSolution_solves (A : Matrix m n Coeff) (v : m → Coeff)
    (rows : n → m) (c : AssemblyVector)
    (hdet : MvPolynomial.eval c (pivotDenominator A rows) ≠ 0)
    (hconsistent : ∃ x : n → ℂ,
      (A.map (MvPolynomial.eval c)).mulVec x = fun j ↦ MvPolynomial.eval c (v j)) :
    (A.map (MvPolynomial.eval c)).mulVec (pivotSolution A v rows c) =
      fun j ↦ MvPolynomial.eval c (v j) :=
  hconsistent.elim fun x hx ↦
    (congrArg (A.map (MvPolynomial.eval c)).mulVec
      (pivotSolution_eq_of_solution A v rows c hdet x hx)).trans hx

/-- Any property of a solution is inherited by the rational pivot solution.
This permits transporting the exact rank and invariant-plane certificates. -/
theorem pivotSolution_property (A : Matrix m n Coeff) (v : m → Coeff)
    (rows : n → m) (c : AssemblyVector)
    (hdet : MvPolynomial.eval c (pivotDenominator A rows) ≠ 0)
    (P : (n → ℂ) → Prop)
    (h : ∃ x : n → ℂ,
      (A.map (MvPolynomial.eval c)).mulVec x = (fun j ↦ MvPolynomial.eval c (v j)) ∧ P x) :
    P (pivotSolution A v rows c) :=
  h.elim fun x hx ↦ (congrArg P
    (pivotSolution_eq_of_solution A v rows c hdet x hx.1)).mpr hx.2

/-- Full column rank supplies an actual nonzero square row minor. -/
theorem exists_pivot_of_injective [Fintype m] (A : Matrix m n ℂ)
    (hA : Function.Injective A.mulVec) :
    ∃ rows : n → m, (A.submatrix rows id).det ≠ 0 := by
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℂ A.row
  let : Fintype κ := Fintype.ofInjective a ha
  have hcard : Fintype.card κ = Fintype.card n := calc
    Fintype.card κ = Module.finrank ℂ (Submodule.span ℂ (Set.range (A.row ∘ a))) :=
      (finrank_span_eq_card hli).symm
    _ = Module.finrank ℂ (Submodule.span ℂ (Set.range A.row)) :=
      congrArg (fun E : Submodule ℂ (n → ℂ) ↦ Module.finrank ℂ E) hspan
    _ = A.rank := A.rank_eq_finrank_span_row.symm
    _ = Fintype.card n := (A.rank_eq_finrank_span_cols).trans
      (finrank_span_eq_card (Matrix.mulVec_injective_iff.mp hA))
  refine ⟨a ∘ Fintype.equivOfCardEq hcard.symm, ?_⟩
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp
      (hli.comp _ (Fintype.equivOfCardEq hcard.symm).injective)))

/-- Multiplying by the original domain polynomial retains every old exclusion. -/
def commonDenominator (q : Coeff) (A : Matrix m n Coeff) (rows : n → m) : Coeff :=
  q * pivotDenominator A rows

/-- Rescale every Cramer numerator by the same domain polynomial. -/
def commonNumerator (q : Coeff) (A : Matrix m n Coeff) (v : m → Coeff)
    (rows : n → m) : n → Coeff :=
  fun i ↦ q * pivotNumerator A v rows i

theorem commonDenominator_ne_zero_iff (q : Coeff) (A : Matrix m n Coeff)
    (rows : n → m) (c : AssemblyVector) :
    MvPolynomial.eval c (commonDenominator q A rows) ≠ 0 ↔
      MvPolynomial.eval c q ≠ 0 ∧ MvPolynomial.eval c (pivotDenominator A rows) ≠ 0 := by
  simp only [commonDenominator, map_mul, mul_ne_zero_iff]

/-- Enlarging the denominator does not change the selected solution. -/
theorem commonRatio_eq_pivotSolution (q : Coeff) (A : Matrix m n Coeff)
    (v : m → Coeff) (rows : n → m) (c : AssemblyVector)
    (hq : MvPolynomial.eval c q ≠ 0) :
    (fun i ↦ MvPolynomial.eval c (commonNumerator q A v rows i) /
      MvPolynomial.eval c (commonDenominator q A rows)) = pivotSolution A v rows c := by
  exact funext fun i ↦ calc
    _ = (MvPolynomial.eval c q * MvPolynomial.eval c (pivotNumerator A v rows i)) /
        (MvPolynomial.eval c q * MvPolynomial.eval c (pivotDenominator A rows)) := by
      simp only [commonNumerator, commonDenominator, map_mul]
    _ = _ := mul_div_mul_left _ _ hq

/-- A single certified specialization proves that the full denominator domain
contains a cyclic member. -/
theorem common_basicOpen_nonempty (T : Tensor3 ℂ 4 4 4) (q : Coeff)
    (A : Matrix m n Coeff) (rows : n → m) (c : AssemblyVector)
    (hc : AssemblyCyclic (assemblyCombination T c))
    (hq : MvPolynomial.eval c q ≠ 0)
    (hminor : ((A.map (MvPolynomial.eval c)).submatrix rows id).det ≠ 0) :
    ∃ d : AssemblyVector, AssemblyCyclic (assemblyCombination T d) ∧
      MvPolynomial.eval d (commonDenominator q A rows) ≠ 0 :=
  ⟨c, hc, (commonDenominator_ne_zero_iff q A rows c).mpr
    ⟨hq, (eval_pivotDenominator A rows c).symm ▸ hminor⟩⟩

/-- Exact elimination for a normalized polynomial system of lift coefficients.
The pivot is selected at the witness, and the same minor works throughout the
resulting nonempty basic open. -/
theorem rankTwoLiftFamily_of_polynomial_system [Fintype m]
    (T : Tensor3 ℂ 4 4 4) (q : Coeff) (A : Matrix m (Fin 4) Coeff) (v : m → Coeff)
    (hnonempty : ∃ c : AssemblyVector, AssemblyCyclic (assemblyCombination T c) ∧
      MvPolynomial.eval c q ≠ 0 ∧
      Function.Injective (A.map (MvPolynomial.eval c)).mulVec)
    (hconsistent : ∀ c : AssemblyVector, AssemblyCyclic (assemblyCombination T c) →
      MvPolynomial.eval c q ≠ 0 → ∃ b : AssemblyVector,
        (A.map (MvPolynomial.eval c)).mulVec b = (fun j ↦ MvPolynomial.eval c (v j)) ∧
          InvariantLiftAt T c b) : RankTwoLiftFamily T :=
  hnonempty.elim fun c₀ hc₀ ↦
    (exists_pivot_of_injective (A.map (MvPolynomial.eval c₀)) hc₀.2.2).elim
      fun rows hminor ↦
        ⟨commonDenominator q A rows, commonNumerator q A v rows,
          common_basicOpen_nonempty T q A rows c₀ hc₀.1 hc₀.2.1 hminor,
          fun c hc hr ↦
            (congrArg (InvariantLiftAt T c) (commonRatio_eq_pivotSolution q A v rows c
              ((commonDenominator_ne_zero_iff q A rows c).mp hr).1)).mpr
                (pivotSolution_property A v rows c
                  ((commonDenominator_ne_zero_iff q A rows c).mp hr).2
                  (InvariantLiftAt T c)
                  (hconsistent c hc ((commonDenominator_ne_zero_iff q A rows c).mp hr).1))⟩

/-- A subspace containing the range of `M - λ I` is stable under `M`.
Consequently every Krylov vector stays in it once the initial vector does. -/
theorem powers_mem_of_shift_range_le (M : AssemblyMatrix) (μ : ℂ)
    (E : Submodule ℂ AssemblyVector)
    (hE : LinearMap.range (M - μ • 1).mulVecLin ≤ E)
    (x : AssemblyVector) (hx : x ∈ E) : ∀ k : ℕ, (M ^ k).mulVec x ∈ E :=
  Nat.rec (by simpa only [pow_zero, Matrix.one_mulVec] using hx)
    (fun k ih ↦ by
      simpa only [Matrix.mulVec_mulVec, ← pow_succ'] using
        (show M.mulVec ((M ^ k).mulVec x) ∈ E from by
          simpa only [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
            Matrix.one_mulVec, sub_add_cancel] using
              E.add_mem (hE ⟨(M ^ k).mulVec x, rfl⟩) (E.smul_mem μ ih)))

/-- Modulo the range of a scalar shift, a cyclic vector spans the quotient. -/
theorem cyclic_shift_range_sup_line (M : AssemblyMatrix) (x : AssemblyVector)
    (hx : AssemblyCyclicVector M x) (μ : ℂ) :
    LinearMap.range (M - μ • 1).mulVecLin ⊔ Submodule.span ℂ {x} = ⊤ :=
  let E := LinearMap.range (M - μ • 1).mulVecLin ⊔ Submodule.span ℂ {x}
  let hspan : Submodule.span ℂ (Set.range (fun i : Fin 4 ↦ (M ^ i.val).mulVec x)) = ⊤ :=
    LinearIndependent.span_eq_top_of_card_eq_finrank' hx (by simp)
  top_unique (hspan ▸ Submodule.span_le.mpr
    (fun y ⟨i, hi⟩ ↦ hi ▸ powers_mem_of_shift_range_le M μ E le_sup_left x
      ((le_sup_right : Submodule.span ℂ {x} ≤ E)
        (Submodule.subset_span (Set.mem_singleton x))) i.val))

/-- A scalar shift of a cyclic four-by-four matrix has rank at least three.
In particular a rank-two lift cannot be an affine combination of `I,M`. -/
theorem cyclic_shift_rank_ge_three (M : AssemblyMatrix) (hM : AssemblyCyclic M) (μ : ℂ) :
    3 ≤ (M - μ • 1).rank :=
  hM.elim fun x hx ↦
    let hx₀ : x ≠ 0 := by
      simpa only [Fin.val_zero, pow_zero, Matrix.one_mulVec] using
        (LinearIndependent.ne_zero (0 : Fin 4) hx)
    Nat.le_of_succ_le_succ (show 4 ≤ (M - μ • 1).rank + 1 from calc
      4 = Module.finrank ℂ
          (LinearMap.range (M - μ • 1).mulVecLin ⊔ Submodule.span ℂ {x} :
            Submodule ℂ AssemblyVector) :=
        ((congrArg (fun E : Submodule ℂ AssemblyVector ↦ Module.finrank ℂ E)
          (cyclic_shift_range_sup_line M x hx μ)).trans (by simp)).symm
      _ ≤ (M - μ • 1).rank + 1 := by
        simpa only [Matrix.rank, finrank_span_singleton hx₀] using
          Submodule.finrank_add_le_finrank_add_finrank
            (LinearMap.range (M - μ • 1).mulVecLin) (Submodule.span ℂ {x}))

/-- The eigenspace bound needed for uniqueness of the affine correction. -/
theorem cyclic_shift_kernel_finrank_le_one (M : AssemblyMatrix)
    (hM : AssemblyCyclic M) (μ : ℂ) :
    Module.finrank ℂ (LinearMap.ker (M - μ • 1).mulVecLin) ≤ 1 :=
  Nat.le_of_add_le_add_left (calc
    3 + Module.finrank ℂ (LinearMap.ker (M - μ • 1).mulVecLin) ≤
        (M - μ • 1).rank + Module.finrank ℂ (LinearMap.ker (M - μ • 1).mulVecLin) :=
      Nat.add_le_add_right (cyclic_shift_rank_ge_three M hM μ) _
    _ = 3 + 1 := by
      simpa only [Matrix.rank, Module.finrank_pi, Fintype.card_fin] using
        (M - μ • 1).mulVecLin.finrank_range_add_finrank_ker)

/-- Cyclicity rules out scalar action on any two-plane, including a kernel
plane selected by pivot minors. -/
theorem cyclic_not_scalar_on_plane (M : AssemblyMatrix) (hM : AssemblyCyclic M)
    (K : Submodule ℂ AssemblyVector) (hK : Module.finrank ℂ K = 2) (μ : ℂ) :
    ¬ (∀ x ∈ K, M.mulVec x = μ • x) :=
  fun h ↦ Nat.not_succ_le_self 1 (calc
    2 = Module.finrank ℂ K := hK.symm
    _ ≤ Module.finrank ℂ (LinearMap.ker (M - μ • 1).mulVecLin) :=
      Submodule.finrank_mono (fun x hx ↦ by
        simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
          Matrix.smul_mulVec, Matrix.one_mulVec] using sub_eq_zero.mpr (h x hx))
    _ ≤ 1 := cyclic_shift_kernel_finrank_le_one M hM μ)

/-- The two columns of the affine correction system are independent on a
kernel plane. This is the uniqueness assertion following equation (7). -/
theorem affineRestriction_linearIndependent (M : AssemblyMatrix) (hM : AssemblyCyclic M)
    (K : Submodule ℂ AssemblyVector) (hK : Module.finrank ℂ K = 2) :
    LinearIndependent ℂ ![K.subtype, M.mulVecLin.comp K.subtype] :=
  let hsub : K.subtype ≠ 0 := fun hz ↦ cyclic_not_scalar_on_plane M hM K hK 0
    (fun x hx ↦ by
      simpa only [Submodule.subtype_apply, LinearMap.zero_apply, Matrix.mulVec_zero, zero_smul] using
        congrArg M.mulVec (LinearMap.congr_fun hz ⟨x, hx⟩))
  (LinearIndependent.pair_iff' hsub).mpr fun μ hμ ↦
    cyclic_not_scalar_on_plane M hM K hK μ
      (fun x hx ↦ (LinearMap.congr_fun hμ ⟨x, hx⟩).symm)

/-- A homogeneous affine correction killing the plane has both coefficients
zero; there is no residual freedom in the Gaussian elimination. -/
theorem affineRestriction_zero (M : AssemblyMatrix) (hM : AssemblyCyclic M)
    (K : Submodule ℂ AssemblyVector) (hK : Module.finrank ℂ K = 2)
    (α β : ℂ) (h : ∀ x ∈ K, α • x + β • M.mulVec x = 0) : α = 0 ∧ β = 0 :=
  (LinearIndependent.pair_iff.mp (affineRestriction_linearIndependent M hM K hK)) α β
    (LinearMap.ext fun x ↦ h x.val x.property)

/-- Two affine corrections with the same restriction to a two-plane coincide. -/
theorem affineRestriction_unique (M : AssemblyMatrix) (hM : AssemblyCyclic M)
    (K : Submodule ℂ AssemblyVector) (hK : Module.finrank ℂ K = 2)
    (α β γ δ : ℂ)
    (h : ∀ x ∈ K, α • x + β • M.mulVec x = γ • x + δ • M.mulVec x) :
    α = γ ∧ β = δ :=
  let hz := affineRestriction_zero M hM K hK (α - γ) (β - δ)
    (fun x hx ↦ calc
      (α - γ) • x + (β - δ) • M.mulVec x =
          (α • x - γ • x) + (β • M.mulVec x - δ • M.mulVec x) :=
        congrArg₂ (fun y z : AssemblyVector ↦ y + z)
          (sub_smul α γ x) (sub_smul β δ (M.mulVec x))
      _ = (α • x + β • M.mulVec x) - (γ • x + δ • M.mulVec x) :=
        sub_add_sub_comm _ _ _ _
      _ = 0 := sub_eq_zero.mpr (h x hx))
  ⟨sub_eq_zero.mp hz.1, sub_eq_zero.mp hz.2⟩

/-- Uniqueness for the actual annihilation equations defining `AffineLift`. -/
theorem affineLift_parameters_unique (M A : AssemblyMatrix) (hM : AssemblyCyclic M)
    (K : Submodule ℂ AssemblyVector) (hK : Module.finrank ℂ K = 2)
    (α β γ δ : ℂ)
    (h₁ : ∀ x ∈ K, (A - (α • 1 + β • M)).mulVec x = 0)
    (h₂ : ∀ x ∈ K, (A - (γ • 1 + δ • M)).mulVec x = 0) : α = γ ∧ β = δ :=
  affineRestriction_unique M hM K hK α β γ δ (fun x hx ↦
    (sub_eq_zero.mp (show A.mulVec x - (α • x + β • M.mulVec x) = 0 from by
      simpa only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec] using h₁ x hx)).symm.trans
      (sub_eq_zero.mp (show A.mulVec x - (γ • x + δ • M.mulVec x) = 0 from by
        simpa only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
          Matrix.one_mulVec] using h₂ x hx)))

theorem affineLift_existsUnique (M A : AssemblyMatrix) (hM : AssemblyCyclic M)
    (K : Submodule ℂ AssemblyVector) (hK : Module.finrank ℂ K = 2)
    (h : AffineLift M A K) :
    ∃! p : ℂ × ℂ, ∀ x ∈ K, (A - (p.1 • 1 + p.2 • M)).mulVec x = 0 :=
  h.elim fun α hα ↦ hα.elim fun β hβ ↦ ⟨(α, β), hβ, fun p hp ↦
    let hu := affineLift_parameters_unique M A hM K hK p.1 p.2 α β hp hβ
    Prod.ext hu.1 hu.2⟩

/-- Freeze auxiliary symmetrizer coordinates at a constant tuple, retaining
polynomial dependence on the four slice coordinates. -/
def freezeAux {ι : Type*} (s : ι → ℂ)
    (p : MvPolynomial (Fin 4 ⊕ ι) ℂ) : Coeff :=
  MvPolynomial.eval₂ MvPolynomial.C
    (Sum.elim MvPolynomial.X (fun i ↦ MvPolynomial.C (s i))) p

theorem eval_freezeAux {ι : Type*} (s : ι → ℂ)
    (p : MvPolynomial (Fin 4 ⊕ ι) ℂ) (c : AssemblyVector) :
    MvPolynomial.eval c (freezeAux s p) = MvPolynomial.eval (Sum.elim c s) p :=
  (MvPolynomial.eval_assoc
    (Sum.elim MvPolynomial.X (fun i ↦ MvPolynomial.C (s i))) c p).symm.trans
      (congrArg (fun f ↦ MvPolynomial.eval f p)
        (funext (Sum.rec (fun i ↦ MvPolynomial.eval_X i)
          (fun i ↦ MvPolynomial.eval_C (s i)))))

/-- A rational family already certified for all symmetrizers can be made
independent of their auxiliary coordinates by specializing at the nonempty
domain witness. The resulting denominator still has a cyclic nonzero point. -/
theorem rankTwoLiftFamily_of_auxiliary_family {ι : Type*}
    (T : Tensor3 ℂ 4 4 4) (r : MvPolynomial (Fin 4 ⊕ ι) ℂ)
    (a : Fin 4 → MvPolynomial (Fin 4 ⊕ ι) ℂ)
    (hnonempty : ∃ (c : AssemblyVector) (s : ι → ℂ),
      AssemblyCyclic (assemblyCombination T c) ∧ MvPolynomial.eval (Sum.elim c s) r ≠ 0)
    (hfamily : ∀ (c : AssemblyVector) (s : ι → ℂ),
      AssemblyCyclic (assemblyCombination T c) → MvPolynomial.eval (Sum.elim c s) r ≠ 0 →
      InvariantLiftAt T c (fun i ↦ MvPolynomial.eval (Sum.elim c s) (a i) /
        MvPolynomial.eval (Sum.elim c s) r)) : RankTwoLiftFamily T :=
  hnonempty.elim fun c₀ h₀ ↦ h₀.elim fun s₀ hs₀ ↦
    ⟨freezeAux s₀ r, fun i ↦ freezeAux s₀ (a i),
      ⟨c₀, hs₀.1, (eval_freezeAux s₀ r c₀).symm ▸ hs₀.2⟩,
      fun c hc hr ↦
        (congrArg (InvariantLiftAt T c)
          (show (fun i ↦ MvPolynomial.eval c (freezeAux s₀ (a i)) /
              MvPolynomial.eval c (freezeAux s₀ r)) =
            (fun i ↦ MvPolynomial.eval (Sum.elim c s₀) (a i) /
              MvPolynomial.eval (Sum.elim c s₀) r) from by
                simp only [eval_freezeAux])).mpr
          (hfamily c s₀ hc ((eval_freezeAux s₀ r c).symm ▸ hr))⟩

open UpperBound.Step1Pfaffian in
/-- The double-root formula uses only polynomial coefficients: no square root
or algebraic field extension is introduced by choosing the root numerator. -/
theorem pfaffian_doubleRoot_numerator {R : Type*} [CommRing R]
    (ω A D : Matrix (Fin 4) (Fin 4) R)
    (hdisc : pf4Polar (Ω ω A) (Ω ω D) ^ 2 = 4 * pf4 (Ω ω A) * pf4 (Ω ω D)) :
    q ω A D (2 * pf4 (Ω ω D)) (-pf4Polar (Ω ω A) (Ω ω D)) = 0 :=
  (q_expansion ω A D (2 * pf4 (Ω ω D)) (-pf4Polar (Ω ω A) (Ω ω D))).trans
    (by linear_combination -pf4 (Ω ω D) * hdisc)

end Maxrank444.Step1Closure.FixedLiftRationalSelection
