module

public import Maxrank444.Closure.Step3Noncyclic
public import Mathlib.Tactic.LinearCombination

/-!
# The quadratic-square branches of Step 3

The geometric reductions in §4 of `docs/research/step3_final_closure.md` are
separated from their exact linear-algebra end games. In particular, the rational
certificate in `TStarCert` is used as a certificate, rather than as an assumed
normal-form theorem. Every remaining obligation is an explicit gap proposition.
-/

@[expose] public section

noncomputable section

namespace Maxrank444

open scoped BigOperators

@[elab_as_elim]
private lemma fin2_rec {motive : Fin 2 → Prop} (h0 : motive 0) (h1 : motive 1) : ∀ i, motive i := by
  rintro ⟨_ | _ | n, hn⟩; exacts [h0, h1, by omega]

@[elab_as_elim]
private lemma fin4_rec {motive : Fin 4 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2)
    (h3 : motive 3) : ∀ i, motive i := by
  rintro ⟨_ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, by omega]

/-- The allowed twelve lift columns of the block construction, over `ℂ`. -/
def step3BlockLiftMatrix : Matrix (Fin 12) (Fin 12) ℂ :=
  blockCertMat.map (fun q ↦ (q : ℂ))

/-- The single obstruction to solving with the six diagonal lifts alone. -/
def step3BlockFunctional : Fin 12 → ℂ := fun i ↦ (blockNullVec i : ℂ)

/-- The certified leading minor solves every right-hand side killed by the
left-null functional. This is the linear system in Step 1, §1.2. -/
theorem step3_blockLift_solve (y : Fin 12 → ℂ)
    (hy : step3BlockFunctional ⬝ᵥ y = 0) :
    ∃ x, step3BlockLiftMatrix.mulVec x = y := by
  let z := (blockCertLeadingInv.map (fun q ↦ (q : ℂ))).mulVec
    (fun i : Fin 11 ↦ y i.castSucc)
  let x : Fin 12 → ℂ := Fin.lastCases 0 z
  have hfirst (i : Fin 11) : (step3BlockLiftMatrix.mulVec x) i.castSucc =
      y i.castSucc := by
    have h := congrFun
      (Matrix.mulVec_mulVec (fun i : Fin 11 ↦ y i.castSucc)
        (blockCertLeading.map (fun q ↦ (q : ℂ)))
        (blockCertLeadingInv.map (fun q ↦ (q : ℂ)))) i
    rw [blockCertLeading_cast_mul_inv, Matrix.one_mulVec] at h
    change (blockCertLeading.map (fun q ↦ (q : ℂ))).mulVec z i = y i.castSucc at h
    change (∑ j : Fin 12, step3BlockLiftMatrix i.castSucc j * x j) = y i.castSucc
    rw [Fin.sum_univ_castSucc]
    simpa only [x, Fin.lastCases_castSucc, Fin.lastCases_last, mul_zero, add_zero,
      step3BlockLiftMatrix, blockCertLeading, Matrix.map_apply, Matrix.submatrix_apply,
      Matrix.mulVec, dotProduct] using h
  have hnull : step3BlockFunctional ⬝ᵥ step3BlockLiftMatrix.mulVec x = 0 := by
    rw [Matrix.dotProduct_mulVec, show Matrix.vecMul step3BlockFunctional
      step3BlockLiftMatrix = 0 from blockNullVec_cast_mul, zero_dotProduct]
  refine ⟨x, funext (Fin.lastCases ?_ hfirst)⟩
  have heq : step3BlockFunctional (Fin.last 11) *
      ((step3BlockLiftMatrix.mulVec x) (Fin.last 11) - y (Fin.last 11)) = 0 := by
    have hsub := sub_eq_zero.mpr (hnull.trans hy.symm)
    simpa [dotProduct, Fin.sum_univ_castSucc, hfirst, mul_sub] using hsub
  have hlast : step3BlockFunctional (Fin.last 11) ≠ 0 := by
    norm_num [step3BlockFunctional, blockNullVec, blockNullMat]
  exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hlast)

/-- A single additional allowed direction outside the certified hyperplane
makes the block linear system surjective. -/
theorem step3_blockLift_solve_with_direction (d y : Fin 12 → ℂ)
    (hd : step3BlockFunctional ⬝ᵥ d ≠ 0) :
    ∃ (x : Fin 12 → ℂ) (a : ℂ), step3BlockLiftMatrix.mulVec x + a • d = y := by
  let a := (step3BlockFunctional ⬝ᵥ y) / (step3BlockFunctional ⬝ᵥ d)
  have hz : step3BlockFunctional ⬝ᵥ (y - a • d) = 0 := by
    rw [dotProduct_sub, dotProduct_smul]
    simp only [smul_eq_mul, a, div_mul_cancel₀ _ hd, sub_self]
  obtain ⟨x, hx⟩ := step3_blockLift_solve (y - a • d) hz
  exact ⟨x, a, by rw [hx, sub_add_cancel]⟩

/-- Equal diagonal blocks and a free upper-right block. -/
def step3EqualBlock (X Y : Step3Matrix2) : AssemblyMatrix :=
  !![X 0 0, X 0 1, Y 0 0, Y 0 1;
     X 1 0, X 1 1, Y 1 0, Y 1 1;
     0, 0, X 0 0, X 0 1;
     0, 0, X 1 0, X 1 1]

/-- The final normal form of the block construction in Step 1, §1.2.
The first three slices use coordinates `X₁₁,X₁₂,X₂₂`; the last is the radical. -/
def step3SymmetricBlockTensor (Y : Fin 3 → Step3Matrix2) (H : Step3Matrix2) :
    Tensor3 ℂ 4 4 4 :=
  ![step3EqualBlock !![1, 0; 0, 0] (Y 0),
    step3EqualBlock !![0, 1; 1, 0] (Y 1),
    step3EqualBlock !![0, 0; 0, 1] (Y 2), step3EqualBlock 0 H]

/-- Rank-three geometry and the simultaneous normalization of the two block maps.
The radical must become an invertible corner block, not merely a singular slice. -/
def Gap_Step3QuadraticInvariantThreeBlockReduction : Prop :=
  ∀ T Q, AssemblyStanding T → Step3Quadratic T Q → Q.rank = 3 →
    Step3InvariantPlane T → ∃ (Y : Fin 3 → Step3Matrix2) (H : Step3Matrix2), H.det ≠ 0 ∧
      AssemblyReducesTo T (step3SymmetricBlockTensor Y H)

/-- Conversion of the solved lift equations into six diagonal lifts and two
corner terms. This has only the normalized block family as input. -/
def Gap_Step3SymmetricBlockConstruction : Prop :=
  ∀ (Y : Fin 3 → Step3Matrix2) (H : Step3Matrix2), H.det ≠ 0 →
    HasRankLe (step3SymmetricBlockTensor Y H) 8

/-- Two rank-two contractions with an invertible sum. -/
def Step3RankTwoPair (T : Tensor3 ℂ 4 4 4) : Prop :=
  ∃ a b : AssemblyVector, (assemblyCombination T a).rank = 2 ∧
    (assemblyCombination T b).rank = 2 ∧
    (assemblyCombination T a + assemblyCombination T b).det ≠ 0

/-- The ruling-line argument on the smooth quadric produces a pair outside
one totally isotropic line. -/
def Gap_Step3QuadraticInvariantFourRulingPoints : Prop :=
  ∀ T Q, AssemblyStanding T → Step3Quadratic T Q → Q.rank = 4 →
    Step3InvariantPlane T → Step3RankTwoPair T

/-- Normalize the invertible sum and identify the complementary rank-two
summands as projections, including an invertible change of slice basis. -/
def Gap_Step3RankTwoPairDiagonalizable : Prop :=
  ∀ T, Step3RankTwoPair T → AssemblyDiagonalizablePencil T

/-- The first two coordinate vectors, as a plane embedding. -/
def step3CoordinatePlane : Matrix (Fin 4) (Fin 2) ℂ :=
  !![1, 0; 0, 1; 0, 0; 0, 0]

/-- The matrix in a similarity frame. Similarity is essential here: arbitrary
left/right rank transport does not transport an invariant plane. -/
def step3InFrame (T : Tensor3 ℂ 4 4 4) (S : AssemblyMatrixˣ)
    (c : AssemblyVector) : AssemblyMatrix :=
  S.inv * assemblyCombination T c * S.val

/-- The vertex plane contains the general right kernel on the quadratic cone. -/
def Step3QuadraticKernelPlane (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (K : Submodule ℂ AssemblyVector) : Prop :=
  Module.finrank ℂ K = 2 ∧ Step3GeneralOn {c | c ⬝ᵥ Q.mulVec c = 0} (fun c ↦
    (assemblyCombination T c).rank = 3 ∧
      LinearMap.ker (assemblyCombination T c).mulVecLin ≤ K)

/-- The full minors identity in a similarity frame. The factor is `Q(X)/Q(I)`:
the original quadratic gap permits both signs of `Q`. Here `Q(I) = Q 0 0`;
its nonvanishing follows from the identity slice and `det = Q²`. -/
def Step3QuadraticMinorIdentity (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (S : AssemblyMatrixˣ) : Prop :=
  ∀ c i j,
    step3InFrame T S c i 0 * step3InFrame T S c j 1 -
        step3InFrame T S c i 1 * step3InFrame T S c j 0 =
      ((c ⬝ᵥ Q.mulVec c) / Q 0 0) *
        ((1 : AssemblyMatrix) i 0 * (1 : AssemblyMatrix) j 1 -
          (1 : AssemblyMatrix) i 1 * (1 : AssemblyMatrix) j 0)

/-- Every line on the rank-three cone passes through the vertex; its rank-two
matrix kills the varying general kernel lines, which span its kernel plane. -/
def Gap_Step3QuadraticNullThreeVertex : Prop :=
  ∀ T Q, AssemblyStanding T → Step3Quadratic T Q → Q.rank = 3 →
    Step3FixedNullLines T Q → ∃ K, Step3QuadraticKernelPlane T Q K

/-- Divisibility of the restriction minors by the irreducible quadratic,
with constants fixed by the identity slice and a basis extending `K`. -/
def Gap_Step3QuadraticNullThreeMinors : Prop :=
  ∀ T Q K, AssemblyStanding T → Step3Quadratic T Q → Q.rank = 3 →
    Step3QuadraticKernelPlane T Q K → ∃ S : AssemblyMatrixˣ,
      LinearMap.range (S.val.mulVecLin.comp step3CoordinatePlane.mulVecLin) = K ∧
        Step3QuadraticMinorIdentity T Q S

/-- Concrete data after choosing the opposite ruling, both tests (9), and a
rank-one split of `C`. The first split summand is the allowed perturbation. -/
structure Step3QuadraticPencilSeed (U : Tensor3 ℂ 4 4 4) where
  left : Fin 4 → AssemblyVector
  right : Fin 4 → AssemblyVector
  slice_zero : U 0 = Matrix.vecMulVec (left 0) (right 0) +
    Matrix.vecMulVec (left 1) (right 1)
  slice_one : U 1 = Matrix.vecMulVec (left 2) (right 2) +
    Matrix.vecMulVec (left 3) (right 3)
  leading : ℂ
  leading_ne : leading ≠ 0
  determinant : ∀ s t : ℂ, (s • U 2 + t • U 3).det = leading * s ^ 2 * t ^ 2
  first_test : right 0 ⬝ᵥ (U 2).adjugate.mulVec (left 0) ≠ 0
  second_test : right 0 ⬝ᵥ (U 3).adjugate.mulVec (left 0) ≠ 0

/-- The smooth-quadric geometry and the two open choices in (9), ending with
exact rank-one factors, before any perturbation or spectral assertion. -/
def Gap_Step3QuadraticNullFourRulingReduction : Prop :=
  ∀ T Q, AssemblyStanding T → Step3Quadratic T Q → Q.rank = 4 →
    Step3FixedNullLines T Q → ∃ U, AssemblyReducesTo T U ∧
      Nonempty (Step3QuadraticPencilSeed U)

/-- The coprime-quartic/derivative argument, stated only for one explicit
rank-one perturbation of a pencil. The adjugate criterion supplies exact factors. -/
def Gap_Step3QuadraticPencilPerturbation : Prop :=
  ∀ (B C : AssemblyMatrix) (u v : AssemblyVector) (c₀ : ℂ), c₀ ≠ 0 →
    (∀ s t : ℂ, (s • B + t • C).det = c₀ * s ^ 2 * t ^ 2) →
    v ⬝ᵥ B.adjugate.mulVec u ≠ 0 → v ⬝ᵥ C.adjugate.mulVec u ≠ 0 →
    ∃ ε : ℂ, (C + ε • Matrix.vecMulVec u v).det ≠ 0 ∧
      ((C + ε • Matrix.vecMulVec u v).adjugate *
        (B + ε • Matrix.vecMulVec u v)).charpoly.Separable

/-- Comparing the minors at `X` and `I+X` kills the lower-left corner.
Only four of the full minors identities are needed. -/
theorem step3_corner_zero_of_minorIdentity (T : Tensor3 ℂ 4 4 4)
    (Q : AssemblyMatrix) (S : AssemblyMatrixˣ) (hT : T 0 = 1)
    (hm : Step3QuadraticMinorIdentity T Q S) :
    ∀ (c : AssemblyVector) (i j : Fin 2),
      step3InFrame T S c ⟨i.val + 2, by omega⟩ ⟨j.val, by omega⟩ = 0 := by
  intro c i j
  let r : Fin 4 := ⟨i.val + 2, by omega⟩
  have hr₀ : r ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    change i.val + 2 = 0 at hv
    omega
  have hr₁ : r ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    change i.val + 2 = 1 at hv
    omega
  have hs : assemblyCombination T (Pi.single 0 1) = 1 := by
    simpa only [assemblyCombination, Pi.single_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hT
  have ha : assemblyCombination T (c + Pi.single 0 1) =
      assemblyCombination T c + assemblyCombination T (Pi.single 0 1) := by
    simp only [assemblyCombination, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have hshift : step3InFrame T S (c + Pi.single 0 1) = step3InFrame T S c + 1 := by
    simp only [step3InFrame, ha, hs, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, S.inv_val]
  have h₀ := hm c 0 r
  have h₁ := hm c 1 r
  have h₀' := hm (c + Pi.single 0 1) 0 r
  have h₁' := hm (c + Pi.single 0 1) 1 r
  have h01 : (0 : Fin 4) ≠ 1 := by decide +kernel
  simp only [hshift, Matrix.add_apply, Matrix.one_apply, hr₀, hr₁, h01, Ne.symm h01,
    ↓reduceIte, mul_zero, sub_zero, add_zero] at h₀ h₁ h₀' h₁'
  cases j using fin2_rec
  · change step3InFrame T S c r 0 = 0
    linear_combination h₁ - h₁'
  · change step3InFrame T S c r 1 = 0
    linear_combination h₀' - h₀

/-- A zero lower-left corner in one similarity frame gives a genuine invariant
two-dimensional submodule in the original coordinates. -/
theorem step3_invariantPlane_of_corner_zero (T : Tensor3 ℂ 4 4 4)
    (S : AssemblyMatrixˣ)
    (hc : ∀ (c : AssemblyVector) (i j : Fin 2),
      step3InFrame T S c ⟨i.val + 2, by omega⟩ ⟨j.val, by omega⟩ = 0) :
    Step3InvariantPlane T := by
  have he : Function.Injective step3CoordinatePlane.mulVec := by
    intro u v huv
    have h₀ := congrFun huv 0
    have h₁ := congrFun huv 1
    ext j
    cases j using fin2_rec
    · simpa [step3CoordinatePlane, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using h₀
    · simpa [step3CoordinatePlane, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using h₁
  let f := S.val.mulVecLin.comp step3CoordinatePlane.mulVecLin
  have hf : Function.Injective f := (Matrix.mulVec_injective_of_isUnit S.isUnit).comp he
  refine ⟨LinearMap.range f, ?_, ?_⟩
  · simpa using LinearMap.finrank_range_of_inj hf
  · intro c x hx
    obtain ⟨y, rfl⟩ := hx
    let w := (step3InFrame T S c).mulVec (step3CoordinatePlane.mulVec y)
    let z : Fin 2 → ℂ := ![w 0, w 1]
    have h₂₀ : step3InFrame T S c 2 0 = 0 := hc c 0 0
    have h₂₁ : step3InFrame T S c 2 1 = 0 := hc c 0 1
    have h₃₀ : step3InFrame T S c 3 0 = 0 := hc c 1 0
    have h₃₁ : step3InFrame T S c 3 1 = 0 := hc c 1 1
    have hz : step3CoordinatePlane.mulVec z =
        (step3InFrame T S c).mulVec (step3CoordinatePlane.mulVec y) := by
      ext i
      cases i using fin4_rec <;>
        simp [step3CoordinatePlane, z, w, Matrix.mulVec, Matrix.mul_apply, dotProduct,
          Fin.sum_univ_succ,
          h₂₀, h₂₁, h₃₀, h₃₁]
    refine ⟨z, ?_⟩
    change S.val.mulVec (step3CoordinatePlane.mulVec z) =
      (assemblyCombination T c).mulVec (S.val.mulVec (step3CoordinatePlane.mulVec y))
    rw [hz]
    simp only [Matrix.mulVec_mulVec, step3InFrame, ← Matrix.mul_assoc, S.val_inv,
      Matrix.one_mul]

/-- The rank-three invariant branch reduces to the normalized block construction. -/
theorem gap_step3QuadraticInvariantThree_of_subgaps
    (hnormal : Gap_Step3QuadraticInvariantThreeBlockReduction)
    (hblock : Gap_Step3SymmetricBlockConstruction) : Gap_Step3QuadraticInvariantThree := by
  intro T Q hT hQ hthree hK
  obtain ⟨Y, H, hH, hred⟩ := hnormal T Q hT hQ hthree hK
  exact step3_hasRankLe_of_reducesTo hred (hblock Y H hH)

/-- The smooth invariant branch is incompatible with the standing pencil exclusion
once the ruling points and the complementary-projection reduction are supplied. -/
theorem gap_step3QuadraticInvariantFour_of_subgaps
    (hruling : Gap_Step3QuadraticInvariantFourRulingPoints)
    (hprojection : Gap_Step3RankTwoPairDiagonalizable) : Gap_Step3QuadraticInvariantFour := by
  intro T Q hT hQ hfour hK
  exact (hT.2.2 (hprojection T (hruling T Q hT hQ hfour hK))).elim

/-- The vertex and divisibility steps imply the rank-three fixed-null branch;
the implication from the minors identity to invariance is unconditional. -/
theorem gap_step3QuadraticNullThree_of_subgaps
    (hvertex : Gap_Step3QuadraticNullThreeVertex)
    (hminors : Gap_Step3QuadraticNullThreeMinors) : Gap_Step3QuadraticNullThree := by
  intro T Q hT hQ hthree hnull
  obtain ⟨K, hK⟩ := hvertex T Q hT hQ hthree hnull
  obtain ⟨S, _, hm⟩ := hminors T Q K hT hQ hthree hK
  exact step3_invariantPlane_of_corner_zero T S
    (step3_corner_zero_of_minorIdentity T Q S hT.1 hm)

/-- The exact four-plus-four assembly in §4.2. The perturbation is absorbed
in the coefficient vector of the first of the four prescribed rank-one terms. -/
theorem step3_quadratic_four_plus_four (U : Tensor3 ℂ 4 4 4)
    (u v : Fin 4 → AssemblyVector)
    (h₀ : U 0 = Matrix.vecMulVec (u 0) (v 0) + Matrix.vecMulVec (u 1) (v 1))
    (h₁ : U 1 = Matrix.vecMulVec (u 2) (v 2) + Matrix.vecMulVec (u 3) (v 3))
    (ε : ℂ)
    (hp : HasRankLe (fun k : Fin 2 ↦
      if k = 0 then U 2 + ε • Matrix.vecMulVec (u 0) (v 0)
      else U 3 + ε • Matrix.vecMulVec (u 0) (v 0)) 4) : HasRankLe U 8 := by
  let D := Matrix.vecMulVec (u 0) (v 0)
  let R : Tensor3 ℂ 4 4 4 :=
    (rankOne (u 0) (v 0) ![1, 0, -ε, -ε] +
      rankOne (u 1) (v 1) ![1, 0, 0, 0]) +
    (rankOne (u 2) (v 2) ![0, 1, 0, 0] +
      rankOne (u 3) (v 3) ![0, 1, 0, 0])
  have hR : HasRankLe R 4 :=
    hasRankLe_add
      (hasRankLe_add (hasRankLe_rankOne _ _ _) (hasRankLe_rankOne _ _ _))
      (hasRankLe_add (hasRankLe_rankOne _ _ _) (hasRankLe_rankOne _ _ _))
  have hP := hasRankLe_of_pencil_span (U 2 + ε • D) (U 3 + ε • D)
    ![0, 0, 1, 0] ![0, 0, 0, 1] hp
  convert hasRankLe_add hR hP using 1
  funext k i j
  cases k using fin4_rec <;> simp [R, D, rankOne, Matrix.vecMulVec, h₀, h₁] <;> ring

/-- The normalization denominator in the minors identity is nonzero. The
quadratic-square hypothesis determines its square, rather than its sign. -/
theorem step3_quadratic_identity_value (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (hT : T 0 = 1) (hQ : Step3Quadratic T Q) : (Q 0 0) ^ 2 = 1 ∧ Q 0 0 ≠ 0 := by
  have hs : assemblyCombination T (Pi.single 0 1) = 1 := by
    simpa only [assemblyCombination, Pi.single_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hT
  have hq : (Pi.single 0 1 : AssemblyVector) ⬝ᵥ Q.mulVec (Pi.single 0 1) = Q 0 0 := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have h := hQ.2.2 (Pi.single 0 1)
  rw [hs, Matrix.det_one, hq] at h
  refine ⟨h.symm, ?_⟩
  intro hz
  norm_num [hz] at h

/-- The smooth fixed-null branch separates the ruling geometry and the local
quartic perturbation; the final eight-term assembly is proved above. -/
theorem gap_step3QuadraticNullFour_of_subgaps
    (hruling : Gap_Step3QuadraticNullFourRulingReduction)
    (hperturb : Gap_Step3QuadraticPencilPerturbation) : Gap_Step3QuadraticNullFour := by
  intro T Q hT hQ hfour hnull
  obtain ⟨U, hred, ⟨D⟩⟩ := hruling T Q hT hQ hfour hnull
  obtain ⟨ε, hreg, hsep⟩ := hperturb (U 2) (U 3) (D.left 0) (D.right 0) D.leading
    D.leading_ne D.determinant D.first_test D.second_test
  exact step3_hasRankLe_of_reducesTo hred
    (step3_quadratic_four_plus_four U D.left D.right D.slice_zero D.slice_one ε
      (hasRankLe_pencil_of_separable_adjugate _ _ hreg hsep))

/-- Rank-two summands of the identity are complementary projections. -/
theorem step3_projection_of_rank_two (A B : AssemblyMatrix)
    (hA : A.rank = 2) (hB : B.rank = 2) (h : A + B = 1) : A * A = A := by
  have hsup : LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin = ⊤ := by
    apply top_unique
    intro x _
    have hx : x = A.mulVec x + B.mulVec x := by
      rw [← Matrix.add_mulVec, h, Matrix.one_mulVec]
    rw [hx]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have hinf : LinearMap.range A.mulVecLin ⊓ LinearMap.range B.mulVecLin = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    have hd := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
    rw [hsup, finrank_top] at hd
    change Module.finrank ℂ AssemblyVector + Module.finrank ℂ
      ↥(LinearMap.range A.mulVecLin ⊓ LinearMap.range B.mulVecLin) = A.rank + B.rank at hd
    have hdim : Module.finrank ℂ AssemblyVector = 4 := by simp
    rw [hdim, hA, hB] at hd
    omega
  have hzero (x : AssemblyVector) : B.mulVec (A.mulVec x) = 0 := by
    have hx : B.mulVec (A.mulVec x) = A.mulVec (x - A.mulVec x) := by
      have hs := congrArg (fun M : AssemblyMatrix ↦ M.mulVec (A.mulVec x)) h
      simp only [Matrix.add_mulVec, Matrix.one_mulVec] at hs
      rw [Matrix.mulVec_sub]
      exact eq_sub_of_add_eq' hs
    have hm : B.mulVec (A.mulVec x) ∈
        LinearMap.range A.mulVecLin ⊓ LinearMap.range B.mulVecLin :=
      ⟨⟨x - A.mulVec x, hx.symm⟩, ⟨A.mulVec x, rfl⟩⟩
    simpa only [hinf, Submodule.mem_bot] using hm
  have hAB : B * A = 0 := by
    apply Matrix.mulVec_injective
    funext x
    simpa only [Matrix.mulVec_mulVec, Matrix.zero_mulVec] using hzero x
  have hm := congrArg (fun M : AssemblyMatrix ↦ M * A) h
  simpa only [Matrix.add_mul, hAB, add_zero, Matrix.one_mul] using hm

/-- An idempotent has a basis of eigenvectors with eigenvalues zero and one. -/
theorem step3_diagonal_factors_of_projection (A : AssemblyMatrix) (hA : A * A = A) :
    ∃ (S : AssemblyMatrix) (d : AssemblyVector),
      IsUnit S.det ∧ A = S * Matrix.diagonal d * S⁻¹ := by
  classical
  let f : Module.End ℂ AssemblyVector := A.toLin'
  let s : Set AssemblyVector := {v | ∃ μ : ℂ, v ∈ f.eigenspace μ}
  have hf (x : AssemblyVector) : f (f x) = f x := by
    change A.mulVec (A.mulVec x) = A.mulVec x
    rw [Matrix.mulVec_mulVec, hA]
  have hs : ⊤ ≤ Submodule.span ℂ s := by
    intro x _
    have h₁ : f x ∈ Submodule.span ℂ s :=
      Submodule.subset_span ⟨1, Module.End.mem_eigenspace_iff.mpr (by simpa using hf x)⟩
    have h₀ : x - f x ∈ Submodule.span ℂ s :=
      Submodule.subset_span ⟨0, Module.End.mem_eigenspace_iff.mpr
        (by simp only [map_sub, hf, sub_self, zero_smul])⟩
    simpa only [sub_add_cancel] using (Submodule.span ℂ s).add_mem h₀ h₁
  let b := Module.Basis.ofSpan hs
  let ι := (linearIndepOn_empty ℂ (@id AssemblyVector)).extend (Set.empty_subset s)
  have : Fintype ι := FiniteDimensional.fintypeBasisIndex b
  have hcard : Fintype.card ι = Fintype.card (Fin 4) := by
    rw [← Module.finrank_eq_card_basis b]
    simp
  let e := Fintype.equivOfCardEq hcard
  let b' := b.reindex e
  have he (i : Fin 4) : ∃ μ : ℂ, f (b' i) = μ • b' i := by
    obtain ⟨μ, hμ⟩ := Module.Basis.ofSpan_subset hs (Set.mem_range_self (e.symm i))
    exact ⟨μ, Module.End.mem_eigenspace_iff.mp (by simpa [b', b] using hμ)⟩
  choose d hd using he
  let b₀ := Pi.basisFun ℂ (Fin 4)
  let S := b₀.toMatrix b'
  let V := b'.toMatrix b₀
  have hSV : S * V = 1 := b₀.toMatrix_mul_toMatrix_flip b'
  have hdet : IsUnit S.det := by
    apply isUnit_iff_ne_zero.mpr
    have h := congrArg Matrix.det hSV
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact left_ne_zero_of_mul_eq_one h
  refine ⟨S, d, hdet, ?_⟩
  have hAS : A * S = S * Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal]
    have hij := congrFun (hd j) i
    simpa [S, b₀, Module.Basis.toMatrix_apply, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm, f] using hij
  calc
    A = A * (S * V) := by rw [hSV, Matrix.mul_one]
    _ = S * Matrix.diagonal d * S⁻¹ := by
      rw [← Matrix.mul_assoc, hAS, Matrix.inv_eq_right_inv hSV]

/-- Extend two independent slice coefficient rows to an invertible slice frame. -/
theorem step3_two_vector_frame (a b : AssemblyVector) (h : LinearIndependent ℂ ![a, b]) :
    ∃ F : AssemblyMatrixˣ, F.val 0 = a ∧ F.val 1 = b := by
  classical
  have extend {n : ℕ} (v : Fin n → AssemblyVector) (hv : LinearIndependent ℂ v)
      (hn : n < 4) : ∃ w, LinearIndependent ℂ (Fin.snoc v w) := by
    have hne : Submodule.span ℂ (Set.range v) ≠ ⊤ := by
      intro ht
      have hd := finrank_span_eq_card hv
      rw [ht, finrank_top] at hd
      exact hn.ne (by simpa using hd.symm)
    obtain ⟨w, hw⟩ : ∃ w, w ∉ Submodule.span ℂ (Set.range v) := by
      by_contra! hall
      exact hne (Submodule.eq_top_iff'.mpr hall)
    exact ⟨w, hv.finSnoc hw⟩
  obtain ⟨c, hc⟩ := extend ![a, b] h (by decide)
  obtain ⟨d, hd⟩ := extend (Fin.snoc ![a, b] c) hc (by decide)
  let F : AssemblyMatrix := Fin.snoc (Fin.snoc ![a, b] c) d
  change LinearIndependent ℂ F.row at hd
  obtain ⟨Fu, hFu⟩ := Matrix.linearIndependent_row_iff_isUnit.mp hd
  refine ⟨Fu, ?_, ?_⟩ <;> rw [hFu] <;> rfl

/-- The complementary projections supply the complete regular-pencil witness. -/
theorem gap_step3RankTwoPairDiagonalizable : Gap_Step3RankTwoPairDiagonalizable := by
  classical
  intro T ⟨a, b, hA, hB, hdet⟩
  let A := assemblyCombination T a
  let B := assemblyCombination T b
  obtain ⟨G, hG⟩ := (Matrix.isUnit_iff_isUnit_det (A + B)).mpr
    (isUnit_iff_ne_zero.mpr hdet)
  have hGinv : IsUnit G.inv.det := (Matrix.isUnit_iff_isUnit_det _).mp (G⁻¹).isUnit
  have hP : (G.inv * A).rank = 2 :=
    (Matrix.rank_mul_eq_right_of_isUnit_det _ _ hGinv).trans hA
  have hN : (G.inv * B).rank = 2 :=
    (Matrix.rank_mul_eq_right_of_isUnit_det _ _ hGinv).trans hB
  have hsum : G.inv * A + G.inv * B = 1 := by
    rw [← Matrix.mul_add, ← hG, G.inv_val]
  obtain ⟨S, d, hS, hdiag⟩ := step3_diagonal_factors_of_projection _
    (step3_projection_of_rank_two _ _ hP hN hsum)
  have hrows : LinearIndependent ℂ ![a + b, a] := by
    rw [linearIndependent_fin2]
    constructor
    · intro ha
      change a = 0 at ha
      simp [ha, assemblyCombination] at hA
    · intro t ht
      have hm : t • A = A + B := by
        simpa [assemblyCombination, A, B, Finset.smul_sum, smul_smul,
          add_smul, Finset.sum_add_distrib] using congrArg (assemblyCombination T) ht
      have hr := Matrix.rank_of_det_ne_zero hdet
      change (A + B).rank = 4 at hr
      rw [← hm] at hr
      by_cases ht0 : t = 0
      · simp [ht0] at hr
      · rw [Matrix.rank_smul_of_mem_nonZeroDivisors _
          (mem_nonZeroDivisors_of_ne_zero ht0), hA] at hr
        contradiction
  obtain ⟨F, hF₀, hF₁⟩ := step3_two_vector_frame (a + b) a hrows
  let U : Tensor3 ℂ 4 4 4 := fun k ↦ G.inv * (∑ l, F.val k l • T l)
  have hU₀ : U 0 = 1 := by
    dsimp only [U]
    rw [hF₀]
    have hc : assemblyCombination T (a + b) = A + B := by
      simp [assemblyCombination, A, B, add_smul, Finset.sum_add_distrib]
    change G.inv * assemblyCombination T (a + b) = 1
    rw [hc, ← hG, G.inv_val]
  have hU₁ : U 1 = S * Matrix.diagonal d * S⁻¹ := by
    dsimp only [U]
    rw [hF₁]
    exact hdiag
  refine ⟨U, ⟨G, 1, F⁻¹, 0, ?_⟩, hU₀, S, d, hS, hU₁⟩
  change T = fun k ↦ G.val * (∑ l, F.inv k l • U l) * 1
  funext k
  have hcomp (H J : AssemblyMatrix) :
      (∑ l, H k l • (∑ j, J l j • T j)) = ∑ j, (H * J) k j • T j := by
    simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    exact Finset.sum_comm
  have hcancel : (∑ l, F.inv k l • U l) =
      G.inv * (∑ l, F.inv k l • (∑ j, F.val l j • T j)) := by
    simp only [U, Matrix.mul_sum, Matrix.mul_smul]
  rw [hcancel, hcomp, F.inv_val, ← Matrix.mul_assoc, G.val_inv,
    Matrix.one_mul, Matrix.mul_one]
  simp [Matrix.one_apply]

private lemma step3EqualBlock_add (X Y X' Y' : Step3Matrix2) :
    step3EqualBlock X Y + step3EqualBlock X' Y' = step3EqualBlock (X + X') (Y + Y') := by
  ext i j
  cases i using fin4_rec <;> cases j using fin4_rec <;> simp [step3EqualBlock]

private lemma smul_step3EqualBlock (c : ℂ) (X Y : Step3Matrix2) :
    c • step3EqualBlock X Y = step3EqualBlock (c • X) (c • Y) := by
  ext i j
  cases i using fin4_rec <;> cases j using fin4_rec <;> simp [step3EqualBlock]

private lemma step3SymmetricBlockTensor_eq_piecewise (v : Fin 12 → ℂ) :
    step3SymmetricBlockTensor
      (fun a i j ↦ v ⟨4 * a.val + 2 * i.val + j.val, by omega⟩) 0 =
      (fun (k i j : Fin 4) ↦
        if hk : k.val < 3 then
          if hi : i.val < 2 then
            if hj : j.val < 2 then
              if k.val = i.val + j.val then (1 : ℂ) else 0
            else
              v ⟨4 * k.val + 2 * i.val + (j.val - 2), by omega⟩
          else
            if _hj : j.val < 2 then 0
            else if k.val = (i.val - 2) + (j.val - 2) then (1 : ℂ) else 0
        else 0) := by
  funext k i j
  cases k using fin4_rec <;> cases i using fin4_rec <;> cases j using fin4_rec <;> rfl

/-- The twelve certified lift parameters are realized by six rank-one tensors. -/
theorem step3_six_block_lifts (x : Fin 12 → ℂ) :
    HasRankLe (step3SymmetricBlockTensor
      (fun a i j ↦ step3BlockLiftMatrix.mulVec x
        ⟨4 * a.val + 2 * i.val + j.val, by omega⟩) 0) 6 := by
  rw [step3SymmetricBlockTensor_eq_piecewise (step3BlockLiftMatrix.mulVec x)]
  exact blockCert_six_lifts (K := ℂ) x

private lemma step3_rankOne_slice_eq (u v w : AssemblyVector) (k : Fin 4) :
    rankOne u v w k = w k • Matrix.vecMulVec u v := by
  ext i j
  simp only [rankOne, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
  ring

private lemma step3SymmetricBlockTensor_decomp
    (Y Z : Fin 3 → Step3Matrix2) (H : Step3Matrix2)
    (a : Fin 3) (α : ℂ)
    (hY : ∀ (k : Fin 3) (i j : Fin 2),
      Y k i j = Z k i j + α *
        (if k = a then H i 0 * (if j = 0 then 1 else 0) else 0)) :
    step3SymmetricBlockTensor Y H = step3SymmetricBlockTensor Z 0 +
      (rankOne ![H 0 0, H 1 0, 0, 0] ![0, 0, 1, 0]
          ![if (0 : Fin 3) = a then α else 0, if (1 : Fin 3) = a then α else 0,
            if (2 : Fin 3) = a then α else 0, 1] +
        rankOne ![H 0 1, H 1 1, 0, 0] ![0, 0, 0, 1] ![0, 0, 0, 1]) := by
  have hr0 : Matrix.vecMulVec ![H 0 0, H 1 0, 0, 0] ![0, 0, 1, 0] =
      step3EqualBlock 0 !![H 0 0, 0; H 1 0, 0] := by
    ext i j; cases i using fin4_rec <;> cases j using fin4_rec <;> simp [Matrix.vecMulVec, step3EqualBlock]
  have hr1 : Matrix.vecMulVec ![H 0 1, H 1 1, 0, 0] ![0, 0, 0, 1] =
      step3EqualBlock 0 !![0, H 0 1; 0, H 1 1] := by
    ext i j; cases i using fin4_rec <;> cases j using fin4_rec <;> simp [Matrix.vecMulVec, step3EqualBlock]
  have hcol (k : Fin 3) :
      Y k = Z k + (if k = a then α else 0) • !![H 0 0, 0; H 1 0, 0] := by
    ext i j
    rw [hY k i j]
    by_cases hk : k = a <;> cases i using fin2_rec <;> cases j using fin2_rec <;> simp [hk]
  have hslice (k : Fin 3) (D : Step3Matrix2) :
      step3EqualBlock D (Y k) = step3EqualBlock D (Z k) +
        ((if k = a then α else 0) • Matrix.vecMulVec ![H 0 0, H 1 0, 0, 0] ![0, 0, 1, 0] +
         (0 : ℂ) • Matrix.vecMulVec ![H 0 1, H 1 1, 0, 0] ![0, 0, 0, 1]) := by
    rw [zero_smul, add_zero, hr0, smul_step3EqualBlock, step3EqualBlock_add, smul_zero, add_zero,
      hcol k]
  funext k
  simp only [Pi.add_apply, step3_rankOne_slice_eq]
  cases k using fin4_rec
  · exact hslice 0 !![1, 0; 0, 0]
  · exact hslice 1 !![0, 1; 1, 0]
  · exact hslice 2 !![0, 0; 0, 1]
  · change step3EqualBlock 0 H = step3EqualBlock 0 0 +
      ((1 : ℂ) • Matrix.vecMulVec ![H 0 0, H 1 0, 0, 0] ![0, 0, 1, 0] +
       (1 : ℂ) • Matrix.vecMulVec ![H 0 1, H 1 1, 0, 0] ![0, 0, 0, 1])
    rw [one_smul, one_smul, hr0, hr1, step3EqualBlock_add, step3EqualBlock_add]
    congr 1; simp; ext i j; cases i using fin2_rec <;> cases j using fin2_rec <;> simp

/-- Six diagonal lifts and the two column terms of `H` span the normalized block family. -/
theorem gap_step3SymmetricBlockConstruction : Gap_Step3SymmetricBlockConstruction := by
  intro Y H hH
  let d (a : Fin 3) (r : Fin 12) : ℂ :=
    if r.val / 4 = a.val then
      H ⟨r.val % 4 / 2, by omega⟩ 0 * (if r.val % 2 = 0 then 1 else 0)
    else 0
  have hdir : ∃ a : Fin 3, step3BlockFunctional ⬝ᵥ d a ≠ 0 := by
    by_contra! hall
    have hsum0 : step3BlockFunctional ⬝ᵥ d 0 = 71 * H 0 0 - 21 * H 1 0 := by
      have hsub : ∀ i ∈ (Finset.univ : Finset (Fin 12)), i ∉ ({0, 2} : Finset (Fin 12)) →
          step3BlockFunctional i * d 0 i = 0 := by
        intro i _ hi
        have : d 0 i = 0 := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hi
          dsimp only [d]
          by_cases h4 : i.val / 4 = 0
          · have h2 : i.val % 2 ≠ 0 := by omega
            simp [h4, h2]
          · simp [h4]
        rw [this, mul_zero]
      rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ {0, 2}) hsub,
        Finset.sum_pair (by decide)]
      have h0 : step3BlockFunctional 0 = 71 := by
        norm_num [step3BlockFunctional, blockNullVec, blockNullMat]
      have h2 : step3BlockFunctional 2 = -21 := by
        norm_num [step3BlockFunctional, blockNullVec, blockNullMat]
      simp only [h0, h2, d, Fin.val_zero, Fin.val_two]; norm_num; ring
    have hsum1 : step3BlockFunctional ⬝ᵥ d 1 = 231 * H 0 0 - 71 * H 1 0 := by
      have hsub : ∀ i ∈ (Finset.univ : Finset (Fin 12)), i ∉ ({4, 6} : Finset (Fin 12)) →
          step3BlockFunctional i * d 1 i = 0 := by
        intro i _ hi
        have : d 1 i = 0 := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hi
          dsimp only [d]
          by_cases h4 : i.val / 4 = 1
          · have h2 : i.val % 2 ≠ 0 := by omega
            simp [h4, h2]
          · simp [h4]
        rw [this, mul_zero]
      rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ {4, 6}) hsub,
        Finset.sum_pair (by decide)]
      have h4 : step3BlockFunctional 4 = 231 := by
        norm_num [step3BlockFunctional, blockNullVec, blockNullMat]
      have h6 : step3BlockFunctional 6 = -71 := by
        norm_num [step3BlockFunctional, blockNullVec, blockNullMat]
      simp only [h4, h6, d]; norm_num; ring
    have h₀ : 71 * H 0 0 - 21 * H 1 0 = 0 := hsum0.symm.trans (hall 0)
    have h₁ : 231 * H 0 0 - 71 * H 1 0 = 0 := hsum1.symm.trans (hall 1)
    have ha : H 0 0 = 0 := by linear_combination (71 * h₀ - 21 * h₁) / 190
    have hb : H 1 0 = 0 := by linear_combination (231 * h₀ - 71 * h₁) / 190
    exact hH (by simp [Matrix.det_fin_two, ha, hb])
  obtain ⟨a, ha⟩ := hdir
  let y (r : Fin 12) : ℂ :=
    Y ⟨r.val / 4, by omega⟩ ⟨r.val % 4 / 2, by omega⟩ ⟨r.val % 2, by omega⟩
  obtain ⟨x, α, hx⟩ := step3_blockLift_solve_with_direction (d a) y ha
  let Z : Fin 3 → Step3Matrix2 := fun k i j ↦ step3BlockLiftMatrix.mulVec x
    ⟨4 * k.val + 2 * i.val + j.val, by omega⟩
  have hY (k : Fin 3) (i j : Fin 2) :
      Y k i j = Z k i j + α *
        (if k = a then H i 0 * (if j = 0 then 1 else 0) else 0) := by
    have hk : (4 * k.val + 2 * i.val + j.val) / 4 = k.val := by omega
    have hi : (4 * k.val + 2 * i.val + j.val) % 4 / 2 = i.val := by omega
    have hj : (4 * k.val + 2 * i.val + j.val) % 2 = j.val := by omega
    have hh := congrFun hx ⟨4 * k.val + 2 * i.val + j.val, by omega⟩
    change step3BlockLiftMatrix.mulVec x ⟨4 * k.val + 2 * i.val + j.val, by omega⟩ +
      α * d a ⟨4 * k.val + 2 * i.val + j.val, by omega⟩ =
        y ⟨4 * k.val + 2 * i.val + j.val, by omega⟩ at hh
    dsimp only [d, y] at hh
    simp only [hk, hi, hj, Fin.eta] at hh
    simpa only [Z, Fin.ext_iff, Fin.val_zero] using hh.symm
  let w : AssemblyVector :=
    ![if (0 : Fin 3) = a then α else 0, if (1 : Fin 3) = a then α else 0,
      if (2 : Fin 3) = a then α else 0, 1]
  let R : Tensor3 ℂ 4 4 4 :=
    rankOne ![H 0 0, H 1 0, 0, 0] ![0, 0, 1, 0] w +
      rankOne ![H 0 1, H 1 1, 0, 0] ![0, 0, 0, 1] ![0, 0, 0, 1]
  have hR : HasRankLe R 2 :=
    hasRankLe_add (hasRankLe_rankOne _ _ _) (hasRankLe_rankOne _ _ _)
  have hZ : HasRankLe (step3SymmetricBlockTensor Z 0) 6 := step3_six_block_lifts x
  have heq : step3SymmetricBlockTensor Y H = step3SymmetricBlockTensor Z 0 + R :=
    step3SymmetricBlockTensor_decomp Y Z H a α hY
  rw [heq]
  exact hasRankLe_add hZ hR

end Maxrank444
