module

public import Maxrank444.Closure.Step1Pfaffian

/-!
# Central members and the equal-block reduction

The central-member case of §6.1 of `docs/research/step1_omega_pfaffian.md`.
All coordinate calculations use ordinary transposes and exact complex arithmetic.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step1Closure.CentralMemberBlockReduction

open scoped BigOperators Matrix

/-- A common invariant line contracts to a small slice in another mode. -/
theorem smallSlice_of_invariant_line (T : Tensor3 ℂ 4 4 4)
    (L : Submodule ℂ AssemblyVector) (hd : Module.finrank ℂ L = 1)
    (hi : ∀ k, ∀ x ∈ L, (T k).mulVec x ∈ L) : AssemblySmallSlice T := by
  classical
  let b := Module.finBasisOfFinrankEq ℂ L hd
  let v : AssemblyVector := b 0
  have hv0 : v ≠ 0 := by
    intro h
    exact b.ne_zero 0 (Subtype.ext h)
  have ha (k : Fin 4) : ∃ a : ℂ, (T k).mulVec v = a • v := by
    let z : L := ⟨(T k).mulVec v, hi k v (b 0).property⟩
    refine ⟨b.repr z 0, ?_⟩
    simpa [Fin.sum_univ_succ, v, z] using
      (congrArg Subtype.val (b.sum_repr z)).symm
  choose a ha using ha
  exact smallSlice_of_right_eigenvector T v hv0 a ha

/-- Commutation preserves every eigenspace, without a cyclicity hypothesis. -/
theorem eigenspace_invariant (T : Tensor3 ℂ 4 4 4) (H : AssemblyMatrix)
    (hc : ∀ k, H * T k = T k * H) (μ : ℂ) :
    ∀ k, ∀ x ∈ Module.End.eigenspace H.toLin' μ, (T k).mulVec x ∈ Module.End.eigenspace H.toLin' μ := by
  intro k x hx
  rw [Module.End.mem_eigenspace_iff] at hx ⊢
  change H.mulVec ((T k).mulVec x) = μ • (T k).mulVec x
  rw [Matrix.mulVec_mulVec, hc k, ← Matrix.mulVec_mulVec]
  change H.mulVec x = μ • x at hx
  rw [hx, Matrix.mulVec_smul]

/-- The image of any commuting map is a common invariant subspace. -/
theorem range_invariant (T : Tensor3 ℂ 4 4 4) (B : AssemblyMatrix)
    (hc : ∀ k, B * T k = T k * B) :
    ∀ k, ∀ x ∈ LinearMap.range B.toLin', (T k).mulVec x ∈ LinearMap.range B.toLin' := by
  rintro k _ ⟨x, rfl⟩
  refine ⟨(T k).mulVec x, ?_⟩
  change B.mulVec ((T k).mulVec x) = (T k).mulVec (B.mulVec x)
  rw [Matrix.mulVec_mulVec, hc k, ← Matrix.mulVec_mulVec]

/-- The surviving nilpotent member in coordinates adapted to its image. -/
def nilpotentBlock : AssemblyMatrix := blockUpper 0 1 0

/-- The commutant of the rank-two square-zero normal form has equal diagonal blocks. -/
theorem commutant_nilpotentBlock (A : AssemblyMatrix)
    (hc : nilpotentBlock * A = A * nilpotentBlock) :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℂ, A = blockUpper X Y X := by
  let X : Matrix (Fin 2) (Fin 2) ℂ := !![A 0 0, A 0 1; A 1 0, A 1 1]
  let Y : Matrix (Fin 2) (Fin 2) ℂ := !![A 0 2, A 0 3; A 1 2, A 1 3]
  have he (i j : Fin 4) := congrFun (congrFun hc i) j
  have h20 : A 2 0 = 0 := by simpa [nilpotentBlock, blockUpper,
    Matrix.mul_apply, Fin.sum_univ_succ] using he 0 0
  have h21 : A 2 1 = 0 := by simpa [nilpotentBlock, blockUpper,
    Matrix.mul_apply, Fin.sum_univ_succ] using he 0 1
  have h30 : A 3 0 = 0 := by simpa [nilpotentBlock, blockUpper,
    Matrix.mul_apply, Fin.sum_univ_succ] using he 1 0
  have h31 : A 3 1 = 0 := by simpa [nilpotentBlock, blockUpper,
    Matrix.mul_apply, Fin.sum_univ_succ] using he 1 1
  have h22 : A 2 2 = A 0 0 := by simpa [nilpotentBlock, blockUpper,
    Matrix.mul_apply, Fin.sum_univ_succ] using he 0 2
  have h23 : A 2 3 = A 0 1 := by simpa [nilpotentBlock, blockUpper,
    Matrix.mul_apply, Fin.sum_univ_succ] using he 0 3
  have h32 : A 3 2 = A 1 0 := by simpa [nilpotentBlock, blockUpper,
    Matrix.mul_apply, Fin.sum_univ_succ] using he 1 2
  have h33 : A 3 3 = A 1 1 := by simpa [nilpotentBlock, blockUpper,
    Matrix.mul_apply, Fin.sum_univ_succ] using he 1 3
  refine ⟨X, Y, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp_all [X, Y, blockUpper]

/-- Conjugating the square-zero normal form gives all the required block data. -/
theorem equalCharpolyBlocks_of_normalForm (T : Tensor3 ℂ 4 4 4)
    (P : AssemblyMatrixˣ) (b : AssemblyVector)
    (hb : assemblyCombination T b = P.val * nilpotentBlock * P.inv)
    (hc : ∀ k, assemblyCombination T b * T k = T k * assemblyCombination T b) :
    EqualCharpolyBlocks T := by
  have hcomm (k : Fin 4) : nilpotentBlock * (P.inv * T k * P.val) =
      (P.inv * T k * P.val) * nilpotentBlock := by
    have h := congrArg (fun A : AssemblyMatrix ↦ P.inv * A * P.val) (hc k)
    rw [hb] at h
    have hleft (A : AssemblyMatrix) : P.inv * (P.val * A) = A := by
      rw [← Matrix.mul_assoc, P.inv_val, Matrix.one_mul]
    simpa only [Matrix.mul_assoc, hleft, P.inv_val, Matrix.mul_one] using h
  choose X Y he using fun k ↦ commutant_nilpotentBlock _ (hcomm k)
  refine ⟨P, X, Y, X, b, 1, by simp, ?_, hb, fun _ ↦ rfl⟩
  intro k
  rw [← he k]
  simp only [← Matrix.mul_assoc]
  rw [P.val_inv, Matrix.one_mul, Matrix.mul_assoc, P.val_inv, Matrix.mul_one]

/-- An adapted basis for a square-zero map with two-dimensional image. -/
theorem squareZero_basis (N : AssemblyMatrix) (hsq : N * N = 0) (hr : N.rank = 2) :
    ∃ b : Module.Basis (Fin 4) ℂ AssemblyVector,
      N.mulVec (b 0) = 0 ∧ N.mulVec (b 1) = 0 ∧
      N.mulVec (b 2) = b 0 ∧ N.mulVec (b 3) = b 1 := by
  classical
  let U := LinearMap.range N.toLin'
  have hd : Module.finrank ℂ U = 2 := hr
  let u := Module.finBasisOfFinrankEq ℂ U hd
  have hu : LinearIndependent ℂ (fun i : Fin 2 ↦ (u i : AssemblyVector)) :=
    u.linearIndependent.map' U.subtype U.ker_subtype
  have hNu (i : Fin 2) : N.mulVec (u i) = 0 := by
    obtain ⟨v, hv⟩ := (u i).property
    change N.mulVec v = (u i : AssemblyVector) at hv
    rw [← hv, Matrix.mulVec_mulVec, hsq, Matrix.zero_mulVec]
  choose v hv using fun i : Fin 2 ↦ (u i).property
  let w : Fin 4 → AssemblyVector := ![u 0, u 1, v 0, v 1]
  have hli : LinearIndependent ℂ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hN := congrArg N.toLin' hc
    have he : c 2 • (u 0 : AssemblyVector) + c 3 • (u 1 : AssemblyVector) = 0 := by
      simpa [w, Fin.sum_univ_succ, map_add, map_smul, hNu, hv] using hN
    have htail (j : Fin 2) : c (j.addNat 2) = 0 := by
      apply Fintype.linearIndependent_iff.mp hu (fun j : Fin 2 ↦ c (j.addNat 2)) _ j
      simpa [Fin.sum_univ_succ] using he
    have h2 : c 2 = 0 := htail 0
    have h3 : c 3 = 0 := htail 1
    have hhead : c 0 • (u 0 : AssemblyVector) + c 1 • (u 1 : AssemblyVector) = 0 := by
      simpa [w, Fin.sum_univ_succ, h2, h3] using hc
    have hfirst (j : Fin 2) : c (j.castAdd 2) = 0 := by
      apply Fintype.linearIndependent_iff.mp hu (fun j : Fin 2 ↦ c (j.castAdd 2)) _ j
      simpa [Fin.sum_univ_succ] using hhead
    fin_cases i
    · exact hfirst 0
    · exact hfirst 1
    · exact h2
    · exact h3
  refine ⟨basisOfPiSpaceOfLinearIndependent hli, ?_⟩
  simpa [coe_basisOfPiSpaceOfLinearIndependent, w, hNu] using
    And.intro (hNu 0) (And.intro (hNu 1) (And.intro (hv 0) (hv 1)))

/-- The adapted basis gives the exact similarity to the rank-two nilpotent block. -/
theorem squareZero_normalForm (N : AssemblyMatrix) (hsq : N * N = 0) (hr : N.rank = 2) :
    ∃ P : AssemblyMatrixˣ, N = P.val * nilpotentBlock * P.inv := by
  classical
  obtain ⟨b, h0, h1, h2, h3⟩ := squareZero_basis N hsq hr
  let b₀ := Pi.basisFun ℂ (Fin 4)
  let S := b₀.toMatrix b
  let V := b.toMatrix b₀
  have hSV : S * V = 1 := b₀.toMatrix_mul_toMatrix_flip b
  obtain ⟨P, hP⟩ := (Matrix.isUnit_iff_isUnit_det S).mpr
    (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one (by
      simpa only [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hSV)))
  have hV : V = P.inv := by
    apply_fun (fun A : AssemblyMatrix ↦ P.inv * A) at hSV
    rw [← hP, ← Matrix.mul_assoc, P.inv_val, Matrix.one_mul, Matrix.mul_one] at hSV
    exact hSV
  have hNS : N * S = S * nilpotentBlock := by
    ext i j
    have hcol (j : Fin 4) : (N * S) i j = N.mulVec (b j) i := by
      simp [S, b₀, Module.Basis.toMatrix_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hcol]
    fin_cases j <;> simp [nilpotentBlock, blockUpper, Matrix.mul_apply,
      Fin.sum_univ_succ, S, b₀, Module.Basis.toMatrix_apply, h0, h1, h2, h3]
  refine ⟨P, ?_⟩
  calc
    N = N * (S * V) := by rw [hSV, Matrix.mul_one]
    _ = S * nilpotentBlock * V := by rw [← Matrix.mul_assoc, hNS]
    _ = P.val * nilpotentBlock * P.inv := by rw [hP, hV]

/-- Primary decomposition when there is only one eigenvalue: the characteristic
polynomial is a fourth power, so the scalar shift is nilpotent. -/
theorem fourthPower_zero_of_unique_eigenvalue (H : AssemblyMatrix) (μ : ℂ)
    (hμ : ∀ ν, Module.End.HasEigenvalue H.toLin' ν → ν = μ) :
    (H - μ • 1) ^ 4 = 0 := by
  have hr : H.charpoly.roots = Multiset.replicate 4 μ := by
    apply Multiset.eq_replicate.mpr
    refine ⟨by simp [IsAlgClosed.card_roots_eq_natDegree], ?_⟩
    intro ν hν
    apply hμ ν
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    exact (Polynomial.mem_roots (Matrix.charpoly_monic H).ne_zero).mp hν
  have hp : H.charpoly = (Polynomial.X - Polynomial.C μ) ^ 4 := by
    rw [(IsAlgClosed.splits H.charpoly).eq_prod_roots_of_monic (Matrix.charpoly_monic H), hr]
    simp
    ring
  simpa only [hp, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one] using Matrix.aeval_self_charpoly H

/-- A nilpotent map of rank two has square of rank at most one. This is the
kernel-stabilization replacement for enumerating the `3,1` and `2,2` Jordan types. -/
theorem square_rank_le_one (N : AssemblyMatrix) (hr : N.rank = 2) (hn : N ^ 4 = 0) :
    (N * N).rank ≤ 1 := by
  let f : Module.End ℂ AssemblyVector := Matrix.toLinAlgEquiv' N
  have hd1 : Module.finrank ℂ (LinearMap.range f) = 2 := hr
  have hd2 : Module.finrank ℂ (LinearMap.range (f ^ 2)) = (N * N).rank := by
    rw [pow_two, ← map_mul]
    rfl
  have hf4 : f ^ 4 = 0 := by
    change (Matrix.toLinAlgEquiv' N) ^ 4 = 0
    rw [← map_pow, hn, map_zero]
  have hle : (N * N).rank ≤ 2 := (Matrix.rank_mul_le_left N N).trans_eq hr
  by_contra h
  have heq : (N * N).rank = 2 := by omega
  have hk : LinearMap.ker f = LinearMap.ker (f ^ 2) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · intro x hx
      change f (f x) = 0
      rw [show f x = 0 from hx, map_zero]
    · have h1 := f.finrank_range_add_finrank_ker
      have h2 := (f ^ 2).finrank_range_add_finrank_ker
      rw [hd1] at h1
      rw [hd2, heq] at h2
      omega
  have hk4 : LinearMap.ker f = ⊤ := by
    have h := Module.End.ker_pow_constant (f := f) (k := 1) (by simpa using hk) 3
    simpa [hf4] using h
  have hf : f = 0 := LinearMap.ker_eq_top.mp hk4
  rw [hf, LinearMap.range_zero, finrank_bot] at hd1
  omega

/-- Subtracting a scalar identity stays inside the frontal slice space. -/
theorem scalarShift_combination (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (b : AssemblyVector) (μ : ℂ) :
    assemblyCombination T (b - μ • Pi.single 0 1) = assemblyCombination T b - μ • 1 := by
  have hs : μ • (Pi.single 0 1 : AssemblyVector) = Pi.single 0 μ := by
    ext k
    by_cases hk : k = 0 <;> simp [hk]
  rw [hs]
  simp [assemblyCombination, sub_smul, Finset.sum_sub_distrib, hT]

/-- A nonscalar slice member cannot have a scalar shift of rank at most one. -/
theorem scalarShift_rank_ge_two (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (b : AssemblyVector) (hb : ∀ μ : ℂ, assemblyCombination T b ≠ μ • 1) (μ : ℂ) :
    2 ≤ (assemblyCombination T b - μ • 1).rank := by
  by_contra h
  have hsmall : AssemblySmallSlice T := by
    refine ⟨0, b - μ • Pi.single 0 1, ?_, ?_⟩
    · intro he
      apply hb μ
      have hz : assemblyCombination T (b - μ • Pi.single 0 1) = 0 := by
        rw [he]
        simp [assemblyCombination]
      rw [scalarShift_combination T hT.1] at hz
      exact sub_eq_zero.mp hz
    · change (assemblyCombination T (b - μ • Pi.single 0 1)).rank ≤ 1
      rw [scalarShift_combination T hT.1]
      omega
  exact hT.2.1 hsmall

/-- Rank-nullity identifies the eigenspace dimension with the rank of a scalar shift. -/
theorem scalarShift_rank_nullity (H : AssemblyMatrix) (μ : ℂ) :
    (H - μ • 1).rank + Module.finrank ℂ (Module.End.eigenspace H.toLin' μ) = 4 := by
  have he : Module.End.eigenspace H.toLin' μ = LinearMap.ker (H - μ • 1).toLin' := by
    ext x
    rw [Module.End.mem_eigenspace_iff, LinearMap.mem_ker]
    change H.mulVec x = μ • x ↔ (H - μ • 1).mulVec x = 0
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
  rw [he, Matrix.toLin'_apply']
  simpa only [Matrix.rank, Module.finrank_pi, Fintype.card_fin] using
    (H - μ • 1).mulVecLin.finrank_range_add_finrank_ker

/-- The standing exclusions force each nonzero eigenspace of a central member
 to have dimension exactly two. -/
theorem central_eigenspace_finrank (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (b : AssemblyVector) (hb : ∀ μ : ℂ, assemblyCombination T b ≠ μ • 1)
    (hc : ∀ k, assemblyCombination T b * T k = T k * assemblyCombination T b)
    (μ : ℂ) (hμ : Module.End.HasEigenvalue (assemblyCombination T b).toLin' μ) :
    Module.finrank ℂ (Module.End.eigenspace (assemblyCombination T b).toLin' μ) = 2 := by
  have hdim := scalarShift_rank_nullity (assemblyCombination T b) μ
  have hr := scalarShift_rank_ge_two T hT b hb μ
  have hpos : 1 ≤ Module.finrank ℂ
      (Module.End.eigenspace (assemblyCombination T b).toLin' μ) :=
    Submodule.one_le_finrank_iff.mpr hμ
  have hne : Module.finrank ℂ
      (Module.End.eigenspace (assemblyCombination T b).toLin' μ) ≠ 1 := by
    intro he
    exact hT.2.1 (smallSlice_of_invariant_line T _ he
      (eigenspace_invariant T _ hc μ))
  omega

/-- A pair of complementary eigenspaces supplies exact diagonal similarity.
The basis-selection argument follows `step0_diagonal_factors_of_semisimple`. -/
theorem diagonalFactors_of_eigenspaces (H : AssemblyMatrix) (μ ν : ℂ)
    (ht : Module.End.eigenspace H.toLin' μ ⊔ Module.End.eigenspace H.toLin' ν = ⊤) :
    ∃ (S : AssemblyMatrix) (d : AssemblyVector), IsUnit S.det ∧
      H = S * Matrix.diagonal d * S⁻¹ := by
  classical
  let f : Module.End ℂ AssemblyVector := H.toLin'
  let s : Set AssemblyVector := {v | ∃ α, v ∈ f.eigenspace α}
  have hs : ⊤ ≤ Submodule.span ℂ s := by
    rw [← ht]
    exact sup_le (fun v hv ↦ Submodule.subset_span ⟨μ, hv⟩)
      (fun v hv ↦ Submodule.subset_span ⟨ν, hv⟩)
  let b := Module.Basis.ofSpan hs
  let ι := (linearIndepOn_empty ℂ (@id AssemblyVector)).extend (Set.empty_subset s)
  have : Fintype ι := FiniteDimensional.fintypeBasisIndex b
  have hcard : Fintype.card ι = Fintype.card (Fin 4) := by
    rw [← Module.finrank_eq_card_basis b]
    simp
  let e := Fintype.equivOfCardEq hcard
  let b' := b.reindex e
  have he (i : Fin 4) : ∃ α : ℂ, f (b' i) = α • b' i := by
    obtain ⟨α, hα⟩ := Module.Basis.ofSpan_subset hs (Set.mem_range_self (e.symm i))
    exact ⟨α, Module.End.mem_eigenspace_iff.mp (by simpa [b', b] using hα)⟩
  choose d hd using he
  let b₀ := Pi.basisFun ℂ (Fin 4)
  let S := b₀.toMatrix b'
  let V := b'.toMatrix b₀
  have hSV : S * V = 1 := b₀.toMatrix_mul_toMatrix_flip b'
  have hdet : IsUnit S.det := by
    apply isUnit_iff_ne_zero.mpr
    exact left_ne_zero_of_mul_eq_one (by
      simpa only [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hSV)
  refine ⟨S, d, hdet, ?_⟩
  have hHS : H * S = S * Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal]
    have hij := congrFun (hd j) i
    simpa [S, b₀, Module.Basis.toMatrix_apply, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm, f] using hij
  calc
    H = H * (S * V) := by rw [hSV, Matrix.mul_one]
    _ = S * Matrix.diagonal d * S⁻¹ := by
      rw [← Matrix.mul_assoc, hHS, Matrix.inv_eq_right_inv hSV]

/-- Complete a nonscalar coefficient vector to an invertible slice frame fixing
 the identity slice. The construction follows `step0_tail_frame`. -/
theorem coefficientFrame (b : AssemblyVector)
    (hb : ∃ j : Fin 3, b j.succ ≠ 0) :
    ∃ F : AssemblyMatrixˣ, F.val 0 = (1 : AssemblyMatrix) 0 ∧ F.val 1 = b := by
  classical
  obtain ⟨j, hj⟩ := hb
  let F₀ : AssemblyMatrix := Matrix.updateRow 1 j.succ b
  let e := Equiv.swap j.succ (1 : Fin 4)
  let F : AssemblyMatrix := F₀.submatrix e id
  have hsum : (∑ k, b k • (1 : AssemblyMatrix) k) = b := by
    ext i
    simp [Matrix.one_apply]
  have hdet : F₀.det = b j.succ := by
    simpa only [hsum, Matrix.det_one, smul_eq_mul, mul_one] using
      Matrix.det_updateRow_sum (1 : AssemblyMatrix) j.succ b
  have hF : IsUnit F.det := by
    change IsUnit (F₀.submatrix e id).det
    rw [Matrix.det_permute]
    exact ((e.sign.isUnit).map (Int.castRingHom ℂ)).mul
      (isUnit_iff_ne_zero.mpr (hdet ▸ hj))
  obtain ⟨Fu, hFu⟩ := (Matrix.isUnit_iff_isUnit_det F).mpr hF
  have he0 : e 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j).symm (by decide)
  refine ⟨Fu, ?_, ?_⟩
  · rw [hFu]
    ext l
    change F₀ (e 0) l = _
    rw [he0]
    exact congrFun (Matrix.updateRow_ne (Fin.succ_ne_zero j).symm) l
  · rw [hFu]
    change F₀ (e 1) = b
    rw [Equiv.swap_apply_right]
    exact Matrix.updateRow_self

/-- A nonscalar diagonalizable member gives the actual excluded regular pencil,
 including the invertible change of frontal coordinates. -/
theorem pencil_of_diagonalizable_member (T : Tensor3 ℂ 4 4 4) (hT : T 0 = 1)
    (b : AssemblyVector) (hb : ∀ μ : ℂ, assemblyCombination T b ≠ μ • 1)
    (S : AssemblyMatrix) (d : AssemblyVector) (hS : IsUnit S.det)
    (hd : assemblyCombination T b = S * Matrix.diagonal d * S⁻¹) :
    AssemblyDiagonalizablePencil T := by
  classical
  have htail : ∃ j : Fin 3, b j.succ ≠ 0 := by
    by_contra! h
    apply hb (b 0)
    simp [assemblyCombination, Fin.sum_univ_succ, h, hT]
  obtain ⟨F, h0, h1⟩ := coefficientFrame b htail
  let U : Tensor3 ℂ 4 4 4 := fun k ↦ ∑ l, F.val k l • T l
  have hU0 : U 0 = 1 := by
    change (∑ l, F.val 0 l • T l) = 1
    rw [h0]
    simp [Matrix.one_apply, hT]
  have hU1 : U 1 = S * Matrix.diagonal d * S⁻¹ := by
    change (∑ l, F.val 1 l • T l) = _
    rw [h1]
    exact hd
  have hback : (fun k ↦ ∑ l, F.inv k l • U l) = T := by
    funext k
    change (∑ l, F.inv k l • (∑ j, F.val l j • T j)) = T k
    calc
      _ = ∑ j, (F.inv * F.val) k j • T j := by
        simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
        exact Finset.sum_comm
      _ = T k := by rw [F.inv_val]; simp [Matrix.one_apply]
  refine ⟨U, ⟨1, 1, F⁻¹, 0, ?_⟩, hU0, S, d, hS, hU1⟩
  have hFinv : (F⁻¹).val = F.inv := rfl
  simpa only [assemblyPermute, Matrix.cons_val_zero, Units.val_one, hFinv,
    Matrix.one_mul, Matrix.mul_one] using hback.symm

/-- Primary decomposition and the standing exclusions leave a rank-two square-zero
 scalar shift of the central member. The excluded `3,1` type is detected by the
 one-dimensional image of the square, without choosing a Jordan chain. -/
theorem centralMember_squareZero_shift (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (hcentral : CentralMember T) :
    ∃ (b : AssemblyVector) (μ : ℂ),
      (assemblyCombination T b - μ • 1).rank = 2 ∧
      (assemblyCombination T b - μ • 1) * (assemblyCombination T b - μ • 1) = 0 ∧
      ∀ k, (assemblyCombination T b - μ • 1) * T k =
        T k * (assemblyCombination T b - μ • 1) := by
  obtain ⟨b, hb, hc⟩ := hcentral
  let H := assemblyCombination T b
  obtain ⟨μ, hroot⟩ := IsAlgClosed.exists_root H.charpoly (by simp)
  have hμ : Module.End.HasEigenvalue H.toLin' μ := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    exact hroot
  have heμ : Module.finrank ℂ (Module.End.eigenspace H.toLin' μ) = 2 :=
    central_eigenspace_finrank T hT b hb hc μ hμ
  have hunique (ν : ℂ) (hν : Module.End.HasEigenvalue H.toLin' ν) : ν = μ := by
    by_contra hne
    have heν : Module.finrank ℂ (Module.End.eigenspace H.toLin' ν) = 2 :=
      central_eigenspace_finrank T hT b hb hc ν hν
    have htop : Module.End.eigenspace H.toLin' μ ⊔ Module.End.eigenspace H.toLin' ν = ⊤ := by
      apply Submodule.eq_top_of_disjoint
      · simpa only [Module.finrank_pi, Fintype.card_fin, heμ, heν] using
          (show 4 ≤ 2 + 2 by decide)
      · exact (Module.End.eigenspaces_iSupIndep H.toLin').pairwiseDisjoint (Ne.symm hne)
    obtain ⟨S, d, hS, hd⟩ := diagonalFactors_of_eigenspaces H μ ν htop
    exact hT.2.2 (pencil_of_diagonalizable_member T hT.1 b hb S d hS hd)
  let N := H - μ • 1
  have hn : N ^ 4 = 0 := fourthPower_zero_of_unique_eigenvalue H μ hunique
  have hr : N.rank = 2 := by
    have h := scalarShift_rank_nullity H μ
    rw [heμ] at h
    change (H - μ • 1).rank = 2
    omega
  have hcomm (k : Fin 4) : N * T k = T k * N := by
    dsimp [N, H]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hc k]
  have hs : N * N = 0 := by
    have hle : (N * N).rank ≤ 1 := square_rank_le_one N hr hn
    by_cases hz : (N * N).rank = 0
    · have hf : (N * N).mulVecLin = 0 :=
        LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)
      apply Matrix.toLinAlgEquiv'.injective
      apply LinearMap.ext
      intro v
      rw [Matrix.toLinAlgEquiv'_apply, Matrix.toLinAlgEquiv'_apply, Matrix.zero_mulVec]
      exact LinearMap.congr_fun hf v
    · have hr1 : Module.finrank ℂ (LinearMap.range (N * N).toLin') = 1 := by
        change (N * N).rank = 1
        omega
      have hc2 (k : Fin 4) : (N * N) * T k = T k * (N * N) := by
        calc
          (N * N) * T k = N * (T k * N) := by rw [Matrix.mul_assoc, hcomm k]
          _ = (T k * N) * N := by rw [← Matrix.mul_assoc, hcomm k]
          _ = T k * (N * N) := Matrix.mul_assoc _ _ _
      exact (hT.2.1 (smallSlice_of_invariant_line T _ hr1 (range_invariant T _ hc2))).elim
  exact ⟨b, μ, hr, hs, hcomm⟩

end Maxrank444.Step1Closure.CentralMemberBlockReduction

namespace Maxrank444.Step1Closure

/-- The central-member reduction of Step 1 §6.1 is unconditional. -/
theorem gap_centralMemberBlockReduction : Gap_CentralMemberBlockReduction := by
  intro T hT hcentral
  obtain ⟨b, μ, hr, hs, hc⟩ :=
    CentralMemberBlockReduction.centralMember_squareZero_shift T hT hcentral
  obtain ⟨P, hP⟩ := CentralMemberBlockReduction.squareZero_normalForm _ hs hr
  right
  apply CentralMemberBlockReduction.equalCharpolyBlocks_of_normalForm T P
    (b - μ • Pi.single 0 1)
  · rw [CentralMemberBlockReduction.scalarShift_combination T hT.1]
    exact hP
  · intro k
    rw [CentralMemberBlockReduction.scalarShift_combination T hT.1]
    exact hc k

end Maxrank444.Step1Closure
