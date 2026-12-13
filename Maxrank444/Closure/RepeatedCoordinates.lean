module

public import Maxrank444.Closure.RepeatedImage

/-!
# Coordinates adapted to a repeated kernel plane

The basis and polynomial transports implement §3 of
`docs/research/step3_final_closure.md`, as checked in `step3_audit.md`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444

open scoped BigOperators

@[elab_as_elim]
private lemma fin2_rec {motive : Fin 2 → Prop} (h0 : motive 0) (h1 : motive 1) : ∀ i, motive i := by
  rintro ⟨_ | _ | n, hn⟩; exacts [h0, h1, by omega]

@[elab_as_elim]
private lemma fin3_rec {motive : Fin 3 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2) :
    ∀ i, motive i := by
  rintro ⟨_ | _ | _ | n, hn⟩; exacts [h0, h1, h2, by omega]

@[elab_as_elim]
private lemma fin4_rec {motive : Fin 4 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2)
    (h3 : motive 3) : ∀ i, motive i := by
  rintro ⟨_ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, by omega]

/-- Complete a basis of the kernel plane by the common image generator. -/
theorem repeatedCoordinates_adapted_basis (K : Submodule ℂ AssemblyVector)
    (hK : Module.finrank ℂ K = 2) (b : AssemblyVector) (hb : b ∉ K) :
    ∃ e : Module.Basis (Fin 4) ℂ AssemblyVector,
      (∀ j : Fin 2, e (Fin.castLE (by decide) j) ∈ K) ∧ e 2 = b ∧
      Submodule.span ℂ (Set.range (fun j : Fin 2 ↦ e (Fin.castLE (by decide) j))) = K := by
  classical
  let k := Module.finBasisOfFinrankEq ℂ K hK
  let v : Fin 2 → AssemblyVector := fun j ↦ k j
  have hv : LinearIndependent ℂ v := k.linearIndependent.map' K.subtype
    (by simp)
  have hspan : Submodule.span ℂ (Set.range v) = K := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (k j).property)
    · rw [finrank_span_eq_card hv, hK]
      rfl
  have hb' : b ∉ Submodule.span ℂ (Set.range v) := hspan ▸ hb
  let w : Fin 3 → AssemblyVector := Fin.snoc v b
  have hw : LinearIndependent ℂ w := hv.finSnoc hb'
  have hlt : Submodule.span ℂ (Set.range w) < ⊤ :=
    Submodule.lt_top_of_finrank_lt_finrank (by rw [finrank_span_eq_card hw]; simp)
  obtain ⟨z, hz⟩ : ∃ z, z ∉ Submodule.span ℂ (Set.range w) := by
    by_contra! h
    exact ne_of_lt hlt (Submodule.eq_top_iff'.mpr h)
  let e := basisOfPiSpaceOfLinearIndependent (hw.finSnoc hz)
  have he (j : Fin 2) : e (Fin.castLE (by decide) j) = v j := by
    change e j.castSucc.castSucc = v j
    simp [e, w]
  refine ⟨e, fun j ↦ he j ▸ (k j).property, ?_, ?_⟩
  · change e (Fin.last 2).castSucc = b
    simp only [e, coe_basisOfPiSpaceOfLinearIndependent, Fin.snoc_castSucc, w,
      Fin.snoc_last]
  · simpa only [he] using hspan

/-- The restriction row in a basis whose third vector is the image generator. -/
def repeatedCoordinatesRows (T : Tensor3 ℂ 4 4 4)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (e : Module.Basis (Fin 4) ℂ AssemblyVector) :
    ell.ker →ₗ[ℂ] Step3Vector2 where
  toFun c j := e.coord 2 ((assemblyCombination T c).mulVec
    (e (Fin.castLE (by decide) j)))
  map_add' c d := by
    ext j
    change e.coord 2 (((repeatedImageCombination T) (c + d)).mulVec _) = _
    rw [map_add, Matrix.add_mulVec, map_add]
    rfl
  map_smul' a c := by
    ext j
    change e.coord 2 (((repeatedImageCombination T) (a • c)).mulVec _) = _
    rw [map_smul, Matrix.smul_mulVec, map_smul]
    rfl

/-- The first two matrix columns have only their third entry nonzero. -/
theorem repeatedCoordinates_columns (T : Tensor3 ℂ 4 4 4)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (K : Submodule ℂ AssemblyVector)
    (b : AssemblyVector) (e : Module.Basis (Fin 4) ℂ AssemblyVector)
    (he : ∀ j : Fin 2, e (Fin.castLE (by decide) j) ∈ K) (heb : e 2 = b)
    (hi : ∀ c, ell c = 0 → ∀ x ∈ K,
      (assemblyCombination T c).mulVec x ∈ Submodule.span ℂ {b})
    (c : ell.ker) (j : Fin 2) :
    (assemblyCombination T c).mulVec (e (Fin.castLE (by decide) j)) =
      repeatedCoordinatesRows T ell e c j • e 2 := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
    (hi c c.property _ (he j))
  have hv : (assemblyCombination T c).mulVec (e (Fin.castLE (by decide) j)) =
      a • e 2 := by simpa only [heb] using ha.symm
  have hc : repeatedCoordinatesRows T ell e c j = a := by
    change e.coord 2 ((assemblyCombination T c).mulVec _) = a
    rw [hv]
    simp
  rw [hc, hv]

/-- The coefficient rows span the full dual of `K`: a missing direction would
be a common null vector on the repeated hyperplane. -/
theorem repeatedCoordinates_rows_surjective (T : Tensor3 ℂ 4 4 4)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (K : Submodule ℂ AssemblyVector)
    (hT : AssemblyStanding T) (hell : ell (Pi.single 0 1) = 1)
    (b : AssemblyVector) (e : Module.Basis (Fin 4) ℂ AssemblyVector)
    (he : ∀ j : Fin 2, e (Fin.castLE (by decide) j) ∈ K) (heb : e 2 = b)
    (hi : ∀ c, ell c = 0 → ∀ x ∈ K,
      (assemblyCombination T c).mulVec x ∈ Submodule.span ℂ {b}) :
    Function.Surjective (repeatedCoordinatesRows T ell e) := by
  classical
  let F := repeatedCoordinatesRows T ell e
  by_contra hn
  have hlt : LinearMap.range F < ⊤ :=
    lt_top_iff_ne_top.mpr (fun h ↦ hn (LinearMap.range_eq_top.mp h))
  obtain ⟨phi, hphi, hker⟩ := (LinearMap.range F).exists_le_ker_of_lt_top hlt
  let u : Step3Vector2 := fun j ↦ phi (Pi.single j 1)
  have hp (v : Step3Vector2) : phi v = v 0 * u 0 + v 1 * u 1 := by
    have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
      ext j
      cases j using fin2_rec <;> simp
    calc
      phi v = phi (v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1) := congrArg phi hv
      _ = _ := by simp [u]
  have hu : u ≠ 0 := by
    intro hz
    apply hphi
    ext v
    simp [hp, hz]
  let x : AssemblyVector := u 0 • e 0 + u 1 • e 1
  have hx : x ≠ 0 := by
    intro hz
    apply hu
    have h0 := congrArg (e.coord 0) hz
    have h1 := congrArg (e.coord 1) hz
    simp [x] at h0 h1
    ext j
    cases j using fin2_rec <;> assumption
  apply repeatedImage_no_fixed_kernel T ell hT hell x hx
  intro c hc
  have hz : phi (F ⟨c, hc⟩) = 0 := hker ⟨⟨c, hc⟩, rfl⟩
  rw [hp] at hz
  have h0 := repeatedCoordinates_columns T ell K b e he heb hi ⟨c, hc⟩ 0
  have h1 := repeatedCoordinates_columns T ell K b e he heb hi ⟨c, hc⟩ 1
  change (assemblyCombination T c).mulVec (e 0) = F ⟨c, hc⟩ 0 • e 2 at h0
  change (assemblyCombination T c).mulVec (e 1) = F ⟨c, hc⟩ 1 • e 2 at h1
  change (assemblyCombination T c).mulVec (u 0 • e 0 + u 1 • e 1) = 0
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h0, h1,
    smul_smul, smul_smul, ← add_smul]
  have hz' : u 0 * F ⟨c, hc⟩ 0 + u 1 * F ⟨c, hc⟩ 1 = 0 := by
    simpa only [mul_comm] using hz
  rw [hz']
  exact zero_smul _ _

/-- A surjection from a three-space to a two-space admits coordinates `(p₁,p₂,z)`
in which it is the projection onto the first two coordinates. -/
theorem repeatedCoordinates_projection_basis {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (hV : Module.finrank ℂ V = 3)
    (F : V →ₗ[ℂ] Step3Vector2) (hF : Function.Surjective F) :
    ∃ d : Module.Basis (Fin 3) ℂ V,
      ∀ j, F (d j) = ![Pi.single 0 1, Pi.single 1 1, 0] j := by
  classical
  obtain ⟨p, hp⟩ := hF (Pi.single 0 1)
  obtain ⟨q, hq⟩ := hF (Pi.single 1 1)
  have hk : 0 < Module.finrank ℂ (LinearMap.ker F) := by
    have hd := F.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hF, finrank_top, hV] at hd
    norm_num [Step3Vector2] at hd
    omega
  obtain ⟨z, hzK, hz⟩ := (LinearMap.ker F).exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.mp hk)
  have hzF : F z = 0 := hzK
  let v : Fin 3 → V := ![p, q, z]
  have hv : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    simp only [Fin.sum_univ_three] at hc
    change c 0 • p + c 1 • q + c 2 • z = 0 at hc
    have he := congrArg F hc
    simp only [map_add, map_smul, map_zero, hp, hq, hzF,
      smul_zero, add_zero] at he
    have hc0 : c 0 = 0 := by simpa using congrFun he 0
    have hc1 : c 1 = 0 := by simpa using congrFun he 1
    have hc2 : c 2 = 0 := by
      simp only [hc0, hc1, zero_smul, zero_add] at hc
      exact (smul_eq_zero.mp hc).resolve_right hz
    cases i using fin3_rec <;> assumption
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hv (by simpa using hV.symm), ?_⟩
  intro j
  simp only [coe_basisOfLinearIndependentOfCardEqFinrank, v]
  cases j using fin3_rec <;> assumption

/-- Add the identity coefficient to the adapted hyperplane coordinates. -/
theorem repeatedCoordinates_slice_basis (ell : AssemblyVector →ₗ[ℂ] ℂ)
    (hell : ell (Pi.single 0 1) = 1) (F : ell.ker →ₗ[ℂ] Step3Vector2)
    (hF : Function.Surjective F) :
    ∃ d : Module.Basis (Fin 4) ℂ AssemblyVector,
      d 0 = Pi.single 0 1 ∧ ∀ j : Fin 3,
        ∃ hj : ell (d j.succ) = 0,
          F ⟨d j.succ, hj⟩ = ![Pi.single 0 1, Pi.single 1 1, 0] j := by
  classical
  have helln : ell ≠ 0 := by intro h; simp [h] at hell
  have hd : Module.finrank ℂ ell.ker = 3 := by
    have hh := Module.Dual.finrank_ker_add_one_of_ne_zero helln
    norm_num [AssemblyVector] at hh
    omega
  obtain ⟨a, ha⟩ := repeatedCoordinates_projection_basis hd F hF
  let v : Fin 3 → AssemblyVector := fun j ↦ a j
  have hv : LinearIndependent ℂ v := a.linearIndependent.map' ell.ker.subtype (by simp)
  have hspan : Submodule.span ℂ (Set.range v) ≤ ell.ker :=
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (a j).property)
  have hout : (Pi.single 0 1 : AssemblyVector) ∉ Submodule.span ℂ (Set.range v) := by
    intro h
    have hh : ell (Pi.single 0 1) = 0 := hspan h
    exact one_ne_zero (hell.symm.trans hh)
  let d := basisOfPiSpaceOfLinearIndependent (hv.finCons hout)
  refine ⟨d, ?_, ?_⟩
  · simp [d]
  · intro j
    have he : d j.succ = (a j : AssemblyVector) := by simp [d, v]
    refine ⟨he ▸ (a j).property, ?_⟩
    simpa only [he] using ha j

/-- The matrix of the basis vectors, together with its displayed inverse. -/
def repeatedCoordinatesBasisUnit (e : Module.Basis (Fin 4) ℂ AssemblyVector) :
    AssemblyMatrixˣ :=
  ⟨(Pi.basisFun ℂ (Fin 4)).toMatrix e, e.toMatrix (Pi.basisFun ℂ (Fin 4)),
    Module.Basis.toMatrix_mul_toMatrix_flip _ _,
    Module.Basis.toMatrix_mul_toMatrix_flip _ _⟩

/-- Conjugation implements the change of vector basis. -/
theorem repeatedCoordinates_matrix (e : Module.Basis (Fin 4) ℂ AssemblyVector)
    (B : AssemblyMatrix) :
    LinearMap.toMatrix e e B.mulVecLin =
      (repeatedCoordinatesBasisUnit e).inv * B * (repeatedCoordinatesBasisUnit e).val := by
  let E := repeatedCoordinatesBasisUnit e
  have he : E.val * LinearMap.toMatrix e e B.mulVecLin * E.inv = B := by
    change (Pi.basisFun ℂ (Fin 4)).toMatrix e * LinearMap.toMatrix e e B.mulVecLin *
      e.toMatrix (Pi.basisFun ℂ (Fin 4)) = B
    rw [basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
    exact LinearMap.toMatrix'_toLin' B
  calc
    _ = E.inv * (E.val * LinearMap.toMatrix e e B.mulVecLin * E.inv) * E.val := by
      simp [← mul_assoc]
    _ = _ := by rw [he]

/-- Extract the free blocks of (4) from the two adapted bases. -/
private theorem repeatedCoordinates_block_ext (A B : AssemblyMatrix)
    (h0 : ∀ i, A i 0 = B i 0) (h1 : ∀ i, A i 1 = B i 1)
    (ht : ∀ i, A i 2 = B i 2) (hu : ∀ i, A i 3 = B i 3) : A = B := by
  ext i j
  cases j using fin4_rec
  · exact h0 i
  · exact h1 i
  · exact ht i
  · exact hu i

private theorem repeatedCoordinates_row_entry (u : Fin 3) (j : Fin 2) :
    (![Pi.single 0 1, Pi.single 1 1, 0] u : Step3Vector2) j =
      if u.val = j.val then 1 else 0 := by
  cases u using fin3_rec <;> cases j using fin2_rec <;> simp

theorem repeatedCoordinates_normal_tensor (T : Tensor3 ℂ 4 4 4)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (K : Submodule ℂ AssemblyVector)
    (hT : T 0 = 1) (b : AssemblyVector)
    (e d : Module.Basis (Fin 4) ℂ AssemblyVector)
    (he : ∀ j : Fin 2, e (Fin.castLE (by decide) j) ∈ K) (heb : e 2 = b)
    (hi : ∀ c, ell c = 0 → ∀ x ∈ K,
      (assemblyCombination T c).mulVec x ∈ Submodule.span ℂ {b})
    (hd : d 0 = Pi.single 0 1)
    (hr : ∀ j : Fin 3, ∃ hj : ell (d j.succ) = 0,
      repeatedCoordinatesRows T ell e ⟨d j.succ, hj⟩ =
        ![Pi.single 0 1, Pi.single 1 1, 0] j) :
    ∃ P h r, (fun k ↦ LinearMap.toMatrix e e
      (assemblyCombination T (d k)).mulVecLin) = step3RepeatedTensor P h r := by
  let A : Tensor3 ℂ 4 4 4 := fun k ↦ LinearMap.toMatrix e e
    (assemblyCombination T (d k)).mulVecLin
  let P : Fin 3 → Step3Matrix2 := fun u i j ↦
    A u.succ (Fin.castLE (by decide) i) ⟨j.val + 2, by omega⟩
  let h : Fin 3 → Step3Vector2 := fun u j ↦ A u.succ 2 ⟨j.val + 2, by omega⟩
  let r : Fin 3 → Step3Vector2 := fun u j ↦ A u.succ 3 ⟨j.val + 2, by omega⟩
  have ha0 : A 0 = 1 := by
    simp [A, hd, assemblyCombination, hT]
  have hcol (u : Fin 3) (j : Fin 2) (i : Fin 4) :
      A u.succ i (Fin.castLE (by decide) j) =
        (if i = 2 then 1 else 0) *
          (![Pi.single 0 1, Pi.single 1 1, 0] u : Step3Vector2) j := by
    obtain ⟨hu, hru⟩ := hr u
    have hh := repeatedCoordinates_columns T ell K b e he heb hi ⟨d u.succ, hu⟩ j
    change (assemblyCombination T (d u.succ)).mulVec _ = _ at hh
    dsimp only [A]
    rw [LinearMap.toMatrix_apply]
    change e.repr ((assemblyCombination T (d u.succ)).mulVec
      (e (Fin.castLE (by decide) j))) i = _
    rw [hh, map_smul]
    change repeatedCoordinatesRows T ell e ⟨d u.succ, hu⟩ j * e.repr (e 2) i = _
    rw [hru]
    simp [Finsupp.single_apply, mul_comm, eq_comm]
  refine ⟨P, h, r, ?_⟩
  change A = step3RepeatedTensor P h r
  funext k
  refine Fin.cases ?_ (fun u ↦ ?_) k
  · simpa [step3RepeatedTensor] using ha0
  · have htensor : step3RepeatedTensor P h r u.succ = step3RepeatedB P h r u := by
      cases u using fin3_rec <;> rfl
    rw [htensor]
    apply repeatedCoordinates_block_ext
    · intro i
      have hc := hcol u 0 i
      rw [repeatedCoordinates_row_entry] at hc
      change A u.succ i 0 = _ at hc
      cases i using fin4_rec <;> cases u using fin3_rec <;>
        convert hc using 1 <;> norm_num [step3RepeatedB]
    · intro i
      have hc := hcol u 1 i
      rw [repeatedCoordinates_row_entry] at hc
      change A u.succ i 1 = _ at hc
      cases i using fin4_rec <;> cases u using fin3_rec <;>
        convert hc using 1 <;> norm_num [step3RepeatedB]
    · intro i
      cases i using fin4_rec <;> rfl
    · intro i
      cases i using fin4_rec <;> rfl

/-- The double determinant factor gives the vanishing linear characteristic
coefficient on the entire repeated hyperplane, including nongeneral points. -/
theorem repeatedCoordinates_charpoly_coeff (T : Tensor3 ℂ 4 4 4)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hT : T 0 = 1)
    (hf : Step3RepeatedFactor T ell) (c : AssemblyVector) (hc : ell c = 0) :
    (assemblyCombination T c).charpoly.coeff 1 = 0 := by
  classical
  obtain ⟨hell, Q, hQ⟩ := hf
  let v : Fin 4 → Polynomial ℂ := fun i ↦
    Polynomial.X * Polynomial.C ((Pi.single 0 1 : AssemblyVector) i) - Polynomial.C (c i)
  let q : Polynomial ℂ := ∑ i, v i * ∑ j, Polynomial.C (Q i j) * v j
  have hv (t : ℂ) (i : Fin 4) :
      (v i).eval t = (t • (Pi.single 0 1 : AssemblyVector) - c) i := by
    simp only [v, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hq (t : ℂ) : q.eval t =
      (t • (Pi.single 0 1 : AssemblyVector) - c) ⬝ᵥ
        Q.mulVec (t • (Pi.single 0 1 : AssemblyVector) - c) := by
    simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      hv, Matrix.mulVec, dotProduct]
  have he (t : ℂ) : assemblyCombination T (t • Pi.single 0 1 - c) =
      Matrix.scalar (Fin 4) t - assemblyCombination T c := by
    change repeatedImageCombination T (t • Pi.single 0 1 - c) = _
    rw [map_sub, map_smul]
    change t • assemblyCombination T (Pi.single 0 1) - assemblyCombination T c = _
    have hid : assemblyCombination T (Pi.single 0 1) = 1 := by
      simp [assemblyCombination, Pi.single_apply, hT]
    rw [hid]
    congr 1
    ext i j
    simp [Matrix.scalar, Matrix.one_apply, Matrix.diagonal_apply]
  have hp : (assemblyCombination T c).charpoly = Polynomial.X ^ 2 * q := by
    apply Polynomial.funext
    intro t
    rw [Matrix.eval_charpoly, ← he, hQ]
    simp [hell, hc, Polynomial.eval_mul, Polynomial.eval_pow, hq]
  rw [hp, Polynomial.mul_coeff_one]
  simp

/-- A coefficient of a linear map, represented by a multivariate polynomial. -/
def repeatedCoordinatesLinearPolynomial (f : AssemblyVector →ₗ[ℂ] AssemblyVector)
    (i : Fin 4) : MvPolynomial (Fin 4) ℂ :=
  ∑ j, MvPolynomial.C (f (Pi.single j 1) i) * MvPolynomial.X j

theorem repeatedCoordinatesLinearPolynomial_eval
    (f : AssemblyVector →ₗ[ℂ] AssemblyVector) (c : AssemblyVector) (i : Fin 4) :
    MvPolynomial.eval c (repeatedCoordinatesLinearPolynomial f i) = f c i := by
  have hc : c = ∑ j, c j • Pi.single j 1 := by ext j; simp [Pi.single_apply]
  calc
    _ = (f (∑ j, c j • Pi.single j 1)) i := by
      simp [repeatedCoordinatesLinearPolynomial, mul_comm]
    _ = _ := congrArg (fun x ↦ f x i) hc.symm

/-- Pull back the witness polynomial of a basic open under a linear change. -/
def repeatedCoordinatesPullback (f : AssemblyVector →ₗ[ℂ] AssemblyVector)
    (p : MvPolynomial (Fin 4) ℂ) : MvPolynomial (Fin 4) ℂ :=
  p.eval₂ MvPolynomial.C (repeatedCoordinatesLinearPolynomial f)

theorem repeatedCoordinatesPullback_eval (f : AssemblyVector →ₗ[ℂ] AssemblyVector)
    (p : MvPolynomial (Fin 4) ℂ) (c : AssemblyVector) :
    MvPolynomial.eval c (repeatedCoordinatesPullback f p) = MvPolynomial.eval (f c) p := by
  rw [repeatedCoordinatesPullback, ← MvPolynomial.eval_assoc]
  apply congrArg (fun x ↦ MvPolynomial.eval x p)
  funext i
  exact repeatedCoordinatesLinearPolynomial_eval f c i

/-- Frontal contraction after a slice change. -/
theorem repeatedCoordinates_slice_combination (T : Tensor3 ℂ 4 4 4)
    (R : AssemblyMatrix) (c : AssemblyVector) :
    assemblyCombination (fun k ↦ ∑ j, R k j • T j) c =
      assemblyCombination T (R.transpose.mulVec c) := by
  simp only [assemblyCombination, Finset.smul_sum, smul_smul, Matrix.mulVec,
    Matrix.transpose_apply, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  congr 1
  funext j
  apply Finset.sum_congr rfl
  intro k hk
  rw [mul_comm]

/-- Contractions in either other mode acquire the transposed slice matrix on
the right. This entrywise identity is shared by both views. -/
private theorem repeatedCoordinates_slice_other (T : Tensor3 ℂ 4 4 4)
    (R : AssemblyMatrix) (c : AssemblyVector) (m : Fin 2) :
    assemblyCombination
      (assemblyView m.succ (fun k ↦ ∑ j, R k j • T j)) c =
      assemblyCombination (assemblyView m.succ T) c * R.transpose := by
  ext i k
  have hs (F : Fin 4 → Fin 4 → ℂ) :
      (∑ u, c u * ∑ j, R k j * F u j) =
        ∑ j, (∑ u, c u * F u j) * R k j := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro u hu
    ring
  cases m using fin2_rec
  · change (∑ u, c u * ∑ j, R k j * T j u i) =
      ∑ j, (∑ u, c u * T j u i) * R k j
    exact hs (fun u j ↦ T j u i)
  · change (∑ u, c u * ∑ j, R k j * T j i u) =
      ∑ j, (∑ u, c u * T j i u) * R k j
    exact hs (fun u j ↦ T j i u)

/-- A slice basis change preserves the standing exclusion in every mode. -/
theorem repeatedCoordinates_noSmall_slice (T : Tensor3 ℂ 4 4 4)
    (R : AssemblyMatrixˣ) (hT : ¬ AssemblySmallSlice T) :
    ¬ AssemblySmallSlice (fun k ↦ ∑ j, R.val k j • T j) := by
  rintro ⟨m, c, hc, hr⟩
  revert hr
  refine Fin.cases ?_ (fun u ↦ ?_) m
  · intro hr
    change (assemblyCombination (fun k ↦ ∑ j, R.val k j • T j) c).rank ≤ 1 at hr
    rw [repeatedCoordinates_slice_combination] at hr
    apply hT
    refine ⟨0, R.val.transpose.mulVec c, ?_, hr⟩
    intro hz
    apply hc
    apply Matrix.mulVec_injective_of_isUnit (A := R.val.transpose)
      ((Matrix.isUnit_iff_isUnit_det _).mpr
        (by simpa only [Matrix.det_transpose] using Matrix.isUnits_det_units R))
    simpa using hz
  · intro hr
    change (assemblyCombination
      (assemblyView u.succ (fun k ↦ ∑ j, R.val k j • T j)) c).rank ≤ 1 at hr
    rw [repeatedCoordinates_slice_other] at hr
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _
      (by simpa only [Matrix.det_transpose] using Matrix.isUnits_det_units R)] at hr
    exact hT ⟨u.succ, c, hc, hr⟩

/-- The two factor permutations preserve the small-slice exclusion. -/
theorem repeatedCoordinates_noSmall_modeA (T : Tensor3 ℂ 4 4 4)
    (hT : ¬ AssemblySmallSlice T) : ¬ AssemblySmallSlice (modeA T) := by
  rintro ⟨m, c, hc, hr⟩
  cases m using fin3_rec
  · exact hT ⟨1, c, hc, hr⟩
  · have he : assemblyCombination (assemblyView 1 (modeA T)) c =
        (assemblyCombination (assemblyView 2 T) c).transpose := by
      ext i j
      simp [assemblyCombination, assemblyView, modeA, modeB]
    change (assemblyCombination (assemblyView 1 (modeA T)) c).rank ≤ 1 at hr
    rw [he, Matrix.rank_transpose] at hr
    exact hT ⟨2, c, hc, hr⟩
  · have he : assemblyCombination (assemblyView 2 (modeA T)) c =
        (assemblyCombination T c).transpose := by
      ext i j
      simp [assemblyCombination, assemblyView, modeA, modeB]
    change (assemblyCombination (assemblyView 2 (modeA T)) c).rank ≤ 1 at hr
    rw [he, Matrix.rank_transpose] at hr
    exact hT ⟨0, c, hc, hr⟩

theorem repeatedCoordinates_noSmall_modeB (T : Tensor3 ℂ 4 4 4)
    (hT : ¬ AssemblySmallSlice T) : ¬ AssemblySmallSlice (modeB T) := by
  rintro ⟨m, c, hc, hr⟩
  cases m using fin3_rec
  · exact hT ⟨2, c, hc, hr⟩
  · have he : assemblyCombination (assemblyView 1 (modeB T)) c =
        (assemblyCombination (assemblyView 1 T) c).transpose := by
      ext i j
      simp [assemblyCombination, assemblyView, modeA, modeB]
    change (assemblyCombination (assemblyView 1 (modeB T)) c).rank ≤ 1 at hr
    rw [he, Matrix.rank_transpose] at hr
    exact hT ⟨1, c, hc, hr⟩
  · exact hT ⟨0, c, hc, hr⟩

/-- Transpose an invertible matrix, displaying both inverse identities. -/
def repeatedCoordinatesTransposeUnit (R : AssemblyMatrixˣ) : AssemblyMatrixˣ :=
  ⟨R.val.transpose, R.inv.transpose,
    by rw [← Matrix.transpose_mul, R.inv_val, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, R.val_inv, Matrix.transpose_one]⟩

/-- Left multiplication is a slice change in the row mode. -/
theorem repeatedCoordinates_noSmall_left (T : Tensor3 ℂ 4 4 4)
    (P : AssemblyMatrixˣ) (hT : ¬ AssemblySmallSlice T) :
    ¬ AssemblySmallSlice (fun k ↦ P.val * T k) := by
  have he : modeA (fun k ↦ P.val * T k) =
      (fun i ↦ ∑ j, P.val i j • modeA T j) := by
    ext i j k
    simp [modeA, Matrix.mul_apply]
  have hh := repeatedCoordinates_noSmall_slice (modeA T) P
    (repeatedCoordinates_noSmall_modeA T hT)
  rw [← he] at hh
  exact repeatedCoordinates_noSmall_modeA _ (repeatedCoordinates_noSmall_modeA _ hh)

/-- Right multiplication is a slice change in the column mode. -/
theorem repeatedCoordinates_noSmall_right (T : Tensor3 ℂ 4 4 4)
    (Q : AssemblyMatrixˣ) (hT : ¬ AssemblySmallSlice T) :
    ¬ AssemblySmallSlice (fun k ↦ T k * Q.val) := by
  have he : modeB (fun k ↦ T k * Q.val) =
      (fun i ↦ ∑ j, (repeatedCoordinatesTransposeUnit Q).val i j • modeB T j) := by
    ext i j k
    simp [modeB, repeatedCoordinatesTransposeUnit, Matrix.mul_apply, mul_comm]
  have hh := repeatedCoordinates_noSmall_slice (modeB T)
    (repeatedCoordinatesTransposeUnit Q) (repeatedCoordinates_noSmall_modeB T hT)
  rw [← he] at hh
  exact repeatedCoordinates_noSmall_modeB _ hh

/-- The tensor expressed in the two chosen bases. -/
def repeatedCoordinatesChange (T : Tensor3 ℂ 4 4 4)
    (e d : Module.Basis (Fin 4) ℂ AssemblyVector) : Tensor3 ℂ 4 4 4 :=
  fun k ↦ LinearMap.toMatrix e e (assemblyCombination T (d k)).mulVecLin

theorem repeatedCoordinates_basis_mulVec (d : Module.Basis (Fin 4) ℂ AssemblyVector)
    (c : AssemblyVector) : (repeatedCoordinatesBasisUnit d).val.mulVec c =
      d.equivFun.symm c := by
  change ((Pi.basisFun ℂ (Fin 4)).toMatrix d).mulVec c = _
  ext i
  simp only [Matrix.mulVec, dotProduct, Module.Basis.toMatrix_apply,
    Pi.basisFun_repr, Module.Basis.equivFun_symm_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j hj
  exact mul_comm _ _

theorem repeatedCoordinates_change_eq (T : Tensor3 ℂ 4 4 4)
    (e d : Module.Basis (Fin 4) ℂ AssemblyVector) :
    repeatedCoordinatesChange T e d = fun k ↦ (repeatedCoordinatesBasisUnit e).inv *
      (∑ j, (repeatedCoordinatesTransposeUnit (repeatedCoordinatesBasisUnit d)).val k j •
        T j) * (repeatedCoordinatesBasisUnit e).val := by
  funext k
  rw [repeatedCoordinatesChange, repeatedCoordinates_matrix]
  congr 2

/-- Displayed inverse matrices give the reduction in the direction required
by `AssemblyReducesTo`. -/
private theorem repeatedCoordinates_reduces_units (T : Tensor3 ℂ 4 4 4)
    (P Q S : AssemblyMatrixˣ) :
    AssemblyReducesTo T (fun k ↦ P.val * (∑ j, S.val k j • T j) * Q.val) := by
  classical
  refine ⟨P⁻¹, Q⁻¹, S⁻¹, 0, ?_⟩
  change T = fun k ↦ P.inv *
    (∑ l, S.inv k l • (P.val * (∑ j, S.val l j • T j) * Q.val)) * Q.inv
  funext k
  have hs : (∑ l, S.inv k l • (∑ j, S.val l j • T j)) = T k := by
    calc
      _ = ∑ j, (S.inv * S.val) k j • T j := by
        simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
        exact Finset.sum_comm
      _ = T k := by simp only [S.inv_val, Matrix.one_apply, ite_smul, one_smul,
          zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hm : (∑ l, S.inv k l • (P.val * (∑ j, S.val l j • T j) * Q.val)) =
      P.val * T k * Q.val := by
    rw [← hs]
    simp only [Finset.mul_sum, Finset.sum_mul, Matrix.smul_mul, Matrix.mul_smul]
  rw [hm]
  simp [← mul_assoc]

theorem repeatedCoordinates_reduces (T : Tensor3 ℂ 4 4 4)
    (e d : Module.Basis (Fin 4) ℂ AssemblyVector) :
    AssemblyReducesTo T (repeatedCoordinatesChange T e d) := by
  rw [repeatedCoordinates_change_eq]
  exact repeatedCoordinates_reduces_units T (repeatedCoordinatesBasisUnit e)⁻¹
    (repeatedCoordinatesBasisUnit e)
    (repeatedCoordinatesTransposeUnit (repeatedCoordinatesBasisUnit d))

theorem repeatedCoordinates_noSmall (T : Tensor3 ℂ 4 4 4)
    (e d : Module.Basis (Fin 4) ℂ AssemblyVector) (hT : ¬ AssemblySmallSlice T) :
    ¬ AssemblySmallSlice (repeatedCoordinatesChange T e d) := by
  rw [repeatedCoordinates_change_eq]
  exact repeatedCoordinates_noSmall_right _ (repeatedCoordinatesBasisUnit e)
    (repeatedCoordinates_noSmall_left _ (repeatedCoordinatesBasisUnit e)⁻¹
      (repeatedCoordinates_noSmall_slice T
        (repeatedCoordinatesTransposeUnit (repeatedCoordinatesBasisUnit d)) hT))

/-- Contraction commutes with the two basis changes. -/
theorem repeatedCoordinates_change_combination (T : Tensor3 ℂ 4 4 4)
    (e d : Module.Basis (Fin 4) ℂ AssemblyVector) (c : AssemblyVector) :
    assemblyCombination (repeatedCoordinatesChange T e d) c =
      (repeatedCoordinatesBasisUnit e).inv *
        assemblyCombination T (d.equivFun.symm c) * (repeatedCoordinatesBasisUnit e).val := by
  rw [repeatedCoordinates_change_eq]
  let S := repeatedCoordinatesTransposeUnit (repeatedCoordinatesBasisUnit d)
  have hm : assemblyCombination (fun k ↦ (repeatedCoordinatesBasisUnit e).inv *
      (∑ j, S.val k j • T j) * (repeatedCoordinatesBasisUnit e).val) c =
      (repeatedCoordinatesBasisUnit e).inv *
        assemblyCombination (fun k ↦ ∑ j, S.val k j • T j) c *
          (repeatedCoordinatesBasisUnit e).val := by
    simp only [assemblyCombination, Finset.mul_sum, Finset.sum_mul,
      Matrix.smul_mul, Matrix.mul_smul]
  rw [hm, repeatedCoordinates_slice_combination]
  have hs : S.val.transpose = (repeatedCoordinatesBasisUnit d).val :=
    Matrix.transpose_transpose _
  rw [hs, repeatedCoordinates_basis_mulVec]

/-- The first new slice coordinate is precisely the repeated linear factor. -/
theorem repeatedCoordinates_hyperplane (ell : AssemblyVector →ₗ[ℂ] ℂ)
    (hell : ell (Pi.single 0 1) = 1) (d : Module.Basis (Fin 4) ℂ AssemblyVector)
    (hd : d 0 = Pi.single 0 1) (ht : ∀ j : Fin 3, ell (d j.succ) = 0)
    (c : AssemblyVector) : ell (d.equivFun.symm c) = c 0 := by
  rw [Module.Basis.equivFun_symm_apply, map_sum]
  simp only [map_smul, smul_eq_mul]
  rw [Fin.sum_univ_succ]
  simp only [hd, hell, ht, mul_one, mul_zero, Finset.sum_const_zero, add_zero]

theorem repeatedCoordinates_conjugate_rank (E : AssemblyMatrixˣ) (B : AssemblyMatrix) :
    (E.inv * B * E.val).rank = B.rank := by
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Matrix.isUnits_det_units E)]
  exact Matrix.rank_mul_eq_right_of_isUnit_det E.inv B (Matrix.isUnits_det_units E⁻¹)

theorem repeatedCoordinates_conjugate_charpoly (E : AssemblyMatrixˣ) (B : AssemblyMatrix) :
    (E.inv * B * E.val).charpoly = B.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← mul_assoc, E.val_inv, one_mul]

/-- Pull back the actual nonempty basic open of rank-three matrices. -/
theorem repeatedCoordinates_general_rank (T : Tensor3 ℂ 4 4 4)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (K : Submodule ℂ AssemblyVector)
    (hell : ell (Pi.single 0 1) = 1) (hK : Step3KernelPlane T ell K)
    (e d : Module.Basis (Fin 4) ℂ AssemblyVector)
    (hd : d 0 = Pi.single 0 1) (ht : ∀ j : Fin 3, ell (d j.succ) = 0) :
    Step3GeneralOn {c | c 0 = 0} (fun c ↦
      (assemblyCombination (repeatedCoordinatesChange T e d) c).rank = 3) := by
  obtain ⟨q, ⟨a, ha, hqa⟩, hq⟩ := hK.2
  let f := d.equivFun.symm.toLinearMap
  have hf (c : AssemblyVector) : ell (f c) = c 0 :=
    repeatedCoordinates_hyperplane ell hell d hd ht c
  refine ⟨repeatedCoordinatesPullback f q, ⟨d.equivFun a, ?_, ?_⟩, ?_⟩
  · change d.equivFun a 0 = 0
    have hh := hf (d.equivFun a)
    have hfa : f (d.equivFun a) = a := d.equivFun.symm_apply_apply a
    rw [hfa] at hh
    exact hh.symm.trans ha
  · rw [repeatedCoordinatesPullback_eval]
    simpa only [f, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] using hqa
  · intro c hc hne
    have hc' : f c ∈ ell.ker := (hf c).trans hc
    have hne' : MvPolynomial.eval (f c) q ≠ 0 := by
      simpa only [repeatedCoordinatesPullback_eval] using hne
    have hh := (hq (f c) hc' hne').1
    rw [repeatedCoordinates_change_combination, repeatedCoordinates_conjugate_rank]
    exact hh

/-- Transport the double-root test along the same coefficient map and
conjugation as the rank-three open. -/
theorem repeatedCoordinates_change_charpoly_coeff (T : Tensor3 ℂ 4 4 4)
    (ell : AssemblyVector →ₗ[ℂ] ℂ) (hT : T 0 = 1) (hf : Step3RepeatedFactor T ell)
    (e d : Module.Basis (Fin 4) ℂ AssemblyVector)
    (hd : d 0 = Pi.single 0 1) (ht : ∀ j : Fin 3, ell (d j.succ) = 0)
    (x : Fin 3 → ℂ) :
    (assemblyCombination (repeatedCoordinatesChange T e d) (Fin.cons 0 x)).charpoly.coeff 1 =
      0 := by
  rw [repeatedCoordinates_change_combination, repeatedCoordinates_conjugate_charpoly]
  apply repeatedCoordinates_charpoly_coeff T ell hT hf
  exact repeatedCoordinates_hyperplane ell hf.1 d hd ht (Fin.cons 0 x)

/-- The adapted bases, together with exact transport of every test, close the
coordinate obligation of §3 unconditionally. -/
theorem gap_step3RepeatedCoordinates : Gap_Step3RepeatedCoordinates := by
  intro T ell K hT hf hK himage
  obtain ⟨b, hb, hi⟩ := himage
  obtain ⟨e, he, heb, _⟩ := repeatedCoordinates_adapted_basis K hK.1 b hb
  have hsurj := repeatedCoordinates_rows_surjective T ell K hT hf.1 b e he heb hi
  obtain ⟨d, hd, hr⟩ := repeatedCoordinates_slice_basis ell hf.1
    (repeatedCoordinatesRows T ell e) hsurj
  have ht (j : Fin 3) : ell (d j.succ) = 0 := (hr j).choose
  obtain ⟨P, h, r, hnormal⟩ :=
    repeatedCoordinates_normal_tensor T ell K hT.1 b e d he heb hi hd hr
  change repeatedCoordinatesChange T e d = step3RepeatedTensor P h r at hnormal
  refine ⟨P, h, r, ?_, ?_, ?_, ?_⟩
  · rw [← hnormal]
    exact repeatedCoordinates_reduces T e d
  · rw [← hnormal]
    exact repeatedCoordinates_noSmall T e d hT.2.1
  · rw [← hnormal]
    exact repeatedCoordinates_general_rank T ell K hf.1 hK e d hd ht
  · rw [← hnormal]
    exact repeatedCoordinates_change_charpoly_coeff T ell hT.1 hf e d hd ht

/-- Assemble the common-image and coordinate theorems into the repeated
normal form, with no remaining geometric hypotheses. -/
theorem gap_step3RepeatedNormalForm : Gap_Step3RepeatedNormalForm :=
  gap_step3RepeatedNormalForm_of_subgaps gap_step3RepeatedCommonImage
    gap_step3RepeatedCoordinates

end Maxrank444
