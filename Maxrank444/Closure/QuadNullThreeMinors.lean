module

public import Maxrank444.Closure.Step3Quadratic
public import Maxrank444.Closure.QuadFrameTransport
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Restriction minors on the rank-three quadric

The divisibility argument of §4.2 of `step3_final_closure.md`, with the
normalization at the identity retained explicitly.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.QuadNullThreeMinors

open scoped BigOperators
open MvPolynomial

abbrev Poly := MvPolynomial (Fin 4) ℂ

/-- The homogeneous polynomial of the symmetric quadratic matrix. -/
def quadratic (Q : AssemblyMatrix) : Poly :=
  ∑ i, ∑ j, C (Q i j) * X i * X j

theorem eval_quadratic (Q : AssemblyMatrix) (c : AssemblyVector) :
    eval c (quadratic Q) = c ⬝ᵥ Q.mulVec c := by
  simp only [quadratic, map_sum, map_mul, eval_C, eval_X,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  congr 1
  funext i
  congr 1
  funext j
  ring

theorem quadratic_degree_le (Q : AssemblyMatrix) : (quadratic Q).totalDegree ≤ 2 := by
  apply totalDegree_finsetSum_le
  intro i _
  apply totalDegree_finsetSum_le
  intro j _
  exact (totalDegree_mul _ _).trans (by
    have h := totalDegree_mul (C (Q i j)) (X i)
    simp only [totalDegree_C, totalDegree_X, zero_add] at h
    simpa only [totalDegree_X] using Nat.add_le_add_right h 1)

/-- A polynomial of degree at most one is its affine linear expression. -/
theorem affine_expansion (p : Poly) (hp : p.totalDegree ≤ 1) :
    p = C (p.coeff 0) + ∑ i : Fin 4, C (p.coeff (Finsupp.single i 1)) * X i := by
  apply MvPolynomial.ext
  intro d
  by_cases hd : d = 0
  · subst d
    simp
  by_cases hw : d.sum (fun _ n ↦ n) = 1
  · obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff d).mp hw
    simp [coeff_C_mul, coeff_X, Finsupp.single_left_inj, eq_comm]
  have hweight : 1 < d.sum (fun _ n ↦ n) := by
    have hn : d.sum (fun _ n ↦ n) ≠ 0 := by
      intro hz
      apply hd
      ext i
      by_cases hi : d i = 0
      · exact hi
      · exact (Finset.sum_eq_zero_iff.mp hz) i (Finsupp.mem_support_iff.mpr hi)
    omega
  have hp0 : p.coeff d = 0 := coeff_eq_zero_of_totalDegree_lt (hp.trans_lt hweight)
  have hds (i : Fin 4) : Finsupp.single i 1 ≠ d := by
    rintro rfl
    simp at hw
  simp [coeff_C_mul, coeff_X, Ne.symm hd, hds, hp0]

/-- The linear part, with the constant coefficient omitted. -/
def linear (p : Poly) : AssemblyVector →ₗ[ℂ] ℂ :=
  ∑ i : Fin 4, p.coeff (Finsupp.single i 1) • LinearMap.proj i

theorem eval_affine (p : Poly) (hp : p.totalDegree ≤ 1) (c : AssemblyVector) :
    eval c p = p.coeff 0 + linear p c := by
  nth_rw 1 [affine_expansion p hp]
  simp [linear, LinearMap.sum_apply, LinearMap.smul_apply]

theorem quadratic_zero (Q : AssemblyMatrix) : (quadratic Q).coeff 0 = 0 := by
  simpa only [eval_zero, constantCoeff_eq, Matrix.mulVec_zero, zero_dotProduct]
    using eval_quadratic Q 0

theorem quadratic_identity (Q : AssemblyMatrix) :
    eval (Pi.single 0 1 : AssemblyVector) (quadratic Q) = Q 0 0 := by
  rw [eval_quadratic]
  simp [dotProduct, Matrix.mulVec, Pi.single_apply]

/-- A nonzero identity value fixes the total degree without any choice of sign. -/
theorem quadratic_degree (Q : AssemblyMatrix) (hQ : Q 0 0 ≠ 0) :
    (quadratic Q).totalDegree = 2 := by
  have hle := quadratic_degree_le Q
  by_contra hn
  have hsmall : (quadratic Q).totalDegree ≤ 1 := by omega
  have hpos := eval_affine (quadratic Q) hsmall (Pi.single 0 1)
  have hneg := eval_affine (quadratic Q) hsmall (-Pi.single 0 1)
  rw [quadratic_identity, quadratic_zero, zero_add] at hpos
  rw [eval_quadratic, quadratic_zero, zero_add, map_neg] at hneg
  have he : (-Pi.single 0 1 : AssemblyVector) ⬝ᵥ
      Q.mulVec (-Pi.single 0 1) = Q 0 0 := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [he] at hneg
  apply hQ
  linear_combination (hpos + hneg) / 2

/-- Polarization of a product of linear forms factors its matrix through `ℂ²`. -/
theorem product_rank_le_two (Q : AssemblyMatrix) (hQ : Q.transpose = Q)
    (f g : AssemblyVector →ₗ[ℂ] ℂ)
    (h : ∀ c, c ⬝ᵥ Q.mulVec c = f c * g c) : Q.rank ≤ 2 := by
  have hpolar (c d : AssemblyVector) :
      2 * (d ⬝ᵥ Q.mulVec c) = f c * g d + f d * g c := by
    have hcd := h (c + d)
    simp only [map_add] at hcd
    linear_combination hcd - h c - h d - quadBlock_quadratic_polar Q hQ c d
  let A : Matrix (Fin 4) (Fin 2) ℂ := fun i k ↦
    if k = 0 then f (Pi.single i 1) / 2 else g (Pi.single i 1) / 2
  let B : Matrix (Fin 2) (Fin 4) ℂ := fun k j ↦
    if k = 0 then g (Pi.single j 1) else f (Pi.single j 1)
  have hfactor : Q = A * B := by
    ext i j
    have he := hpolar (Pi.single j 1) (Pi.single i 1)
    simp only [single_dotProduct, one_mul, Matrix.mulVec_single_one,
      Matrix.col_apply] at he
    change Q i j = ∑ k : Fin 2, A i k * B k j
    simp only [Fin.sum_univ_two, A, B]
    norm_num
    linear_combination he / 2
  rw [hfactor]
  exact (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_width A)

theorem degree_pos_of_nonunit (p : Poly) (hp : p ≠ 0) (hu : ¬ IsUnit p) :
    0 < p.totalDegree := by
  by_contra hn
  have he : p = C (p.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
  have hc : p.coeff 0 ≠ 0 := by
    intro hz
    exact hp (by rw [he, hz, map_zero])
  exact hu (he ▸ (isUnit_iff_ne_zero.mpr hc).map C)

/-- In particular the rank-three quadratic is irreducible over `ℂ`.
The proof uses the linear parts of possible degree-one factors. -/
theorem quadratic_irreducible (Q : AssemblyMatrix) (hQ : Q.transpose = Q)
    (hrank : Q.rank = 3) (h00 : Q 0 0 ≠ 0) : Irreducible (quadratic Q) := by
  have hd := quadratic_degree Q h00
  have hn : quadratic Q ≠ 0 := by
    intro hz
    simp [hz] at hd
  refine ⟨?_, ?_⟩
  · intro hu
    have := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
    omega
  · intro a b hab
    by_cases ha : IsUnit a
    · exact Or.inl ha
    by_cases hb : IsUnit b
    · exact Or.inr hb
    have ha0 : a ≠ 0 := by intro hz; exact hn (by rw [hab, hz, zero_mul])
    have hb0 : b ≠ 0 := by intro hz; exact hn (by rw [hab, hz, mul_zero])
    have hda := degree_pos_of_nonunit a ha0 ha
    have hdb := degree_pos_of_nonunit b hb0 hb
    have hsum : a.totalDegree + b.totalDegree = 2 := by
      rw [← totalDegree_mul_of_isDomain ha0 hb0, ← hab, hd]
    have hda1 : a.totalDegree ≤ 1 := by omega
    have hdb1 : b.totalDegree ≤ 1 := by omega
    have hfactor (c : AssemblyVector) :
        c ⬝ᵥ Q.mulVec c = linear a c * linear b c := by
      have hpos := congrArg (eval c) hab
      have hneg := congrArg (eval (-c)) hab
      have hzero := congrArg (eval (0 : AssemblyVector)) hab
      simp only [map_mul, eval_affine a hda1, eval_affine b hdb1,
        eval_quadratic, map_neg, map_zero, add_zero, Matrix.mulVec_zero,
        zero_dotProduct, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg,
        neg_neg] at hpos hneg hzero
      linear_combination (hpos + hneg) / 2 - hzero
    have hle := product_rank_le_two Q hQ (linear a) (linear b) hfactor
    omega

/-- Vanishing on a nonempty basic open of an irreducible hypersurface
implies polynomial divisibility. -/
theorem dvd_of_general_zero (F p : Poly) (hF : Irreducible F)
    (hg : Step3GeneralOn {c | eval c F = 0} (fun c ↦ eval c p = 0)) : F ∣ p := by
  obtain ⟨q, ⟨d, hd, hqd⟩, hzero⟩ := hg
  let I : Ideal Poly := Ideal.span {F}
  have hprime : I.IsPrime :=
    Ideal.isPrime_span_singleton_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hF)
  have : I.IsPrime := hprime
  have hprod : p * q ∈ vanishingIdeal ℂ (zeroLocus ℂ I) := by
    intro c hc
    have hcF : eval c F = 0 := hc F (Ideal.subset_span (Set.mem_singleton F))
    change eval c (p * q) = 0
    rw [map_mul]
    by_cases hq : eval c q = 0
    · rw [hq, mul_zero]
    · rw [hzero c hcF hq, zero_mul]
  rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) I] at hprod
  have hq : q ∉ I := by
    intro hqi
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hqi
    apply hqd
    rw [hr, map_mul, hd, zero_mul]
  exact Ideal.mem_span_singleton.mp ((hprime.mem_or_mem hprod).resolve_right hq)

/-- Degree two divisibility leaves a scalar factor, including the zero minor. -/
theorem scalar_of_dvd (F p : Poly) (hF : F.totalDegree = 2)
    (hp : p.totalDegree ≤ 2) (hdiv : F ∣ p) : ∃ a : ℂ, p = C a * F := by
  by_cases hp0 : p = 0
  · exact ⟨0, by simp [hp0]⟩
  obtain ⟨r, hr⟩ := hdiv
  have hF0 : F ≠ 0 := by intro hz; simp [hz] at hF
  have hr0 : r ≠ 0 := by intro hz; exact hp0 (by rw [hr, hz, mul_zero])
  have hd : r.totalDegree = 0 := by
    rw [hr, totalDegree_mul_of_isDomain hF0 hr0, hF] at hp
    omega
  refine ⟨r.coeff 0, ?_⟩
  rw [hr, totalDegree_eq_zero_iff_eq_C.mp hd, mul_comm]
  simp

/-- The scalar in a degree-two divisibility identity is determined at any
point where the quadratic is nonzero. -/
theorem normalized_of_dvd (F p : Poly) (hF : F.totalDegree = 2)
    (hp : p.totalDegree ≤ 2) (hdiv : F ∣ p) (e : AssemblyVector)
    (he : eval e F ≠ 0) (c : AssemblyVector) :
    eval c p = (eval c F / eval e F) * eval e p := by
  obtain ⟨a, ha⟩ := scalar_of_dvd F p hF hp hdiv
  simp only [ha, map_mul, eval_C]
  field_simp

/-- A nonzero vector killed by a two-column matrix forces all its minors to vanish. -/
theorem minors_of_kernel (A : Matrix (Fin 4) (Fin 2) ℂ) (u : Step3Vector2)
    (hu : u ≠ 0) (hAu : A.mulVec u = 0) (i j : Fin 4) :
    A i 0 * A j 1 - A i 1 * A j 0 = 0 := by
  have hi := congrFun hAu i
  have hj := congrFun hAu j
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at hi hj
  by_cases h0 : u 0 = 0
  · have h1 : u 1 ≠ 0 := by
      intro h1
      apply hu
      ext k
      fin_cases k <;> assumption
    have hm : (A i 0 * A j 1 - A i 1 * A j 0) * u 1 = 0 := by
      linear_combination A i 0 * hj - A j 0 * hi
    exact (mul_eq_zero.mp hm).resolve_right h1
  · have hm : (A i 0 * A j 1 - A i 1 * A j 0) * u 0 = 0 := by
      linear_combination A j 1 * hi - A i 1 * hj
    exact (mul_eq_zero.mp hm).resolve_right h0

/-- In an adapted frame the rank-three kernel condition kills the minors of
the first two columns. -/
theorem frame_minors_zero (B : AssemblyMatrix) (K : Submodule ℂ AssemblyVector)
    (hB : B.rank = 3) (hker : LinearMap.ker B.mulVecLin ≤ K)
    (S : AssemblyMatrixˣ)
    (hS : LinearMap.range (S.val * step3CoordinatePlane).mulVecLin = K)
    (i j : Fin 4) :
    (S.inv * B * S.val) i 0 * (S.inv * B * S.val) j 1 -
      (S.inv * B * S.val) i 1 * (S.inv * B * S.val) j 0 = 0 := by
  have hnker : LinearMap.ker B.mulVecLin ≠ ⊥ := by
    intro hz
    have hd := B.mulVecLin.finrank_range_add_finrank_ker
    change B.rank + Module.finrank ℂ (LinearMap.ker B.mulVecLin) =
      Module.finrank ℂ AssemblyVector at hd
    rw [hB, hz, finrank_bot] at hd
    norm_num [AssemblyVector] at hd
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnker
  have hzin : z ∈ LinearMap.range (S.val * step3CoordinatePlane).mulVecLin :=
    hS.symm ▸ hker hz
  obtain ⟨u, hu⟩ := hzin
  change (S.val * step3CoordinatePlane).mulVec u = z at hu
  have hu0 : u ≠ 0 := by
    intro he
    exact hz0 (by simpa only [he, Matrix.mulVec_zero] using hu.symm)
  let A := S.inv * B * S.val * step3CoordinatePlane
  have hAu : A.mulVec u = 0 := by
    have he : A.mulVec u = S.inv.mulVec (B.mulVec
        ((S.val * step3CoordinatePlane).mulVec u)) := by
      simp only [A, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    change B.mulVec z = 0 at hz
    rw [he, hu, hz, Matrix.mulVec_zero]
  have hentry (r : Fin 4) (k : Fin 2) :
      A r k = (S.inv * B * S.val) r ⟨k.val, by omega⟩ := by
    change (∑ l : Fin 4, (S.inv * B * S.val) r l * step3CoordinatePlane l k) = _
    fin_cases k <;> simp [step3CoordinatePlane, Fin.sum_univ_succ]
  simpa [hentry] using minors_of_kernel A u hu0 hAu i j

/-- The polynomial representing a linear coefficient functional. -/
def linearPolynomial (f : AssemblyVector →ₗ[ℂ] ℂ) : Poly :=
  ∑ k : Fin 4, C (f (Pi.single k 1)) * X k

theorem eval_linearPolynomial (f : AssemblyVector →ₗ[ℂ] ℂ) (c : AssemblyVector) :
    eval c (linearPolynomial f) = f c := by
  have hc : (∑ k : Fin 4, c k • Pi.single k 1 : AssemblyVector) = c := by
    ext i
    simp [Pi.single_apply]
  simp only [linearPolynomial, map_sum, map_mul, eval_C, eval_X]
  calc
    ∑ k : Fin 4, f (Pi.single k 1) * c k =
        f (∑ k : Fin 4, c k • Pi.single k 1) := by simp [mul_comm]
    _ = f c := congrArg f hc

theorem linearPolynomial_degree (f : AssemblyVector →ₗ[ℂ] ℂ) :
    (linearPolynomial f).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro k _
  exact (totalDegree_mul _ _).trans (by simp)

/-- An entry in the similarity frame, before evaluation of its coefficients. -/
def entry (T : Tensor3 ℂ 4 4 4) (S : AssemblyMatrixˣ) (i j : Fin 4) : Poly :=
  linearPolynomial ((LinearMap.proj j).comp
    ((LinearMap.proj i).comp (QuadFrameTransport.frameMap T S)))

theorem eval_entry (T : Tensor3 ℂ 4 4 4) (S : AssemblyMatrixˣ)
    (i j : Fin 4) (c : AssemblyVector) :
    eval c (entry T S i j) = QuadFrameTransport.frameMap T S c i j := by
  rw [entry, eval_linearPolynomial]
  rfl

/-- A two-row minor of the restriction to the adapted plane. -/
def minor (T : Tensor3 ℂ 4 4 4) (S : AssemblyMatrixˣ) (i j : Fin 4) : Poly :=
  entry T S i 0 * entry T S j 1 - entry T S i 1 * entry T S j 0

theorem eval_minor (T : Tensor3 ℂ 4 4 4) (S : AssemblyMatrixˣ)
    (i j : Fin 4) (c : AssemblyVector) :
    eval c (minor T S i j) =
      QuadFrameTransport.frameMap T S c i 0 * QuadFrameTransport.frameMap T S c j 1 -
        QuadFrameTransport.frameMap T S c i 1 * QuadFrameTransport.frameMap T S c j 0 := by
  simp only [minor, map_sub, map_mul, eval_entry]

theorem minor_degree (T : Tensor3 ℂ 4 4 4) (S : AssemblyMatrixˣ) (i j : Fin 4) :
    (minor T S i j).totalDegree ≤ 2 := by
  apply (totalDegree_sub _ _).trans
  apply max_le
  · exact (totalDegree_mul _ _).trans
      (Nat.add_le_add (linearPolynomial_degree _) (linearPolynomial_degree _))
  · exact (totalDegree_mul _ _).trans
      (Nat.add_le_add (linearPolynomial_degree _) (linearPolynomial_degree _))

/-- The basic open from the kernel-plane hypothesis is also an open on which
every restriction minor vanishes. -/
theorem minor_general_zero (T : Tensor3 ℂ 4 4 4) (Q : AssemblyMatrix)
    (K : Submodule ℂ AssemblyVector) (hK : Step3QuadraticKernelPlane T Q K)
    (S : AssemblyMatrixˣ)
    (hS : LinearMap.range (S.val * step3CoordinatePlane).mulVecLin = K)
    (i j : Fin 4) :
    Step3GeneralOn {c | eval c (quadratic Q) = 0}
      (fun c ↦ eval c (minor T S i j) = 0) := by
  obtain ⟨q, hq, hg⟩ := hK.2
  refine ⟨q, ?_, ?_⟩
  · simpa only [eval_quadratic] using hq
  · intro c hc hqc
    obtain ⟨hB, hker⟩ := hg c (by simpa only [eval_quadratic] using hc) hqc
    simpa only [eval_minor, QuadFrameTransport.frameMap_apply, step3InFrame]
      using frame_minors_zero (assemblyCombination T c) K hB hker S hS i j

end Maxrank444.QuadNullThreeMinors

namespace Maxrank444

open QuadNullThreeMinors in
/-- The rank-three kernel-plane hypothesis implies the full restriction-minor
identity, with no additional hypotheses or sign choice for the quadratic. -/
theorem gap_step3QuadraticNullThreeMinors : Gap_Step3QuadraticNullThreeMinors := by
  intro T Q K hT hQ hthree hK
  obtain ⟨S, hS⟩ := quadBlock_adapted_frame K hK.1
  have h00 := (step3_quadratic_identity_value T Q hT.1 hQ).2
  have hirr := quadratic_irreducible Q hQ.1 hthree h00
  refine ⟨S, ?_, ?_⟩
  · simpa only [Matrix.mulVecLin_mul] using hS
  · intro c i j
    have hdiv := dvd_of_general_zero (quadratic Q) (minor T S i j) hirr
      (minor_general_zero T Q K hK S hS i j)
    have hn := normalized_of_dvd (quadratic Q) (minor T S i j)
      (quadratic_degree Q h00) (minor_degree T S i j) hdiv (Pi.single 0 1)
      (by simpa only [quadratic_identity] using h00) c
    rw [quadratic_identity] at hn
    simp only [eval_minor, QuadFrameTransport.frame_identity T S hT.1] at hn
    simpa only [eval_quadratic, QuadFrameTransport.frameMap_apply] using hn

end Maxrank444
