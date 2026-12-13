module

public import Maxrank444.Closure.RankOneCollision

/-!
# The nonempty principal spectral open in Step 2

The cyclic-algebra witness is transported through a companion/Frobenius frame.
Polynomial square roots normalize the bilinear form, including repeated-root
algebras. Determinants of polynomial evaluations define the principal open in
the original affine parameters. The source is §2 of
`docs/research/step2_c2c3_proof.md` and its audit `step2_audit.md`.
-/

@[expose] public section

noncomputable section

namespace Maxrank444

open scoped BigOperators
open Step2Closure

@[elab_as_elim]
private lemma fin4_rec {motive : Fin 4 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2)
    (h3 : motive 3) : ∀ i, motive i := by
  rintro ⟨_ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, by omega]

namespace C2SpectralOpen

/-- A root of the characteristic polynomial makes the corresponding linear
matrix polynomial singular. -/
theorem det_sub_scalar_eq_zero (F : AssemblyMatrix) (z : ℂ)
    (hz : F.charpoly.eval z = 0) :
    (F - algebraMap ℂ AssemblyMatrix z).det = 0 := by
  have he : F - algebraMap ℂ AssemblyMatrix z = -(Matrix.scalar (Fin 4) z - F) := by
    change F - Matrix.scalar (Fin 4) z = _
    abel
  rw [he, Matrix.det_neg, ← Matrix.eval_charpoly, hz, mul_zero]

/-- Evaluation at a matrix detects coprimality with its characteristic
polynomial. This also applies to a characteristic polynomial with repeated roots. -/
theorem det_aeval_ne_zero_iff (F : AssemblyMatrix) (p : Polynomial ℂ) :
    (Polynomial.aeval F p).det ≠ 0 ↔ IsCoprime F.charpoly p := by
  constructor
  · intro h
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed
      (K := ℂ) ℂ F.charpoly p).mpr
    intro z
    by_cases hz : F.charpoly.eval z ≠ 0
    · exact Or.inl (by simpa using hz)
    · right
      intro hp
      have hp' : p.eval z = 0 := by simpa using hp
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hp'
      have he : p = q * (Polynomial.X - Polynomial.C z) := by
        simpa only [mul_comm] using hq
      apply h
      rw [he, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        Matrix.det_mul, det_sub_scalar_eq_zero F z (not_ne_iff.mp hz), mul_zero]
  · rintro ⟨a, b, hab⟩
    have he := congrArg (Polynomial.aeval F) hab
    simp only [map_add, map_mul, Matrix.aeval_self_charpoly, mul_zero,
      zero_add, map_one] at he
    have hd := congrArg Matrix.det he
    rw [Matrix.det_mul, Matrix.det_one] at hd
    exact fun hz ↦ by simp [hz] at hd

/-- Matrix polynomial evaluation commutes with change of coefficient ring. -/
theorem map_aeval {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (F : Matrix (Fin 4) (Fin 4) R) (p : Polynomial R) :
    (Polynomial.aeval F p).map f = Polynomial.aeval (F.map f) (p.map f) := by
  exact Polynomial.map_aeval_eq_aeval_map (φ := f) (ψ := f.mapMatrix)
    (by ext r i j; by_cases h : i = j <;>
      simp [Matrix.algebraMap_matrix_apply, h]) p F

abbrev ParameterPolynomial (n : ℕ) := MvPolynomial (Fin 4 ⊕ Fin n) ℂ

/-- The four coordinates of the perturbing vector. -/
def universalU (n : ℕ) : Fin 4 → ParameterPolynomial n :=
  fun i ↦ MvPolynomial.X (Sum.inl i)

/-- The coordinates of the vector in the prescribed linear family. -/
def universalX {n : ℕ} (b : Fin n → AssemblyVector) : Fin 4 → ParameterPolynomial n :=
  fun i ↦ ∑ j, MvPolynomial.X (Sum.inr j) * MvPolynomial.C (b j i)

/-- The perturbation over the polynomial coordinate ring. -/
def universalF (M ω : AssemblyMatrix) (n : ℕ) :
    Matrix (Fin 4) (Fin 4) (ParameterPolynomial n) :=
  M.map MvPolynomial.C - Matrix.vecMulVec (universalU n)
    ((ω.map MvPolynomial.C).mulVec (universalU n))

/-- Krylov matrices over the coefficient ring, before specialization. -/
def universalKrylov {R : Type*} [CommRing R]
    (F : Matrix (Fin 4) (Fin 4) R) (x : Fin 4 → R) : Matrix (Fin 4) (Fin 4) R :=
  fun i j ↦ ((F ^ j.val).mulVec x) i

/-- One explicit polynomial for all five spectral exclusions. -/
def spectralPolynomial (M ω : AssemblyMatrix) {n : ℕ} (b : Fin n → AssemblyVector) :
    ParameterPolynomial n :=
  let F := universalF M ω n
  (Polynomial.aeval F F.charpoly.derivative).det *
    ((Polynomial.aeval F ((M.map (MvPolynomial.C : ℂ →+* ParameterPolynomial n)).charpoly)).det *
      ((universalKrylov F (universalU n)).det *
        ((universalKrylov F (universalX b)).det *
          (universalU n ⬝ᵥ (ω.map MvPolynomial.C).mulVec (universalX b)))))

@[simp] theorem eval_universalU {n : ℕ} (t : Parameters n) (i : Fin 4) :
    MvPolynomial.eval t (universalU n i) = parameterU t i := by
  simp [universalU, parameterU]

@[simp] theorem eval_universalX {n : ℕ} (b : Fin n → AssemblyVector)
    (t : Parameters n) (i : Fin 4) :
    MvPolynomial.eval t (universalX b i) = parameterX b t i := by
  simp [universalX, parameterX, vector, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]

@[simp] theorem map_constant (M : AssemblyMatrix) {n : ℕ} (t : Parameters n) :
    (M.map (MvPolynomial.C : ℂ →+* ParameterPolynomial n)).map (MvPolynomial.eval t) = M := by
  ext i j
  simp

@[simp] theorem eval_universalF (M ω : AssemblyMatrix) {n : ℕ} (t : Parameters n) :
    (universalF M ω n).map (MvPolynomial.eval t) = secularMatrix M ω (parameterU t) := by
  ext i j
  simp [universalF, secularMatrix, Matrix.vecMulVec, Matrix.mulVec, dotProduct]

/-- Specializing a polynomial Krylov matrix specializes its operator and vector. -/
theorem map_universalKrylov {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (F : Matrix (Fin 4) (Fin 4) R) (x : Fin 4 → R) :
    (universalKrylov F x).map f = universalKrylov (F.map f) (f ∘ x) := by
  ext i j
  change f (((F ^ j.val).mulVec x) i) = _
  simpa only [Matrix.map_pow, Function.comp_apply, universalKrylov] using
    (RingHom.map_mulVec f (F ^ j.val) x i)

/-- The polynomial is nonzero precisely at the intrinsic spectral chart. -/
theorem eval_spectralPolynomial_ne_zero_iff (M ω : AssemblyMatrix) {n : ℕ}
    (b : Fin n → AssemblyVector) (t : Parameters n) :
    MvPolynomial.eval t (spectralPolynomial M ω b) ≠ 0 ↔
      SpectralAt M ω (parameterU t) (parameterX b t) := by
  have hu : (MvPolynomial.eval t) ∘ universalU n = parameterU t := by
    ext i
    exact eval_universalU t i
  have hx : (MvPolynomial.eval t) ∘ universalX b = parameterX b t := by
    ext i
    exact eval_universalX b t i
  have hmul (F : Matrix (Fin 4) (Fin 4) (ParameterPolynomial n))
      (x : Fin 4 → ParameterPolynomial n) :
      (MvPolynomial.eval t) ∘ F.mulVec x =
        (F.map (MvPolynomial.eval t)).mulVec ((MvPolynomial.eval t) ∘ x) := by
    ext i
    exact RingHom.map_mulVec _ _ _ _
  simp only [spectralPolynomial, map_mul, RingHom.map_det, RingHom.mapMatrix_apply, map_aeval,
    ← Polynomial.derivative_map, ← Matrix.charpoly_map, eval_universalF,
    map_constant, map_universalKrylov, RingHom.map_dotProduct, hmul, hu, hx]
  simp only [mul_ne_zero_iff, det_aeval_ne_zero_iff, ← Polynomial.separable_def]
  rfl

/-- A single successful spectral specialization gives an explicit nonempty
principal open in exactly the original parameters. -/
theorem polynomialOpen_of_spectral_point (M ω : AssemblyMatrix) {n : ℕ}
    (b : Fin n → AssemblyVector)
    (h : ∃ t : Parameters n, SpectralAt M ω (parameterU t) (parameterX b t)) :
    PolynomialOpen (fun t : Parameters n ↦
      SpectralAt M ω (parameterU t) (parameterX b t)) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨spectralPolynomial M ω b, ?_, ?_⟩
  · intro hz
    have hn := (eval_spectralPolynomial_ne_zero_iff M ω b s).mpr hs
    simp [hz] at hn
  · intro t ht
    exact (eval_spectralPolynomial_ne_zero_iff M ω b t).mp ht

/-- Nonzero projections onto four distinct left eigenlines imply cyclicity.
The proof uses polynomial root counting rather than a chosen Vandermonde inverse. -/
theorem krylov_det_ne_zero_of_left_eigenframe (F W : AssemblyMatrix) (μ x : AssemblyVector)
    (hμ : Function.Injective μ) (hWF : W * F = Matrix.diagonal μ * W)
    (hx : ∀ i, (W.mulVec x) i ≠ 0) : (krylov F x).det ≠ 0 := by
  intro hzero
  obtain ⟨c, hc, hkc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hzero
  have hp (n : ℕ) : W * F ^ n = Matrix.diagonal μ ^ n * W :=
    SemiconjBy.pow_right hWF n
  have hrow (i j : Fin 4) :
      (W * krylov F x) i j = μ i ^ j.val * (W.mulVec x) i := by
    change (W.mulVec ((F ^ j.val).mulVec x)) i = _
    rw [Matrix.mulVec_mulVec, hp, ← Matrix.mulVec_mulVec, Matrix.diagonal_pow,
      Matrix.mulVec_diagonal]
    rfl
  have heval (i : Fin 4) : (Polynomial.ofFn 4 c).eval (μ i) = 0 := by
    have he := congrFun (congrArg W.mulVec hkc) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at he
    have he' : (Polynomial.ofFn 4 c).eval (μ i) * (W.mulVec x) i = 0 := by
      have hpoly : (Polynomial.ofFn 4 c).eval (μ i) =
          ∑ j : Fin 4, c j * μ i ^ j.val := by
        rw [Polynomial.ofFn_eq_sum_monomial]
        change (Polynomial.evalRingHom (μ i)) (∑ j : Fin 4,
          Polynomial.monomial j.val (c j)) = _
        simp only [map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
      rw [hpoly, Finset.sum_mul]
      simpa only [Matrix.mulVec, dotProduct, hrow, Pi.zero_apply,
        mul_assoc, mul_comm, mul_left_comm] using he
    exact (mul_eq_zero.mp he').resolve_right (hx i)
  have hpzero : Polynomial.ofFn 4 c = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hμ heval
      (by simpa using Polynomial.ofFn_natDegree_lt (by omega) c)
  apply hc
  ext i
  have he := congrArg (fun p : Polynomial ℂ ↦ p.coeff i.val) hpzero
  simpa [i.isLt] using he

namespace CyclicWitness

open UpperBound.Step2Cyclic

/-- Bezout gives a unit in the actual quotient algebra. -/
theorem isUnit_mk_of_isCoprime (m p : Polynomial ℂ) (h : IsCoprime m p) :
    IsUnit (AdjoinRoot.mk m p) := by
  obtain ⟨a, b, hab⟩ := h
  have he := congrArg (AdjoinRoot.mk m) hab
  simp only [map_add, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add, map_one] at he
  exact isUnit_iff_exists_inv'.mpr ⟨AdjoinRoot.mk m b, he⟩

/-- When the top coefficient vanishes, multiplication by `z` needs no
reduction. This is the resolvent-numerator calculation without fractions. -/
theorem representative_Lz_of_top_zero (m : Polynomial ℂ) (hm : m.Monic)
    (hd : m.natDegree = 4) (y : D m) (hy : φ m hm y = 0) :
    representative m hm (Lz m y) = Polynomial.X * representative m hm y := by
  have h3 : (representative m hm y).degree < 3 := by
    apply (Polynomial.degree_lt_iff_coeff_zero _ 3).mpr
    intro i hi
    by_cases hi3 : i = 3
    · subst i
      exact hy
    · apply Polynomial.coeff_eq_zero_of_degree_lt
      exact (representative_degree m hm hd y).trans_le (by
        exact_mod_cast (show 4 ≤ i by omega))
  have hsmall : (Polynomial.X * representative m hm y).degree < m.degree := by
    rw [Polynomial.degree_eq_natDegree hm.ne_zero, hd]
    by_cases hz : representative m hm y = 0
    · simp only [hz, mul_zero, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · have hn : (representative m hm y).natDegree < 3 :=
        (Polynomial.natDegree_lt_iff_degree_lt hz).mpr h3
      have hn4 : (Polynomial.X * representative m hm y).natDegree < 4 := by
        calc
          (Polynomial.X * representative m hm y).natDegree ≤
              Polynomial.X.natDegree + (representative m hm y).natDegree :=
            Polynomial.natDegree_mul_le
          _ < 4 := by simp only [Polynomial.natDegree_X]; omega
      exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast hn4)
  have he : AdjoinRoot.mk m (Polynomial.X * representative m hm y) = Lz m y := by
    simp [Lz, map_mul]
  rw [← he]
  exact (Polynomial.modByMonic_eq_self_iff hm).mpr hsmall

/-- A zero pairing removes the leading coefficient of the resolvent numerator. -/
theorem eval_representative_Lz_sub_smul (m : Polynomial ℂ) (hm : m.Monic)
    (hd : m.natDegree = 4) (y : D m) (hy : φ m hm y = 0) (z : ℂ) :
    (representative m hm (Lz m y - z • y)).eval z = 0 := by
  rw [map_sub, representative_Lz_of_top_zero m hm hd y hy, map_smul]
  simp

/-- The perturbation is self-adjoint for the Frobenius pairing. -/
theorem F_selfAdjoint (m : Polynomial ℂ) (hm : m.Monic) (u r y : D m) :
    pairing m hm (F m hm u r) y = pairing m hm r (F m hm u y) := by
  have hz := Lz_selfAdjoint m hm r y
  simp only [F, pairing, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    map_sub, map_smul, smul_eq_mul] at hz ⊢
  rw [hz]
  congr 1
  rw [mul_comm r u, mul_comm]

/-- The mixed-numerator exclusion forces a nonzero projection onto every
eigenline. This is the fraction-free content of `rᵢ* x ≠ 0` in §2. -/
theorem eigenvector_pairing_ne_zero (m : Polynomial ℂ) (hm : m.Monic)
    (hd : m.natDegree = 4) (u x r : D m) (z : ℂ) (hr : r ≠ 0)
    (heigen : F m hm u r = z • r) (hmz : m.eval z ≠ 0)
    (hxz : (representative m hm (u * x)).eval z ≠ 0) :
    pairing m hm r x ≠ 0 := by
  have hcop : IsCoprime m (Polynomial.X - Polynomial.C z) := by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed
      (K := ℂ) ℂ _ _).mpr
    intro s
    simp only [Polynomial.coe_aeval_eq_eval, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    by_cases hs : s = z
    · exact Or.inl (hs ▸ hmz)
    · exact Or.inr (sub_ne_zero.mpr hs)
  have hunit := isUnit_mk_of_isCoprime m _ hcop
  have ha : pairing m hm u r ≠ 0 := by
    intro ha0
    have he : AdjoinRoot.mk m (Polynomial.X - Polynomial.C z) * r = 0 := by
      simp only [F, ha0, zero_smul, sub_zero] at heigen
      simp only [map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
      simpa only [Lz, sub_mul, Algebra.smul_def, AdjoinRoot.algebraMap_eq] using
        sub_eq_zero.mpr heigen
    obtain ⟨v, hv⟩ := hunit.exists_left_inv
    apply hr
    calc
      r = v * (AdjoinRoot.mk m (Polynomial.X - Polynomial.C z) * r) := by
        rw [← mul_assoc, hv, one_mul]
      _ = 0 := by rw [he, mul_zero]
  intro hzero
  have he : Lz m (r * x) - z • (r * x) = pairing m hm u r • (u * x) := by
    dsimp only [F] at heigen
    simp only [Lz, Algebra.smul_def] at heigen ⊢
    linear_combination x * heigen
  have hev := congrArg (fun a : D m ↦ (representative m hm a).eval z) he
  rw [eval_representative_Lz_sub_smul m hm hd (r * x) hzero z,
    map_smul, Polynomial.eval_smul, smul_eq_mul] at hev
  exact mul_ne_zero ha hxz hev.symm

/-- The secular exclusions imply cyclicity of `x` for the perturbed matrix.
This includes nonunits `x` in nonreduced quartic algebras. -/
theorem krylov_matrixF_det_ne_zero (m : Polynomial ℂ) (hm : m.Monic)
    (hd : m.natDegree = 4) (u x : D m)
    (hsep : (matrixF m hm u).charpoly.Separable)
    (hdisjoint : IsCoprime (matrixF m hm u).charpoly m)
    (hmixed : IsCoprime (matrixF m hm u).charpoly (representative m hm (u * x))) :
    (krylov (matrixF m hm u) (coordinates m hm x)).det ≠ 0 := by
  obtain ⟨S, μ, hμ, hFS, hroots⟩ := step2_simple_eigenbasis (matrixF m hm u) hsep
  let r : Fin 4 → D m := fun i ↦ encode m (S.val.col i)
  have hS : S.val.det ≠ 0 := Matrix.det_ne_zero_of_left_inverse S.inv_val
  have hr (i : Fin 4) : r i ≠ 0 := by
    intro hz
    apply (Matrix.linearIndependent_cols_of_det_ne_zero hS).ne_zero i
    apply encode_injective m hm hd
    simpa only [encode_zero] using hz
  have heigen (i : Fin 4) : F m hm u (r i) = μ i • r i := by
    have he : (matrixF m hm u).mulVec (S.val.col i) = μ i • S.val.col i := by
      ext j
      have hh := congrFun (congrFun hFS j) i
      rw [Matrix.mul_diagonal] at hh
      simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Matrix.col, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hh
    have hh := congrArg (encode m) he
    simpa only [matrixF_represents_F m hm hd, encode_smul] using hh
  let W : AssemblyMatrix := fun i ↦ dualVec (fun j ↦ m.coeff j) (coordinates m hm (r i))
  have hW (y : D m) : W.mulVec (coordinates m hm y) = fun i ↦ pairing m hm (r i) y := by
    ext i
    have he := pairing_coordinates m hm hd (coordinates m hm (r i)) (coordinates m hm y)
    simpa only [W, Matrix.mulVec, dotProduct, encode_coordinates m hm hd] using he.symm
  have hwF (v : AssemblyVector) : W.mulVec ((matrixF m hm u).mulVec v) =
      (Matrix.diagonal μ).mulVec (W.mulVec v) := by
    have hy : (matrixF m hm u).mulVec v = coordinates m hm (F m hm u (encode m v)) := by
      have he := congrArg (coordinates m hm) (matrixF_represents_F m hm hd u v)
      simpa only [coordinates_encode m hm hd] using he
    have hWv : W.mulVec v = fun i ↦ pairing m hm (r i) (encode m v) := by
      simpa only [coordinates_encode m hm hd] using hW (encode m v)
    rw [hy, hW, hWv]
    ext i
    rw [Matrix.mulVec_diagonal]
    rw [← F_selfAdjoint m hm u (r i) (encode m v), heigen]
    simp [pairing]
  have hWF : W * matrixF m hm u = Matrix.diagonal μ * W := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact hwF _
  apply krylov_det_ne_zero_of_left_eigenframe _ W μ _ hμ hWF
  intro i
  rw [hW]
  have hmz : m.eval (μ i) ≠ 0 := by
    have he := (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed
      (K := ℂ) ℂ _ _).mp hdisjoint (μ i)
    simpa only [Polynomial.coe_aeval_eq_eval, hroots i, ne_eq, not_true_eq_false,
      false_or] using he
  have hxz : (representative m hm (u * x)).eval (μ i) ≠ 0 := by
    have he := (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed
      (K := ℂ) ℂ _ _).mp hmixed (μ i)
    simpa only [Polynomial.coe_aeval_eq_eval, hroots i, ne_eq, not_true_eq_false,
      false_or] using he
  exact eigenvector_pairing_ne_zero m hm hd u x (r i) (μ i) (hr i) (heigen i) hmz hxz

/-- All five intrinsic spectral tests hold at a point of every cyclic quartic
algebra, for every nonzero fixed `x`. -/
theorem exists_spectral_witness (m : Polynomial ℂ) (hm : m.Monic)
    (hd : m.natDegree = 4) (x : D m) (hx : x ≠ 0) :
    ∃ u : D m, (matrixF m hm u).charpoly.Separable ∧
      IsCoprime (matrixF m hm u).charpoly m ∧
      (krylov (matrixF m hm u) (coordinates m hm u)).det ≠ 0 ∧
      (krylov (matrixF m hm u) (coordinates m hm x)).det ≠ 0 ∧
      pairing m hm u x ≠ 0 := by
  obtain ⟨u, _, hpair, hsep, hdisjoint, hmixed⟩ := exists_c2_algebraic_parameters m hm hd x hx
  have huu : IsCoprime (matrixF m hm u).charpoly (representative m hm (u * u)) := by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed
      (K := ℂ) ℂ _ _).mpr
    intro z
    simp only [Polynomial.coe_aeval_eq_eval]
    by_cases hz : (matrixF m hm u).charpoly.eval z ≠ 0
    · exact Or.inl hz
    · right
      intro hg
      have hmz : m.eval z = 0 := by
        have he := not_ne_iff.mp hz
        rw [step2_secular_charpoly m hm hd, Polynomial.eval_add, hg, add_zero] at he
        exact he
      have he := (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed
        (K := ℂ) ℂ _ _).mp hdisjoint z
      simp only [Polynomial.coe_aeval_eq_eval, hmz, not_ne_iff.mp hz,
        ne_eq, not_true_eq_false, or_self] at he
  exact ⟨u, hsep, hdisjoint, krylov_matrixF_det_ne_zero m hm hd u u hsep hdisjoint huu,
    krylov_matrixF_det_ne_zero m hm hd u x hsep hdisjoint hmixed, hpair⟩

/-- The matrix of the Frobenius pairing in the ordered power basis. -/
def frobeniusMatrix (m : Polynomial ℂ) : AssemblyMatrix :=
  !![0, 0, 0, 1;
     0, 0, 1, -m.coeff 3;
     0, 1, -m.coeff 3, m.coeff 3 ^ 2 - m.coeff 2;
     1, -m.coeff 3, m.coeff 3 ^ 2 - m.coeff 2,
       -m.coeff 3 ^ 3 + 2 * m.coeff 3 * m.coeff 2 - m.coeff 1]

theorem frobeniusMatrix_mulVec (m : Polynomial ℂ) (v : AssemblyVector) :
    (frobeniusMatrix m).mulVec v = dualVec (fun i ↦ m.coeff i) v := by
  ext i
  cases i using fin4_rec <;>
    simp [frobeniusMatrix, dualVec, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem pairing_coordinates_matrix (m : Polynomial ℂ) (hm : m.Monic)
    (hd : m.natDegree = 4) (v w : AssemblyVector) :
    v ⬝ᵥ (frobeniusMatrix m).mulVec w = pairing m hm (encode m v) (encode m w) := by
  rw [frobeniusMatrix_mulVec, pairing_symm m hm, pairing_coordinates m hm hd]
  simp only [dotProduct, mul_comm]

theorem secularMatrix_companion (m : Polynomial ℂ) (hm : m.Monic)
    (_hd : m.natDegree = 4) (u : D m) :
    secularMatrix (companion m) (frobeniusMatrix m) (coordinates m hm u) =
      matrixF m hm u := by
  rw [secularMatrix, matrixF, frobeniusMatrix_mulVec]

theorem charpoly_companion (m : Polynomial ℂ) (hm : m.Monic) (hd : m.natDegree = 4) :
    (companion m).charpoly = m := by
  have he := step2_secular_charpoly m hm hd (0 : D m)
  have hz : coordinates m hm (0 : D m) = 0 := (coordinatesEquiv m hm hd).map_zero
  have hF : matrixF m hm (0 : D m) = companion m := by
    simp only [matrixF, hz, Matrix.zero_vecMulVec, sub_zero]
  simpa only [hF, zero_mul, map_zero, add_zero] using he

/-- A genuine `SpectralAt` witness in the companion/Frobenius model, including
both Krylov determinants and the normalization pairing. -/
theorem exists_spectralAt_companion (m : Polynomial ℂ) (hm : m.Monic)
    (hd : m.natDegree = 4) (x : AssemblyVector) (hx : x ≠ 0) :
    ∃ u : AssemblyVector, SpectralAt (companion m) (frobeniusMatrix m) u x := by
  have hx' : encode m x ≠ 0 := by
    intro hz
    apply hx
    apply encode_injective m hm hd
    simpa only [encode_zero] using hz
  obtain ⟨u, hsep, hdisjoint, hu, hxcyc, hpair⟩ :=
    exists_spectral_witness m hm hd (encode m x) hx'
  refine ⟨coordinates m hm u, ?_⟩
  unfold SpectralAt
  rw [secularMatrix_companion m hm hd, charpoly_companion m hm hd]
  refine ⟨hsep, hdisjoint, hu, ?_, ?_⟩
  · simpa only [coordinates_encode m hm hd] using hxcyc
  · rw [pairing_coordinates_matrix m hm hd, encode_coordinates m hm hd]
    exact hpair

/-- For every nonzero linear family, the companion/Frobenius spectral chart
contains the explicitly defined nonempty principal open. -/
theorem polynomialOpen_companion (m : Polynomial ℂ) (hm : m.Monic)
    (hd : m.natDegree = 4) {n : ℕ} (b : Fin n → AssemblyVector)
    (hb : ∃ s, vector b s ≠ 0) :
    PolynomialOpen (fun t : Parameters n ↦
      SpectralAt (companion m) (frobeniusMatrix m) (parameterU t) (parameterX b t)) := by
  obtain ⟨s, hs⟩ := hb
  obtain ⟨u, hu⟩ := exists_spectralAt_companion m hm hd (vector b s) hs
  apply polynomialOpen_of_spectral_point
  exact ⟨Sum.elim u s, hu⟩

end CyclicWitness

/-- An invertible intertwiner preserves the characteristic polynomial. -/
theorem charpoly_of_intertwine (A B : AssemblyMatrix) (P : AssemblyMatrixˣ)
    (h : P.val * A = B * P.val) : B.charpoly = A.charpoly := by
  have he : B = (P.val * A) * P.inv := by
    rw [h, Matrix.mul_assoc, P.val_inv, Matrix.mul_one]
  rw [he, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, P.inv_val, Matrix.one_mul]

/-- An intertwiner transports every column of a Krylov matrix. -/
theorem krylov_of_intertwine (A B : AssemblyMatrix) (P : AssemblyMatrix)
    (h : P * A = B * P) (y : AssemblyVector) :
    krylov B (P.mulVec y) = P * krylov A y := by
  ext i j
  change ((B ^ j.val).mulVec (P.mulVec y)) i =
    (P.mulVec ((A ^ j.val).mulVec y)) i
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, SemiconjBy.pow_right h j.val]

/-- The intrinsic spectral chart is invariant under a simultaneous change of
operator coordinates and congruence of the symmetric bilinear form. -/
theorem spectralAt_transport (M ω N η : AssemblyMatrix) (P : AssemblyMatrixˣ)
    (hM : P.val * M = N * P.val) (hω : ω = P.val.transpose * η * P.val)
    (u x : AssemblyVector) :
    SpectralAt N η (P.val.mulVec u) (P.val.mulVec x) ↔ SpectralAt M ω u x := by
  have hrow : Matrix.vecMul (η.mulVec (P.val.mulVec u)) P.val = ω.mulVec u := by
    rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hω]
  have hF : P.val * secularMatrix M ω u =
      secularMatrix N η (P.val.mulVec u) * P.val := by
    simp only [secularMatrix, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hM, hrow]
  have hpair : P.val.mulVec u ⬝ᵥ η.mulVec (P.val.mulVec x) = u ⬝ᵥ ω.mulVec x := by
    rw [hω, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    conv_rhs => rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hP : P.val.det ≠ 0 := Matrix.det_ne_zero_of_left_inverse P.inv_val
  simp only [SpectralAt, charpoly_of_intertwine _ _ P hF,
    charpoly_of_intertwine _ _ P hM, krylov_of_intertwine _ _ P.val hF,
    Matrix.det_mul, hpair]
  constructor
  · rintro ⟨ha, hb, hu, hx, hp⟩
    exact ⟨ha, hb, (mul_ne_zero_iff.mp hu).2, (mul_ne_zero_iff.mp hx).2, hp⟩
  · rintro ⟨ha, hb, hu, hx, hp⟩
    exact ⟨ha, hb, mul_ne_zero hP hu, mul_ne_zero hP hx, hp⟩

/-- Once a companion/Frobenius frame has been constructed, the actual original
parameters have a nonempty principal spectral open. The polynomial is the one
defined above, so no descent from a root cover is required. -/
theorem polynomialOpen_of_companion_frame (M ω : AssemblyMatrix)
    (m : Polynomial ℂ) (hm : m.Monic) (hd : m.natDegree = 4) (P : AssemblyMatrixˣ)
    (hM : P.val * M = UpperBound.Step2Cyclic.companion m * P.val)
    (hω : ω = P.val.transpose * CyclicWitness.frobeniusMatrix m * P.val)
    {n : ℕ} (b : Fin n → AssemblyVector) (hb : ∃ s, vector b s ≠ 0) :
    PolynomialOpen (fun t : Parameters n ↦
      SpectralAt M ω (parameterU t) (parameterX b t)) := by
  obtain ⟨s, hs⟩ := hb
  have hx : P.val.mulVec (vector b s) ≠ 0 := by
    intro hz
    apply hs
    have he := congrArg P.inv.mulVec hz
    simpa only [Matrix.mulVec_mulVec, P.inv_val, Matrix.one_mulVec,
      Matrix.mulVec_zero] using he
  obtain ⟨v, hv⟩ := CyclicWitness.exists_spectralAt_companion m hm hd _ hx
  let u := P.inv.mulVec v
  have hu : P.val.mulVec u = v := by
    rw [Matrix.mulVec_mulVec, P.val_inv, Matrix.one_mulVec]
  have hspec : SpectralAt M ω u (vector b s) := by
    apply (spectralAt_transport M ω _ _ P hM hω u (vector b s)).mp
    rw [hu]
    exact hv
  exact polynomialOpen_of_spectral_point M ω b ⟨Sum.elim u s, hspec⟩

/-- Every unit modulo a monic complex polynomial has a polynomial square root.
The induction adds one linear factor at a time, including repeated factors. -/
theorem exists_square_root_mod (m f : Polynomial ℂ) (hm : m.Monic)
    (hcop : IsCoprime m f) : ∃ g : Polynomial ℂ, m ∣ g * g - f := by
  suffices ∀ n : ℕ, ∀ m : Polynomial ℂ, m.natDegree = n → m.Monic →
      IsCoprime m f → ∃ g : Polynomial ℂ, m ∣ g * g - f from
    this m.natDegree m rfl hm hcop
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m hn hm hcop
    by_cases hn0 : m.natDegree = 0
    · rw [Polynomial.eq_one_of_monic_natDegree_zero hm hn0]
      exact ⟨0, one_dvd _⟩
    have hdegree : m.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hm.ne_zero]
      exact_mod_cast hn0
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root m hdegree
    have ha0 : m.eval a = 0 := ha
    obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr ha
    have hrmonic : r.Monic := (Polynomial.monic_X_sub_C a).of_mul_monic_left (hr ▸ hm)
    have hnr : m.natDegree = 1 + r.natDegree := by
      rw [hr, Polynomial.natDegree_mul (Polynomial.monic_X_sub_C a).ne_zero hrmonic.ne_zero,
        Polynomial.natDegree_X_sub_C]
    have hrcop : IsCoprime r f := hcop.of_isCoprime_of_dvd_left
      ⟨Polynomial.X - Polynomial.C a, by rw [mul_comm]; exact hr⟩
    obtain ⟨g, q, hq⟩ := ih r.natDegree (by omega) r rfl hrmonic hrcop
    have hfa : f.eval a ≠ 0 := by
      have he := (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed
        (K := ℂ) ℂ _ _).mp hcop a
      simpa only [Polynomial.coe_aeval_eq_eval, ha0, ne_eq, not_true_eq_false,
        false_or] using he
    let Q : Polynomial ℂ := Polynomial.C (q.eval a) +
      Polynomial.C (2 * g.eval a) * Polynomial.X +
      Polynomial.C (r.eval a) * Polynomial.X ^ 2
    have hQ : Q.degree ≠ 0 := by
      intro hzero
      have hc1 : Q.coeff 1 = 0 := Polynomial.coeff_eq_zero_of_degree_lt (by
        rw [hzero]; norm_num)
      have hc2 : Q.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_degree_lt (by
        rw [hzero]; norm_num)
      norm_num [Q] at hc1 hc2
      have hg : g.eval a = 0 := hc1
      have he := congrArg (Polynomial.eval a) hq
      apply hfa
      simpa [hg, hc2] using he
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root Q hQ
    have hc' : q.eval a + 2 * g.eval a * c + r.eval a * c ^ 2 = 0 := by
      simpa [Q] using hc
    let R : Polynomial ℂ := q + 2 * Polynomial.C c * g + Polynomial.C c ^ 2 * r
    have hR : Polynomial.X - Polynomial.C a ∣ R := by
      apply Polynomial.dvd_iff_isRoot.mpr
      change R.eval a = 0
      simp only [R, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_ofNat, Polynomial.eval_pow]
      linear_combination hc'
    obtain ⟨s, hs⟩ := hR
    refine ⟨g + Polynomial.C c * r, s, ?_⟩
    calc
      _ = r * R := by dsimp only [R]; linear_combination hq
      _ = m * s := by rw [hs, hr]; ring

/-- An operator commuting with a cyclic matrix is a polynomial in that matrix. -/
theorem commuting_is_polynomial (C B : AssemblyMatrix) (w : AssemblyVector)
    (hw : (krylov C w).det ≠ 0) (hcomm : B * C = C * B) :
    ∃ p : Polynomial ℂ, Polynomial.aeval C p = B := by
  let a := (krylov C w)⁻¹.mulVec (B.mulVec w)
  have hK : krylov C (B.mulVec w) = B * krylov C w := by
    ext i j
    change ((C ^ j.val).mulVec (B.mulVec w)) i =
      (B.mulVec ((C ^ j.val).mulVec w)) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, SemiconjBy.pow_right hcomm j.val]
  have hF : secularMatrix C 0 w = C := by simp [secularMatrix]
  have he := interpolator_polynomial C 0 w (B.mulVec w) (by rwa [hF])
  rw [interpolator, hF, hK, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hw), Matrix.mul_one] at he
  refine ⟨Polynomial.ofFn 4 a, ?_⟩
  rw [Polynomial.ofFn_eq_sum_monomial, map_sum]
  simp only [Polynomial.aeval_monomial, ← Algebra.smul_def]
  exact he.symm

/-- Polynomial functional calculus preserves self-adjointness for a bilinear
form, including a form that is not positive definite. -/
theorem aeval_selfAdjoint (C H : AssemblyMatrix) (hC : H * C = C.transpose * H)
    (p : Polynomial ℂ) :
    H * Polynomial.aeval C p = (Polynomial.aeval C p).transpose * H := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Matrix.mul_add, Matrix.transpose_add, Matrix.add_mul, hp, hq]
  | monomial n a =>
    have he := SemiconjBy.pow_right hC n
    simpa only [Polynomial.aeval_monomial, ← Algebra.smul_def, Matrix.mul_smul,
      Matrix.transpose_smul, Matrix.smul_mul, Matrix.transpose_pow] using
      congrArg (fun A : AssemblyMatrix ↦ a • A) he

/-- Any two nondegenerate forms making a cyclic operator self-adjoint differ
by a congruence that commutes with that operator. -/
theorem normalize_cyclic_form (C H η : AssemblyMatrix) (w : AssemblyVector)
    (hw : (krylov C w).det ≠ 0) (hH : H.det ≠ 0) (hη : η.det ≠ 0)
    (hHC : H * C = C.transpose * H) (hηC : η * C = C.transpose * η) :
    ∃ R : AssemblyMatrixˣ, R.val * C = C * R.val ∧ η = R.val.transpose * H * R.val := by
  let U : AssemblyMatrixˣ := ⟨H, H⁻¹,
    Matrix.mul_nonsing_inv H (isUnit_iff_ne_zero.mpr hH),
    Matrix.nonsing_inv_mul H (isUnit_iff_ne_zero.mpr hH)⟩
  let B := U.inv * η
  have hHB : H * B = η := by
    change U.val * (U.inv * η) = η
    rw [← Matrix.mul_assoc, U.val_inv, Matrix.one_mul]
  have hB : B.det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (Matrix.det_ne_zero_of_left_inverse U.val_inv) hη
  have hcomm : B * C = C * B := by
    have he : H * (B * C) = H * (C * B) := by
      calc
        _ = (H * B) * C := (Matrix.mul_assoc _ _ _).symm
        _ = η * C := by rw [hHB]
        _ = C.transpose * η := hηC
        _ = C.transpose * (H * B) := by rw [hHB]
        _ = (C.transpose * H) * B := (Matrix.mul_assoc _ _ _).symm
        _ = (H * C) * B := by rw [hHC]
        _ = _ := Matrix.mul_assoc _ _ _
    have hh := congrArg (fun A : AssemblyMatrix ↦ U.inv * A) he
    change U.inv * (U.val * (B * C)) = U.inv * (U.val * (C * B)) at hh
    simpa only [← Matrix.mul_assoc, U.inv_val, Matrix.one_mul] using hh
  obtain ⟨p, hp⟩ := commuting_is_polynomial C B w hw hcomm
  have hcop : IsCoprime C.charpoly p := (det_aeval_ne_zero_iff C p).mp (by rwa [hp])
  obtain ⟨g, q, hg⟩ := exists_square_root_mod C.charpoly p C.charpoly_monic hcop
  let R := Polynomial.aeval C g
  have hRR : R * R = B := by
    have he := congrArg (Polynomial.aeval C) hg
    simp only [map_sub, map_mul, Matrix.aeval_self_charpoly, zero_mul, hp] at he
    exact sub_eq_zero.mp he
  have hR : R.det ≠ 0 := by
    intro hz
    apply hB
    rw [← hRR, Matrix.det_mul, hz, zero_mul]
  obtain ⟨V, hV⟩ := (Matrix.isUnit_iff_isUnit_det R).mpr (isUnit_iff_ne_zero.mpr hR)
  refine ⟨V, ?_, ?_⟩
  · rw [hV]
    simpa only [map_mul, Polynomial.aeval_X] using
      congrArg (Polynomial.aeval C) (mul_comm g Polynomial.X)
  · rw [hV]
    calc
      η = H * B := hHB.symm
      _ = H * (R * R) := by rw [hRR]
      _ = (H * R) * R := (Matrix.mul_assoc _ _ _).symm
      _ = _ := by rw [aeval_selfAdjoint C H hHC g]

/-- The Krylov basis gives a companion presentation of any cyclic matrix. -/
theorem exists_companion_intertwiner (M : AssemblyMatrix) (hcyc : AssemblyCyclic M) :
    ∃ P : AssemblyMatrixˣ,
      P.val * M = UpperBound.Step2Cyclic.companion M.charpoly * P.val := by
  open UpperBound.Step2Cyclic in
    obtain ⟨v, hv⟩ := hcyc
    let K := krylov M v
    have hK : IsUnit K := (Matrix.linearIndependent_col_iff_isUnit (A := K)).mp hv
    obtain ⟨Q, hQ⟩ := hK
    have hd : M.charpoly.natDegree = 4 := by simp
    have hCH : M ^ 4 = -∑ j : Fin 4, M.charpoly.coeff j.val • M ^ j.val := by
      have he := M.aeval_self_charpoly
      rw [modulus_expansion M.charpoly M.charpoly_monic hd] at he
      simp only [map_add, map_pow, Polynomial.aeval_X, Polynomial.ofFn_eq_sum_monomial,
        map_sum, Polynomial.aeval_monomial, ← Algebra.smul_def] at he
      exact eq_neg_of_add_eq_zero_left he
    have hpow (n : ℕ) : M.mulVec ((M ^ n).mulVec v) = (M ^ (n + 1)).mulVec v := by
      rw [Matrix.mulVec_mulVec, pow_succ']
    have hMK : M * K = K * companion M.charpoly := by
      ext i j
      have hleft : (M * K) i j = ((M ^ (j.val + 1)).mulVec v) i := by
        change (M.mulVec ((M ^ j.val).mulVec v)) i = _
        exact congrFun (hpow j.val) i
      rw [hleft]
      cases j using fin4_rec
      · simp [K, krylov, companion, Matrix.mul_apply, Fin.sum_univ_succ]
      · simp [K, krylov, companion, Matrix.mul_apply, Fin.sum_univ_succ]
      · simp [K, krylov, companion, Matrix.mul_apply, Fin.sum_univ_succ]
      · have he := congrFun (congrArg (fun A : AssemblyMatrix ↦ A.mulVec v) hCH) i
        simp only [Matrix.sum_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
          Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at he
        have hrhs : (K * companion M.charpoly) i 3 =
            -∑ j : Fin 4, M.charpoly.coeff j.val * ((M ^ j.val).mulVec v) i := by
          simp [K, krylov, companion, Matrix.mul_apply, Fin.sum_univ_succ]; ring
        change (M ^ 4).mulVec v i = (K * companion M.charpoly) i 3
        rw [hrhs]
        exact he
    have hMQ : M * Q.val = Q.val * companion M.charpoly := by
      rw [hQ]
      exact hMK
    refine ⟨Q⁻¹, ?_⟩
    change Q.inv * M = companion M.charpoly * Q.inv
    have he : Q.inv * (M * Q.val) = companion M.charpoly := by
      rw [hMQ, ← Matrix.mul_assoc, Q.inv_val, Matrix.one_mul]
    calc
      _ = (Q.inv * (M * Q.val)) * Q.inv := by
        simp only [Matrix.mul_assoc, Q.val_inv, Matrix.mul_one]
      _ = _ := by rw [he]

namespace CyclicWitness

open UpperBound.Step2Cyclic

theorem frobeniusMatrix_det (m : Polynomial ℂ) : (frobeniusMatrix m).det = 1 := by
  norm_num [frobeniusMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    Matrix.det_fin_three, Fin.succAbove]

theorem frobeniusMatrix_selfAdjoint (m : Polynomial ℂ) :
    frobeniusMatrix m * companion m = (companion m).transpose * frobeniusMatrix m := by
  ext i j
  cases i using fin4_rec <;> cases j using fin4_rec <;>
    simp [frobeniusMatrix, companion, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem companion_krylov (m : Polynomial ℂ) :
    krylov (companion m) (Pi.single 0 1) = 1 := by
  have h01 : (companion m).mulVec (Pi.single 0 1) = Pi.single 1 1 := by
    ext i
    cases i using fin4_rec <;> norm_num [companion, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      Pi.single_apply]
  have h12 : (companion m).mulVec (Pi.single 1 1) = Pi.single 2 1 := by
    ext i
    cases i using fin4_rec <;> norm_num [companion, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      Pi.single_apply]
  have h23 : (companion m).mulVec (Pi.single 2 1) = Pi.single 3 1 := by
    ext i
    cases i using fin4_rec <;> norm_num [companion, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      Pi.single_apply]
  have h2 : (companion m ^ 2).mulVec (Pi.single 0 1) = Pi.single 2 1 := by
    rw [pow_two, ← Matrix.mulVec_mulVec, h01, h12]
  have h3 : (companion m ^ 3).mulVec (Pi.single 0 1) = Pi.single 3 1 := by
    rw [pow_succ' (companion m) 2, ← Matrix.mulVec_mulVec, h2, h23]
  ext i j
  cases j using fin4_rec
  · simp [krylov, Matrix.one_apply]
  · simpa [krylov, Matrix.one_apply, Pi.single_apply, eq_comm] using congrFun h01 i
  · simpa [krylov, Matrix.one_apply, Pi.single_apply, eq_comm] using congrFun h2 i
  · simpa [krylov, Matrix.one_apply, Pi.single_apply, eq_comm] using congrFun h3 i

end CyclicWitness

/-- Cyclicity and nondegeneracy give a companion presentation that also
normalizes the bilinear form to its Frobenius matrix. -/
theorem exists_frobenius_frame (M ω : AssemblyMatrix) (hcyc : AssemblyCyclic M)
    (hω : ω.det ≠ 0) (hself : ω * M = M.transpose * ω) :
    ∃ P : AssemblyMatrixˣ,
      P.val * M = UpperBound.Step2Cyclic.companion M.charpoly * P.val ∧
      ω = P.val.transpose * CyclicWitness.frobeniusMatrix M.charpoly * P.val := by
  let C := UpperBound.Step2Cyclic.companion M.charpoly
  let H := CyclicWitness.frobeniusMatrix M.charpoly
  obtain ⟨P, hPM⟩ := exists_companion_intertwiner M hcyc
  let η := P.inv.transpose * ω * P.inv
  have hMQ : M * P.inv = P.inv * C := by
    calc
      _ = (P.inv * (P.val * M)) * P.inv := by
        rw [← Matrix.mul_assoc, P.inv_val, Matrix.one_mul]
      _ = (P.inv * (C * P.val)) * P.inv := by rw [hPM]
      _ = _ := by simp only [Matrix.mul_assoc, P.val_inv, Matrix.mul_one]
  have hη : η.det ≠ 0 := by
    have hi : P.inv.det ≠ 0 := Matrix.det_ne_zero_of_left_inverse P.val_inv
    change (P.inv.transpose * ω * P.inv).det ≠ 0
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hi hω) hi
  have hηC : η * C = C.transpose * η := by
    calc
      _ = P.inv.transpose * ω * (P.inv * C) := Matrix.mul_assoc _ _ _
      _ = P.inv.transpose * ω * (M * P.inv) := by rw [hMQ]
      _ = P.inv.transpose * (ω * M) * P.inv := by simp only [Matrix.mul_assoc]
      _ = P.inv.transpose * (M.transpose * ω) * P.inv := by rw [hself]
      _ = (M * P.inv).transpose * ω * P.inv := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (P.inv * C).transpose * ω * P.inv := by rw [hMQ]
      _ = _ := by simp only [η, Matrix.transpose_mul, Matrix.mul_assoc]
  obtain ⟨R, hRC, hηR⟩ := normalize_cyclic_form C H η (Pi.single 0 1)
    (by rw [CyclicWitness.companion_krylov]; simp)
    (by rw [CyclicWitness.frobeniusMatrix_det]; exact one_ne_zero) hη
    (CyclicWitness.frobeniusMatrix_selfAdjoint _) hηC
  have hωP : ω = P.val.transpose * η * P.val := by
    have ht : P.val.transpose * P.inv.transpose = 1 := by
      rw [← Matrix.transpose_mul, P.inv_val, Matrix.transpose_one]
    symm
    calc
      _ = (P.val.transpose * P.inv.transpose) * ω * (P.inv * P.val) := by
        simp only [η, Matrix.mul_assoc]
      _ = ω := by rw [ht, P.inv_val, Matrix.one_mul, Matrix.mul_one]
  refine ⟨R * P, ?_, ?_⟩
  · change (R.val * P.val) * M = C * (R.val * P.val)
    rw [Matrix.mul_assoc, hPM, ← Matrix.mul_assoc, hRC, Matrix.mul_assoc]
  · change ω = (R.val * P.val).transpose * H * (R.val * P.val)
    rw [hωP, hηR, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]

end C2SpectralOpen

/-- The intrinsic C2 spectral chart contains a nonempty principal open for
every cyclic self-adjoint matrix and every nonzero linear family of vectors. -/
theorem gap_step2C2SpectralOpen : Gap_Step2C2SpectralOpen := by
  intro M ω hcyc _ hdet hself n b hb
  obtain ⟨P, hPM, hωP⟩ := C2SpectralOpen.exists_frobenius_frame M ω hcyc hdet hself
  exact C2SpectralOpen.polynomialOpen_of_companion_frame M ω M.charpoly
    M.charpoly_monic (by simp) P hPM hωP b hb

end Maxrank444
