module

public import Maxrank444.Real.RealInvariantPlaneFullBlocks
import Mathlib.Tactic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm

namespace Maxrank444.Real

open Matrix Set Filter
open scoped Topology

private abbrev V := Fin 4 → ℝ
private abbrev R2 := Matrix (Fin 2) (Fin 2) ℝ
private abbrev R4 := Matrix (Fin 4) (Fin 4) ℝ

private def flatten : R2 ≃ₗ[ℝ] V where
  toFun M := ![M 0 0, M 0 1, M 1 0, M 1 1]
  invFun v := !![v 0, v 1; v 2, v 3]
  left_inv M := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' M N := by ext i; fin_cases i <;> rfl
  map_smul' a M := by ext i; fin_cases i <;> rfl

private noncomputable def detGram : R4 :=
  !![0, 0, 0, 1/2; 0, 0, -1/2, 0; 0, -1/2, 0, 0; 1/2, 0, 0, 0]

private noncomputable def detMatrix (L : V ≃ₗ[ℝ] R2) : R4 :=
  let C := (L.trans flatten).toLinearMap.toMatrix'
  Cᵀ * detGram * C

private theorem detMatrix_spec (L : V ≃ₗ[ℝ] R2) :
    (detMatrix L).IsSymm ∧ (detMatrix L).det ≠ 0 ∧
      ∀ x, x ⬝ᵥ (detMatrix L *ᵥ x) = (L x).det := by
  let C := (L.trans flatten).toLinearMap.toMatrix'
  have hJ : detGram.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [detGram]
  have hC : C.det ≠ 0 := by
    exact isUnit_iff_ne_zero.mp (by
      simpa only [LinearMap.toMatrix_eq_toMatrix'] using
        (L.trans flatten).isUnit_det (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4)))
  refine ⟨?_, ?_, ?_⟩
  · change (Cᵀ * detGram * C).IsSymm
    simp only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose,
      hJ.eq, Matrix.mul_assoc]
  · change (Cᵀ * detGram * C).det ≠ 0
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hC (show detGram.det ≠ 0 by
        norm_num [detGram, Matrix.det_succ_row_zero, Matrix.det_fin_three, Matrix.submatrix,
          Fin.succAbove, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two])) hC
  · intro x
    change x ⬝ᵥ ((Cᵀ * detGram * C) *ᵥ x) = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
    simp only [C, LinearMap.toMatrix'_mulVec]
    change (flatten (L x)) ⬝ᵥ (detGram *ᵥ flatten (L x)) = _
    simp [flatten, detGram, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.det_fin_two]
    ring

private def pairing {R : Type*} [CommRing R]
    (A : Matrix (Fin 4) (Fin 4) R) (x y : Fin 4 → R) : R :=
  x ⬝ᵥ (A *ᵥ y)

private def resultant {R : Type*} [CommRing R]
    (A B : Matrix (Fin 4) (Fin 4) R) (x y : Fin 4 → R) : R :=
  (pairing A x x * pairing B y y - pairing A y y * pairing B x x) ^ 2 -
    4 * (pairing A x x * pairing B x y - pairing A x y * pairing B x x) *
      (pairing A x y * pairing B y y - pairing A y y * pairing B x y)

private theorem map_pairing {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A : Matrix (Fin 4) (Fin 4) R) (x y : Fin 4 → R) :
    f (pairing A x y) = pairing (A.map f) (fun i ↦ f (x i)) (fun i ↦ f (y i)) := by
  simp [pairing, dotProduct, Matrix.mulVec, map_sum, map_mul]

private theorem map_resultant {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A B : Matrix (Fin 4) (Fin 4) R) (x y : Fin 4 → R) :
    f (resultant A B x y) =
      resultant (A.map f) (B.map f) (fun i ↦ f (x i)) (fun i ↦ f (y i)) := by
  simp only [resultant, map_sub, map_pow, map_mul, map_ofNat, map_pairing]

private theorem polynomial_extension (p : Polynomial ℝ)
    (hp : ∀ᶠ t in 𝓝 (0 : ℝ), p.eval t = 0) : p.eval 1 = 0 := by
  have hz := Polynomial.eq_zero_of_infinite_isRoot p (infinite_of_mem_nhds 0 hp)
  simp [hz]

private theorem pairing_line (A : R4) (hA : A.IsSymm) (x y : V) (t : ℝ) :
    pairing A (y - t • x) (y - t • x) =
      pairing A y y - 2 * pairing A x y * t + pairing A x x * t ^ 2 := by
  simp only [pairing, Matrix.mulVec_sub, Matrix.mulVec_smul,
    dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, hA.dotProduct_mulVec_comm (x := y) (y := x)]
  ring

private theorem opposite_of_products {a b c : ℝ} (hab : 0 < a * b)
    (hac : a * c < 0) : b * c < 0 := by
  rcases mul_pos_iff.mp hab with h | h <;>
    rcases mul_neg_iff.mp hac with h' | h' <;> nlinarith

private theorem resultant_extension (A B : R4) (x v : V) (s : Set V)
    (hs : IsOpen s) (hv : v ∈ s) (hz : ∀ y ∈ s, resultant A B x y = 0)
    (w : V) : resultant A B x w = 0 := by
  let p := resultant (A.map Polynomial.C) (B.map Polynomial.C)
    (fun i ↦ Polynomial.C (x i))
    (fun i ↦ Polynomial.C (v i) + Polynomial.X * Polynomial.C (w i - v i))
  have heval (t : ℝ) : p.eval t = resultant A B x (v + t • (w - v)) := by
    change (Polynomial.evalRingHom t) _ = _
    rw [map_resultant]
    congr 1 <;> ext <;>
      simp [Matrix.map_apply, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, v + t • (w - v) ∈ s :=
    (show Continuous (fun t : ℝ ↦ v + t • (w - v)) by fun_prop).continuousAt.eventually
      (hs.mem_nhds (by simpa using hv))
  have hp : p.eval 1 = 0 := polynomial_extension p (hnear.mono (fun t ht ↦
    (heval t).trans (hz _ ht)))
  simpa [heval] using hp

private theorem good_pair (A B : R4) (hA : A.IsSymm) (hB : B.IsSymm)
    (hBd : B.det ≠ 0)
    (hnonprop : ¬ ∃ c : ℝ, ∀ x, pairing B x x = c * pairing A x x)
    (u v : V) (hPa : pairing A u u * pairing A v v < 0)
    (hPb : pairing B u u * pairing B v v < 0) :
    ∃ x y : V, pairing A x x * pairing A y y < 0 ∧
      pairing B x x * pairing B y y < 0 ∧ resultant A B x y ≠ 0 := by
  classical
  by_contra! hn
  let s : Set V := {x | 0 < pairing A u u * pairing A x x ∧
    0 < pairing B u u * pairing B x x}
  let t : Set V := {y | pairing A u u * pairing A y y < 0 ∧
    pairing B u u * pairing B y y < 0}
  have hcA : Continuous (fun x : V ↦ pairing A u u * pairing A x x) := by
    dsimp [pairing, dotProduct, Matrix.mulVec]; fun_prop
  have hcB : Continuous (fun x : V ↦ pairing B u u * pairing B x x) := by
    dsimp [pairing, dotProduct, Matrix.mulVec]; fun_prop
  have hs : IsOpen s := by
    simpa only [s, ofPred_and] using
      (isOpen_lt continuous_const hcA).inter (isOpen_lt continuous_const hcB)
  have ht : IsOpen t := by
    simpa only [t, ofPred_and] using
      (isOpen_lt hcA continuous_const).inter (isOpen_lt hcB continuous_const)
  have hau : pairing A u u ≠ 0 := by intro h; simp [h] at hPa
  have hbu : pairing B u u ≠ 0 := by intro h; simp [h] at hPb
  have hu : u ∈ s := ⟨mul_self_pos.mpr hau, mul_self_pos.mpr hbu⟩
  have hv : v ∈ t := ⟨hPa, hPb⟩
  have hzero (x : V) (hx : x ∈ s) (w : V) : resultant A B x w = 0 :=
    resultant_extension A B x v t ht hv (fun y hy ↦ hn x y
      (opposite_of_products hx.1 hy.1) (opposite_of_products hx.2 hy.2)) w
  have hsing (x : V) (hx : x ∈ s) :
      (B - (pairing B x x / pairing A x x) • A).det = 0 := by
    let a := pairing A x x
    let b := pairing B x x
    have ha : a ≠ 0 := (mul_ne_zero_iff.mp (ne_of_gt hx.1)).2
    let M := a • B - b • A
    have hm (z w : V) : pairing M z w = a * pairing B z w - b * pairing A z w := by
      simp [M, pairing, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
    have hd : M.det = 0 := det_eq_zero_of_quad_zero_on_ker M
      ((hB.smul a).sub (hA.smul b)) (M.toBilin' x) (by
        intro w hw
        have hc : a * pairing B x w - pairing A x w * b = 0 := by
          rw [Matrix.toBilin'_apply'] at hw
          change pairing M x w = 0 at hw
          rw [hm] at hw
          nlinarith [hw]
        have hr := hzero x hx w
        change (a * pairing B w w - pairing A w w * b) ^ 2 -
          4 * (a * pairing B x w - pairing A x w * b) *
            (pairing A x w * pairing B w w - pairing A w w * pairing B x w) = 0 at hr
        rw [hc] at hr
        change pairing M w w = 0
        rw [hm]
        nlinarith [sq_nonneg (a * pairing B w w - b * pairing A w w)])
    have he : M = a • (B - (b / a) • A) := by
      simp [M, smul_sub, smul_smul, mul_div_cancel₀ b ha]
    rw [he, Matrix.det_smul] at hd
    exact (mul_eq_zero.mp hd).resolve_left (pow_ne_zero _ ha)
  let p : Polynomial ℝ := (B.map Polynomial.C - (Polynomial.X : Polynomial ℝ) • A.map Polynomial.C).det
  have hpval (r : ℝ) : p.eval r = (B - r • A).det := by
    change (Polynomial.evalRingHom r) ((B.map Polynomial.C -
      (Polynomial.X : Polynomial ℝ) • A.map Polynomial.C).det) = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.map_apply]
    ring
  have hp : p ≠ 0 := by
    intro he
    have := hpval 0
    simp [he] at this
    exact hBd this.symm
  let c := pairing B u u / pairing A u u
  apply hnonprop
  refine ⟨c, fun w ↦ ?_⟩
  let l (r : ℝ) := u + r • (w - u)
  have hnear : ∀ᶠ r : ℝ in 𝓝 0, l r ∈ s :=
    (show Continuous l by dsimp [l]; fun_prop).continuousAt.eventually
      (hs.mem_nhds (by simpa [l] using hu))
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.mp hnear
  have hls (r : ℝ) (hr : r ∈ Ioo (-δ) δ) : l r ∈ s :=
    hδs (by simpa only [Real.dist_eq, sub_zero, abs_lt, mem_Ioo] using hr)
  have hla (r : ℝ) (hr : r ∈ Ioo (-δ) δ) : pairing A (l r) (l r) ≠ 0 :=
    (mul_ne_zero_iff.mp (ne_of_gt (hls r hr).1)).2
  let f (r : ℝ) := pairing B (l r) (l r) / pairing A (l r) (l r)
  have hf : ContinuousOn f (Ioo (-δ) δ) := by
    apply ContinuousOn.div _ _ hla <;>
      apply Continuous.continuousOn <;>
        dsimp [pairing, dotProduct, Matrix.mulVec, l] <;> fun_prop
  have hfc (r : ℝ) (hr : r ∈ Ioo (-δ) δ) : f r = c := by
    have he := isPreconnected_Ioo.constant_of_mapsTo
      (Polynomial.finite_setOfPred_isRoot hp).isDiscrete hf
      (fun r hr ↦ (hpval (f r)).trans (hsing (l r) (hls r hr)))
      hr (show (0 : ℝ) ∈ Ioo (-δ) δ by constructor <;> linarith)
    simpa [f, l, c] using he
  let z (i : Fin 4) : Polynomial ℝ :=
    Polynomial.C (u i) + Polynomial.X * Polynomial.C (w i - u i)
  let q := pairing (B.map Polynomial.C) z z -
    Polynomial.C c * pairing (A.map Polynomial.C) z z
  have hqval (r : ℝ) : q.eval r = pairing B (l r) (l r) - c * pairing A (l r) (l r) := by
    change (Polynomial.evalRingHom r) _ = _
    rw [map_sub, map_mul, map_pairing, map_pairing]
    have hz : (fun i ↦ (Polynomial.evalRingHom r) (z i)) = l r := by
      ext i
      simp [z, l, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    rw [hz]
    have hm (D : R4) : (D.map Polynomial.C).map (Polynomial.evalRingHom r) = D := by
      ext i j
      simp [Matrix.map_apply]
    rw [hm A, hm B]
    simp
  have hq : q.eval 1 = 0 := polynomial_extension q (by
    filter_upwards [Ioo_mem_nhds (by linarith : -δ < (0 : ℝ)) hδ] with r hr
    rw [hqval, sub_eq_zero]
    exact (div_eq_iff (hla r hr)).mp (hfc r hr))
  simpa [hqval, l, sub_eq_zero] using hq

private theorem quadratic_roots (a b c : ℝ) (hac : a * c < 0) :
    ∃ r : Fin 2 → ℝ, Function.Injective r ∧ ∀ i, a + 2 * b * r i + c * r i ^ 2 = 0 := by
  have hc : c ≠ 0 := by intro h; simp [h] at hac
  have hd : 0 < b ^ 2 - a * c := by nlinarith [sq_nonneg b]
  have hs : 0 < Real.sqrt (b ^ 2 - a * c) := Real.sqrt_pos.mpr hd
  have hsq := Real.sq_sqrt hd.le
  refine ⟨![(-b + Real.sqrt (b ^ 2 - a * c)) / c,
    (-b - Real.sqrt (b ^ 2 - a * c)) / c], ?_, ?_⟩
  · intro i j he
    fin_cases i <;> fin_cases j <;> simp at he ⊢
    all_goals have := (div_left_inj₀ hc).mp he; linarith
  · intro i
    fin_cases i <;> simp
    all_goals field_simp; nlinarith [hsq]

private theorem diagonalize (C : R4) (d : Fin 4 → ℝ) (hd : Function.Injective d)
    (hroot : ∀ i, (C - d i • 1).det = 0) :
    ∃ S : R4, IsUnit S.det ∧ C = S * diagonal d * S⁻¹ := by
  classical
  choose v hv hCv using fun i ↦ Matrix.exists_mulVec_eq_zero_iff.mpr (hroot i)
  have hev (i : Fin 4) : Module.End.HasEigenvector (Matrix.toLin' C) (d i) (v i) := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv i⟩
    simpa only [Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_eq_zero] using hCv i
  have hli := Module.End.eigenvectors_linearIndependent' (Matrix.toLin' C) d hd v hev
  let S : R4 := fun i j ↦ v j i
  have hS : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp
    (Matrix.linearIndependent_col_iff_isUnit.mp hli)
  refine ⟨S, hS, ?_⟩
  have he : C * S = S * diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal]
    change (C *ᵥ v j) i = v j i * d j
    simpa only [Matrix.toLin'_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using
      congrFun (Module.End.mem_eigenspace_iff.mp (hev j).1) i
  have := congrArg (fun M ↦ M * S⁻¹) he
  simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv S hS] using this

private theorem independent_blocks (p q a b c d : R2) (h : p.det * q.det < 0) :
    LinearIndependent ℝ (![doubletBlocks p a 0 c, doubletBlocks q b 0 d] : Fin 2 → R4) := by
  let F : R4 →ₗ[ℝ] R2 :=
    { toFun M := !![M 0 0, M 0 1; M 1 0, M 1 1]
      map_add' a b := by ext i j; fin_cases i <;> fin_cases j <;> rfl
      map_smul' a b := by ext i j; fin_cases i <;> fin_cases j <;> rfl }
  have he : F ∘ (![doubletBlocks p a 0 c, doubletBlocks q b 0 d] : Fin 2 → R4) = ![p, q] := by
    ext k i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;> rfl
  apply LinearIndependent.of_comp F
  rw [he, linearIndependent_fin2]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  refine ⟨?_, fun t ht ↦ ?_⟩
  · intro hz
    simp [hz] at h
  · have he := congrArg Matrix.det ht
    rw [Matrix.det_smul] at he
    norm_num only [Fintype.card_fin] at he
    rw [← he] at h
    nlinarith only [h, sq_nonneg (t * q.det)]

private theorem rank_of_good_pair
    (P Z : V ≃ₗ[ℝ] R2) (Y : V →ₗ[ℝ] R2)
    (x y : V)
    (hP : (P x).det * (P y).det < 0)
    (hZ : (Z x).det * (Z y).det < 0)
    (hR : resultant (detMatrix P) (detMatrix Z) x y ≠ 0) :
    HasRankLe (fun k ↦ doubletBlocks (P (Pi.single k 1))
      (Y (Pi.single k 1)) 0 (Z (Pi.single k 1))) 8 := by
  classical
  let U : V →ₗ[ℝ] R4 :=
    { toFun w := doubletBlocks (P w) (Y w) 0 (Z w)
      map_add' a b := by ext i j; fin_cases i <;> fin_cases j <;> simp [doubletBlocks]
      map_smul' a b := by ext i j; fin_cases i <;> fin_cases j <;> simp [doubletBlocks] }
  have hdet (w : V) : (U w).det = (P w).det * (Z w).det := by
    simp [U, doubletBlocks, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.succAbove,
      Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two]
    ring
  have hu : IsUnit (U x).det := isUnit_iff_ne_zero.mpr (by
    rw [hdet]
    exact mul_ne_zero (by intro h; simp [h] at hP) (by intro h; simp [h] at hZ))
  let A := detMatrix P
  let B := detMatrix Z
  obtain ⟨hA, _, hqa⟩ := detMatrix_spec P
  obtain ⟨hB, _, hqb⟩ := detMatrix_spec Z
  obtain ⟨r, hr, hpr⟩ := quadratic_roots (pairing A y y) (-pairing A x y)
    (pairing A x x) (by simpa only [A, pairing, hqa, mul_comm] using hP)
  obtain ⟨s, hs, hqs⟩ := quadratic_roots (pairing B y y) (-pairing B x y)
    (pairing B x x) (by simpa only [B, pairing, hqb, mul_comm] using hZ)
  have hdis (i j : Fin 2) : r i ≠ s j := by
    intro he
    have hp := hpr i
    have hq := hqs j
    rw [← he] at hq
    have hp' : pairing A y y = 2 * pairing A x y * r i - pairing A x x * r i ^ 2 := by
      linarith only [hp]
    have hq' : pairing B y y = 2 * pairing B x y * r i - pairing B x x * r i ^ 2 := by
      linarith only [hq]
    apply hR
    change resultant A B x y = 0
    dsimp only [resultant]
    rw [hp', hq']
    ring
  let d : Fin 4 → ℝ := Fin.append r s
  have hd : Function.Injective d := Fin.append_injective_iff.mpr ⟨hr, hs, hdis⟩
  have hroot (i : Fin 4) : (U (y - d i • x)).det = 0 := by
    rw [hdet, ← hqa, ← hqb]
    change pairing A (y - d i • x) (y - d i • x) *
      pairing B (y - d i • x) (y - d i • x) = 0
    rw [pairing_line A hA, pairing_line B hB]
    refine Fin.addCases (m := 2) (n := 2) ?_ ?_ i
    · intro j
      simp only [d, Fin.append_left]
      have hj : pairing A y y - 2 * pairing A x y * r j + pairing A x x * r j ^ 2 = 0 := by
        nlinarith only [hpr j]
      rw [hj, zero_mul]
    · intro j
      simp only [d, Fin.append_right]
      have hj : pairing B y y - 2 * pairing B x y * s j + pairing B x x * s j ^ 2 = 0 := by
        nlinarith only [hqs j]
      rw [hj, mul_zero]
  have hdiag : ∃ S : R4, ∃ d : Fin 4 → ℝ,
      IsUnit S.det ∧ (U x)⁻¹ * U y = S * diagonal d * S⁻¹ := by
    obtain ⟨S, hS, he⟩ := diagonalize ((U x)⁻¹ * U y) d hd (by
      intro i
      have he : (U x)⁻¹ * U y - d i • 1 = (U x)⁻¹ * U (y - d i • x) := by
        simp only [map_sub, map_smul, Matrix.mul_sub, Matrix.mul_smul,
          Matrix.nonsing_inv_mul _ hu]
      rw [he, Matrix.det_mul, hroot, mul_zero])
    exact ⟨S, d, hS, he⟩
  have hspan (w : V) : U w ∈ Submodule.span ℝ (Set.range (fun k ↦ U (Pi.single k 1))) := by
    apply (Submodule.mem_span_range_iff_exists_fun ℝ).mpr
    refine ⟨w, ?_⟩
    calc
      ∑ k, w k • U (Pi.single k 1) = U (∑ k, w k • Pi.single k 1) := by
        simp only [map_sum, map_smul]
      _ = U w := by congr 1; ext i; simp [Pi.single_apply]
  have hli := independent_blocks (P x) (P y) (Y x) (Y y) (Z x) (Z y) hP
  exact real_four_plus_four_rank_le_eight _ (U x) (U y) (hspan x) (hspan y) hli hu hdiag

/-- Nonproportional full invariant-plane blocks have real tensor rank at most eight. -/
public theorem real_nonproportional_full_blocks_rank_le_eight
    (P Z : (Fin 4 → ℝ) ≃ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (Y : (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (hnonprop : ¬ ∃ c : ℝ, ∀ x, (Z x).det = c * (P x).det) :
    HasRankLe (fun k ↦ doubletBlocks (P (Pi.single k 1))
      (Y (Pi.single k 1)) 0 (Z (Pi.single k 1))) 8 := by
  obtain ⟨hA, _, hqa⟩ := detMatrix_spec P
  obtain ⟨hB, hBd, hqb⟩ := detMatrix_spec Z
  obtain ⟨u, v, hu, hv⟩ := real_full_blocks_opposite_signs P Z
  obtain ⟨x, y, hx, hy, hR⟩ := good_pair (detMatrix P) (detMatrix Z) hA hB hBd
    (by simpa only [pairing, hqa, hqb] using hnonprop) u v
    (by simpa only [pairing, hqa] using hu)
    (by simpa only [pairing, hqb] using hv)
  exact rank_of_good_pair P Z Y x y
    (by simpa only [pairing, hqa] using hx)
    (by simpa only [pairing, hqb] using hy) hR

/-- The both-blocks-isomorphism case, normalized at a common identity member. -/
public theorem real_both_blocks_iso_rank_le_eight
    (P Z : (Fin 4 → ℝ) ≃ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (Y : (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (e : Fin 4 → ℝ) (hP : P e = 1) (hZ : Z e = 1) :
    HasRankLe (fun k ↦ doubletBlocks (P (Pi.single k 1))
      (Y (Pi.single k 1)) 0 (Z (Pi.single k 1))) 8 := by
  by_cases hprop : ∃ c : ℝ, ∀ x, (Z x).det = c * (P x).det
  · exact real_proportional_full_blocks_rank_le_eight P Z Y e hP hZ hprop
  · exact real_nonproportional_full_blocks_rank_le_eight P Z Y hprop

end Maxrank444.Real
