module

public import Maxrank444.Closure.Step1Pfaffian
public import Maxrank444.Closure.MovingRootSkewRank
public import Maxrank444.Closure.HyperplanePersistence
public import Maxrank444.Closure.MovingSelection
public import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Discriminant strata of the binary slice Pfaffian

The discriminant uses the sign convention of `assemblyPfaffianLinear`:
the coefficient of `s * t` is its negative. See
`docs/research/step1_omega_pfaffian.md` §3 and `step1_audit_partB.md` §3.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.Step1Closure.PfaffianDiscriminantStrata

open scoped BigOperators Matrix
open UpperBound.Step1Pfaffian
open HyperplanePersistence
open Step3Closure.MovingSelection (Coeff coordinates evaluate)

theorem pfaffian_combination (S H : AssemblyMatrix) (s t : ℂ) :
    assemblyPfaffian (s • S + t • H) =
      s ^ 2 * assemblyPfaffian S - s * t * assemblyPfaffianLinear S H +
        t ^ 2 * assemblyPfaffian H := by
  simp only [assemblyPfaffian, assemblyPfaffianLinear, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem mixed_shear (S H : AssemblyMatrix) (t : ℂ) :
    assemblyPfaffianLinear (S + t • H) H =
      assemblyPfaffianLinear S H - 2 * t * assemblyPfaffian H := by
  simp only [assemblyPfaffianLinear, assemblyPfaffian, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- A quadratic with nonzero leading coefficient and discriminant has a simple root. -/
theorem scalar_simple_root (a b d : ℂ) (hd : d ≠ 0)
    (hdisc : b ^ 2 - 4 * a * d ≠ 0) :
    ∃ t : ℂ, a - b * t + d * t ^ 2 = 0 ∧ b - 2 * t * d ≠ 0 := by
  obtain ⟨t, ht⟩ := exists_quadratic_eq_zero (a := d) (b := -b) (c := a) hd
    (IsAlgClosed.isSquare (discrim d (-b) a))
  have he : a - b * t + d * t ^ 2 = 0 := by linear_combination ht
  refine ⟨t, he, fun hz ↦ hdisc ?_⟩
  linear_combination (b - 2 * t * d) * hz - 4 * d * he

/-- Change of the two complementary directions, keeping `I,M` fixed. -/
theorem frame_change (M A D : AssemblyMatrix)
    (hli : LinearIndependent ℂ ![1, M, A, D]) (u v s t : ℂ)
    (hdet : u * t - v * s ≠ 0) :
    LinearIndependent ℂ ![1, M, u • A + v • D, s • A + t • D] := by
  apply Fintype.linearIndependent_iff.mpr
  intro f hf
  have he : ∑ i : Fin 4,
      (![f 0, f 1, f 2 * u + f 3 * s, f 2 * v + f 3 * t] : Fin 4 → ℂ) i •
        (![1, M, A, D] : Fin 4 → AssemblyMatrix) i = 0 := by
    simp only [Fin.sum_univ_four, Matrix.cons_val,
      add_smul, smul_add, smul_smul] at hf ⊢
    convert hf using 1; module
  have hz := Fintype.linearIndependent_iff.mp hli _ he
  have h0 : f 0 = 0 := by simpa using hz 0
  have h1 : f 1 = 0 := by simpa using hz 1
  have h2 : f 2 * u + f 3 * s = 0 := by simpa using hz 2
  have h3 : f 2 * v + f 3 * t = 0 := by simpa using hz 3
  have hf2 : f 2 = 0 := by
    apply (mul_eq_zero.mp (show (u * t - v * s) * f 2 = 0 by
      linear_combination t * h2 - s * h3)).resolve_left hdet
  have hf3 : f 3 = 0 := by
    apply (mul_eq_zero.mp (show (u * t - v * s) * f 3 = 0 by
      linear_combination u * h3 - v * h2)).resolve_left hdet
  intro i
  fin_cases i <;> assumption

/-- The Plücker relation for a four dimensional alternating form. -/
private theorem four_index (S : AssemblyMatrix) (hS : S.transpose = -S)
    (hp : assemblyPfaffian S = 0) (i j k l : Fin 4) :
    S i j * S k l - S i k * S j l + S i l * S j k = 0 :=
  MovingRootSkewRank.plucker S hS hp i j k l

/-- A nonzero alternating form on the Pfaffian quadric has rank two. -/
theorem skew_rank_two (S : AssemblyMatrix) (hS : S.transpose = -S)
    (hp : assemblyPfaffian S = 0) (hne : S ≠ 0) : S.rank = 2 := by
  classical
  obtain ⟨i, j, hij⟩ : ∃ i j, S i j ≠ 0 := by
    contrapose! hne
    ext i j
    exact hne i j
  have h (a b : Fin 4) : S b a = -S a b := congrFun (congrFun hS a) b
  have hd (a : Fin 4) : S a a = 0 := CharZero.eq_neg_self_iff.mp (h a a)
  let P : Matrix (Fin 4) (Fin 2) ℂ := fun k ↦ ![S i k / S i j, -S j k / S i j]
  let Q : Matrix (Fin 2) (Fin 4) ℂ := fun k l ↦ ![S j l, S i l] k
  have he : S = P * Q := by
    ext k l
    change S k l = ∑ x : Fin 2, P k x * Q x l
    simp only [Fin.sum_univ_two, P, Q, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    field_simp
    linear_combination four_index S hS hp i j k l
  have hu : S.rank ≤ 2 := by
    rw [he]
    exact (Matrix.rank_mul_le_left P Q).trans (Matrix.rank_le_width P)
  let B := S.submatrix ![i, j] ![i, j]
  have hb : B.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    change S i i * S j j - S i j * S j i ≠ 0
    simpa [hd, h i j] using mul_ne_zero hij hij
  have hl : 2 ≤ S.rank := by
    have hh := Matrix.rank_submatrix_le S ![i, j] ![i, j]
    change B.rank ≤ S.rank at hh
    simpa only [Matrix.rank_of_det_ne_zero hb, Fintype.card_fin] using hh
  exact le_antisymm hu hl

/-- A nonzero discriminant produces the exact witnesses in `SimpleRoot`. -/
theorem simpleRoot_of_discriminant (T : Tensor3 ℂ 4 4 4)
    (c a d : AssemblyVector) (ω : AssemblyMatrix) (hω : ω.transpose = ω)
    (hli : LinearIndependent ℂ ![1, assemblyCombination T c,
      assemblyCombination T a, assemblyCombination T d])
    (hD : assemblyPfaffian (assemblySkewFor ω (assemblyCombination T d)) ≠ 0)
    (hdisc : assemblyPfaffianLinear (assemblySkewFor ω (assemblyCombination T a))
        (assemblySkewFor ω (assemblyCombination T d)) ^ 2 -
      4 * assemblyPfaffian (assemblySkewFor ω (assemblyCombination T a)) *
        assemblyPfaffian (assemblySkewFor ω (assemblyCombination T d)) ≠ 0) :
    SimpleRoot T c ω := by
  let S := assemblySkewFor ω (assemblyCombination T a)
  let H := assemblySkewFor ω (assemblyCombination T d)
  obtain ⟨t, ht, hsimple⟩ := scalar_simple_root
    (assemblyPfaffian S) (assemblyPfaffianLinear S H) (assemblyPfaffian H) hD hdisc
  have hskew : assemblySkewFor ω (assemblyCombination T (a + t • d)) = S + t • H := by
    change Ω ω (combinationLinear T (a + t • d)) = _
    rw [map_add, map_smul, Ω_add, Ω_smul]
    rfl
  have hroot : assemblyPfaffian (S + t • H) = 0 := by
    have he := pfaffian_combination S H 1 t
    simp only [one_pow, one_mul, one_smul] at he
    linear_combination he + ht
  have hlin : assemblyPfaffianLinear (S + t • H) H ≠ 0 := by
    rw [mixed_shear]
    exact hsimple
  have hne : S + t • H ≠ 0 := by
    intro hz
    apply hlin
    rw [hz]
    simp [assemblyPfaffianLinear, assemblyPfaffian]
  refine ⟨a + t • d, d, ?_, ?_, ?_, hD, ?_⟩
  · have hf := frame_change _ _ _ hli 1 t 0 1 (by norm_num)
    simpa only [one_smul, zero_smul, zero_add, map_add, map_smul,
      ← combinationLinear_apply] using hf
  · rw [hskew]
    exact skew_rank_two _ (by
      rw [← hskew]
      exact Ω_transpose _ _ hω) hroot hne
  · rwa [hskew]
  · rwa [hskew]

/-- Polynomial entries of the skew form, in the joint assembly coordinates. -/
def skewPolynomial (A : AssemblyMatrix) (i j : Fin 4) : Coeff :=
  (∑ k, MvPolynomial.X (Sum.inr (i, k)) * MvPolynomial.C (A k j)) -
    ∑ k, MvPolynomial.C (A k i) * MvPolynomial.X (Sum.inr (k, j))

theorem eval_skewPolynomial (c : AssemblyVector) (ω A : AssemblyMatrix) (i j : Fin 4) :
    MvPolynomial.eval (coordinates c ω) (skewPolynomial A i j) =
      assemblySkewFor ω A i j := by
  simp [skewPolynomial, coordinates, assemblySkewFor, Matrix.mul_apply]

def pfaffianPolynomial (A : AssemblyMatrix) : Coeff := pf4 (skewPolynomial A)

theorem eval_pfaffianPolynomial (c : AssemblyVector) (ω A : AssemblyMatrix) :
    MvPolynomial.eval (coordinates c ω) (pfaffianPolynomial A) =
      assemblyPfaffian (assemblySkewFor ω A) := by
  simp only [pfaffianPolynomial, pf4, map_add, map_sub, map_mul,
    eval_skewPolynomial, assemblyPfaffian]

def mixedPolynomial (A D : AssemblyMatrix) : Coeff :=
  pf4 (skewPolynomial A - skewPolynomial D) - pfaffianPolynomial A - pfaffianPolynomial D

theorem eval_mixedPolynomial (c : AssemblyVector) (ω A D : AssemblyMatrix) :
    MvPolynomial.eval (coordinates c ω) (mixedPolynomial A D) =
      assemblyPfaffianLinear (assemblySkewFor ω A) (assemblySkewFor ω D) := by
  simp only [mixedPolynomial, pf4, map_add, map_sub, map_mul,
    Pi.sub_apply, Matrix.sub_apply, eval_skewPolynomial, eval_pfaffianPolynomial,
    assemblyPfaffianLinear, assemblyPfaffian]

def discriminantPolynomial (A D : AssemblyMatrix) : Coeff :=
  mixedPolynomial A D ^ 2 - 4 * pfaffianPolynomial A * pfaffianPolynomial D

theorem eval_discriminantPolynomial (c : AssemblyVector) (ω A D : AssemblyMatrix) :
    evaluate (discriminantPolynomial A D) c ω =
      assemblyPfaffianLinear (assemblySkewFor ω A) (assemblySkewFor ω D) ^ 2 -
        4 * assemblyPfaffian (assemblySkewFor ω A) *
          assemblyPfaffian (assemblySkewFor ω D) := by
  simp only [evaluate, discriminantPolynomial, map_sub, map_pow, map_mul,
    map_ofNat, eval_mixedPolynomial, eval_pfaffianPolynomial]

/-- An identity on a nonempty basic open in one symmetrizer fiber holds
on every nonsingular symmetrizer in that fiber. -/
theorem fibre_identity (T : Tensor3 ℂ 4 4 4) (c : AssemblyVector)
    (ω : AssemblyMatrix) (hdata : AssemblyCyclicData T c ω) (q p : Coeff)
    (hq : evaluate q c ω ≠ 0)
    (h : ∀ ρ, AssemblyCyclicData T c ρ → evaluate q c ρ ≠ 0 → evaluate p c ρ = 0) :
    ∀ ρ, AssemblyCyclicData T c ρ → evaluate p c ρ = 0 := by
  let M := assemblyCombination T c
  let σ := symmetrizerCoordinates M
  obtain ⟨x₀, hx₀⟩ := symmetrizerCoordinates_surjective M ω
    ⟨hdata.2.1, hdata.2.2.2⟩
  let r := fibrePolynomial c σ q * Matrix.det (Matrix.of (matrixPolynomial σ))
  have he (x) : MvPolynomial.eval x r = evaluate q c (σ x) * (σ x).det := by
    simp only [r, map_mul, fibrePolynomial_eval, matrixPolynomial_det_eval,
      evaluate, coordinates]
  have hr : r ≠ 0 := by
    intro hz
    have hn : MvPolynomial.eval x₀ r ≠ 0 := by
      rw [he, hx₀]
      exact mul_ne_zero hq hdata.2.2.1
    exact hn (by rw [hz, map_zero])
  have hp : fibrePolynomial c σ p = 0 := by
    apply eq_zero_of_eval_zero_on_open r _ hr
    intro x hx
    rw [he, mul_ne_zero_iff] at hx
    rw [fibrePolynomial_eval]
    have hs := symmetrizerCoordinates_mem M x
    exact h (σ x) ⟨hdata.1, hs.1, hx.2, hs.2⟩ hx.1
  intro ρ hρ
  obtain ⟨x, hx⟩ := symmetrizerCoordinates_surjective M ρ ⟨hρ.2.1, hρ.2.2.2⟩
  have hz := congrArg (MvPolynomial.eval x) hp
  have hx' : σ x = ρ := hx
  simpa only [fibrePolynomial_eval, hx', evaluate, coordinates, map_zero] using hz

/-- A fixed complementary pair on a basic open suffices for the two strata.
No rational choice of the individual simple root is required. -/
theorem strata_of_frame_open (T : Tensor3 ℂ 4 4 4) (a d : AssemblyVector) (q : Coeff)
    (hq : ∃ c ω, AssemblyCyclicData T c ω ∧ evaluate q c ω ≠ 0)
    (hframe : ∀ c ω, AssemblyCyclicData T c ω → evaluate q c ω ≠ 0 →
      LinearIndependent ℂ ![1, assemblyCombination T c,
        assemblyCombination T a, assemblyCombination T d] ∧
      assemblyPfaffian (assemblySkewFor ω (assemblyCombination T d)) ≠ 0) :
    AssemblyGeneral T (SimpleRoot T) ∨ AssemblyGeneral T (RepeatedPfaffian T) := by
  let Δ := discriminantPolynomial (assemblyCombination T a) (assemblyCombination T d)
  by_cases hΔ : ∃ c ω, AssemblyCyclicData T c ω ∧ evaluate (q * Δ) c ω ≠ 0
  · refine Or.inl ⟨q * Δ, hΔ, fun c ω hc hne ↦ ?_⟩
    have hn : evaluate q c ω ≠ 0 ∧ evaluate Δ c ω ≠ 0 := by
      simpa only [evaluate, coordinates, map_mul, mul_ne_zero_iff] using hne
    obtain ⟨hli, hD⟩ := hframe c ω hc hn.1
    exact simpleRoot_of_discriminant T c a d ω hc.2.1 hli hD
      (by simpa only [Δ, eval_discriminantPolynomial] using hn.2)
  · refine Or.inr ⟨q, hq, fun c ω hc hne ↦ ?_⟩
    obtain ⟨hli, hD⟩ := hframe c ω hc hne
    have hz : ∀ ρ, AssemblyCyclicData T c ρ → evaluate Δ c ρ = 0 := by
      apply fibre_identity T c ω hc q Δ hne
      intro ρ hρ hqρ
      by_contra hn
      exact hΔ ⟨c, ρ, hρ, by
        simpa only [evaluate, map_mul, mul_ne_zero_iff] using And.intro hqρ hn⟩
    refine ⟨a, d, hli, hD, fun ρ hρ ↦ ?_⟩
    exact sub_eq_zero.mp (by simpa only [Δ, eval_discriminantPolynomial] using hz ρ hρ)

/-- Nonvanishing of the slice Pfaffian supplies a transverse member in
some complementary frame, at an actual nonsingular symmetrizer. -/
theorem exists_transverse_frame (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (hcyclic : ∃ c, AssemblyCyclic (assemblyCombination T c)) (hzero : ¬ PfaffianZero T) :
    ∃ (c a d : AssemblyVector) (ω : AssemblyMatrix), AssemblyCyclicData T c ω ∧
      LinearIndependent ℂ ![1, assemblyCombination T c,
        assemblyCombination T a, assemblyCombination T d] ∧
      assemblyPfaffian (assemblySkewFor ω (assemblyCombination T d)) ≠ 0 := by
  obtain ⟨c, hc⟩ := hcyclic
  have hn : ¬ ∀ ω a, AssemblyCyclicData T c ω →
      assemblyPfaffian (assemblySkewFor ω (assemblyCombination T a)) = 0 :=
    fun h ↦ hzero ⟨c, hc, h⟩
  push Not at hn
  obtain ⟨ω, r, hdata, hpf⟩ := hn
  obtain ⟨a, b, hli, hspan⟩ := complement_frame T c hT hc
  by_cases hb : assemblyPfaffian (assemblySkewFor ω (assemblyCombination T b)) ≠ 0
  · exact ⟨c, a, b, ω, hdata, hli, hb⟩
  by_cases ha : assemblyPfaffian (assemblySkewFor ω (assemblyCombination T a)) ≠ 0
  · refine ⟨c, b, a, ω, hdata, ?_, ha⟩
    simpa only [zero_smul, one_smul, zero_add, add_zero] using
      frame_change _ _ _ hli 0 1 1 0 (by norm_num)
  have haz : assemblyPfaffian (assemblySkewFor ω (assemblyCombination T a)) = 0 :=
    not_ne_iff.mp ha
  have hbz : assemblyPfaffian (assemblySkewFor ω (assemblyCombination T b)) = 0 :=
    not_ne_iff.mp hb
  have hsum : assemblyPfaffian (assemblySkewFor ω (assemblyCombination T (a + b))) ≠ 0 := by
    intro hz
    have he : assemblySkewFor ω (assemblyCombination T (a + b)) =
        assemblySkewFor ω (assemblyCombination T a) +
          assemblySkewFor ω (assemblyCombination T b) := by
      change Ω ω (combinationLinear T (a + b)) = _
      rw [map_add, Ω_add]
      rfl
    rw [he] at hz
    have hl : assemblyPfaffianLinear (assemblySkewFor ω (assemblyCombination T a))
        (assemblySkewFor ω (assemblyCombination T b)) = 0 := by
      have hh := pfaffian_combination (assemblySkewFor ω (assemblyCombination T a))
        (assemblySkewFor ω (assemblyCombination T b)) 1 1
      simp only [one_smul, one_pow, one_mul] at hh
      linear_combination hh - hz + haz + hbz
    obtain ⟨α, β, s, t, hr⟩ := hspan r
    have hrskew : assemblySkewFor ω (assemblyCombination T r) =
        s • assemblySkewFor ω (assemblyCombination T a) +
          t • assemblySkewFor ω (assemblyCombination T b) := by
      rw [hr, skew_remove_commuting _ _ _ _ hdata.2.2.2 α β s t]
      change Ω ω (s • assemblyCombination T a + t • assemblyCombination T b) = _
      rw [Ω_add, Ω_smul, Ω_smul]
      rfl
    apply hpf
    rw [hrskew, pfaffian_combination, haz, hbz, hl]
    ring
  refine ⟨c, a, a + b, ω, hdata, ?_, hsum⟩
  have hf := frame_change _ _ _ hli 1 0 1 1 (by norm_num)
  have he : assemblyCombination T (a + b) =
      assemblyCombination T a + assemblyCombination T b := (combinationLinear T).map_add a b
  simpa only [one_smul, zero_smul, add_zero, he] using hf

/-- The determinant tests the coefficient frame, before applying the injective
coefficient-to-slice map. -/
def coefficientFrame (c a d : AssemblyVector) : AssemblyMatrix :=
  fun i j ↦ (![Pi.single 0 1, c, a, d] : Fin 4 → AssemblyVector) j i

def framePolynomial (a d : AssemblyVector) : Coeff :=
  Matrix.det (Matrix.of (fun i j ↦ (![MvPolynomial.C ((Pi.single 0 1 : AssemblyVector) i),
    MvPolynomial.X (Sum.inl i), MvPolynomial.C (a i), MvPolynomial.C (d i)] :
      Fin 4 → Coeff) j))

theorem eval_framePolynomial (c a d : AssemblyVector) (ω : AssemblyMatrix) :
    MvPolynomial.eval (coordinates c ω) (framePolynomial a d) =
      (coefficientFrame c a d).det := by
  rw [framePolynomial, (MvPolynomial.eval (coordinates c ω)).map_det]
  apply congrArg Matrix.det
  ext i j
  fin_cases j <;> simp [coefficientFrame, coordinates]

theorem combination_frame (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (c a d : AssemblyVector) :
    (combinationLinear T ∘ ![Pi.single 0 1, c, a, d]) =
      ![1, assemblyCombination T c, assemblyCombination T a, assemblyCombination T d] := by
  funext i
  fin_cases i <;>
    simp [combinationLinear_apply, assemblyCombination, Pi.single_apply, hT.1]

/-- A single transverse frame extends to a joint basic open by its determinant
and the transverse Pfaffian, both in the original twenty coordinates. -/
theorem exists_frame_open (T : Tensor3 ℂ 4 4 4) (hT : AssemblyStanding T)
    (hcyclic : ∃ c, AssemblyCyclic (assemblyCombination T c)) (hzero : ¬ PfaffianZero T) :
    ∃ (a d : AssemblyVector) (q : Coeff),
      (∃ c ω, AssemblyCyclicData T c ω ∧ evaluate q c ω ≠ 0) ∧
      ∀ c ω, AssemblyCyclicData T c ω → evaluate q c ω ≠ 0 →
        LinearIndependent ℂ ![1, assemblyCombination T c,
          assemblyCombination T a, assemblyCombination T d] ∧
        assemblyPfaffian (assemblySkewFor ω (assemblyCombination T d)) ≠ 0 := by
  obtain ⟨c₀, a, d, ω₀, hdata, hli, hD⟩ := exists_transverse_frame T hT hcyclic hzero
  have hcoef : LinearIndependent ℂ ![(Pi.single 0 1 : AssemblyVector), c₀, a, d] := by
    apply LinearIndependent.of_comp (combinationLinear T)
    rw [combination_frame T hT]
    exact hli
  have hdet : (coefficientFrame c₀ a d).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.linearIndependent_col_iff_isUnit (A := coefficientFrame c₀ a d)).mp hcoef)).ne_zero
  let q := framePolynomial a d * pfaffianPolynomial (assemblyCombination T d)
  have he (c : AssemblyVector) (ω : AssemblyMatrix) : evaluate q c ω =
      (coefficientFrame c a d).det *
        assemblyPfaffian (assemblySkewFor ω (assemblyCombination T d)) := by
    simp only [q, evaluate, map_mul, eval_framePolynomial, eval_pfaffianPolynomial]
  refine ⟨a, d, q, ⟨c₀, ω₀, hdata, ?_⟩, fun c ω _hc hne ↦ ?_⟩
  · rw [he]
    exact mul_ne_zero hdet hD
  · rw [he, mul_ne_zero_iff] at hne
    have hcf : LinearIndependent ℂ ![(Pi.single 0 1 : AssemblyVector), c, a, d] :=
      (Matrix.linearIndependent_col_iff_isUnit (A := coefficientFrame c a d)).mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne.1))
    have hf := hcf.map' (combinationLinear T)
      (LinearMap.ker_eq_bot.mpr (combination_injective T hT))
    change LinearIndependent ℂ (combinationLinear T ∘ ![Pi.single 0 1, c, a, d]) at hf
    rw [combination_frame T hT] at hf
    exact ⟨hf, hne.2⟩

/-- The discriminant alternatives of Step 1, with no remaining assumptions. -/
theorem gap_pfaffianDiscriminantStrata : Gap_PfaffianDiscriminantStrata := by
  intro T hT hcyclic hzero
  obtain ⟨a, d, q, hq, hframe⟩ := exists_frame_open T hT hcyclic hzero
  exact strata_of_frame_open T a d q hq hframe

end Maxrank444.Step1Closure.PfaffianDiscriminantStrata
