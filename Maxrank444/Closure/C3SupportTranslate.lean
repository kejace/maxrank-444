module

public import Maxrank444.UpperBound.Step2Cyclic

/-!
# Scalar recentering of the cyclic quartic algebra

The new root is the old root minus the supporting eigenvalue. Translation
preserves the top-coefficient Frobenius functional, including for quartics
with repeated roots.
-/

@[expose] public section

noncomputable section

namespace Maxrank444.C3SupportTranslate

open Polynomial UpperBound.Step2Cyclic

/-- Recenter the polynomial at `r`. -/
def translate (m : ℂ[X]) (r : ℂ) : ℂ[X] := m.comp (X + C r)

theorem translate_monic (m : ℂ[X]) (hm : m.Monic) (r : ℂ) :
    (translate m r).Monic :=
  hm.comp_X_add_C r

theorem translate_natDegree (m : ℂ[X]) (r : ℂ) :
    (translate m r).natDegree = m.natDegree := by
  simp [translate, natDegree_comp]

theorem translate_quartic (m : ℂ[X]) (hd : m.natDegree = 4) (r : ℂ) :
    (translate m r).natDegree = 4 :=
  (translate_natDegree m r).trans hd

theorem translate_neg (m : ℂ[X]) (r : ℂ) :
    translate (translate m r) (-r) = m := by
  simp [translate, comp_assoc]

/-- The quotient homomorphism substitutes the translated root plus `r`. -/
def translateHom (m : ℂ[X]) (r : ℂ) : D m →ₐ[ℂ] D (translate m r) :=
  AdjoinRoot.liftAlgHom m (Algebra.ofId ℂ _) (AdjoinRoot.root (translate m r) +
    algebraMap ℂ (D (translate m r)) r) (by
      change aeval (AdjoinRoot.root (translate m r) +
        algebraMap ℂ (D (translate m r)) r) m = 0
      simpa only [aeval_comp, map_add, aeval_X, aeval_C] using
        (show aeval (AdjoinRoot.root (translate m r)) (m.comp (X + C r)) = 0 from
            AdjoinRoot.eval₂_root (translate m r)))

@[simp] theorem translateHom_root (m : ℂ[X]) (r : ℂ) :
    translateHom m r (AdjoinRoot.root m) = AdjoinRoot.root (translate m r) +
      algebraMap ℂ (D (translate m r)) r :=
  AdjoinRoot.liftAlgHom_root ..

/-- Substitute the old root minus `r` in the translated quotient. -/
def untranslateHom (m : ℂ[X]) (r : ℂ) : D (translate m r) →ₐ[ℂ] D m :=
  AdjoinRoot.liftAlgHom (translate m r) (Algebra.ofId ℂ _)
    (AdjoinRoot.root m - algebraMap ℂ (D m) r)
    (show aeval (AdjoinRoot.root m - algebraMap ℂ (D m) r)
      (m.comp (X + C r)) = 0 from by
        simpa only [aeval_comp, map_add, aeval_X, aeval_C, sub_add_cancel] using
          (show aeval (AdjoinRoot.root m) m = 0 from AdjoinRoot.eval₂_root m))

@[simp] theorem untranslateHom_root (m : ℂ[X]) (r : ℂ) :
    untranslateHom m r (AdjoinRoot.root (translate m r)) =
      AdjoinRoot.root m - algebraMap ℂ (D m) r :=
  AdjoinRoot.liftAlgHom_root ..

/-- Scalar recentering as an equivalence of the actual quotient algebras. -/
def translateEquiv (m : ℂ[X]) (r : ℂ) : D m ≃ₐ[ℂ] D (translate m r) :=
  AlgEquiv.ofAlgHom (translateHom m r) (untranslateHom m r)
    (AdjoinRoot.algHom_ext (by
      simp only [AlgHom.comp_apply, untranslateHom_root, map_sub, translateHom_root,
        AlgHom.commutes, AlgHom.id_apply, add_sub_cancel_right]))
    (AdjoinRoot.algHom_ext (by
      simp only [AlgHom.comp_apply, translateHom_root, map_add, untranslateHom_root,
        AlgHom.commutes, AlgHom.id_apply, sub_add_cancel]))

@[simp] theorem translateEquiv_root (m : ℂ[X]) (r : ℂ) :
    translateEquiv m r (AdjoinRoot.root m) = AdjoinRoot.root (translate m r) +
      algebraMap ℂ (D (translate m r)) r :=
  translateHom_root m r

@[simp] theorem translateEquiv_symm_root (m : ℂ[X]) (r : ℂ) :
    (translateEquiv m r).symm (AdjoinRoot.root (translate m r)) =
      AdjoinRoot.root m - algebraMap ℂ (D m) r :=
  untranslateHom_root m r

/-- Substitution on polynomial classes, before reducing representatives. -/
theorem translateEquiv_mk (m p : ℂ[X]) (r : ℂ) :
    translateEquiv m r (AdjoinRoot.mk m p) =
      AdjoinRoot.mk (translate m r) (p.comp (X + C r)) := by
  change aeval (AdjoinRoot.root (translate m r) +
    algebraMap ℂ (D (translate m r)) r) p = _
  conv_rhs => rw [← AdjoinRoot.aeval_eq, aeval_comp, map_add, aeval_X, aeval_C]

/-- Translation of the reduced representative requires no further reduction. -/
theorem representative_translate (m : ℂ[X]) (hm : m.Monic)
    (hd : m.natDegree = 4) (r : ℂ) (w : D m) :
    representative (translate m r) (translate_monic m hm r) (translateEquiv m r w) =
      (representative m hm w).comp (X + C r) := by
  calc
    _ = representative (translate m r) (translate_monic m hm r)
        (translateEquiv m r (AdjoinRoot.mk m (representative m hm w))) :=
      congrArg (fun v ↦ representative (translate m r) (translate_monic m hm r)
        (translateEquiv m r v)) (mk_representative m hm w).symm
    _ = representative (translate m r) (translate_monic m hm r)
        (AdjoinRoot.mk (translate m r) ((representative m hm w).comp (X + C r))) :=
      congrArg (representative (translate m r) (translate_monic m hm r))
        (translateEquiv_mk m (representative m hm w) r)
    _ = _ := (modByMonic_eq_self_iff (translate_monic m hm r)
      (p := (representative m hm w).comp (X + C r))).mpr
      (degree_lt_degree (by
        simpa only [natDegree_comp, natDegree_X_add_C, mul_one,
          translate_quartic m hd r] using representative_natDegree m hm hd w))

/-- Translation preserves any coefficient at or above the original degree. -/
theorem coeff_comp_X_add_C_of_natDegree_le (p : ℂ[X]) (r : ℂ) (k : ℕ)
    (hp : p.natDegree ≤ k) : (p.comp (X + C r)).coeff k = p.coeff k :=
  (lt_or_eq_of_le hp).elim
    (fun hlt ↦ (coeff_eq_zero_of_natDegree_lt (p := p.comp (X + C r))
      (by simpa only [natDegree_comp, natDegree_X_add_C, mul_one] using hlt)).trans
        (coeff_eq_zero_of_natDegree_lt hlt).symm)
    (fun he ↦ by
      have hc := Polynomial.coeff_comp_degree_mul_degree (p := p)
        (q := (X + C r : ℂ[X])) (by simp)
      rw [natDegree_X_add_C r, leadingCoeff_X_add_C r, mul_one, one_pow, mul_one] at hc
      simpa only [← he, coeff_natDegree] using hc)

/-- The Frobenius functional is unchanged by scalar recentering. -/
theorem φ_translate (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (r : ℂ) (w : D m) :
    φ (translate m r) (translate_monic m hm r) (translateEquiv m r w) = φ m hm w :=
  (congrArg (fun p : ℂ[X] ↦ p.coeff 3) (representative_translate m hm hd r w)).trans
    (coeff_comp_X_add_C_of_natDegree_le (representative m hm w) r 3
      (Nat.le_of_lt_succ (representative_natDegree m hm hd w)))

/-- Multiplication by the old root is multiplication by the new root plus `r`. -/
theorem translateEquiv_Lz (m : ℂ[X]) (r : ℂ) (w : D m) :
    translateEquiv m r (Lz m w) = Lz (translate m r) (translateEquiv m r w) +
      r • translateEquiv m r w := by
  simp only [Lz, map_mul, translateEquiv_root, add_mul, Algebra.smul_def]

/-- A vector supported at `r` becomes a vector supported at zero. -/
theorem zero_support (m : ℂ[X]) (r : ℂ) (g : D m) (hg : Lz m g = r • g) :
    Lz (translate m r) (translateEquiv m r g) = 0 := by
  simpa only [translateEquiv_Lz, map_smul, add_eq_right] using
    congrArg (translateEquiv m r) hg

/-- The full Frobenius pairing is preserved, as well as its top functional. -/
theorem pairing_translate (m : ℂ[X]) (hm : m.Monic) (hd : m.natDegree = 4)
    (r : ℂ) (a b : D m) :
    pairing (translate m r) (translate_monic m hm r)
      (translateEquiv m r a) (translateEquiv m r b) = pairing m hm a b := by
  simpa only [pairing, ← map_mul] using φ_translate m hm hd r (a * b)

theorem translate_eval_zero (m : ℂ[X]) (r : ℂ) :
    (translate m r).eval 0 = m.eval r := by
  simp only [translate, eval_comp, eval_add, eval_X, eval_C, zero_add]

/-- The supporting factor supplies the zero-root hypothesis in the new chart. -/
theorem translate_eval_zero_of_dvd (m : ℂ[X]) (r : ℂ) (hr : X - C r ∣ m) :
    (translate m r).eval 0 = 0 :=
  (translate_eval_zero m r).trans (dvd_iff_isRoot.mp hr)

end Maxrank444.C3SupportTranslate
