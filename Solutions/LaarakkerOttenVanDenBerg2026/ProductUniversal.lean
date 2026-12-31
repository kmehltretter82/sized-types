import Solutions.LaarakkerOttenVanDenBerg2026.Naturality
import Solutions.LaarakkerOttenVanDenBerg2026.Equivalence

/-! # Proposition 2, the dependent product and universal size quantifier -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ : C.Ctx}

namespace FunctionTypes
variable (F : FunctionTypes C) {X Y : C.Ty Γ}

/-- Apply an abstraction after any change of context. -/
theorem beta_sub (b : C.Tm (C.ext Γ X) (C.tySub Y C.fst))
    (σ : C.Sub Δ Γ) (a : C.Tm Δ (C.tySub X σ)) :
    HEq (F.app (F.sub (F.lam b) σ) a) (C.tmSub b (C.pair σ a)) := by
  have e : C.tySub (C.tySub Y C.fst) (C.lift σ X) = C.tySub (C.tySub Y σ) C.fst := by
    rw [C.tySub_comp, C.lift_fst, C.tySub_comp]
  let b' := C.castTm e (C.tmSub b (C.lift σ X))
  have hb : HEq (C.tmSub b (C.lift σ X)) b' := (C.castTm_heq e _).symm
  have hl : F.sub (F.lam b) σ = F.lam b' := F.lam_sub b σ b' hb
  rw [hl]
  have hc := C.tmSub_comp b (C.lift σ X) (C.termSub a)
  rw [C.lift_termSub] at hc
  exact (F.beta b' a).trans ((C.tmSub_heq e.symm hb.symm _).trans hc)

end FunctionTypes

namespace CoreTheory
open InternalEquivalence Parametricity
variable (T : CoreTheory C) (A : T.univ.Code Γ)
    (B : T.univ.Code (C.ext (C.ext Γ (T.univ.el A))
      (T.size.type (C.ext Γ (T.univ.el A)))))

theorem piAllToAllPi_app (σ : C.Sub Δ Γ) (a : C.Tm Δ (C.tySub (T.piAll A B) σ)) :
    T.functions.app (T.functions.sub (T.piAllToAllPi A B) σ) a = T.interchangeAt A B σ a :=
  eq_of_heq ((T.functions.beta_sub _ σ a).trans
    (T.interchangeAt_natural A B (C.pair_fst _ _) _ _ (Pull.var σ a)).tm)

theorem allPiToPiAll_app (σ : C.Sub Δ Γ) (a : C.Tm Δ (C.tySub (T.allPi A B) σ)) :
    T.functions.app (T.functions.sub (T.allPiToPiAll A B) σ) a =
      (T.interchangeAt A B σ).symm a := by
  have hx := C.tySub_fst_pair (T.allPi A B) (T.piAll A B) σ a
  have h := Pull.inverse _ _ hx (T.interchangeAt_natural A B (C.pair_fst σ a)) (Pull.var σ a)
  exact eq_of_heq ((T.functions.beta_sub _ σ a).trans h.tm)

theorem product_universal :
    T.HasTypeEquivalence (T.piAll A B) (T.allPi A B) := by
  refine ⟨ofStrict (f := T.piAllToAllPi A B) (g := T.allPiToPiAll A B)
    T.products T.sums T.identitySubstitution ?_ ?_⟩
  · unfold Cancels
    rw [T.piAllToAllPi_app, T.allPiToPiAll_app, Equiv.symm_apply_apply]
  · unfold Cancels
    rw [T.allPiToPiAll_app, T.piAllToAllPi_app, Equiv.apply_symm_apply]

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
