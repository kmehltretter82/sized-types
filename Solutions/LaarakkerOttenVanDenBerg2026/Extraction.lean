import Solutions.LaarakkerOttenVanDenBerg2026.BoundedMap

/-! # Naturality and substitution of the extraction map of Lemma 8 -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) {A B D : T.univ.Code Γ}

theorem weaken_comp (g : C.Tm Γ (T.hom B D)) (f : C.Tm Γ (T.hom A B)) :
    T.weaken (T.functions.compose g f) = T.functions.compose (T.weaken g) (T.weaken f) :=
  (Pull.small _ _).unique ((Pull.small g _).compose (Pull.small f _)
    (T.univ.el_sub _ _) (T.univ.el_sub _ _) (T.univ.el_sub _ _))

theorem extract_natural (f : C.Tm Γ (T.hom A B)) :
    Joined T (T.functions.compose (T.weaken f) (extract T A))
      (T.functions.compose (extract T B) (T.diaMap (T.weaken f))) := by
  have hp := T.forget_natural f
  have h := hp.reindex (Pull.small _ (@C.fst Γ (T.size.type Γ))) (Pull.small _ _)
  change Joined T (T.weaken _) (T.weaken _) at h
  rw [T.weaken_comp, T.weaken_comp] at h
  have h1 := h.pre (T.dropBound (T.fixSize A))
  rw [T.functions.assoc, T.functions.assoc] at h1
  have h2 := (T.drop_natural (T.weaken f)).post (T.weaken (forgetSize T B))
  exact h1.trans (h2.trans (Joined.of_eq (T.functions.assoc _ _ _).symm))

theorem extract_pull {A' : T.univ.Code Δ} (e : T.univ.sub A σ = A') :
    Pull (T.size.lift σ) (extract T A) (extract T A') :=
  (T.forget_sub e).weaken.compose (T.drop_sub _ (T.sub_fixed e))
    (Universe.decode (T.subDia (T.sub_fixed e)))
    (Universe.decode (T.sub_fixed (T.sub_ex (T.sub_fixed e)))) (Universe.decode (T.sub_fixed e))

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
