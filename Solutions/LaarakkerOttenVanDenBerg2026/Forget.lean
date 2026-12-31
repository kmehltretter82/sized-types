import Solutions.LaarakkerOttenVanDenBerg2026.ArrowPaths

/-! # Naturality of the projection from an existential constant family -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) {A B : T.univ.Code Γ}

abbrev fixSize (A : T.univ.Code Γ) := T.univ.sub A (@C.fst Γ (T.size.type Γ))
abbrev weaken (f : C.Tm Γ (T.hom A B)) :=
  SmallHom.sub T.univ T.functions f (@C.fst Γ (T.size.type Γ))
abbrev two (A : T.Family Γ) := ExistentialSizeQuantifier.base A

theorem weakenTy (A : T.univ.Code Γ) {X : C.Ty (C.ext Γ (T.size.type Γ))} :
    C.tySub (T.univ.el (T.fixSize A)) (@C.fst _ X) =
      C.tySub (T.univ.el A) (C.comp C.fst C.fst) :=
  (congrArg (fun V ↦ C.tySub V C.fst) (T.univ.el_sub A C.fst).symm).trans (C.tySub_comp _ _ _)

abbrev value (A : T.univ.Code Γ) :=
  C.castTm (T.weakenTy A (X := T.univ.el (T.fixSize A))) C.snd

theorem forget_natural (f : C.Tm Γ (T.hom A B)) :
    Joined T (T.functions.compose f (forgetSize T A))
      (T.functions.compose (forgetSize T B) (T.ex.map T.functions _ _ (T.weaken f))) := by
  let δ := T.graph (T.weaken f)
  let π := @C.fst _ (T.univ.el (T.fixSize A))
  have h := (Pull.fn f (T.two (T.fixSize A))).unComp (C.comp_id _)
    ((Pull.small f C.fst).comp (Pull.fn (T.weaken f) π))
  have k := h.app ((Pull.ident (T.value A)).ofCastR)
    ((C.tySub_id _).trans (T.weakenTy B).symm)
  have he := (Pull.var C.fst (T.functions.app (T.functions.sub (T.weaken f) π) C.snd)).castL
    (T.weakenTy B)
  have h' := (he.comp (Pull.ident _)).changeSub (C.comp_id _)
  have heq : Pull δ (T.value B)
      (T.functions.app (T.functions.sub f (T.two (T.fixSize A))) (T.value A)) :=
    ⟨by rw [C.tySub_comp, T.graph_base],
      h'.tm.trans (k.tm.symm.trans (C.tmSub_id _))⟩
  exact T.rec_square (T.weaken f) f (T.value A) (T.value B) heq (Joined.of_eq rfl)

theorem sub_fixed {A' : T.univ.Code Δ} (ea : T.univ.sub A σ = A') :
    T.univ.sub (T.fixSize A) (T.size.lift σ) = T.fixSize A' := by
  subst A'; exact T.weaken_size A σ

theorem sub_ex {L : T.Family Γ} {L' : T.Family Δ} (ea : T.univ.sub L (T.size.lift σ) = L') :
    T.univ.sub (T.ex.code L) σ = T.ex.code L' :=
  (T.exSubstitution.code_sub _ _).trans (congrArg T.ex.code ea)

theorem forget_sub {A' : T.univ.Code Δ} (ea : T.univ.sub A σ = A') :
    Pull σ (forgetSize T A) (forgetSize T A') :=
  Pull.ex_rec T.exTermSubstitution (T.sub_fixed ea) ea
    (((Pull.liftElVar (T.sub_fixed ea)).castL (T.weakenTy A)).castR (T.weakenTy A'))

end CoreTheory

theorem Pull.weaken {A B : T.univ.Code Γ} {A' B' : T.univ.Code Δ}
    {f : C.Tm Γ (T.hom A B)} {f' : C.Tm Δ (T.hom A' B')} (h : Pull σ f f') :
    Pull (T.size.lift σ) (T.weaken f) (T.weaken f') :=
  (Pull.small _ _).unComp (T.size.lift_fst σ) (h.comp (Pull.small _ _))

end LaarakkerOttenVanDenBerg2026.V2.Theory
