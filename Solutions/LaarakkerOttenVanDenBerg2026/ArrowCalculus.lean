import Definitions.Def_LaarakkerOttenVanDenBerg2026_EncodingRevision2
import Solutions.LaarakkerOttenVanDenBerg2026.UniversalPath

/-! # Contextual arrow calculations for the sized algebra constructions -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ}
    {X Y Z : C.Ty Γ} {X' Y' Z' : C.Ty Δ}
    {F : FunctionTypes C} {P : DependentProducts C}
    {f : C.Tm Γ (F.arr X Y)} {g : C.Tm Γ (F.arr Y Z)}
    {f' : C.Tm Δ (F.arr X' Y')} {g' : C.Tm Δ (F.arr Y' Z')}

theorem Universe.decode {U : Universe C} {A : U.Code Γ} {A' : U.Code Δ}
    (e : U.sub A σ = A') : C.tySub (U.el A) σ = U.el A' :=
  (U.el_sub A σ).trans (congrArg U.el e)

namespace Pull

theorem atId {a b : C.Tm Γ X} (h : Pull C.id a b) : a = b := (ident a).unique h

theorem changeSub {a : C.Tm Γ X} {b : C.Tm Δ X'} {τ : C.Sub Δ Γ}
    (h : Pull σ a b) (e : σ = τ) : Pull τ a b := e ▸ h

theorem ofCastL {a : C.Tm Γ X} {b : C.Tm Δ X'} {e : X = Y}
    (h : Pull σ (C.castTm e a) b) : Pull σ a b := by cases e; exact h

theorem ofCastR {a : C.Tm Γ X} {b : C.Tm Δ X'} {e : X' = Y'}
    (h : Pull σ a (C.castTm e b)) : Pull σ a b := by cases e; exact h

theorem lam {a : C.Tm (C.ext Γ X) (C.tySub Y C.fst)}
    {a' : C.Tm (C.ext Δ X') (C.tySub Y' C.fst)}
    (ex : C.tySub X σ = X') (ey : C.tySub Y σ = Y')
    (h : Pull (C.liftAs σ X X' ex) a a') : Pull σ (F.lam a) (F.lam a') := by
  subst X' Y'
  exact ⟨F.arr_sub _ _ _, (F.sub_heq _ _).symm.trans (heq_of_eq (F.lam_sub _ _ _ h.tm))⟩

theorem identity (F : FunctionTypes C) (ex : C.tySub X σ = X') :
    Pull σ (F.identity X) (F.identity X') := lam ex ex (liftVar ex)

theorem compose (hg : Pull σ g g') (hf : Pull σ f f')
    (ex : C.tySub X σ = X') (ey : C.tySub Y σ = Y') (ez : C.tySub Z σ = Z') :
    Pull σ (F.compose g f) (F.compose g' f') :=
  lam ex ez ((hg.liftFn ex).app ((hf.liftFn ex).app (liftVar ex) (lifted ex ey)) (lifted ex ez))

theorem beta {a : C.Tm (C.ext Γ X) (C.tySub Y C.fst)}
    (h : Pull σ (F.lam a) f') (ex : C.tySub X σ = X') (ey : C.tySub Y σ = Y')
    (x : C.Tm Δ X') : Pull (extend σ ex x) a (F.app f' x) := by
  subst X' Y'
  have e := (fn (F.lam a) σ).unique h
  subst f'
  exact ⟨C.tySub_fst_pair _ _ _ _, (F.beta_sub a σ x).symm⟩

theorem evalSub
    (F : FunctionTypes C) (z : C.Tm (C.ext Γ X) (C.tySub Y C.fst))
    (x : C.Tm Δ (C.tySub X σ)) :
    Pull (C.pair σ x) z (F.app (F.sub (F.lam z) σ) x) :=
  ⟨C.tySub_fst_pair _ _ _ _, (F.beta_sub z σ x).symm⟩

end Pull

namespace FunctionTypes
variable (F : FunctionTypes C)

theorem id_at (σ : C.Sub Δ Γ) (x : C.Tm Δ (C.tySub X σ)) :
    F.app (F.sub (F.identity X) σ) x = x :=
  (Pull.evalSub F C.snd x).unique (Pull.var σ x)

theorem comp_at (g : C.Tm Γ (F.arr Y Z)) (f : C.Tm Γ (F.arr X Y))
    (σ : C.Sub Δ Γ) (x : C.Tm Δ (C.tySub X σ)) :
    F.app (F.sub (F.compose g f) σ) x = F.app (F.sub g σ) (F.app (F.sub f σ) x) :=
  (Pull.evalSub F _ x).unique ((Pull.app_sub g (C.pair_fst _ _)
    (Pull.app_sub f (C.pair_fst _ _) (Pull.var σ x))))

end FunctionTypes

/-- Existence of an internal path, with no external reflection principle. -/
def Joined (T : CoreTheory C) {Γ : C.Ctx} {X : C.Ty Γ} (x y : C.Tm Γ X) : Prop :=
  Nonempty (C.Tm Γ (T.identities.id X x y))

namespace Joined
variable {T : CoreTheory C} {a b c : C.Tm Γ X}

theorem of_eq (h : a = b) : Joined T a b := by subst b; exact ⟨T.identities.refl a⟩

theorem symm (h : Joined T a b) : Joined T b a :=
  h.elim fun p ↦ ⟨InternalPath.symm T.identities T.identityElimination p⟩

theorem trans (h : Joined T a b) (k : Joined T b c) : Joined T a c := by
  obtain ⟨p⟩ := h
  obtain ⟨q⟩ := k
  exact ⟨C.castTm (T.identities.basedPath_sub a c)
    (InternalPath.transport T.identities T.identityElimination (T.identities.basedPath a) q
      (C.castTm (T.identities.basedPath_sub a b).symm p))⟩

theorem reindex {a' b' : C.Tm Δ X'} (h : Joined T a b)
    (ha : Pull σ a a') (hb : Pull σ b b') : Joined T a' b' :=
  h.elim fun p ↦ ⟨C.castTm (Pull.idTy T.identities ha hb) (C.tmSub p σ)⟩

theorem cast (h : Joined T a b) (e : X = Y) : Joined T (C.castTm e a) (C.castTm e b) := by
  cases e; exact h

theorem ap (h : Joined T a b) (f : C.Tm Γ (T.functions.arr X Y)) :
    Joined T (T.functions.app f a) (T.functions.app f b) :=
  h.elim fun p ↦ ⟨InternalPath.ap T.functions T.identities T.identityElimination f p⟩

theorem through (h : Joined T a b) {u v : C.Tm Γ Y}
    {d : C.Tm (C.ext Γ X) (C.tySub Y C.fst)}
    (hu : Pull (C.termSub a) d u) (hv : Pull (C.termSub b) d v) : Joined T u v := by
  have hp := h.ap (T.functions.lam d)
  rw [eq_of_heq ((T.functions.beta d a).trans hu.tm),
    eq_of_heq ((T.functions.beta d b).trans hv.tm)] at hp
  exact hp

theorem funext {f g : C.Tm Γ (T.functions.arr X Y)}
    (h : Joined T (T.functions.app (T.functions.sub f C.fst) C.snd)
      (T.functions.app (T.functions.sub g C.fst) C.snd)) : Joined T f g := by
  obtain ⟨p⟩ := h
  have e (u : C.Tm Γ (T.functions.arr X Y)) :
      T.products.unlam (C.castTm (T.functionProducts.arr_eq X Y) u) =
        T.functions.app (T.functions.sub u C.fst) C.snd := by
    have hu := (C.castTm_heq (T.functionProducts.arr_eq X Y) u).trans
      ((heq_of_eq (T.functions.eta u).symm).trans (T.functionProducts.lam_eq _))
    exact (congrArg T.products.unlam (eq_of_heq hu)).trans (T.products.beta _)
  apply T.restore_path (T.functionProducts.arr_eq X Y)
  refine ⟨T.funext.funextApply (T.products.lam ?_)⟩
  rw [e, e]
  exact p

theorem on_generators {f g : C.Tm Γ (T.functions.arr X Y)} {x : C.Tm Δ (C.tySub X σ)}
    (h : T.Extends (C.pair σ x)) (sy : T.Small Y)
    (k : Joined T (T.functions.app (T.functions.sub f σ) x)
      (T.functions.app (T.functions.sub g σ) x)) : Joined T f g := by
  obtain ⟨p⟩ := k
  have u := Pull.app_sub f (C.pair_fst _ _) (Pull.var σ x)
  have v := Pull.app_sub g (C.pair_fst _ _) (Pull.var σ x)
  obtain ⟨w, _⟩ := h ((sy.sub C.fst).path _ _) (Pull.idTy T.identities u v) p
  exact funext ⟨w⟩

theorem all {A : T.univ.Code (C.ext Γ (T.size.type Γ))}
    {a b : C.Tm Γ (T.univ.el (T.all.code A))}
    (h : Joined T (T.all.unlam a) (T.all.unlam b)) : Joined T a b :=
  h.elim (T.all_ext A a b)

end Joined
end LaarakkerOttenVanDenBerg2026.V2.Theory
