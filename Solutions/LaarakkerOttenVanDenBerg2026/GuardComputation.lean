import Solutions.LaarakkerOttenVanDenBerg2026.GuardPaths

/-! # Computing the path step on the restricted comparison -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}
namespace CoreTheory
variable (T : CoreTheory C) {X : C.Ty Γ} {G Y : C.Ty (C.ext Γ X)}
    {a b : C.Tm (C.ext Γ X) Y}

abbrev guardInput (X : C.Ty Γ) (G : C.Ty (C.ext Γ X))
    {Y : C.Ty (C.ext Γ X)} (a b : C.Tm _ Y) :=
  T.products.pi X (T.functions.arr G (T.identities.id Y a b))

abbrev guardOutput (X : C.Ty Γ) (G : C.Ty (C.ext Γ X))
    {Y : C.Ty (C.ext Γ X)} (a b : C.Tm _ Y) :=
  T.identities.id _ (T.guardFamily X G a) (T.guardFamily X G b)

theorem input_sub (X : C.Ty Γ) (G : C.Ty (C.ext Γ X))
    {Y : C.Ty (C.ext Γ X)} (a b : C.Tm _ Y) (σ : C.Sub Δ Γ) :
    C.tySub (T.guardInput X G a b) σ =
      T.guardInput (C.tySub X σ) (C.tySub G (C.lift σ X))
        (C.tmSub a (C.lift σ X)) (C.tmSub b (C.lift σ X)) :=
  Pull.piTy _ rfl (arrTy T rfl (T.identities.id_sub _ _ _))

theorem guard_sub (X : C.Ty Γ) (G : C.Ty (C.ext Γ X))
    {Y : C.Ty (C.ext Γ X)} (a : C.Tm _ Y) (σ : C.Sub Δ Γ) :
    Pull σ (T.guardFamily X G a)
      (T.guardFamily (C.tySub X σ) (C.tySub G (C.lift σ X)) (C.tmSub a (C.lift σ X))) :=
  Pull.piLam rfl (Pull.lam rfl rfl ((Pull.sub a (C.lift σ X)).overVar rfl))

theorem output_sub (X : C.Ty Γ) (G : C.Ty (C.ext Γ X))
    {Y : C.Ty (C.ext Γ X)} (a b : C.Tm _ Y) (σ : C.Sub Δ Γ) :
    C.tySub (T.guardOutput X G a b) σ =
      T.guardOutput (C.tySub X σ) (C.tySub G (C.lift σ X))
        (C.tmSub a (C.lift σ X)) (C.tmSub b (C.lift σ X)) :=
  Pull.idTy T.identities (T.guard_sub X G a σ) (T.guard_sub X G b σ)

def guardArrowPath (X : C.Ty Γ) (G : C.Ty (C.ext Γ X))
    {Y : C.Ty (C.ext Γ X)} (a b : C.Tm _ Y) :
    Arr T (T.guardInput X G a b) (T.guardOutput X G a b) :=
  T.functions.lam (C.castTm (T.output_sub X G a b C.fst).symm
    (T.guardPath (C.castTm (T.input_sub X G a b C.fst) C.snd)))

theorem guardArrowPath_beta (u : C.Tm Γ (T.guardInput X G a b)) :
    T.functions.app (T.guardArrowPath X G a b) u = T.guardPath u := by
  let π := @C.fst Γ (T.guardInput X G a b)
  let e := C.tySub_fst_termSub X u
  let δ := C.liftAs (C.termSub u) _ _ e
  have he : C.comp (C.lift π X) δ = C.id := C.liftAs_section (C.termSub_fst u) rfl e
  have ek : C.tySub (C.tySub G (C.lift π X)) δ = G := by rw [C.tySub_comp, he, C.tySub_id]
  have h (v : C.Tm _ Y) := (Pull.sub v _).unComp he (Pull.ident v)
  have hp := Pull.guardPath (T := T) e ek (h a) (h b) ((Pull.varAt u).castL (T.input_sub X G a b π))
  exact eq_of_heq ((T.functions.beta _ u).trans (hp.castL (T.output_sub X G a b π).symm).tm)

variable {U V R : C.Ty Γ} (f : Arr T U V) {l r : C.Tm Γ U} {x y : C.Tm Γ V}
    (p : C.Tm Γ (T.identities.id V x (T.functions.app f l)))
    (q : C.Tm Γ (T.identities.id V y (T.functions.app f r)))
    (v : Arr T R (T.identities.id U l r))

def shiftPath : Arr T R (T.identities.id V x y) :=
  let π := @C.fst Γ R
  let w := T.functions.app (T.functions.sub v π) C.snd
  let d := C.castTm (T.identities.id_sub l r π) w
  let k := T.pathImage (T.functions.sub f π) _ _ d
  let s := C.castTm (Pull.idTy T.identities (Pull.sub x π)
    ((Pull.fn f π).app (Pull.sub l π) rfl)) (C.tmSub p π)
  let t := C.castTm (Pull.idTy T.identities (Pull.sub y π)
    ((Pull.fn f π).app (Pull.sub r π) rfl)) (C.tmSub q π)
  T.functions.lam (C.castTm (T.identities.id_sub x y π).symm
    (T.concat (T.concat s k) (InternalPath.symm T.identities T.identityElimination t)))

theorem shift_beta (u : C.Tm Γ R) :
    T.functions.app (T.shiftPath f p q v) u =
      T.concat (T.concat p (T.pathImage f _ _ (T.functions.app v u)))
        (InternalPath.symm T.identities T.identityElimination q) := by
  let I := T.identities
  let π := @C.fst Γ R
  have wk {M : C.Ty Γ} (a : C.Tm Γ M) := (Pull.sub a π).unComp (C.termSub_fst u) (Pull.ident a)
  have wf {M N : C.Ty Γ} (a : Arr T M N) := (Pull.fn a π).unComp (C.termSub_fst u) (Pull.ident a)
  have d := ((wf v).app (Pull.varAt u) (C.tySub_fst_termSub _ _)).castL (I.id_sub _ _ π)
  have k := Pull.ap_natural T.identitySubstitution (wf f) (wk l) (wk r) (C.tySub_fst_termSub _ _) d
  have hl := (wf f).app (wk l) (C.tySub_fst_termSub _ _)
  have hr := (wf f).app (wk r) (C.tySub_fst_termSub _ _)
  have s := (wk p).castL (Pull.idTy I (Pull.sub x π) ((Pull.fn f π).app (Pull.sub l π) rfl))
  have t := (wk q).castL (Pull.idTy I (Pull.sub y π) ((Pull.fn f π).app (Pull.sub r π) rfl))
  have m := Pull.concat (T := T) (wk x) hl hr s k
  have h := Pull.concat (T := T) (wk x) hr (wk y) m (Pull.reverse T.identitySubstitution (wk y) hr t)
  exact eq_of_heq ((T.functions.beta _ u).trans (h.castL _).tm)

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
