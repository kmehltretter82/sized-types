import Solutions.LaarakkerOttenVanDenBerg2026.Encodings.SizedTerminal
import Solutions.LaarakkerOttenVanDenBerg2026.Encodings.Restriction

/-! Arrows into a universal type correspond to uniform families of arrows.
Both composites compute strictly by eta. -/
namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ Λ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) {A B : T.Family Γ} {A' B' : T.Family Δ}
    {X Y : T.univ.Code Γ} {X' Y' : T.univ.Code Δ}
open Parametricity

abbrev down (f : C.Tm Γ (T.hom X (T.all.code A))) :=
  T.all.arrowAtSize T.allSubstitution T.functions f
abbrev up (f : C.Tm _ (T.hom (T.fixSize X) A)) :=
  T.all.arrowFromSize T.allSubstitution T.functions f
abbrev observe (f : C.Tm Γ (T.hom X (T.all.code A))) :=
  T.look A (@C.fst Γ (T.univ.el X)) (T.plug f)

theorem obs_pull (f : C.Tm Γ (T.hom X (T.all.code A))) :
    Pull (interchange T.size X) (T.observe f) (T.plug (T.down f)) :=
  let π := @C.fst Γ (T.univ.el X)
  let s := interchange T.size X
  let e := (congrArg (fun Z ↦ C.tySub Z s) (T.univ.el_sub A (T.size.lift π)).symm).trans
    ((C.tySub_comp _ _ _).trans (congrArg (C.tySub _) (interchangeSizeMap_interchange T.size X)))
  let b := C.castTm e (C.tmSub (T.observe f) s)
  ⟨e, (C.castTm_heq e _).symm.trans (heq_of_eq (T.functions.generic_beta b).symm)⟩

theorem up_pull (g : C.Tm _ (T.hom (T.fixSize X) A)) :
    Pull (interchangeInverse T.size X) (T.plug g) (T.observe (T.up g)) :=
  let π := @C.fst Γ (T.univ.el X)
  let s := interchangeInverse T.size X
  let e := (C.tySub_comp (T.univ.el A) C.fst s).trans
    ((congrArg (C.tySub _) (interchangeInverse_fst T.size X)).trans (T.univ.el_sub A (T.size.lift π)))
  let a := C.castTm e (C.tmSub (T.plug g) s)
  let b := C.castTm (T.allTy_sub A π).symm (T.all.lam a)
  have he : T.plug (T.up g) = b := T.functions.generic_beta b
  have k : C.castTm (T.allTy_sub A π) (T.plug (T.up g)) = T.all.lam a :=
    eq_of_heq ((C.castTm_heq _ _).trans ((heq_of_eq he).trans (C.castTm_heq _ _)))
  ⟨e, (C.castTm_heq e _).symm.trans (heq_of_eq
    ((congrArg T.all.unlam k).trans (T.all.beta a)).symm)⟩

theorem down_up (g : C.Tm _ (T.hom (T.fixSize X) A)) : T.down (T.up g) = g :=
  FunctionTypes.ext (((T.up_pull g).comp (T.obs_pull (T.up g))).changeSub
    (inverse_interchange T.size X)).atId.symm

theorem up_down (f : C.Tm Γ (T.hom X (T.all.code A))) : T.up (T.down f) = f :=
  FunctionTypes.ext (T.look_injective A _ (((T.obs_pull f).comp (T.up_pull (T.down f))).changeSub
    (interchange_inverse T.size X)).atId.symm)

theorem down_inj {f g : C.Tm Γ (T.hom X (T.all.code A))} (e : T.down f = T.down g) : f = g :=
  (T.up_down f).symm.trans ((congrArg T.up e).trans (T.up_down g))

theorem observe_sub (ex : T.univ.sub X σ = X') (ea : T.univ.sub A (T.size.lift σ) = A')
    {f : C.Tm Γ (T.hom X (T.all.code A))} {f' : C.Tm Δ (T.hom X' (T.all.code A'))}
    (h : Pull σ f f') : Pull (T.size.lift (T.univ.liftElAs σ X X' ex)) (T.observe f) (T.observe f') :=
  let π := @C.fst Γ (T.univ.el X)
  let ρ := @C.fst Δ (T.univ.el X')
  have hp := T.univ.liftElAs_fst σ X X' ex
  have he := family_triangle (ρ := π) hp
    ((congrArg (T.univ.sub A) (T.size.lift_comp σ ρ).symm).trans
      ((T.univ.sub_comp _ _ _).symm.trans (congrArg (fun U ↦ T.univ.sub U (T.size.lift ρ)) ea)))
  have hf := (Pull.fn f π).unComp hp (h.comp (Pull.fn f' ρ))
  have hk := hf.app (Pull.liftElVar ex)
    ((C.tySub_comp _ _ _).trans ((congrArg (C.tySub _) hp).trans
      ((C.tySub_comp _ _ _).symm.trans (congrArg (fun U ↦ C.tySub U ρ) (Universe.decode (T.all_sub ea))))))
  T.all_natural he _ _ ((hk.castL (T.allTy_sub A π)).castR (T.allTy_sub A' ρ))


theorem down_sub (ex : T.univ.sub X σ = X') (ea : T.univ.sub A (T.size.lift σ) = A')
    {f : C.Tm Γ (T.hom X (T.all.code A))} {f' : C.Tm Δ (T.hom X' (T.all.code A'))}
    (h : Pull σ f f') : Pull (T.size.lift σ) (T.down f) (T.down f') :=
  match X', ex with
  | _, rfl =>
    have k := (T.obs_pull f).unComp (T.interchange_natural X σ)
      ((T.observe_sub rfl ea h).comp (T.obs_pull f'))
    have l := k.changeSub (T.univ.liftElAs_eq_liftAs _ _ _ (T.weaken_size X σ))
    have p := Pull.lam (F := T.functions) (Universe.decode (T.sub_fixed (A := X) rfl))
      (Universe.decode ea) l
    (T.functions.eta _ : T.functions.lam (T.plug (T.down f)) = _) ▸
      (T.functions.eta _ : T.functions.lam (T.plug (T.down f')) = _) ▸ p

def uniformEquiv (X : T.univ.Code Γ) (A : T.Family Γ) :
    C.Tm Γ (T.hom X (T.all.code A)) ≃ C.Tm _ (T.hom (T.fixSize X) A) :=
  ⟨T.down, T.up, T.up_down, T.down_up⟩

theorem up_sub (ex : T.univ.sub X σ = X') (ea : T.univ.sub A (T.size.lift σ) = A')
    {g : C.Tm _ (T.hom (T.fixSize X) A)} {g' : C.Tm _ (T.hom (T.fixSize X') A')}
    (h : Pull (T.size.lift σ) g g') : Pull σ (T.up g) (T.up g') :=
  Pull.inverse (T.uniformEquiv X A) (T.uniformEquiv X' A') (T.hom_sub ex (T.all_sub ea))
    (fun _ _ ↦ T.down_sub ex ea) h

theorem down_post (f : C.Tm Γ (T.hom X (T.all.code A))) (g : C.Tm _ (T.hom A B)) :
    T.down (T.functions.compose (T.allMap g) f) = T.functions.compose g (T.down f) :=
  let π := @C.fst Γ (T.univ.el X)
  let ρ := @C.fst _ (T.univ.el (T.fixSize X))
  have he : T.observe (T.functions.compose (T.allMap g) f) =
      T.functions.app (SmallHom.sub T.univ T.functions g (T.size.lift π)) (T.observe f) :=
    (congrArg (T.look B π) (T.functions.comp_at _ _ π C.snd)).trans (T.all_at g π _)
  have hg := (Pull.small g (T.size.lift π)).unComp (interchangeSizeMap_interchange T.size X)
    (Pull.fn g ρ)
  have h := hg.app (T.obs_pull f) (T.obs_pull (T.functions.compose (T.allMap g) f)).ty
  FunctionTypes.ext (((T.obs_pull (T.functions.compose (T.allMap g) f)).unique
    (he.symm ▸ h)).trans (T.functions.comp_at _ _ ρ C.snd).symm)


theorem apply_lift (u : C.Tm Γ (T.hom X Y)) :
    C.comp (T.applySub u) (T.univ.liftEl (@C.fst Γ (T.size.type Γ)) X) =
    C.comp (T.univ.liftEl (@C.fst Γ (T.size.type Γ)) Y) (T.applySub (T.weaken u)) :=
  let π := @C.fst Γ (T.size.type Γ)
  let ρ := @C.fst _ (T.univ.el (T.fixSize X))
  have p := T.univ.liftEl_fst π X
  have he := (Pull.fn u C.fst).unComp p ((Pull.small u π).comp (Pull.fn (T.weaken u) ρ))
  have hb := he.app (Pull.liftElVar rfl)
    ((C.tySub_comp _ _ _).trans ((congrArg (C.tySub _) p).trans
      ((C.tySub_comp _ _ _).symm.trans (congrArg (fun Z ↦ C.tySub Z ρ) (T.univ.el_sub Y π)))))
  C.sub_ext (by erw [← C.assoc, C.pair_fst, T.univ.liftEl_fst, ← C.assoc C.fst,
      T.univ.liftEl_fst, C.assoc, C.pair_fst])
    (((Pull.var _ (T.plug u)).comp hb).tm.trans
      (((Pull.liftElVar (U := T.univ) (X := Y) (σ := π) rfl).comp
        (Pull.var _ (T.plug (T.weaken u)))).tm.symm))

theorem swap_apply (u : C.Tm Γ (T.hom X Y)) :
    C.comp (interchange T.size Y) (T.applySub (T.weaken u)) =
      C.comp (T.size.lift (T.applySub u)) (interchange T.size X) :=
  T.size.hom_ext (by erw [← C.assoc, interchange_fst, ← C.assoc C.fst,
      T.size.lift_fst, C.assoc, interchange_fst, T.apply_lift])
    (by erw [← T.size.sub_comp, generic_sub_interchange, T.size.sub_comp, C.pair_fst,
      ← T.size.sub_comp, T.size.generic_sub_lift, generic_sub_interchange])

theorem down_pre (f : C.Tm Γ (T.hom Y (T.all.code A))) (u : C.Tm Γ (T.hom X Y)) :
    T.down (T.functions.compose f u) = T.functions.compose (T.down f) (T.weaken u) :=
  let π := @C.fst Γ (T.univ.el X)
  let ρ := @C.fst Γ (T.univ.el Y)
  have he := family_triangle (T := T) (A := A) (ρ := ρ) (C.pair_fst π (T.plug u)) rfl
  have ha := T.all_natural he _ _
    (((T.plug_comp f u).castL (T.allTy_sub A ρ)).castR (T.allTy_sub A π))
  have p := (T.obs_pull f).unComp (T.swap_apply u) (ha.comp (T.obs_pull (T.functions.compose f u)))
  FunctionTypes.ext (p.unique (T.plug_comp (T.down f) (T.weaken u)))

theorem lam_all {a : C.Tm _ (T.univ.el A)} {a' : C.Tm _ (T.univ.el A')}
    (ea : T.univ.sub A (T.size.lift σ) = A') (h : Pull (T.size.lift σ) a a') :
    Pull σ (T.all.lam a) (T.all.lam a') :=
  Pull.inverse _ _ (Universe.decode (T.all_sub ea)) (T.all_natural ea) h

theorem all_value (f : C.Tm _ (T.hom A B)) (x : C.Tm Γ (T.univ.el (T.all.code A))) :
    T.all.unlam (T.functions.app (T.allMap f) x) = T.functions.app f (T.all.unlam x) :=
  let π := @C.fst Γ (T.univ.el (T.all.code A))
  let s := C.termSub x
  have ea := family_triangle (C.termSub_fst x) (T.family_id A)
  have eb := family_triangle (C.termSub_fst x) (T.family_id B)
  have hi := T.all_natural ea _ _ ((Pull.varAt x).castL (T.allTy_sub A π))
  have eq : C.comp (T.size.lift π) (T.size.lift s) = C.id :=
    (T.size.lift_comp π s).trans ((congrArg T.size.lift (C.termSub_fst x)).trans
      (T.size.hom_ext (by rw [T.size.lift_fst, C.id_comp, C.comp_id])
        (by rw [T.size.generic_sub_lift, T.size.sub_id])))
  have hf := (Pull.small f _).unComp eq (Pull.ident _)
  have hp := T.lam_all eb (hf.app hi (Universe.decode eb))
  have he : T.functions.app (T.allMap f) x = T.all.lam (T.functions.app f (T.all.unlam x)) :=
    eq_of_heq ((T.functions.beta _ x).trans (hp.castL (T.allTy_sub B π).symm).tm)
  (congrArg T.all.unlam he).trans (T.all.beta _)

theorem all_inj {x y : C.Tm Γ (T.univ.el (T.all.code A))}
    (e : T.all.unlam x = T.all.unlam y) : x = y :=
  (T.all.eta x).symm.trans ((congrArg T.all.lam e).trans (T.all.eta y))

theorem plug_natural {X Y : T.univ.Code Γ} {X' Y' : T.univ.Code Δ}
    (ex : T.univ.sub X σ = X') (ey : T.univ.sub Y σ = Y')
    {f : C.Tm Γ (T.hom X Y)} {f' : C.Tm Δ (T.hom X' Y')} (hf : Pull σ f f') :
    Pull (T.univ.liftElAs σ X X' ex) (T.plug f) (T.plug f') :=
  let e := T.univ.liftElAs_fst σ X X' ex
  ((Pull.fn f _).unComp e (hf.comp (Pull.fn f' _))).app (Pull.liftElVar ex)
    ((C.tySub_comp _ _ _).trans ((congrArg (C.tySub _) e).trans
      ((C.tySub_comp _ _ _).symm.trans (congrArg (fun Z ↦ C.tySub Z C.fst) (Universe.decode ey)))))
end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
