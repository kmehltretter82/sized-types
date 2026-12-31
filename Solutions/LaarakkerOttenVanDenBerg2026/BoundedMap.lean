import Solutions.LaarakkerOttenVanDenBerg2026.Forget

/-! # The map forgetting an existential bound -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) (A : T.Family Γ)
abbrev dropBound := Parametricity.boundedToExists T.size T.functions T.small T.ex A
abbrev payloadMap := T.small.forgetFirst T.functions T.size.boundCode (T.univ.sub A T.size.inner)
abbrev payloadBase := @C.fst _ (T.univ.el (T.under A))
abbrev innerBase := C.comp T.size.inner (T.payloadBase A)

theorem payloadTy : C.tySub (T.univ.el (T.univ.sub A T.size.inner)) (T.payloadBase A) =
    C.tySub (T.univ.el A) (T.innerBase A) :=
  (congrArg (fun V ↦ C.tySub V (T.payloadBase A)) (T.univ.el_sub A T.size.inner).symm).trans
    (C.tySub_comp _ _ _)

abbrev payload := C.castTm (T.payloadTy A)
  (T.functions.app (T.functions.sub (T.payloadMap A) (T.payloadBase A)) C.snd)

theorem inner_eq : C.comp C.fst (T.innerBase A) =
    C.comp (@C.fst Γ (T.size.type Γ)) (T.two (T.under A)) := by
  rw [innerBase, ← C.assoc, T.size.inner_fst, C.assoc]

theorem outputTy : C.tySub (T.univ.el (T.ex.code A)) (C.comp C.fst (T.innerBase A)) =
    C.tySub (T.univ.el (T.fixSize (T.ex.code A))) (T.two (T.under A)) := by
  rw [T.inner_eq, ← C.tySub_comp]
  exact congrArg (fun X ↦ C.tySub X _) (T.univ.el_sub _ _)

abbrev output := C.castTm (T.outputTy A) (T.ex.pairAt A (T.innerBase A) (T.payload A))

theorem drop_sub {A' : T.Family Δ} (e : T.univ.sub A (T.size.lift σ) = A') :
    Pull (T.size.lift σ) (T.dropBound A) (T.dropBound A') := by
  let δ := T.univ.liftElAs _ _ _ (T.subUnder e)
  have he : C.comp (T.innerBase A) δ = C.comp (T.size.lift σ) (T.innerBase A') := by
    unfold innerBase payloadBase
    rw [C.assoc, T.univ.liftElAs_fst, ← C.assoc, T.size.inner_lift, C.assoc]
  have hv := Pull.liftElVar (T.subUnder e)
  have hf := Pull.forget (T.size.boundCode_sub T.sizeSubstitution σ) (T.subInner e) (T := T)
  have hp := (Pull.fn (T.payloadMap A) (T.payloadBase A)).unComp
    (T.univ.liftElAs_fst _ _ _ (T.subUnder e)) (hf.comp (Pull.fn _ _))
  have hk : C.tySub (C.tySub (T.univ.el (T.univ.sub A T.size.inner)) (T.payloadBase A)) δ =
      C.tySub (T.univ.el (T.univ.sub A' T.size.inner)) (T.payloadBase A') := by
    rw [C.tySub_comp, T.univ.liftElAs_fst, ← C.tySub_comp, Universe.decode (T.subInner e)]
  have hu := ((hp.app hv hk).castL (T.payloadTy A)).castR (T.payloadTy A')
  have ho := Pull.ex_pairAt T.exTermSubstitution e he hu
  exact Pull.ex_rec T.exTermSubstitution (T.subUnder e) (T.sub_fixed (T.sub_ex e))
    ((ho.castL (T.outputTy A)).castR (T.outputTy A'))

variable {A} {B : T.Family Γ}

theorem payload_natural (f : C.Tm _ (T.hom A B)) :
    Pull (T.graph (T.underMap f)) (T.payload B)
      (T.functions.app (T.functions.sub f (T.innerBase A)) (T.payload A)) := by
  let π := T.payloadBase A
  let g := T.underMap f
  let x := T.functions.app (T.functions.sub g π) C.snd
  let δ := T.graph g
  have he : C.comp (T.innerBase B) δ = T.innerBase A := by
    dsimp only [δ, graph, innerBase, payloadBase]
    rw [C.assoc, C.pair_fst]
  have hv := Pull.app_sub (T.payloadMap B) (C.pair_fst π x) (Pull.var π x)
  let u := SmallHom.sub T.univ T.functions f T.size.inner
  have e : T.functions.app (T.functions.sub (T.payloadMap B) π) x =
      T.functions.app (T.functions.sub u π)
        (T.functions.app (T.functions.sub (T.payloadMap A) π) C.snd) := by
    unfold x g underMap payloadMap
    rw [← T.coords_eta T.size.boundCode (T.univ.sub A T.size.inner) π C.snd,
      T.product_at, T.forget_at, T.forget_at]
  rw [e] at hv
  have hu := (Pull.fn f (T.innerBase A)).unComp (C.comp_id _) ((Pull.small f _).comp (Pull.fn u π))
  have hy := hu.app (Pull.ident (T.payload A)).ofCastR
    ((C.tySub_id _).trans (show C.tySub (T.univ.el (T.univ.sub B T.size.inner)) π = C.tySub (T.univ.el B) (T.innerBase A) from (congrArg (fun V ↦ C.tySub V π) (T.univ.el_sub B T.size.inner).symm).trans (C.tySub_comp _ _ _)).symm)
  exact ⟨(C.tySub_comp _ _ _).trans (congrArg (C.tySub _) he),
    (hv.castL (T.payloadTy B)).tm.trans (hy.tm.symm.trans (C.tmSub_id _))⟩

theorem drop_natural (f : C.Tm _ (T.hom A B)) :
    Joined T (T.functions.compose (T.weaken (T.ex.map T.functions A B f)) (T.dropBound A))
      (T.functions.compose (T.dropBound B) (T.diaMap f)) := by
  let δ := T.graph (T.underMap f)
  let m := T.ex.map T.functions A B f
  let z := T.functions.app (T.functions.sub f (T.innerBase A)) (T.payload A)
  have he : C.comp (T.innerBase B) δ = T.innerBase A := by
    dsimp only [δ, graph, innerBase, payloadBase]
    rw [C.assoc, C.pair_fst]
  have hv := (T.ex.pairAt_natural he (T.payload_natural f)).castL (T.outputTy B)
  have hm := (Pull.fn m _).unComp
    ((C.comp_id _).trans (T.inner_eq A))
    ((Pull.small m C.fst).comp (Pull.fn (T.weaken m) (T.two (T.under A))))
  have hp := hm.app ((Pull.ident (T.ex.pairAt A (T.innerBase A) (T.payload A))).castR (T.outputTy A))
    ((C.tySub_id _).trans (show C.tySub (T.univ.el (T.ex.code B)) (C.comp C.fst (T.innerBase A)) =
      C.tySub (T.univ.el (T.fixSize (T.ex.code B))) (T.two (T.under A)) from by
        rw [T.inner_eq, ← C.tySub_comp]
        exact congrArg (fun X ↦ C.tySub X _) (T.univ.el_sub _ _)))
  dsimp only [m] at hp
  rw [T.ex.map_at] at hp
  have hw := (hv.comp hp).changeSub (C.comp_id _)
  exact T.rec_square (T.underMap f) _ (T.output A) (T.output B) hw (Joined.of_eq rfl)

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
