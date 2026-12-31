import Solutions.LaarakkerOttenVanDenBerg2026.SplitPath

/-! # The square witness is a retract of a pointwise fold equation -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) {X Y : C.Ty Γ}

theorem id_code_pull {A : T.univ.Code Γ} {A' : T.univ.Code Δ}
    {x y : C.Tm Γ (T.univ.el A)} {x' y' : C.Tm Δ (T.univ.el A')}
    (e : T.univ.sub A σ = A') (hx : Pull σ x x') (hy : Pull σ y y') :
    Pull σ (T.small.id A x y) (T.small.id A' x' y') := by
  subst A'
  apply Pull.code
  rw [T.smallSubstitution.id_sub]
  exact congrArg₂ (T.small.id _) (((Pull.sub x σ).castR _).unique hx)
    (((Pull.sub y σ).castR _).unique hy)

theorem shift_path (sm : T.Small X) {x y : C.Tm Γ X} (p : Joined T x y) (z : C.Tm Γ X) :
    T.Retract (T.identities.id X x z) (T.identities.id X y z) := by
  obtain ⟨A,rfl⟩ := sm
  let π := @C.fst Γ (T.univ.el A)
  let d := T.small.id (T.univ.sub A π) (C.castTm (T.univ.el_sub A π) C.snd)
    (C.castTm (T.univ.el_sub A π) (C.tmSub z π))
  have aux (w : C.Tm Γ (T.univ.el A)) : Pull (C.termSub w)
      (C.castTm (T.univ.type_sub π).symm d) (T.small.id A w z) := by
    have e : T.univ.sub (T.univ.sub A π) (C.termSub w) = A := by
      rw [T.univ.sub_comp, C.termSub_fst, T.univ.sub_id]
    exact (T.id_code_pull e ((Pull.varAt w).castL _) (((Pull.sub z π).unComp
      (C.termSub_fst w) (Pull.ident z)).castL _)).castL _
  obtain ⟨q⟩ := p.through (aux x) (aux y)
  rw [← T.small.el_id A x z, ← T.small.el_id A y z]
  exact ⟨_, _, (T.decode_inverse q).1⟩

theorem pointwise_retract {M : C.Ty (C.ext Γ X)} (f g : C.Tm Γ (T.products.pi X M)) :
    T.Retract (T.identities.id _ f g) (T.products.homotopyType T.identities f g) := by
  let k := InternalPath.happly T.products T.identities T.identityElimination T.functions f g
  let w := T.funext.isEquiv_happly f g
  have r := T.inverse_sub (f := k) w (C.tySub_id _) (C.tySub_id _)
    (Pull.ident _) (Pull.ident _)
  exact ⟨_, _, r.1⟩

variable {A B D : T.Family Γ}

theorem expand_split : T.SplitMono (T.expandHom A B) := by
  let π := @C.fst Γ (T.shom A B)
  let h := C.castTm (T.sizedTy A B π) C.snd
  refine ⟨T.contractHom A B, Joined.of_eq ?_⟩
  apply FunctionTypes.ext
  rw [T.functions.comp_at, T.functions.id_at]
  unfold expandHom
  rw [T.functions.generic_beta]
  let a := C.castTm (T.wideTy A B π).symm (T.widen h)
  let ρ := @C.fst Γ (T.wide A B)
  have he (L : T.Family Γ) := family_triangle (ρ := ρ) (C.pair_fst π a)
    (show T.univ.sub L (T.size.lift π) = _ from rfl)
  have hp := ((Pull.var π a).castL (T.wideTy A B ρ)).ofCastR
  have hu := T.narrow_pull (he A) (he B) hp
  rw [T.narrow_widen] at hu
  exact (Pull.evalSub T.functions _ a).unique ((hu.castL (T.sizedTy A B ρ).symm).ofCastR)

def precompose (B : T.Family Γ) (u : C.Tm _ (T.hom D A)) :
    Arr T (T.shom A B) (T.shom D B) :=
  let π := @C.fst Γ (T.shom A B)
  T.functions.lam (T.functions.app
    (T.functions.app (subBinary T (sizedComposition T D A B) π) C.snd)
    (C.tmSub (T.absorb u) π))

theorem pre_app {A' B' D' : T.Family Δ} (ea : T.univ.sub A (T.size.lift σ) = A')
    (eb : T.univ.sub B (T.size.lift σ) = B') (ed : T.univ.sub D (T.size.lift σ) = D')
    {u : C.Tm _ (T.hom D A)} {u' : C.Tm _ (T.hom D' A')} (hu : Pull (T.size.lift σ) u u')
    {x : C.Tm Δ (C.tySub (T.shom A B) σ)} {x' : C.Tm Δ (T.shom A' B')}
    (hx : Pull C.id x x') :
    Pull C.id (T.functions.app (T.functions.sub (T.precompose B u) σ) x)
      (T.scomp x' (T.absorb u')) := by
  let π := @C.fst Γ (T.shom A B)
  let m := subBinary T (sizedComposition T D A B) π
  let e := T.shom_sub ed eb
  let n := T.functions.app (T.functions.app m C.snd) (C.tmSub (T.absorb u) π)
  have he := (Pull.evalSub T.functions n x)
  have hv := (Pull.sub (T.absorb u) π).unComp (C.pair_fst σ x) (Pull.absorb ed ea hu)
  let v := C.castTm (arrTy T (T.shom_sub ea eb) (arrTy T (T.shom_sub ed ea) e))
    (C.tmSub (sizedComposition T D A B) σ)
  have hv' : Pull σ (sizedComposition T D A B) v := (Pull.sub _ _).castR _
  have hm := (sub_binary (sizedComposition T D A B) π).unComp (C.pair_fst σ x) hv'
  have et (X : C.Ty Γ) {Y : C.Ty Δ} (ey : C.tySub X σ = Y) :=
    (C.tySub_fst_pair _ X σ x).trans ey
  have hx' := ((Pull.var σ x).comp hx).changeSub (C.comp_id _)
  have hk := (hm.app hx' (arrTy T (et _ (T.shom_sub ed ea)) (et _ e))).app hv (et _ e)
  rw [sized_binary ed ea eb v hv' x' (T.absorb u')] at hk
  exact he.align hk

theorem pre_value (u : C.Tm _ (T.hom D A)) (x : C.Tm Γ (T.shom A B)) :
    T.functions.app (T.precompose B u) x = T.scomp x (T.absorb u) := by
  have e : T.size.lift (@C.id Γ) = C.id := by
    apply T.size.hom_ext
    · rw [T.size.lift_fst, C.id_comp, C.comp_id]
    · rw [T.size.generic_sub_lift, T.size.sub_id]
  have hx := (Pull.ident x).castR (C.tySub_id _).symm
  have h := T.pre_app (T.family_id A) (T.family_id B) (T.family_id D)
    ((Pull.ident u).changeSub e.symm) (hx.align (Pull.ident x))
  have k := (Pull.fn (T.precompose B u) C.id).align (Pull.ident _)
  exact (h.unique (k.app (hx.align (Pull.ident x)) ((C.tySub_id _).trans (C.tySub_id _)))).symm

theorem pre_cancel (B : T.Family Γ) {u : C.Tm _ (T.hom D A)} {v : C.Tm _ (T.hom A D)}
    (p : Joined T (T.functions.compose u v) (T.functions.identity _))
    (x : C.Tm Γ (T.shom A B)) :
    Joined T (T.scomp (T.scomp x (T.absorb u)) (T.absorb v)) x := by
  apply T.shom_path
  rw [T.at_comp, T.at_comp]
  have h {L M : T.Family Γ} (f : C.Tm _ (T.hom L M)) : T.atSize (T.absorb f) = f :=
    Sized.eval_ofAt _ _ _ _ T.functionProducts _
  rw [h, h, T.functions.assoc]
  have r := p.post (T.atSize x)
  rw [T.functions.comp_id] at r
  exact r

theorem pre_split (B : T.Family Γ) {u : C.Tm _ (T.hom D A)} {v : C.Tm _ (T.hom A D)}
    (p : Joined T (T.functions.compose u v) (T.functions.identity _)) :
    T.SplitMono (T.precompose B u) := by
  let π := @C.fst Γ (T.shom A B)
  let δ := T.size.lift π
  have hu := Pull.small u δ
  have hv := Pull.small v δ
  have e (L : T.Family Γ) : T.univ.sub L δ = T.univ.sub L δ := rfl
  have hp := p.reindex (hu.compose hv (T.univ.el_sub _ _) (T.univ.el_sub _ _) (T.univ.el_sub _ _))
    (Pull.identity _ (T.univ.el_sub _ _))
  have hx := (Pull.ident (@C.snd Γ (T.shom A B))).castR (T.sizedTy _ _ π)
  have hc := T.pre_app (e D) (e B) (e A) hv (T.pre_app (e A) (e B) (e D) hu hx)
  refine ⟨T.precompose B v, Joined.funext ?_⟩
  rw [T.functions.comp_at, T.functions.id_at]
  exact (T.pre_cancel _ hp _).back hc hx

theorem square_retract (x : C.Tm Γ (T.shom A B)) (m : C.Tm Γ (T.shom D A))
    (y : C.Tm Γ (T.shom D B)) (n : C.Tm _ (T.hom A D))
    (p : T.CancelsUpToPath (T.atSize m) n) :
    T.Retract (T.identities.id _ (T.scomp x m) y)
      (T.products.homotopyType T.identities (T.widen x) (T.widen (T.scomp y (T.absorb n)))) := by
  have h := T.path_retract (T.precompose B n) (T.pre_split B p.1) (T.scomp x m) y
  rw [T.pre_value, T.pre_value] at h
  have e := T.pre_cancel B p.2 x
  have hm : T.absorb (T.atSize m) = m := Sized.ofAt_eval _ _ _ _ T.functionProducts _
  rw [hm] at e
  have k := T.path_retract (T.expandHom A B) T.expand_split x (T.scomp y (T.absorb n))
  rw [T.expand_app, T.expand_app] at k
  exact h.trans ((T.shift_path ⟨_,rfl⟩ e _).trans (k.trans (T.pointwise_retract _ _)))

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
