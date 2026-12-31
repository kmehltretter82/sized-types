import Solutions.LaarakkerOttenVanDenBerg2026.Encodings.BoxStep

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ Λ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) {A B D : T.Family Γ}

def after (B : T.Family Γ) (u : C.Tm _ (T.hom D A)) :
    Arr T (T.shom B D) (T.shom B A) :=
  T.functions.app (sizedComposition T B D A) (T.absorb u)

theorem after_app {A' B' D' : T.Family Δ} (eb : T.univ.sub B (T.size.lift σ) = B')
    (ed : T.univ.sub D (T.size.lift σ) = D') (ea : T.univ.sub A (T.size.lift σ) = A')
    {u : C.Tm _ (T.hom D A)} {u' : C.Tm _ (T.hom D' A')} (hu : Pull (T.size.lift σ) u u')
    {x : C.Tm Δ (C.tySub (T.shom B D) σ)} {x' : C.Tm Δ (T.shom B' D')}
    (hx : Pull C.id x x') :
    Pull C.id (T.functions.app (T.functions.sub (T.after B u) σ) x)
      (T.scomp (T.absorb u') x') :=
  have k := sub_binary (sizedComposition T B D A) σ
  have h := k.app (Pull.sub (T.absorb u) σ) (T.functions.arr_sub _ _ σ)
  have he := (Pull.fn (T.after B u) σ).unique h
  have p := (sized_binary eb ed ea).eval (T.shom_sub ed ea) (T.shom_sub eb ed)
    (T.shom_sub eb ea) k ((Pull.sub _ σ).align (Pull.absorb ed ea hu)) hx
    ((C.tySub_id _).trans (T.shom_sub eb ea))
  he.symm ▸ p

theorem after_value (u : C.Tm _ (T.hom D A)) (x : C.Tm Γ (T.shom B D)) :
    T.functions.app (T.after B u) x = T.scomp (T.absorb u) x := by
  have e : T.size.lift (@C.id Γ) = C.id := by
    apply T.size.hom_ext
    · rw [T.size.lift_fst, C.id_comp, C.comp_id]
    · rw [T.size.generic_sub_lift, T.size.sub_id]
  have hx := (Pull.ident x).castR (C.tySub_id _).symm
  have h := T.after_app (T.family_id B) (T.family_id D) (T.family_id A)
    ((Pull.ident u).changeSub e.symm) (hx.align (Pull.ident x))
  have k := (Pull.fn (T.after B u) C.id).align (Pull.ident _)
  exact (h.unique (k.app (hx.align (Pull.ident x)) ((C.tySub_id _).trans (C.tySub_id _)))).symm

theorem after_cancel (B : T.Family Γ) {u : C.Tm _ (T.hom D A)} {v : C.Tm _ (T.hom A D)}
    (p : Joined T (T.functions.compose v u) (T.functions.identity _))
    (x : C.Tm Γ (T.shom B D)) :
    Joined T (T.scomp (T.absorb v) (T.scomp (T.absorb u) x)) x := by
  apply T.shom_path
  rw [T.at_comp, T.at_comp]
  have h {L M : T.Family Γ} (f : C.Tm _ (T.hom L M)) : T.atSize (T.absorb f) = f :=
    Sized.eval_ofAt _ _ _ _ T.functionProducts _
  rw [h, h, ← T.functions.assoc]
  have r := p.pre (T.atSize x)
  rw [T.functions.id_comp] at r
  exact r

theorem after_split (B : T.Family Γ) {u : C.Tm _ (T.hom D A)} {v : C.Tm _ (T.hom A D)}
    (p : Joined T (T.functions.compose v u) (T.functions.identity _)) :
    T.SplitMono (T.after B u) := by
  let π := @C.fst Γ (T.shom B D)
  let δ := T.size.lift π
  have hu := Pull.small u δ
  have hv := Pull.small v δ
  have e (L : T.Family Γ) : T.univ.sub L δ = T.univ.sub L δ := rfl
  have hp := p.reindex (hv.compose hu (T.univ.el_sub _ _) (T.univ.el_sub _ _) (T.univ.el_sub _ _))
    (Pull.identity _ (T.univ.el_sub _ _))
  have hx := (Pull.ident (@C.snd Γ (T.shom B D))).castR (T.sizedTy B D π)
  have hc := T.after_app (e B) (e A) (e D) hv (T.after_app (e B) (e D) (e A) hu hx)
  refine ⟨T.after B v, Joined.funext ?_⟩
  rw [T.functions.comp_at, T.functions.id_at]
  exact (T.after_cancel _ hp _).back hc hx



theorem co_square_retract (x : C.Tm Γ (T.shom B A)) (m : C.Tm Γ (T.shom A D))
    (y : C.Tm Γ (T.shom B D)) (n : C.Tm _ (T.hom D A))
    (p : T.CancelsUpToPath (T.atSize m) n) :
    T.Retract (T.identities.id _ (T.scomp m x) y)
      (T.products.homotopyType T.identities (T.widen x) (T.widen (T.scomp (T.absorb n) y))) :=
  have k := T.path_retract (T.after B n) (T.after_split B p.2) (T.scomp m x) y
  have l := T.path_retract (T.expandHom B A) T.expand_split x (T.scomp (T.absorb n) y)
  have he : T.absorb (T.atSize m) = m := Sized.ofAt_eval _ _ _ _ T.functionProducts _
  have s : Joined T (T.scomp (T.absorb n) (T.scomp m x)) x :=
    he ▸ T.after_cancel B p.1 x
  by rw [T.after_value, T.after_value] at k
     rw [T.expand_app, T.expand_app] at l
     exact k.trans ((T.shift_path ⟨_,rfl⟩ s _).trans (l.trans (T.pointwise_retract _ _)))

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
