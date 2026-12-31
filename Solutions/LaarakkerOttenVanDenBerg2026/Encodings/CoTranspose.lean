import Solutions.LaarakkerOttenVanDenBerg2026.Encodings.AllLift

/-! The universal adjunction on morphisms, with a change of target. -/
namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ Λ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) {A : T.Family Γ} {A' : T.Family Δ}
    {B W : T.univ.Code Γ} {B' : T.univ.Code Δ}

abbrev uniformOut (y : C.Tm Γ (T.shom (T.fixSize B) A)) := T.up (T.atSize y)
abbrev uniformIn (A : T.Family Γ) (f : C.Tm Γ (T.hom B (T.all.code A))) := T.absorb (T.down f)

theorem uniformOut_sub (ea : T.univ.sub A (T.size.lift σ) = A') (eb : T.univ.sub B σ = B')
    {y : C.Tm Γ (T.shom (T.fixSize B) A)} {y' : C.Tm Δ (T.shom (T.fixSize B') A')}
    (hy : Pull σ y y') : Pull σ (T.uniformOut y) (T.uniformOut y') :=
  T.up_sub eb ea (hy.evalSize (T.sub_fixed eb) ea)

theorem uniformIn_sub (ea : T.univ.sub A (T.size.lift σ) = A') (eb : T.univ.sub B σ = B')
    {f : C.Tm Γ (T.hom B (T.all.code A))} {f' : C.Tm Δ (T.hom B' (T.all.code A'))}
    (hf : Pull σ f f') : Pull σ (T.uniformIn A f) (T.uniformIn A' f') :=
  Pull.absorb (T.sub_fixed eb) ea (T.down_sub eb ea hf)

theorem uniformOut_in (A : T.Family Γ) (f : C.Tm Γ (T.hom B (T.all.code A))) :
    Joined T (T.uniformOut (T.uniformIn A f)) f :=
  Joined.of_eq ((congrArg T.up (Sized.eval_ofAt _ _ _ _ T.functionProducts (T.down f))).trans (T.up_down f))

theorem uniformIn_out (y : C.Tm Γ (T.shom (T.fixSize B) A)) :
    T.uniformIn A (T.uniformOut y) = y :=
  (congrArg T.absorb (T.down_up (T.atSize y))).trans (Sized.ofAt_eval _ _ _ _ T.functionProducts _)

abbrev coAdjTy (A : T.Family Γ) (B : T.univ.Code Γ) (σ : C.Sub Δ Γ) :=
  T.shom_sub (B := A) (σ := σ) (T.sub_fixed (A := B) rfl) rfl

abbrev coForward (A : T.Family Γ) (B : T.univ.Code Γ)
    (u : C.Tm Γ (T.hom W (T.all.code A))) : Arr T (T.hom B W) (T.shom (T.fixSize B) A) :=
  let π := @C.fst Γ (T.hom B W)
  let a := T.univ.sub A (T.size.lift π)
  let u' := C.castTm (T.hom_sub (A := W) rfl (T.all_sub (A := A) (σ := π) rfl))
    (C.tmSub u π)
  let f := C.castTm (SmallHom.type_sub T.univ T.functions B W π) C.snd
  T.functions.lam (C.castTm (T.coAdjTy A B π).symm (T.uniformIn a (T.functions.compose u' f)))

theorem coForward_value (A : T.Family Γ) (u : C.Tm Γ (T.hom W (T.all.code A)))
    (f : C.Tm Γ (T.hom B W)) :
    T.functions.app (T.coForward A B u) f = T.uniformIn A (T.functions.compose u f) :=
  let π := @C.fst Γ (T.hom B W)
  have e (Z : T.univ.Code Γ) : T.univ.sub (T.univ.sub Z π) (C.termSub f) = Z := by
    rw [T.univ.sub_comp, C.termSub_fst, T.univ.sub_id]
  have ea := family_triangle (C.termSub_fst f) (T.family_id A)
  have hu := ((Pull.sub u π).unComp (C.termSub_fst f) (Pull.ident u)).castL
    (T.hom_sub (A := W) rfl (T.all_sub (A := A) (σ := π) rfl))
  have hf := (Pull.varAt f).castL (SmallHom.type_sub T.univ T.functions B W π)
  have k := T.uniformIn_sub ea (e B) (hu.compose hf (Universe.decode (e B))
    (Universe.decode (e W)) (Universe.decode (T.all_sub ea)))
  eq_of_heq ((T.functions.beta _ f).trans (k.castL (T.coAdjTy A B π).symm).tm)


abbrev allDisplay (A : T.Family Γ) (B : T.univ.Code Γ) :=
  let π := @C.fst Γ (T.shom (T.fixSize B) A)
  C.castTm (T.hom_sub (A := B) rfl (T.all_sub (A := A) (σ := π) rfl)).symm
    (T.uniformOut (C.castTm (T.coAdjTy A B π) C.snd))

theorem all_pair {A : T.Family Γ} {B : T.univ.Code Γ}
    (σ : C.Sub Δ Γ) (y : C.Tm Δ (T.shom (T.fixSize (T.univ.sub B σ)) (T.univ.sub A (T.size.lift σ)))) :
    Pull (C.pair σ (C.castTm (T.coAdjTy A B σ).symm y)) (T.allDisplay A B) (T.uniformOut y) :=
  let π := @C.fst Γ (T.shom (T.fixSize B) A)
  let x := C.castTm (T.coAdjTy A B σ).symm y
  have ea := family_triangle (ρ := π) (C.pair_fst σ x)
    (show T.univ.sub A (T.size.lift σ) = _ from rfl)
  have eb := T.sub_over (X := B) (τ := σ) rfl rfl x
  (T.uniformOut_sub ea eb (((Pull.var σ x).castL (T.coAdjTy A B π)).ofCastR)).castL _

theorem all_cover (A : T.Family Γ) (B : T.univ.Code Γ) :
    CwF.Covers (C.pair C.fst (T.allDisplay A B)) :=
  let π := @C.fst Γ (T.hom B (T.all.code A))
  let a := T.univ.sub A (T.size.lift π)
  let e := T.hom_sub (A := B) rfl (T.all_sub (A := A) (σ := π) rfl)
  let f := C.castTm e C.snd
  let y := T.uniformIn a f
  let s := C.pair C.fst (T.allDisplay A B)
  let j := C.pair π (C.castTm (T.coAdjTy A B π).symm y)
  have k : C.comp C.fst (C.comp s j) = π := by rw [← C.assoc, C.pair_fst, C.pair_fst]
  T.cover_section j k ((T.uniformOut_in a f).back
    ((C.body_pull _ k).align ((Pull.var _ (T.allDisplay A B)).comp (T.all_pair π y)))
    ((Pull.ident _).castR e))

theorem coForward_split (A : T.Family Γ) (B : T.univ.Code Γ)
    {u : C.Tm Γ (T.hom W (T.all.code A))} {v : C.Tm Γ (T.hom (T.all.code A) W)}
    (p : Joined T (T.functions.compose v u) (T.functions.identity _)) :
    T.SplitMono (T.coForward A B u) :=
  let π := @C.fst Γ (T.hom B W)
  let ρ := @C.fst Γ (T.shom (T.fixSize B) A)
  let a := T.univ.sub A (T.size.lift π)
  let e {Ω : C.Ctx} (σ : C.Sub Ω Γ) := T.all_sub (A := A) (σ := σ) rfl
  let d {Ω : C.Ctx} (σ : C.Sub Ω Γ) := SmallHom.type_sub T.univ T.functions B W σ
  let f := C.castTm (d π) C.snd
  let eu := T.hom_sub (A := W) rfl (e π)
  let ev {Ω : C.Ctx} (σ : C.Sub Ω Γ) := T.hom_sub (B := W) (e σ) rfl
  let u' := C.castTm eu (C.tmSub u π)
  let v' := C.castTm (ev π) (C.tmSub v π)
  let y := T.uniformIn a (T.functions.compose u' f)
  let x := C.castTm (T.coAdjTy A B π).symm y
  let g := C.castTm (T.hom_sub (A := B) rfl (e ρ)) (T.allDisplay A B)
  let w := C.castTm (ev ρ) (C.tmSub v ρ)
  let b := C.castTm (d ρ).symm (T.functions.compose w g)
  have hu := (Pull.sub u π).castR eu
  have hv := (Pull.sub v π).castR (ev π)
  have hp := p.reindex (hv.compose hu (T.univ.el_sub _ _) (Universe.decode (e π))
      (T.univ.el_sub _ _)) (Pull.identity _ (T.univ.el_sub _ _))
  have hk := ((T.uniformOut_in a (T.functions.compose u' f)).post v').trans
    ((Joined.of_eq ((T.functions.assoc v' u' f).symm)).trans ((hp.pre f).trans
      (Joined.of_eq (T.functions.id_comp f))))
  have hw := ((Pull.sub v ρ).unComp (C.pair_fst π x) hv).castL (ev ρ)
  have hg := (T.all_pair π y).castL (T.hom_sub (A := B) rfl (e ρ))
  have he (Z : T.univ.Code Γ) := T.sub_over (X := Z) (τ := π) rfl rfl x
  have l := family_triangle (ρ := ρ) (C.pair_fst π x)
    (show T.univ.sub A (T.size.lift π) = _ from rfl)
  have hb := (hw.compose hg (Universe.decode (he B)) (Universe.decode (T.all_sub l))
    (Universe.decode (he W))).castL (d ρ).symm
  have h := hk.back ((Pull.evalSub T.functions b x).align hb) ((Pull.ident _).castR (d π))
  ⟨T.functions.lam b, Joined.funext ((Joined.of_eq
    ((T.functions.comp_at _ _ π C.snd).trans
      (congrArg (T.functions.app (T.functions.sub (T.functions.lam b) π))
        (T.functions.generic_beta _)))).trans
    (h.trans (Joined.of_eq (T.functions.id_at π C.snd).symm)))⟩


theorem match_uniform {f : C.Tm Γ (T.hom B (T.all.code A))}
    {y : C.Tm Γ (T.shom (T.fixSize B) A)} (p : Joined T f (T.uniformOut y)) :
    Joined T (T.uniformIn A f) y :=
  let i := T.functions.identity (T.univ.el (T.all.code A))
  have k (g : C.Tm Γ (T.hom B (T.all.code A))) :=
    (T.coForward_value A i g).trans (congrArg (T.uniformIn A) (T.functions.id_comp g))
  (Joined.of_eq (k f).symm).trans ((p.ap (T.coForward A B i)).trans
    (Joined.of_eq ((k _).trans (T.uniformIn_out y))))

theorem co_transpose_retract (A : T.Family Γ) (u : C.Tm Γ (T.hom W (T.all.code A)))
    {v : C.Tm Γ (T.hom (T.all.code A) W)}
    (p : Joined T (T.functions.compose v u) (T.functions.identity _))
    (f g : C.Tm Γ (T.hom B W)) (x y : C.Tm Γ (T.shom (T.fixSize B) A))
    (l : Joined T (T.functions.compose u f) (T.uniformOut x))
    (r : Joined T (T.functions.compose u g) (T.uniformOut y)) :
    T.Retract (T.identities.id _ f g) (T.identities.id _ x y) :=
  have k (a : C.Tm Γ (T.hom B W)) (b : C.Tm Γ (T.shom (T.fixSize B) A))
      (h : Joined T (T.functions.compose u a) (T.uniformOut b)) :=
    (Joined.of_eq (T.coForward_value A u a)).trans (T.match_uniform h)
  (T.path_retract _ (T.coForward_split A B p) f g).trans
    ((T.shift_path ⟨_,rfl⟩ (k f x l) _).trans (T.shift_right ⟨_,rfl⟩ (k g y r) x))


end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
