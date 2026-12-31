import Solutions.LaarakkerOttenVanDenBerg2026.Encodings.ActionSplit

/-! Mapping into a universal family, including the comparison on function fibres. -/
namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ Λ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) {B W X : T.univ.Code Γ} {A : T.Family Γ}
open Parametricity

theorem coForward_at (σ : C.Sub Δ Γ) (u : C.Tm Γ (T.hom W (T.all.code A)))
    {u' : C.Tm Δ (T.hom (T.univ.sub W σ) (T.all.code (T.univ.sub A (T.size.lift σ))))}
    (hu : Pull σ u u')
    (x : C.Tm Δ (C.tySub (T.hom B W) σ)) :
    Pull C.id (T.functions.app (T.functions.sub (T.coForward A B u) σ) x)
      (T.uniformIn _ (T.functions.compose u' (C.castTm (SmallHom.type_sub _ _ _ _ σ) x))) :=
  let π := @C.fst Γ (T.hom B W)
  let a := T.univ.sub A (T.size.lift π)
  let eu := T.hom_sub (A := W) rfl (T.all_sub (A := A) (σ := π) rfl)
  let m := C.castTm eu (C.tmSub u π)
  let f := C.castTm (SmallHom.type_sub T.univ T.functions B W π) C.snd
  let b := C.castTm (T.coAdjTy A B π).symm (T.uniformIn a (T.functions.compose m f))
  have ea := family_triangle (ρ := π) (C.pair_fst σ x) (A := A) (T := T) rfl
  have e (Z : T.univ.Code Γ) := T.sub_over (X := Z) (τ := σ) rfl rfl x
  have h := ((Pull.sub u π).unComp (C.pair_fst σ x) hu).castL eu
  have v := ((Pull.var σ x).castL (SmallHom.type_sub T.univ T.functions B W π)).castR
    (SmallHom.type_sub T.univ T.functions B W σ)
  have k := T.uniformIn_sub ea (e B) (h.compose v (Universe.decode (e B))
    (Universe.decode (e W)) (Universe.decode (T.all_sub ea)))
  (Pull.evalSub T.functions b x).align (k.castL (T.coAdjTy A B π).symm)

theorem coForward_inv (B : T.univ.Code Γ) (u : C.Tm Γ (T.hom W (T.all.code A)))
    (h : T.Invertible u) : T.Invertible (T.coForward A B u) :=
  h.elim fun v p ↦ (T.coForward_split A B p.1).elim fun g hg ↦
    let π := @C.fst Γ (T.shom (T.fixSize B) A)
    let y := C.castTm (T.coAdjTy A B π) C.snd
    let z := T.uniformOut y
    let ea := T.all_sub (A := A) (σ := π) rfl
    let ew := T.univ.el_sub W π
    let ex := Universe.decode ea
    let eu := T.hom_sub (A := W) rfl ea
    let ev := T.hom_sub (B := W) ea rfl
    let u' := C.castTm eu (C.tmSub u π)
    let v' := C.castTm ev (C.tmSub v π)
    let f := T.functions.compose v' z
    let x := C.castTm (SmallHom.type_sub T.univ T.functions B W π).symm f
    let b := T.coForward A B u
    let c := T.functions.sub b π
    let d := T.functions.sub g π
    have hu := (Pull.sub u π).castR eu
    have hv := (Pull.sub v π).castR ev
    have hp := p.2.reindex (hu.compose hv ex ew ex) (Pull.identity _ ex)
    have l := (Joined.of_eq (T.functions.assoc u' v' z).symm).trans
      ((hp.pre z).trans (Joined.of_eq (T.functions.id_comp _)))
    have e : C.castTm (SmallHom.type_sub T.univ T.functions B W π) x = f :=
      eq_of_heq ((C.castTm_heq _ _).trans (C.castTm_heq _ _))
    have q := (Joined.of_eq (congrArg (T.functions.compose u') e)).trans l
    have k : Joined T (T.functions.app c x) C.snd :=
      (T.match_uniform q).back (T.coForward_at π u hu x) ((Pull.ident _).castR (T.coAdjTy A B π))
    have t := (hg.reindex ((Pull.fn g π).compose (Pull.fn b π) rfl rfl rfl)
      (Pull.identity _ rfl)).applyTo x
    have r := ((Joined.of_eq (T.comp_value d c x).symm).trans t).trans (Joined.of_eq (T.id_value x))
    have j := ((k.symm.ap d).trans r).ap c
    ⟨g, hg, Joined.funext ((Joined.of_eq (T.functions.comp_at b g π C.snd)).trans
      (j.trans (k.trans (Joined.of_eq (T.functions.id_at π C.snd).symm))))⟩


theorem up_app (g : C.Tm _ (T.hom (T.fixSize X) A)) (x : C.Tm Γ (T.univ.el X)) :
    T.all.unlam (T.functions.app (T.up g) x) =
      T.functions.app g (C.castTm (T.univ.el_sub X C.fst) (C.tmSub x C.fst)) :=
  let π := @C.fst Γ (T.univ.el X)
  let ρ := @C.fst Γ (T.size.type Γ)
  let δ := C.termSub x
  let s := interchangeInverse T.size X
  let a := C.castTm (T.univ.el_sub X ρ) (C.tmSub x ρ)
  have ea := family_triangle (C.termSub_fst x) (T.family_id A)
  have e : C.comp s (T.size.lift δ) = C.termSub a :=
    C.pair_unique _ _ _ ((C.assoc _ _ _).symm.trans
      ((congrArg (fun z ↦ C.comp z _) (interchangeInverse_fst T.size X)).trans
        ((T.size.lift_comp π δ).trans ((congrArg T.size.lift (C.termSub_fst x)).trans
          (T.size.hom_ext (by rw [T.size.lift_fst, C.id_comp, C.comp_id])
            (by rw [T.size.generic_sub_lift, T.size.sub_id]))))))
      (have hp : Pull s C.snd (C.tmSub (@C.snd Γ (T.univ.el X)) (@C.fst _ (T.size.type _))) :=
        ⟨interchangeInverse_snd_type T.size X, interchangeInverse_snd T.size X⟩
       (hp.comp ((Pull.sub _ _).unComp (T.size.lift_fst δ)
         ((Pull.varAt x).comp (((Pull.sub x ρ).castR (T.univ.el_sub X ρ)).castR (C.tySub_id _).symm)))).tm)
  have z := (Pull.fn (T.up g) π).unComp (C.termSub_fst x) (Pull.ident (T.up g))
  have p := T.all_natural ea _ _ ((z.app (Pull.varAt x)
    (C.tySub_fst_termSub _ _)).castL (T.allTy_sub A π))
  have m := ((T.up_pull g).comp p).changeSub e
  have n := (Pull.fn g _).unComp (C.termSub_fst a) (Pull.ident g)
  m.unique (n.app (Pull.varAt a) (C.tySub_fst_termSub _ _))

abbrev coPost (B : T.univ.Code Γ) (u : C.Tm Γ (T.hom W (T.all.code A))) :=
  T.postMap (T.fixSize B) (T.fixSize W) A (T.down u)
abbrev coSlot (B : T.univ.Code Γ) (A : T.Family Γ) := T.small.arrow (T.fixSize B) A
abbrev coAct (B : T.univ.Code Γ) (u : C.Tm Γ (T.hom W (T.all.code A))) :=
  T.packAll (T.small.arrow_sub T.smallSubstitution B W C.fst) (T.coPost B u)

theorem coAct_value (B : T.univ.Code Γ) (u : C.Tm Γ (T.hom W (T.all.code A)))
    (f : C.Tm Γ (T.univ.el (T.small.arrow B W))) :
    T.functions.app (T.coAct B u) f =
      T.uniformIn A (T.functions.compose u (C.castTm (T.small.el_arrow T.functionProducts B W) f)) :=
  let π := @C.fst Γ (T.size.type Γ)
  let a := C.castTm (T.small.el_arrow T.functionProducts B W) f
  let e := T.small.arrow_sub T.smallSubstitution B W π
  let b := C.castTm (Universe.decode e) (C.tmSub f π)
  let m := T.coPost B u
  let k := C.castTm (congrArg (fun z ↦ T.hom z (T.coSlot B A)) e).symm m
  have hb : C.castTm (T.small.el_arrow T.functionProducts (T.fixSize B) (T.fixSize W)) b =
      T.weaken a :=
    ((((Pull.sub f π).castL (T.small.el_arrow T.functionProducts B W)).castR
      (Universe.decode e)).castR (T.small.el_arrow T.functionProducts _ _)).unique (Pull.small a π)
  have hk := ((Pull.ident m).castL (congrArg (fun z ↦ T.hom z (T.coSlot B A)) e).symm)
  have hx := ((Pull.ident (C.tmSub f π)).castL (T.univ.el_sub _ π)).castR (Universe.decode e)
  have he := (T.up_app k f).trans (hk.app hx (C.tySub_id _)).atId
  have hw := (congrArg (C.castTm (T.small.el_arrow T.functionProducts (T.fixSize B) A)) he).trans
    ((T.post_value (T.fixSize B) (T.down u) b).trans
      ((congrArg (T.functions.compose (T.down u)) hb).trans (T.down_pre u a).symm))
  have hu : T.atSize (T.functions.app (T.coAct B u) f) = T.down (T.functions.compose u a) := hw
  (Sized.ofAt_eval _ _ _ _ T.functionProducts _).symm.trans (congrArg T.absorb hu)


theorem coAct_pull {B' W' : T.univ.Code Δ} {A' : T.Family Δ}
    (eb : T.univ.sub B σ = B') (ew : T.univ.sub W σ = W') (ea : T.univ.sub A (T.size.lift σ) = A')
    {u : C.Tm Γ (T.hom W (T.all.code A))} {u' : C.Tm Δ (T.hom W' (T.all.code A'))}
    (hu : Pull σ u u') : Pull σ (T.coAct B u) (T.coAct B' u') :=
  T.pack_sub (T.arr_code_sub eb ew) (T.arr_code_sub (T.sub_fixed eb) ea)
    (T.post_pull (T.sub_fixed eb) (T.sub_fixed ew) ea (T.down_sub ew ea hu))

theorem coAct_inv (B : T.univ.Code Γ) (u : C.Tm Γ (T.hom W (T.all.code A)))
    (h : T.Invertible u) : T.Invertible (T.coAct B u) :=
  let X := T.univ.el (T.small.arrow B W)
  let Y := T.shom (T.fixSize B) A
  let π := @C.fst Γ X
  let b := T.univ.sub B π
  let w := T.univ.sub W π
  let a := T.univ.sub A (T.size.lift π)
  let e := T.small.el_arrow T.functionProducts B W
  let v := C.castTm (congrArg (fun Z ↦ T.functions.arr Z Y) e.symm) (T.coForward A B u)
  have he : T.Invertible v := T.invertible_sub (T.coForward_inv B u h)
    ((C.tySub_id _).trans e.symm) (C.tySub_id _) ((Pull.ident _).castR _)
  let eu := T.hom_sub (A := W) rfl (T.all_sub (A := A) (σ := π) rfl)
  let u' := C.castTm eu (C.tmSub u π)
  let ew := Universe.decode (T.arr_code_sub (R := B) (A := W) (σ := π) rfl rfl)
  let x := C.castTm ew C.snd
  let z := C.castTm (congrArg (fun Z ↦ C.tySub Z π) e) C.snd
  have hu := (Pull.sub u π).castR eu
  have k := T.coAct_pull (B := B) rfl rfl rfl hu
  have hx := ((Pull.ident C.snd).castR ew)
  have hv := ((Pull.fn (T.coForward A B u) π).castL
    (congrArg (fun Z ↦ T.functions.arr Z Y) e.symm)).align (Pull.fn v π)
  have hl := (Pull.fn (T.coAct B u) π).align k
  have l := hl.app hx ((C.tySub_id _).trans (T.coAdjTy A B π))
  have m := T.coForward_at π u hu z
  have i : C.castTm (SmallHom.type_sub T.univ T.functions B W π) z =
      C.castTm (T.small.el_arrow T.functionProducts b w) x :=
    eq_of_heq ((C.castTm_heq _ _).trans ((C.castTm_heq _ _).trans
      ((C.castTm_heq _ _).symm.trans (C.castTm_heq _ _).symm)))
  have eq := (T.coAct_value b u' x).trans
    (congrArg (fun q ↦ T.uniformIn a (T.functions.compose u' q)) i.symm)
  have q := (hv.app ((Pull.ident C.snd).castL (congrArg (fun Z ↦ C.tySub Z π) e))
    (C.tySub_id _))
  have ev : v = T.coAct B u :=
    FunctionTypes.ext (eq_of_heq (q.tm.symm.trans (m.tm.trans
      ((heq_of_eq eq.symm).trans (l.tm.symm.trans (C.tmSub_id _))))))
  ev ▸ he
end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
