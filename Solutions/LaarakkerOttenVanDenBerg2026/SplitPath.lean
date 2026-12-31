import Solutions.LaarakkerOttenVanDenBerg2026.PathAction

/-! # A split monomorphism induces split monomorphisms on paths -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

theorem Pull.alignId {X Y : C.Ty Γ} {a : C.Tm Γ X} {b : C.Tm Γ Y}
    (e : X = Y) (h : HEq a b) : Pull C.id a b :=
  ⟨(C.tySub_id _).trans e, (C.tmSub_id _).trans h⟩

namespace CoreTheory
variable (T : CoreTheory C) {X Y Z : C.Ty Γ}

theorem split_id_image (x y : C.Tm Γ X) :
    T.SplitMono (T.apArrow (T.functions.identity X) x y) := by
  let I := T.identities
  let P := I.id X x y
  let π := @C.fst Γ P
  let f := T.functions.identity X
  have aux {W : C.Ty Γ} (u : Arr T P W) (e : P = W)
      (p : Joined T (T.functions.app (T.functions.sub u π) C.snd)
        (C.castTm (congrArg (fun V ↦ C.tySub V π) e) C.snd)) : T.SplitMono u := by
    subst W
    apply (SplitMono.of_id T P).path
    apply Joined.funext
    rw [T.functions.id_at]
    exact p.symm
  apply aux _ (T.path_id_ty x y)
  let a := C.tmSub x π
  let b := C.tmSub y π
  let q := C.castTm (I.id_sub x y π) C.snd
  have hu := T.apArrow_pull f x y (Pull.identity _ (σ := π) rfl)
    (Pull.sub x π) (Pull.sub y π) rfl
  have he := (Pull.fn _ π).align hu
  have hq := (Pull.ident (@C.snd Γ P)).castR (I.id_sub _ _ _)
  have hc := (T.ap_id a b q)
  have et := (Pull.idTy I ((Pull.identity T.functions (σ := π) (X := X) rfl).app (Pull.sub x π) rfl)
    ((Pull.identity T.functions (σ := π) (X := X) rfl).app (Pull.sub y π) rfl))
  have hl := he.app hq ((C.tySub_id _).trans et)
  erw [T.apArrow_app] at hl
  exact hc.back hl ((hq.castL _).castR _)

theorem split_homotopic_id (x y : C.Tm Γ X) {f : Arr T X X}
    (p : Joined T f (T.functions.identity X)) : T.SplitMono (T.apArrow f x y) := by
  let L := T.functions.arr X X
  let π := @C.fst Γ L
  let g := C.castTm (T.functions.arr_sub X X π) C.snd
  let D := T.splitType (T.apArrow g (C.tmSub x π) (C.tmSub y π))
  have e (k : Arr T X X) : C.tySub D (C.termSub k) = T.splitType (T.apArrow k x y) := by
    have hu := (Pull.varAt k).castL (T.functions.arr_sub X X π)
    have hx := (Pull.sub x π).unComp (C.termSub_fst k) (Pull.ident x)
    have hy := (Pull.sub y π).unComp (C.termSub_fst k) (Pull.ident y)
    have et := C.tySub_fst_termSub X k
    exact T.split_at (Pull.idTy T.identities hx hy)
      (Pull.idTy T.identities (hu.app hx et) (hu.app hy et)) (T.apArrow_pull g _ _ hu hx hy et)
  obtain ⟨q⟩ := p.symm
  obtain ⟨b⟩ := (T.split_iff _).mpr (T.split_id_image x y)
  exact (T.split_iff _).mp ⟨C.castTm (e f) (InternalPath.transport T.identities
    T.identityElimination D q (C.castTm (e _).symm b))⟩

theorem split_path (f : Arr T X Y) (h : T.SplitMono f) (x y : C.Tm Γ X) :
    T.SplitMono (T.apArrow f x y) := by
  obtain ⟨g, hp⟩ := h
  let I := T.identities
  let F := T.functions
  let P := I.id X x y
  let π := @C.fst Γ P
  let k := T.apArrow (F.compose g f) x y
  let u := T.apArrow f x y
  let v := T.apArrow g (F.app f x) (F.app f y)
  let e := T.comp_path_ty f x y g
  let v' := C.castTm (congrArg (F.arr _) e) v
  have eq : Joined T k (F.compose v' u) := by
    apply Joined.funext
    rw [F.comp_at]
    let a := C.tmSub x π
    let b := C.tmSub y π
    let q := C.castTm (I.id_sub x y π) C.snd
    let f' := F.sub f π
    let g' := F.sub g π
    have hu := T.apArrow_pull f x y (Pull.fn f π) (Pull.sub x π) (Pull.sub y π) rfl
    have hx := (Pull.fn f π).app (Pull.sub x π) rfl
    have hy := (Pull.fn f π).app (Pull.sub y π) rfl
    have hv := (T.apArrow_pull g _ _ (Pull.fn g π) hx hy rfl).castL (congrArg (F.arr _) e)
    have hgf := (Pull.fn g π).compose (Pull.fn f π) rfl rfl rfl
    have hk := T.apArrow_pull _ _ _ hgf (Pull.sub x π) (Pull.sub y π) rfl
    have hq := (Pull.ident (@C.snd Γ P)).castR (I.id_sub _ _ _)
    have el := Pull.idTy I (hgf.app (Pull.sub x π) rfl) (hgf.app (Pull.sub y π) rfl)
    have er := Pull.idTy I ((Pull.fn g π).app hx rfl) ((Pull.fn g π).app hy rfl)
    have hl := ((Pull.fn k π).align hk).app hq ((C.tySub_id _).trans el)
    have hmid := ((Pull.fn u π).align hu).app hq ((C.tySub_id _).trans (Pull.idTy I hx hy))
    have hr := ((Pull.fn v' π).align hv).app hmid
      ((C.tySub_id _).trans ((congrArg (fun V ↦ C.tySub V π) e.symm).trans er))
    erw [T.apArrow_app] at hl
    erw [T.apArrow_app, T.apArrow_app] at hr
    exact (T.ap_comp f' a b g' q).back hl (hr.castR _)
  obtain ⟨r, hr⟩ := (T.split_homotopic_id x y hp).path eq
  exact ⟨F.compose r v', by rw [F.assoc]; exact hr⟩

theorem path_retract (f : Arr T X Y) (h : T.SplitMono f) (x y : C.Tm Γ X) :
    T.Retract (T.identities.id X x y)
      (T.identities.id Y (T.functions.app f x) (T.functions.app f y)) :=
  ⟨_, T.split_path f h x y⟩

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
