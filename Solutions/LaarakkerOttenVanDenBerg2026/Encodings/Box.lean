import Solutions.LaarakkerOttenVanDenBerg2026.Encodings.Inverses

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ Λ : C.Ctx} {T : CoreTheory C}
open InternalEquivalence ArrowLifting EncodingFixpoints
namespace CoreTheory
variable (T : CoreTheory C) {X Y : C.Ty Γ} {σ : C.Sub Δ Γ}
    (D : WildEndofunctor T.univ T.functions T.identities Γ)

/-! Universal mapping preserves identity and composition by the beta and eta laws.
These equalities give Proposition 5 for the actual bounded universal action. -/

section Box
variable {A B E : T.Family Γ}

theorem look_injective (A : T.Family Γ) (σ : C.Sub Δ Γ)
    {x y : C.Tm Δ (C.tySub (T.univ.el (T.all.code A)) σ)}
    (e : T.look A σ x = T.look A σ y) : x = y :=
  let u := C.castTm (T.allTy_sub A σ) x
  let v := C.castTm (T.allTy_sub A σ) y
  let k := (T.all.eta u).symm.trans ((congrArg T.all.lam e).trans (T.all.eta v))
  eq_of_heq ((C.castTm_heq _ _).symm.trans ((heq_of_eq k).trans (C.castTm_heq _ _)))

theorem all_identity (A : T.Family Γ) :
    T.allMap (A := A) (B := A) (T.functions.identity _) = T.functions.identity _ :=
  let σ := @C.fst Γ (T.univ.el (T.all.code A))
  let p := T.look A σ C.snd
  let e := (Pull.small (U := T.univ) (X := A) (Y := A)
    (T.functions.identity (T.univ.el A)) (T.size.lift σ)).unique
      (Pull.identity _ (T.univ.el_sub _ _))
  FunctionTypes.ext ((T.look_injective A σ ((T.all_at (A := A) (B := A)
    (T.functions.identity _) σ C.snd).trans ((congrArg (fun f ↦ T.functions.app f p) e).trans
      (T.id_value p)))).trans (T.functions.id_at σ C.snd).symm)

theorem all_composition (g : C.Tm _ (T.hom B E)) (f : C.Tm _ (T.hom A B)) :
    T.allMap (T.functions.compose g f) = T.functions.compose (T.allMap g) (T.allMap f) :=
  let σ := @C.fst Γ (T.univ.el (T.all.code A))
  let τ := T.size.lift σ
  let p := T.look A σ C.snd
  let v := T.functions.app (T.functions.sub (T.allMap f) σ) C.snd
  let g' := SmallHom.sub T.univ T.functions g τ
  let f' := SmallHom.sub T.univ T.functions f τ
  let e := (Pull.small (T.functions.compose g f) τ).unique
    ((Pull.small g τ).compose (Pull.small f τ) (T.univ.el_sub _ _)
      (T.univ.el_sub _ _) (T.univ.el_sub _ _))
  let l := (T.all_at (T.functions.compose g f) σ C.snd).trans
    ((congrArg (fun u ↦ T.functions.app u p) e).trans (T.comp_value g' f' p))
  let r := (T.all_at g σ v).trans (congrArg (T.functions.app g') (T.all_at f σ C.snd))
  FunctionTypes.ext ((T.look_injective E σ (l.trans r.symm)).trans
    (T.functions.comp_at _ _ σ C.snd).symm)

variable (R L M N : T.univ.Code Γ)
abbrev arrAt (σ : C.Sub Δ Γ) :=
  (congrArg (fun X ↦ C.tySub X σ) (T.small.el_arrow T.functionProducts R L)).trans
    (T.functions.arr_sub _ _ σ)
abbrev postMap (f : C.Tm Γ (T.hom L M)) :=
  T.small.postcompose T.functions T.functionProducts R L M f

theorem post_at (f : C.Tm Γ (T.hom L M)) (σ : C.Sub Δ Γ)
    (x : C.Tm Δ (C.tySub (T.univ.el (T.small.arrow R L)) σ)) :
    C.castTm (T.arrAt R M σ)
      (T.functions.app (T.functions.sub (T.postMap R L M f) σ) x) =
    T.functions.compose (T.functions.sub f σ) (C.castTm (T.arrAt R L σ) x) :=
  let π := @C.fst Γ (T.univ.el (T.small.arrow R L))
  let k := (Pull.fn f π).unComp (C.pair_fst σ x) (Pull.fn f σ)
  let a := ((Pull.var σ x).castL (T.arrAt R L π)).castR (T.arrAt R L σ)
  let b := k.compose a (C.tySub_fst_pair _ _ σ x)
    (C.tySub_fst_pair _ _ σ x) (C.tySub_fst_pair _ _ σ x)
  ((Pull.evalSub T.functions _ x).ofCastL.castR (T.arrAt R M σ)).unique b

private theorem unpack_eq {P Q : C.Ty Γ} (e : P = Q) {x y : C.Tm Γ P}
    (h : C.castTm e x = C.castTm e y) : x = y :=
  eq_of_heq ((C.castTm_heq e x).symm.trans ((heq_of_eq h).trans (C.castTm_heq e y)))

theorem post_id : T.postMap R L L (T.functions.identity _) = T.functions.identity _ :=
  let σ := @C.fst Γ (T.univ.el (T.small.arrow R L))
  let p := C.castTm (T.arrAt R L σ) C.snd
  let e := (Pull.fn (T.functions.identity (T.univ.el L)) σ).unique (Pull.identity _ rfl)
  let k := (T.post_at R L L (T.functions.identity _) σ C.snd).trans
    ((congrArg (fun u ↦ T.functions.compose u p) e).trans (T.functions.id_comp p))
  FunctionTypes.ext ((unpack_eq (T.arrAt R L σ) k).trans (T.functions.id_at σ C.snd).symm)

theorem post_comp (g : C.Tm Γ (T.hom M N)) (f : C.Tm Γ (T.hom L M)) :
    T.postMap R L N (T.functions.compose g f) =
      T.functions.compose (T.postMap R M N g) (T.postMap R L M f) :=
  let σ := @C.fst Γ (T.univ.el (T.small.arrow R L))
  let p := C.castTm (T.arrAt R L σ) C.snd
  let g' := T.functions.sub g σ
  let f' := T.functions.sub f σ
  let v := T.functions.app (T.functions.sub (T.postMap R L M f) σ) C.snd
  let e := (Pull.fn (T.functions.compose g f) σ).unique
    ((Pull.fn g _).compose (Pull.fn f _) rfl rfl rfl)
  let l := (T.post_at R L N (T.functions.compose g f) σ C.snd).trans
    ((congrArg (fun u ↦ T.functions.compose u p) e).trans (T.functions.assoc g' f' p))
  let r := (T.post_at R M N g σ v).trans
    (congrArg (T.functions.compose g') (T.post_at R L M f σ C.snd))
  FunctionTypes.ext ((unpack_eq (T.arrAt R N σ) (l.trans r.symm)).trans
    (T.functions.comp_at _ _ σ C.snd).symm)

abbrev boxObj (A : T.Family Γ) := T.size.box T.small T.all A
abbrev boxAt (f : C.Tm _ (T.hom A B)) :=
  T.allMap (T.postMap T.size.boundCode _ _ (SmallHom.sub T.univ T.functions f T.size.inner))

theorem box_id (A : T.Family Γ) :
    T.boxAt (A := A) (B := A) (T.functions.identity _) = T.functions.identity _ :=
  let e := (Pull.small (U := T.univ) (X := A) (Y := A)
    (T.functions.identity (T.univ.el A)) T.size.inner).unique
    (Pull.identity _ (T.univ.el_sub _ _))
  let a := T.univ.sub A T.size.inner
  let p := (congrArg (T.postMap T.size.boundCode a a) e).trans (T.post_id _ _)
  (congrArg (fun z ↦ T.allMap z) p).trans (T.all_identity _)

theorem box_comp (g : C.Tm _ (T.hom B E)) (f : C.Tm _ (T.hom A B)) :
    T.boxAt (T.functions.compose g f) = T.functions.compose (T.boxAt g) (T.boxAt f) :=
  let e := (Pull.small (T.functions.compose g f) T.size.inner).unique
    ((Pull.small g _).compose (Pull.small f _) (T.univ.el_sub _ _)
      (T.univ.el_sub _ _) (T.univ.el_sub _ _))
  let p := (congrArg (T.postMap T.size.boundCode _ _) e).trans (T.post_comp _ _ _ _ _ _)
  (congrArg (fun z ↦ T.allMap z) p).trans (T.all_composition _ _)

abbrev boxArrow (f : C.Tm Γ (T.shom A B)) :=
  Sized.boxMap T.size T.functions T.small T.all T.functionProducts T.allSubstitution f

theorem at_box (f : C.Tm Γ (T.shom A B)) :
    T.atSize (T.boxArrow f) = T.boxAt (T.atSize f) :=
  Sized.eval_ofAt _ _ _ _ T.functionProducts _

theorem at_box_id (A : T.Family Γ) :
    T.atSize (T.boxArrow (Sized.identity T.size T.functions T.small T.all T.functionProducts A))
      = T.functions.identity _ :=
  (T.at_box _).trans ((congrArg (fun x ↦ T.boxAt x) (T.at_id A)).trans (T.box_id A))

theorem at_box_comp (g : C.Tm Γ (T.shom B E)) (f : C.Tm Γ (T.shom A B)) :
    T.atSize (T.boxArrow (T.scomp g f)) =
      T.functions.compose (T.atSize (T.boxArrow g)) (T.atSize (T.boxArrow f)) :=
  (T.at_box _).trans ((congrArg (fun x ↦ T.boxAt x) (T.at_comp g f)).trans
    ((T.box_comp _ _).trans (congrArg₂ T.functions.compose (T.at_box g).symm (T.at_box f).symm)))

theorem box_laws (Γ : C.Ctx) : Sized.BoxFunctorLaws T Γ :=
  ⟨fun A ↦ T.shom_path (Joined.of_eq ((T.at_box_id A).trans (T.at_id _).symm)),
    fun _ _ _ g f ↦ T.shom_path (Joined.of_eq ((T.at_box_comp g f).trans (T.at_comp _ _).symm))⟩

theorem at_lift_box (f : C.Tm Γ (T.shom A B)) :
    T.atSize (Sized.liftBoxMap T D f) = D.map C.fst (T.boxObj A) (T.boxObj B)
      (T.atSize (T.boxArrow f)) :=
  Sized.eval_ofAt _ _ _ _ T.functionProducts _

theorem lifted_box_laws : Sized.LiftBoxFunctorLaws T D :=
  ⟨fun A ↦ T.shom_path (
      (Joined.of_eq ((T.at_lift_box D _).trans
        (congrArg (D.map C.fst _ _) (T.at_box_id A)))).trans
          ((T.wild_id D _ _).trans (Joined.of_eq (T.at_id _).symm))),
    fun _ _ _ g f ↦ T.shom_path (
      (Joined.of_eq ((T.at_lift_box D _).trans
        (congrArg (D.map C.fst _ _) (T.at_box_comp g f)))).trans
          ((T.wild_comp D C.fst (T.atSize (T.boxArrow g)) (T.atSize (T.boxArrow f))).trans
            (Joined.of_eq ((congrArg₂ T.functions.compose (T.at_lift_box D g).symm
              (T.at_lift_box D f).symm).trans (T.at_comp _ _).symm))))⟩

end Box


section UniversalLifting
open QuantifierAdjunction
variable {A B E : T.Family Γ} {A' B' : T.Family Δ}

theorem all_pull (ea : T.univ.sub A (T.size.lift σ) = A')
    (eb : T.univ.sub B (T.size.lift σ) = B') {f : C.Tm _ (T.hom A B)}
    {f' : C.Tm _ (T.hom A' B')} (hf : Pull (T.size.lift σ) f f') :
    Pull σ (T.allMap f) (T.allMap f') :=
  let ex := Universe.decode (T.all_sub ea)
  let ey := Universe.decode (T.all_sub eb)
  let π := @C.fst Γ (T.univ.el (T.all.code A))
  let ρ := @C.fst Δ (T.univ.el (T.all.code A'))
  let τ := C.liftAs σ _ _ ex
  let k := C.liftAs_fst σ _ _ ex
  let a := family_triangle (T := T) (A := A) k rfl
  let b := family_triangle (T := T) (A := B) k rfl
  let u := (T.univ.sub_comp A (T.size.lift σ) (T.size.lift ρ)).symm.trans
    (congrArg (fun V ↦ T.univ.sub V (T.size.lift ρ)) ea)
  let v := (T.univ.sub_comp B (T.size.lift σ) (T.size.lift ρ)).symm.trans
    (congrArg (fun V ↦ T.univ.sub V (T.size.lift ρ)) eb)
  let eq := congrArg (fun s ↦ T.size.lift s) k
  let e1 := a.trans ((congrArg (T.univ.sub A) (T.size.lift_comp σ ρ).symm).trans u)
  let e2 := b.trans ((congrArg (T.univ.sub B) (T.size.lift_comp σ ρ).symm).trans v)
  let path := (T.size.lift_comp π τ).trans (eq.trans (T.size.lift_comp σ ρ).symm)
  let h := (Pull.small f (T.size.lift π)).unComp path (hf.comp (Pull.small f' (T.size.lift ρ)))
  let x := T.all_natural e1 _ _
    (((Pull.liftVar ex).castL (T.allTy_sub A π)).castR (T.allTy_sub A' ρ))
  let res := Pull.inverse _ _ (Universe.decode (T.all_sub e2)) (T.all_natural e2)
    (h.app x (Universe.decode e2))
  Pull.lam ex ey ((res.castL (T.allTy_sub B π).symm).castR (T.allTy_sub B' ρ).symm)

theorem all_unary (ea : T.univ.sub A (T.size.lift σ) = A')
    (eb : T.univ.sub B (T.size.lift σ) = B') :
    Unary T σ (allArrowAction T A B)
      (fun f : C.Tm Δ (T.shom A' B') ↦ T.allMap (T.atSize f)) :=
  fun _ hv f ↦
    let e := T.shom_sub ea eb
    let π := @C.fst Γ (T.shom A B)
    let δ := extend σ e f
    let a := family_triangle (ρ := π) (δ := δ) (C.pair_fst _ _) ea
    let b := family_triangle (ρ := π) (δ := δ) (C.pair_fst _ _) eb
    let w := (newest e f).castL (Sized.homType_sub _ _ _ T.smallSubstitution T.allSubstitution A B π)
    let k := T.hom_sub (T.all_sub ea) (T.all_sub eb)
    (hv.beta e k f).ofCastL.unique (T.all_pull a b (w.evalSize a b))

theorem all_laws : T.AllArrowLaws :=
  ⟨fun _ A ↦
    let e := (T.all_unary (T.family_id A) (T.family_id A)).atId
      (Sized.identity T.size T.functions T.small T.all T.functionProducts A)
    Joined.of_eq (e.trans ((congrArg (fun x ↦ T.allMap x) (T.at_id A)).trans (T.all_identity A))),
   fun Γ A B E ↦
    let τ := twice (T.shom B E) (T.shom A B)
    let h (X Y : T.Family Γ) := Sized.homType_sub T.size T.small T.all
      T.smallSubstitution T.allSubstitution X Y τ
    let e (X : T.Family Γ) := T.allTy_sub X τ
    compose_law ⟨_, _, _, _, _, _, _, _, _, _, _, h A B, h B E, h A E,
      arrTy T (e A) (e B), arrTy T (e B) (e E), arrTy T (e A) (e E),
      T.all_unary rfl rfl, T.all_unary rfl rfl, T.all_unary rfl rfl,
      sized_binary rfl rfl rfl, function_binary T (e A) (e B) (e E),
      fun g f ↦ Joined.of_eq ((congrArg (fun x ↦ T.allMap x) (T.at_comp g f)).trans
        (T.all_composition _ _))⟩⟩

end UniversalLifting

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
