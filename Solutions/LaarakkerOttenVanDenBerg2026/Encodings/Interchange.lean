import Solutions.LaarakkerOttenVanDenBerg2026.Encodings.Generators

/-! The two eliminators agree on a label and its dependent function. -/
namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ Λ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

open Parametricity
namespace Poly
variable (T : CoreTheory C) (A : T.univ.Code Γ) (B : T.univ.Code (C.ext Γ (T.univ.el A)))
    (X Y : T.univ.Code Γ)

abbrev piece (f : C.Tm Γ (T.hom X Y)) :=
  C.castTm (congrArg (C.tySub (T.univ.el (slots T A B Y))) (first_pair T A B X).symm)
    (C.castTm (slot_type T A B Y (σ := base T A B X)
      (i := @C.fst _ (T.univ.el (slots T A B X))) rfl).symm
      (T.functions.compose (T.functions.sub f (base T A B X)) (second T A B X)))

theorem action_generator (f : C.Tm Γ (T.hom X Y))
    (i : C.Sub (C.ext _ (T.univ.el (slots T A B X))) (C.ext Γ (obj T A B X)))
    (e : C.comp (T.small.sigmaSplit A (slots T A B X)) i = C.id) :
    HEq (C.tmSub (T.plug (action T A B X Y f)) i)
      (packed T A (slots T A B Y) (base T A B X) (first T A B X) (piece T A B X Y f)) :=
  let s := T.small.sigmaSplit A (slots T A B X)
  let a := packed T A (slots T A B Y) (base T A B X) (first T A B X) (piece T A B X Y f)
  let k := (C.tySub_comp (obj T A B Y) (base T A B X) s).trans
    (congrArg (C.tySub (obj T A B Y)) (T.small.sigmaSplit_base A (slots T A B X)))
  let b := C.castTm k (C.tmSub a s)
  (heq_of_eq (congrArg (fun z ↦ C.tmSub z i) (T.functions.generic_beta b))).trans
    (((Pull.sub a s).unComp e (Pull.ident a)).castL k).tm

theorem post_generator {R U V : T.univ.Code Δ} {τ : C.Sub (C.ext Γ (T.univ.el A)) Δ}
    (er : T.univ.sub R τ = B)
    (ex : T.univ.sub U τ = T.univ.sub X C.fst)
    (ey : T.univ.sub V τ = T.univ.sub Y C.fst)
    (e : T.univ.sub (T.small.arrow R U) τ = slots T A B X)
    {f : C.Tm Γ (T.hom X Y)} {g : C.Tm Δ (T.hom U V)}
    (h : Pull τ g (SmallHom.sub T.univ T.functions f C.fst)) :
    HEq (C.tmSub (T.plug (T.postMap R U V g)) (T.univ.liftElAs τ _ _ e))
      (piece T A B X Y f) :=
  let p := @C.fst _ (T.univ.el (slots T A B X))
  let q := @C.fst _ (T.univ.el (T.small.arrow R U))
  let l := T.univ.liftElAs τ _ _ e
  have ep := T.univ.liftElAs_fst τ _ _ e
  have ty (Z : T.univ.Code Δ) (W : T.univ.Code (C.ext Γ (T.univ.el A)))
      (ew : T.univ.sub Z τ = W) :
      C.tySub (C.tySub (T.univ.el Z) q) l = C.tySub (T.univ.el W) p :=
    (C.tySub_comp _ _ _).trans ((congrArg (C.tySub _) ep).trans
      ((C.tySub_comp _ _ _).symm.trans (congrArg (fun X ↦ C.tySub X p) (Universe.decode ew))))
  have hx := (ty U _ ex).trans (T.earlier (Y := X) (σ := @C.fst Γ (T.univ.el A)) rfl)
  have hy := (ty V _ ey).trans (T.earlier (Y := Y) (σ := @C.fst Γ (T.univ.el A)) rfl)
  have hf := (Pull.small f (@C.fst Γ (T.univ.el A))).unComp (τ := p) rfl (Pull.fn f (base T A B X))
  have hg := (Pull.fn g q).unComp ep (h.comp hf)
  have hb := ((Pull.liftElVar e).castL (T.arrAt R U q)).castR
    (slot_type T A B X (σ := base T A B X) (i := p) rfl)
  have hp := hg.compose hb (ty R B er) hx hy
  have hk := (T.post_at R U V g q C.snd)
  have hc := (show Pull l (C.castTm (T.arrAt R V q) (T.plug (T.postMap R U V g)))
      (T.functions.compose (T.functions.sub f (base T A B X)) (second T A B X)) from
    hk.symm ▸ hp).ofCastL
  hc.tm.trans ((C.castTm_heq _ _).symm.trans (C.castTm_heq _ _).symm)


abbrev nextB := T.univ.sub B (T.univ.liftEl (@C.fst Γ (T.size.type Γ)) A)

theorem swap_slots (V : T.univ.Code (C.ext Γ (T.univ.el A)))
    (e : T.univ.sub Y C.fst = V) :
    T.univ.sub (T.small.arrow B V) (T.univ.liftEl (@C.fst Γ (T.size.type Γ)) A) =
      slots T (T.fixSize A) (nextB T A B) (T.fixSize Y) :=
  match V, e with | _, rfl => slots_sub (A := A) (σ := @C.fst Γ (T.size.type Γ)) rfl rfl rfl

variable (Z : T.Family Γ)

theorem switch (R : T.univ.Code (C.ext Γ (T.size.type Γ)))
    {U : T.Family (C.ext Γ (T.univ.el A))} (e : T.univ.sub R (T.size.lift C.fst) = U) :
    T.univ.sub U (interchange T.size A) = T.univ.sub R C.fst :=
  (congrArg (fun D ↦ T.univ.sub D _) e.symm).trans
    ((T.univ.sub_comp _ _ _).trans (congrArg (T.univ.sub R) (interchangeSizeMap_interchange T.size A)))

abbrev familyObj :=
  Polynomial.code T.small (T.fixSize A) (nextB T A B) (T.dia Z)

abbrev dropAction :=
  action T (T.fixSize A) (nextB T A B) (T.dia Z) (T.fixSize (T.ex.code Z)) (T.dropBound Z)

theorem compare_family (h : ParametricityAxioms T.functions T.products T.sums
    T.identities T.identityElimination T.univ T.small T.size T.ex T.all
    T.sizeSubstitution T.smallSubstitution T.allSubstitution T.exSubstitution)
    {O : T.univ.Code Γ} (eo : O = Polynomial.code T.small A B (T.ex.code Z))
    (e : T.fixSize O =
      Polynomial.code T.small (T.fixSize A) (nextB T A B) (T.fixSize (T.ex.code Z))) :
    T.Invertible (T.collect e (dropAction T A B Z)) :=
  let Z' := T.argFamily A Z
  let B' := nextB T A B
  let U := T.dia Z
  let V := T.fixSize (T.ex.code Z)
  let δ := interchange T.size A
  let π := @C.fst Γ (T.univ.el A)
  let Q := slots T (T.fixSize A) B' U
  have er : T.univ.sub (T.fixSize B) δ = B' :=
    (T.univ.sub_comp _ _ _).trans (congrArg (T.univ.sub B) (interchange_fst T.size A))
  have hz : T.univ.sub Z (T.size.lift π) = Z' := rfl
  have ex := switch T A U (T.subDia hz)
  have ey := switch T A V (T.sub_fixed (T.sub_ex hz))
  have eh : T.univ.sub (T.underArrow B Z') δ = Q :=
    (T.small.arrow_sub T.smallSubstitution _ _ _).trans (congrArg₂ T.small.arrow er ex)
  have hd := (T.drop_sub Z hz).unComp (interchangeSizeMap_interchange T.size A)
    (Pull.small (T.dropBound Z) C.fst)
  have ek := post_generator T (T.fixSize A) B' U V er ex ey eh hd
  have ew := swap_slots T A B (T.ex.code Z) _ (T.sub_ex hz)
  have eq : O = T.small.sigma A (T.exArrow B Z') :=
    eo.trans (congrArg (fun W ↦ T.small.sigma A (T.small.arrow B W)) (T.sub_ex hz))
  match O, eq with
  | _, rfl =>
    compare_sums T A (T.exArrow B Z') eh ew e
      (T.small.arrow_sub T.smallSubstitution B (T.ex.code Z') C.fst)
      (dropAction T A B Z) (T.branchMap B Z') (T.fiber_invertible B Z' h)
      (first T (T.fixSize A) B' U) (first_pair T (T.fixSize A) B' U)
      (piece T (T.fixSize A) B' U V (T.dropBound Z))
      (action_generator T (T.fixSize A) B' U V (T.dropBound Z)) ek


theorem compare_at (h : ParametricityAxioms T.functions T.products T.sums
    T.identities T.identityElimination T.univ T.small T.size T.ex T.all
    T.sizeSubstitution T.smallSubstitution T.allSubstitution T.exSubstitution)
    {O : T.univ.Code Γ} (eo : O = Polynomial.code T.small A B (T.ex.code Z))
    {A' : T.Family Γ} {B' : T.univ.Code (C.ext _ (T.univ.el A'))}
    (ea : T.fixSize A = A')
    (eb : T.univ.sub B (T.univ.liftElAs (@C.fst Γ (T.size.type Γ)) A A' ea) = B')
    (e : T.fixSize O = Polynomial.code T.small A' B' (T.fixSize (T.ex.code Z))) :
    T.Invertible (T.collect e
      (action T A' B' (T.dia Z) (T.fixSize (T.ex.code Z)) (T.dropBound Z))) :=
  match A', ea, B', eb with
  | _, rfl, _, rfl => compare_family T A B Z h eo e

theorem literal_inverse (h : ParametricityAxioms T.functions T.products T.sums
    T.identities T.identityElimination T.univ T.small T.size T.ex T.all
    T.sizeSubstitution T.smallSubstitution T.allSubstitution T.exSubstitution) :
    T.Invertible (T.genericExistsMap (data T A B)) :=
  let π := @C.fst Γ (T.fam (Δ := Γ))
  let Z := T.gen (Δ := Γ)
  let δ := @C.fst _ (T.size.type (C.ext Γ (T.fam (Δ := Γ))))
  let P := (data T A B).reindex π
  let O := P.obj C.id (T.ex.code Z)
  have eo : O = (data T A B).obj π (T.ex.code Z) :=
    congrArg (fun τ ↦ (data T A B).obj τ (T.ex.code Z)) (C.comp_id π)
  have e : T.fixSize O = P.obj δ (T.fixSize (T.ex.code Z)) :=
    (P.obj_sub C.id (T.ex.code Z) δ).trans (congrArg (fun τ ↦ P.obj τ _) (C.id_comp δ))
  have p := compare_at T (T.univ.sub A π) (T.univ.sub B (T.univ.liftEl π A)) Z h eo
    (T.univ.sub_comp A π δ) (reindexed T A B (δ := π) (τ := δ) rfl) e
  have eq := map_eq T A B (C.comp π δ) (T.dia Z) (T.fixSize (T.ex.code Z)) (T.dropBound Z)
  (congrArg (fun f ↦ T.Invertible (T.collect e f)) eq).mpr p

end Poly

theorem ParametricTheory.polynomial_comparison (P : ParametricTheory C) :
    P.toCoreTheory.PolynomialExistsInverse :=
  fun _ A B ↦ Poly.literal_inverse P.toCoreTheory A B P.parametricity

end LaarakkerOttenVanDenBerg2026.V2.Theory
