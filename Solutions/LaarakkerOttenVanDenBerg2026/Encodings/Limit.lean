import Solutions.LaarakkerOttenVanDenBerg2026.Encodings.Uniform

/-! Naturality of restriction to all smaller sizes. -/
namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ Λ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) {A B : T.Family Γ} {A' B' : T.Family Δ}
    {X Y R : T.univ.Code Γ} {X' Y' R' : T.univ.Code Δ}

abbrev arrowConst (R : T.univ.Code Γ) (x : C.Tm Γ (T.univ.el X)) :=
  C.castTm (T.small.el_arrow T.functionProducts R X).symm (T.functions.constFn (T.univ.el R) x)

theorem const_pull (er : T.univ.sub R σ = R') (ex : T.univ.sub X σ = X')
    {x : C.Tm Γ (T.univ.el X)} {x' : C.Tm Δ (T.univ.el X')} (hx : Pull σ x x') :
    Pull σ (T.arrowConst R x) (T.arrowConst R' x') :=
  have k : Pull σ (T.functions.constFn (T.univ.el R) x) (T.functions.constFn (T.univ.el R') x') :=
    Pull.lam (Universe.decode er) (Universe.decode ex) ((Pull.sub _ _).unComp
      (C.liftAs_fst _ _ _ (Universe.decode er)) (hx.comp (Pull.sub _ _)))
  (k.castL _).castR _

theorem post_value (R : T.univ.Code Γ) (f : C.Tm Γ (T.hom X Y))
    (x : C.Tm Γ (T.univ.el (T.small.arrow R X))) :
    C.castTm (T.small.el_arrow T.functionProducts R Y) (T.functions.app (T.postMap R X Y f) x) =
    T.functions.compose f (C.castTm (T.small.el_arrow T.functionProducts R X) x) :=
  let π := @C.fst Γ (T.univ.el (T.small.arrow R X))
  have k := (Pull.fn f π).unComp (C.termSub_fst x) (Pull.ident f)
  have a := ((Pull.varAt x).castL (T.arrAt R X π)).castR (T.small.el_arrow T.functionProducts R X)
  have b := k.compose a (C.tySub_fst_termSub _ _) (C.tySub_fst_termSub _ _) (C.tySub_fst_termSub _ _)
  eq_of_heq ((C.castTm_heq _ _).trans ((T.functions.beta _ x).trans
    (b.castL (T.arrAt R Y π).symm).tm))

theorem post_const (R : T.univ.Code Γ) (f : C.Tm Γ (T.hom X Y)) (x : C.Tm Γ (T.univ.el X)) :
    T.functions.app (T.postMap R X Y f) (T.arrowConst R x) = T.arrowConst R (T.functions.app f x) :=
  let π := @C.fst Γ (T.univ.el R)
  have h : C.castTm (T.small.el_arrow T.functionProducts R X) (T.arrowConst R x) =
      T.functions.constFn (T.univ.el R) x := eq_of_heq ((C.castTm_heq _ _).trans (C.castTm_heq _ _))
  have k : T.functions.compose f (T.functions.constFn (T.univ.el R) x) =
      T.functions.constFn (T.univ.el R) (T.functions.app f x) :=
    congrArg T.functions.lam ((congrArg (T.functions.app (T.functions.sub f π))
      (T.functions.generic_beta (C.tmSub x π))).trans (T.functions.app_sub f x π).symm)
  have p := (T.post_value R f (T.arrowConst R x)).trans
    ((congrArg (T.functions.compose f) h).trans k)
  eq_of_heq ((C.castTm_heq _ _).symm.trans ((heq_of_eq p).trans (C.castTm_heq _ _).symm))

abbrev restrictAll (x : C.Tm Γ (T.univ.el (T.all.code A))) :=
  T.size.forallBound T.small T.all x
abbrev atInner (x : C.Tm Γ (T.univ.el (T.all.code A))) :=
  C.castTm (T.univ.el_sub A T.size.inner) (C.tmSub (T.all.unlam x) T.size.inner)

theorem restrict_eq (x : C.Tm Γ (T.univ.el (T.all.code A))) :
    T.restrictAll x = T.all.lam (T.all.lam (T.arrowConst T.size.boundCode (T.atInner x))) :=
  let V := T.univ.sub A T.size.inner
  let w := T.atInner x
  let b := C.tmSub w (@C.fst _ T.size.bound)
  have e := T.univ.el_sub V (@C.fst _ T.size.bound)
  have k : HEq (T.products.lam (C.castTm e b)) (T.products.lam b) :=
    (show ∀ {D : C.Ty _} (k : C.tySub (T.univ.el V) (@C.fst _ T.size.bound) = D),
      HEq (T.products.lam (C.castTm k b)) (T.products.lam b) from
      fun {_} k ↦ match k with | rfl => HEq.rfl) e
  congrArg T.all.lam (congrArg T.all.lam (eq_of_heq ((C.castTm_heq _ _).trans
    (k.trans ((T.functionProducts.lam_eq b).symm.trans (C.castTm_heq _ _).symm)))))


theorem restrict_sub (ea : T.univ.sub A (T.size.lift σ) = A')
    {x : C.Tm Γ (T.univ.el (T.all.code A))} {x' : C.Tm Δ (T.univ.el (T.all.code A'))}
    (h : Pull σ x x') : Pull σ (T.restrictAll x) (T.restrictAll x') :=
  have k := T.all_natural ea x x' h
  have p := ((Pull.sub (T.all.unlam x) T.size.inner).unComp (T.size.inner_lift σ)
    (k.comp (Pull.sub (T.all.unlam x') T.size.inner))).castL (T.univ.el_sub A T.size.inner)
  let er := T.size.boundCode_sub T.sizeSubstitution σ
  have c := T.const_pull er (T.subInner ea) (p.castR (T.univ.el_sub A' T.size.inner))
  (T.restrict_eq x).symm ▸ (T.restrict_eq x').symm ▸
    T.lam_all (T.subBox ea) (T.lam_all (T.arr_code_sub er (T.subInner ea)) c)

theorem restrict_natural (f : C.Tm _ (T.hom A B)) (x : C.Tm Γ (T.univ.el (T.all.code A))) :
    T.functions.app (T.allMap (T.boxAt f)) (T.restrictAll x) =
      T.restrictAll (T.functions.app (T.allMap f) x) :=
  let v := SmallHom.sub T.univ T.functions f T.size.inner
  let z := T.functions.app (T.allMap f) x
  have ex (X : T.Family Γ) (y : C.Tm Γ (T.univ.el (T.all.code X))) :
      T.all.unlam (T.restrictAll y) = T.all.lam (T.arrowConst T.size.boundCode (T.atInner y)) :=
    (congrArg T.all.unlam (T.restrict_eq y)).trans (T.all.beta _)
  have he : T.functions.app v (T.atInner x) = T.atInner z :=
    have k := (Pull.small f T.size.inner).app
      ((Pull.sub (T.all.unlam x) T.size.inner).castR (T.univ.el_sub A T.size.inner)) (T.univ.el_sub _ _)
    k.unique ((congrArg (fun w ↦ Pull T.size.inner w (T.atInner z)) (T.all_value f x)).mp
      ((Pull.sub _ _).castR _))
  have p := (T.all_value (T.postMap T.size.boundCode _ _ v)
    (T.all.lam (T.arrowConst T.size.boundCode (T.atInner x)))).trans
      ((congrArg (T.functions.app _) (T.all.beta _)).trans
        ((T.post_const T.size.boundCode v _).trans (congrArg (T.arrowConst T.size.boundCode) he)))
  T.all_inj ((T.all_value (T.boxAt f) (T.restrictAll x)).trans
    ((congrArg (T.functions.app (T.boxAt f)) (ex A x)).trans
      ((T.all_inj (p.trans (T.all.beta _).symm)).trans (ex B z).symm)))

abbrev limits (A : T.Family Γ) :=
  Parametricity.allLtMap T.size T.functions T.small T.all T.sizeSubstitution T.smallSubstitution
    T.allSubstitution A

abbrev psi (A : T.Family Γ) := T.down (T.limits A)
abbrev limitsTy (A : T.Family Γ) (σ : C.Sub Δ Γ) :=
  Universe.decode (T.all_sub (T.subBox (A := A) (σ := σ) rfl))

theorem limits_plug (A : T.Family Γ) :
    T.plug (T.limits A) =
      C.castTm (T.limitsTy A C.fst).symm (T.restrictAll (C.castTm (T.allTy_sub A C.fst) C.snd)) :=
  T.functions.generic_beta _

theorem limits_sub (ea : T.univ.sub A (T.size.lift σ) = A') :
    Pull σ (T.limits A) (T.limits A') :=
  let π := @C.fst Γ (T.univ.el (T.all.code A))
  let ρ := @C.fst Δ (T.univ.el (T.all.code A'))
  let ex := Universe.decode (T.all_sub ea)
  let e := C.liftAs_fst σ _ _ ex
  have ha := family_triangle (ρ := π) e
    ((congrArg (T.univ.sub A) (T.size.lift_comp σ ρ).symm).trans
      ((T.univ.sub_comp _ _ _).symm.trans (congrArg (fun U ↦ T.univ.sub U (T.size.lift ρ)) ea)))
  have hp := T.restrict_sub ha (((Pull.liftVar ex).castL (T.allTy_sub A π)).castR (T.allTy_sub A' ρ))
  Pull.lam ex (Universe.decode (T.all_sub (T.subBox ea)))
    ((hp.castL (T.limitsTy A π).symm).castR (T.limitsTy A' ρ).symm)

theorem psi_sub (ea : T.univ.sub A (T.size.lift σ) = A') :
    Pull (T.size.lift σ) (T.psi A) (T.psi A') :=
  T.down_sub (T.all_sub ea) (T.subBox ea) (T.limits_sub ea)


theorem limits_value (x : C.Tm Γ (T.univ.el (T.all.code A))) :
    T.functions.app (T.limits A) x = T.restrictAll x :=
  let π := @C.fst Γ (T.univ.el (T.all.code A))
  have ea := family_triangle (C.termSub_fst x) (T.family_id A)
  have p := T.restrict_sub ea ((Pull.varAt x).castL (T.allTy_sub A π))
  eq_of_heq ((T.functions.beta _ x).trans (p.castL (T.limitsTy A π).symm).tm)

theorem at_generic {X Y : T.univ.Code Γ} {f g : C.Tm Γ (T.hom X Y)}
    {U V : T.univ.Code (C.ext Γ (T.univ.el X))}
    {a b : C.Tm _ (T.hom U V)}
    (ex : T.univ.sub X C.fst = U) (ey : T.univ.sub Y C.fst = V)
    (hf : Pull C.fst f a) (hg : Pull C.fst g b)
    (h : ∀ x, T.functions.app a x = T.functions.app b x) : f = g :=
  have v := (Pull.ident (@C.snd Γ (T.univ.el X))).castR (Universe.decode ex)
  let e := (C.tySub_id _).trans (Universe.decode ey)
  have p := ((Pull.fn f C.fst).align hf).app v e
  have q := ((Pull.fn g C.fst).align hg).app v e
  FunctionTypes.ext (eq_of_heq ((C.tmSub_id _).symm.trans (p.tm.trans
    ((heq_of_eq (h _)).trans (q.tm.symm.trans (C.tmSub_id _))))))

theorem limits_natural (f : C.Tm _ (T.hom A B)) :
    T.functions.compose (T.allMap (T.boxAt f)) (T.limits A) =
      T.functions.compose (T.limits B) (T.allMap f) :=
  let π := @C.fst Γ (T.univ.el (T.all.code A))
  let ea : T.univ.sub A (T.size.lift π) = _ := rfl
  let eb : T.univ.sub B (T.size.lift π) = _ := rfl
  have hf := Pull.small f (T.size.lift π)
  have ht := T.all_pull (T.subBox ea) (T.subBox eb) (T.box_pull ea eb hf)
  T.at_generic (T.all_sub ea) (T.all_sub (T.subBox eb))
    (ht.compose (T.limits_sub ea) (Universe.decode (T.all_sub ea))
      (Universe.decode (T.all_sub (T.subBox ea))) (Universe.decode (T.all_sub (T.subBox eb))))
    ((T.limits_sub eb).compose (T.all_pull ea eb hf) (Universe.decode (T.all_sub ea))
      (Universe.decode (T.all_sub eb)) (Universe.decode (T.all_sub (T.subBox eb))))
    (fun x ↦ by erw [T.comp_value, T.comp_value, T.limits_value, T.limits_value, T.restrict_natural]
                rfl)

theorem psi_natural (f : C.Tm _ (T.hom A B)) :
    T.functions.compose (T.boxAt f) (T.psi A) =
      T.functions.compose (T.psi B) (T.weaken (T.allMap f)) :=
  (T.down_post (T.limits A) (T.boxAt f)).symm.trans
    ((congrArg T.down (T.limits_natural f)).trans (T.down_pre _ _))

theorem repeat_sub (ex : T.univ.sub X σ = X') : Pull σ (repeatAll T X) (repeatAll T X') :=
  T.up_sub ex (T.sub_fixed ex) (Pull.identity _ (Universe.decode (T.sub_fixed ex)))

theorem insert_sub (ex : T.univ.sub X σ = X') :
    Pull (T.size.lift σ) (insert T X) (insert T X') :=
  let a := T.sub_fixed ex
  (T.psi_sub a).compose (T.repeat_sub ex).weaken (Universe.decode a)
    (Universe.decode (T.sub_fixed (T.all_sub a))) (Universe.decode (T.subBox a))

theorem repeat_comp (f : C.Tm _ (T.hom (T.fixSize X) A)) :
    T.functions.compose (T.allMap f) (repeatAll T X) = T.up f :=
  T.down_inj ((T.down_post _ _).trans
    ((congrArg (T.functions.compose f) (T.down_up (T.functions.identity (T.univ.el (T.fixSize X))))).trans
      ((T.functions.comp_id f).trans (T.down_up f).symm)))

theorem insert_comp (f : C.Tm _ (T.hom (T.fixSize X) A)) :
    T.functions.compose (T.boxAt f) (insert T X) =
      T.functions.compose (T.psi A) (T.weaken (T.up f)) :=
  let r := repeatAll T X
  (T.functions.assoc _ (T.psi (T.fixSize X)) (T.weaken r)).symm.trans
    ((congrArg (fun z ↦ T.functions.compose z (T.weaken r)) (T.psi_natural f)).trans
      ((T.functions.assoc _ _ _).trans (congrArg (T.functions.compose (T.psi A))
        ((T.weaken_comp _ _).symm.trans (congrArg T.weaken (T.repeat_comp f))))))
end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
