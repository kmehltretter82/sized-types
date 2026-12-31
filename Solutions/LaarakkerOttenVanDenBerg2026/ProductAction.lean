import Solutions.LaarakkerOttenVanDenBerg2026.ProductCoordinates

/-! # Action on the payload of a product with a fixed first factor -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) (R A B : T.univ.Code Γ)
    (σ : C.Sub Δ Γ) (r : C.Tm Δ (C.tySub (T.univ.el R) σ)) (a : C.Tm Δ (C.tySub (T.univ.el A) σ))

abbrev pairCtx := C.pair (C.pair σ r) (C.castTm (T.second_eq R A σ r).symm a)
abbrev splitProd := T.small.sigmaSplit R (T.univ.sub A C.fst)

theorem split_coords :
    C.comp (T.splitProd R A) (C.pair σ (T.coords R A σ r a)) = T.pairCtx R A σ r a := by
  let D := T.univ.sub A (@C.fst Γ (T.univ.el R))
  let p := C.pair σ (T.coords R A σ r a)
  let d := C.castExt (T.small.el_sigma R D)
  let y := C.castTm (T.second_eq R A σ r).symm a
  let b := C.castTm (DependentSums.second_ty _ (T.univ.el D) σ r).symm y
  have he : C.comp C.fst (C.comp d p) = σ := by
    rw [← C.assoc, C.castExt_fst, C.pair_fst]
  have h : Pull (C.comp d p) C.snd (T.sums.pair r b) := by
    have u : Pull d C.snd C.snd :=
      ⟨by rw [C.tySub_comp, C.castExt_fst, ← T.small.el_sigma], C.castExt_snd _⟩
    exact (u.comp (Pull.var _ _)).ofCastR.ofCastR
  unfold splitProd SmallTypeConstructors.sigmaSplit
  rw [C.assoc, T.sums.split_at _ _ T.sumSubstitution he _ h]
  apply C.pair_unique
  · rw [DependentSums.unpack, C.pair_fst, T.sums.fst_pair]
  · exact (T.sums.unpack_snd _ _ _ _).tm.trans
      ((T.sums.snd_pair _ _).trans (C.castTm_heq _ _))



abbrev prodBase := C.comp (@C.fst Γ (T.univ.el R)) (@C.fst _ (T.univ.el (T.univ.sub A C.fst)))
abbrev genericLeft := C.castTm (C.tySub_comp (T.univ.el R) C.fst
  (@C.fst _ (T.univ.el (T.univ.sub A (@C.fst Γ (T.univ.el R)))))) (C.tmSub C.snd C.fst)
abbrev genericRight : C.Tm _ (C.tySub (T.univ.el A) (T.prodBase R A)) :=
  C.castTm ((congrArg (fun X ↦ C.tySub X C.fst) (T.univ.el_sub A C.fst).symm).trans
    (C.tySub_comp _ _ _)) C.snd

theorem prodBase_pair : C.comp (T.prodBase R A) (T.pairCtx R A σ r a) = σ := by
  rw [prodBase, C.assoc, pairCtx, C.pair_fst, C.pair_fst]

theorem generic_right_at : Pull (T.pairCtx R A σ r a) (T.genericRight R A) a :=
  ((Pull.var _ _).ofCastR).castL _

theorem forget_at :
    T.functions.app (T.functions.sub (T.small.forgetFirst T.functions R A) σ)
      (T.coords R A σ r a) = a := by
  have h := (Pull.sub _ (T.splitProd R A)).unComp (T.split_coords R A σ r a)
    (T.generic_right_at R A σ r a).ofCastL
  exact (Pull.evalSub T.functions _ _).ofCastL.unique h

abbrev onProduct (f : C.Tm Γ (T.hom A B)) := T.small.productMap T.functions R A B f

theorem product_at (f : C.Tm Γ (T.hom A B)) :
    T.functions.app (T.functions.sub (T.onProduct R A B f) σ) (T.coords R A σ r a) =
      T.coords R B σ r (T.functions.app (T.functions.sub f σ) a) := by
  have e := T.prodBase_pair R A σ r a
  have er : Pull (T.pairCtx R A σ r a) (T.genericLeft R A) r :=
    ((Pull.var σ r).over).castL _
  have eb := Pull.app_sub f e (T.generic_right_at R A σ r a)
  have hc := Pull.coords (T := T) ((C.tySub_comp (T.productTy R B) _ _).trans
    (congrArg (C.tySub _) e)) er eb
  have h := (Pull.sub _ (T.splitProd R A)).unComp (T.split_coords R A σ r a) hc
  exact (Pull.evalSub T.functions _ _).ofCastL.unique h

end CoreTheory

theorem FunctionTypes.ext {F : FunctionTypes C} {X Y : C.Ty Γ} {f g : C.Tm Γ (F.arr X Y)}
    (e : F.app (F.sub f C.fst) C.snd = F.app (F.sub g C.fst) C.snd) : f = g :=
  (F.eta f).symm.trans ((congrArg F.lam e).trans (F.eta g))

namespace CoreTheory
variable (T : CoreTheory C) (R A B D : T.univ.Code Γ)

theorem product_id : T.onProduct R A A (T.functions.identity _) = T.functions.identity _ := by
  apply FunctionTypes.ext
  rw [← T.coords_eta R A C.fst C.snd, T.product_at, T.functions.id_at, T.functions.id_at]

theorem product_comp (g : C.Tm Γ (T.hom B D)) (f : C.Tm Γ (T.hom A B)) :
    T.onProduct R A D (T.functions.compose g f) =
      T.functions.compose (T.onProduct R B D g) (T.onProduct R A B f) := by
  apply FunctionTypes.ext
  rw [← T.coords_eta R A C.fst C.snd, T.product_at, T.functions.comp_at,
    T.functions.comp_at, T.product_at, T.product_at]

end CoreTheory

namespace Pull

theorem of_generic {F : FunctionTypes C} {X Y : C.Ty Γ} {X' Y' : C.Ty Δ}
    {f : C.Tm Γ (F.arr X Y)} {f' : C.Tm Δ (F.arr X' Y')}
    (ex : C.tySub X σ = X') (ey : C.tySub Y σ = Y')
    (h : Pull (C.liftAs σ X X' ex)
      (F.app (F.sub f C.fst) C.snd) (F.app (F.sub f' C.fst) C.snd)) :
    Pull σ f f' := by
  have k := lam (F := F) ex ey h
  erw [F.eta, F.eta] at k
  exact k

variable {R A B : T.univ.Code Γ} {R' A' B' : T.univ.Code Δ}

theorem product_components (er : T.univ.sub R σ = R') (ea : T.univ.sub A σ = A') :
    let τ := C.liftAs σ _ _ (Universe.decode (T.product_sub er ea))
    Pull τ (T.left R A C.fst C.snd) (T.left R' A' C.fst C.snd) ∧
    Pull τ (T.right R A C.fst C.snd) (T.right R' A' C.fst C.snd) :=
  coordinates (liftVar _) (lifted _ (Universe.decode er)) (lifted _ (Universe.decode ea))

theorem product {f : C.Tm Γ (T.hom A B)} {f' : C.Tm Δ (T.hom A' B')}
    (er : T.univ.sub R σ = R') (ea : T.univ.sub A σ = A') (eb : T.univ.sub B σ = B')
    (hf : Pull σ f f') : Pull σ (T.onProduct R A B f) (T.onProduct R' A' B' f') := by
  have ex := Universe.decode (T.product_sub er ea)
  have ey := Universe.decode (T.product_sub er eb)
  apply of_generic ex ey
  rw [← T.coords_eta R A C.fst C.snd, ← T.coords_eta R' A' C.fst C.snd, T.product_at, T.product_at]
  obtain ⟨hl, hr⟩ := product_components (T := T) er ea
  exact coords (lifted ex ey) hl ((hf.liftFn ex).app hr (lifted ex (Universe.decode eb)))

theorem forget (er : T.univ.sub R σ = R') (ea : T.univ.sub A σ = A') :
    Pull σ (T.small.forgetFirst T.functions R A) (T.small.forgetFirst T.functions R' A') := by
  apply of_generic (Universe.decode (T.product_sub er ea)) (Universe.decode ea)
  rw [← T.coords_eta R A C.fst C.snd, ← T.coords_eta R' A' C.fst C.snd, T.forget_at, T.forget_at]
  exact (product_components (T := T) er ea).2

end Pull
end LaarakkerOttenVanDenBerg2026.V2.Theory
