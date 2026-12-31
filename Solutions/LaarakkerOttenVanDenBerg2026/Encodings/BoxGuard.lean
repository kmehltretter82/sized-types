import Solutions.LaarakkerOttenVanDenBerg2026.Encodings.Structure

/-! A recursive family of maps induces a map on bounded products.
The same proof of the bound is used for the function and the input. -/
namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ Λ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) (R A B : T.univ.Code Γ)

theorem arr_code_sub {R A : T.univ.Code Γ} {R' A' : T.univ.Code Δ}
    (er : T.univ.sub R σ = R') (ea : T.univ.sub A σ = A') :
    T.univ.sub (T.small.arrow R A) σ = T.small.arrow R' A' :=
  (T.small.arrow_sub T.smallSubstitution R A σ).trans (congrArg₂ T.small.arrow er ea)

abbrev guardedFn (f : C.Tm Γ (T.guarded R A B)) :=
  let π := @C.fst Γ (T.univ.el (T.small.arrow R A))
  let x := C.castTm (T.arrAt R A π) C.snd
  let ρ := @C.fst _ (C.tySub (T.univ.el R) π)
  let k := C.castTm (congrArg (T.functions.arr _) (T.functions.arr_sub _ _ π))
    (T.functions.sub f π)
  let g := C.castTm (T.functions.arr_sub _ _ ρ) (T.functions.app (T.functions.sub k ρ) C.snd)
  T.functions.lam (C.castTm (T.arrAt R B π).symm
    (T.functions.lam (T.functions.app g (T.functions.app (T.functions.sub x ρ) C.snd))))

theorem guardedFn_sub {R' A' B' : T.univ.Code Δ} {f : C.Tm Γ (T.guarded R A B)}
    {f' : C.Tm Δ (T.guarded R' A' B')} (er : T.univ.sub R σ = R')
    (ea : T.univ.sub A σ = A') (eb : T.univ.sub B σ = B') (h : Pull σ f f') :
    Pull σ (T.guardedFn R A B f) (T.guardedFn R' A' B' f') :=
  let ex := Universe.decode (T.arr_code_sub er ea)
  let ey := Universe.decode (T.arr_code_sub er eb)
  let r := Pull.lifted ex (Universe.decode er)
  let a := Pull.lifted ex (Universe.decode ea)
  let b := Pull.lifted ex (Universe.decode eb)
  have hx := ((Pull.liftVar ex).castL (T.arrAt R A _)).castR (T.arrAt R' A' _)
  have hk := ((h.liftFn ex).castL (congrArg (T.functions.arr _) (T.functions.arr_sub _ _ _))).castR
    (congrArg (T.functions.arr _) (T.functions.arr_sub _ _ _))
  have hg := ((((hk.liftFn r).app (Pull.liftVar r) (Pull.lifted r (arrTy T a b))).castL
    (T.functions.arr_sub _ _ _)).castR (T.functions.arr_sub _ _ _))
  have hu := hg.app ((hx.liftFn r).app (Pull.liftVar r) (Pull.lifted r a)) (Pull.lifted r b)
  Pull.lam ex ey (((Pull.lam r b hu).castL (T.arrAt R B _).symm).castR (T.arrAt R' B' _).symm)


theorem guardedFn_const (f : C.Tm Γ (T.hom A B)) :
    T.guardedFn R A B (T.functions.constFn (T.univ.el R) f) = T.postMap R A B f :=
  let π := @C.fst Γ (T.univ.el (T.small.arrow R A))
  let r := C.tySub (T.univ.el R) π
  let ρ := @C.fst _ r
  let g := T.functions.sub f π
  let x := C.castTm (T.arrAt R A π) C.snd
  let k := C.castTm (congrArg (T.functions.arr r) (T.functions.arr_sub _ _ π))
    (T.functions.sub (T.functions.constFn (T.univ.el R) f) π)
  have he : k = T.functions.constFn r g :=
    ((Pull.fn (T.functions.constFn _ f) π).castR _).unique (Pull.lam rfl
      (T.functions.arr_sub _ _ π) ((Pull.sub f C.fst).unComp (C.liftAs_fst _ _ _ rfl)
        ((Pull.fn f π).comp (Pull.sub _ ρ))))
  have h : C.castTm (T.functions.arr_sub _ _ ρ) (T.functions.app (T.functions.sub k ρ) C.snd) =
      T.functions.sub g ρ :=
    congrArg (C.castTm (T.functions.arr_sub _ _ ρ)) ((congrArg (fun w ↦ T.functions.app (T.functions.sub w ρ) C.snd) he).trans
      (T.functions.generic_beta (C.tmSub g ρ)))
  congrArg T.functions.lam (congrArg (C.castTm (T.arrAt R B π).symm)
    (congrArg T.functions.lam (congrArg (fun w ↦ T.functions.app w (T.functions.app (T.functions.sub x ρ) C.snd)) h)))

abbrev guardAll (R A B : T.Family Γ) (f : C.Tm Γ (T.guardPi R A B)) :=
  T.allMap (T.guardedFn R A B (T.products.unlam f))

theorem guardAll_sub {R A B : T.Family Γ} {R' A' B' : T.Family Δ}
    (er : T.univ.sub R (T.size.lift σ) = R') (ea : T.univ.sub A (T.size.lift σ) = A')
    (eb : T.univ.sub B (T.size.lift σ) = B') {f : C.Tm Γ (T.guardPi R A B)}
    {f' : C.Tm Δ (T.guardPi R' A' B')} (hf : Pull σ f f') :
    Pull σ (T.guardAll R A B f) (T.guardAll R' A' B' f') :=
  have he := arrTy T (Universe.decode er) (T.hom_sub ea eb)
  T.all_pull (T.arr_code_sub er ea) (T.arr_code_sub er eb)
    (T.guardedFn_sub R A B er ea eb ⟨he,T.size.unlam_subst T.products σ he hf.tm⟩)

theorem subBox {A : T.Family Γ} {A' : T.Family Δ} (e : T.univ.sub A (T.size.lift σ) = A') :
    T.univ.sub (T.boxObj A) (T.size.lift σ) = T.boxObj A' :=
  (T.size.box_sub T.small T.all T.sizeSubstitution T.smallSubstitution T.allSubstitution A σ).trans
    (congrArg T.boxObj e)


variable (T : CoreTheory C) (R A B : T.Family Γ)

abbrev boxGuardTarget :=
  T.hom (T.all.code (T.small.arrow R A)) (T.all.code (T.small.arrow R B))

theorem boxGuardTarget_sub (σ : C.Sub Δ Γ) :
    C.tySub (T.boxGuardTarget R A B) σ = T.boxGuardTarget (T.univ.sub R (T.size.lift σ))
      (T.univ.sub A (T.size.lift σ)) (T.univ.sub B (T.size.lift σ)) :=
  T.hom_sub (T.all_sub (T.arr_code_sub rfl rfl)) (T.all_sub (T.arr_code_sub rfl rfl))

def boxGuard : Arr T (T.guardPi R A B) (T.boxGuardTarget R A B) :=
  let π := @C.fst Γ (T.guardPi R A B)
  let r := T.univ.sub R (T.size.lift π)
  let a := T.univ.sub A (T.size.lift π)
  let b := T.univ.sub B (T.size.lift π)
  let x := C.castTm (T.guardPi_sub (R := R) (A := A) (B := B) (σ := π) rfl rfl rfl) C.snd
  T.functions.lam (C.castTm (T.boxGuardTarget_sub R A B π).symm (T.guardAll r a b x))

theorem boxGuard_beta (x : C.Tm Γ (T.guardPi R A B)) :
    T.functions.app (T.boxGuard R A B) x = T.guardAll R A B x := by
  let π := @C.fst Γ (T.guardPi R A B)
  have e (D : T.Family Γ) := family_triangle (ρ := π) (C.termSub_fst x) (T.family_id D)
  have hx := (Pull.varAt x).castL (T.guardPi_sub (σ := π) (R := R) (A := A) (B := B) rfl rfl rfl)
  have hp := T.guardAll_sub (e R) (e A) (e B) hx
  exact eq_of_heq ((T.functions.beta _ x).trans (hp.castL (T.boxGuardTarget_sub R A B π).symm).tm)

def partialBox :
    C.Tm _ (T.functions.arr (T.partialHom A B) (T.hom (T.boxObj A) (T.boxObj B))) :=
  C.castTm (congrArg (fun V ↦ T.functions.arr V (T.hom (T.boxObj A) (T.boxObj B)))
    (T.partial_ty A B).symm)
    (T.boxGuard T.size.boundCode (T.univ.sub A T.size.inner) (T.univ.sub B T.size.inner))

theorem partialBox_beta (h : C.Tm Γ (T.products.pi (T.size.type Γ) (T.hom A B))) :
    T.functions.app (T.partialBox A B) (T.size.restrict T.products T.functions h) =
      T.boxAt (T.products.unlam h) := by
  have aux {Λ : C.Ctx} {X X' Y : C.Ty Λ} (e : X = X') (v : Arr T X' Y) (x : C.Tm Λ X) :
      T.functions.app (C.castTm (congrArg (fun V ↦ T.functions.arr V Y) e.symm) v) x =
        T.functions.app v (C.castTm e x) := by cases e; rfl
  unfold partialBox
  erw [aux (T.partial_ty A B), T.boxGuard_beta, T.restrictions]
  unfold guardAll
  erw [T.products.beta, T.guardedFn_const]

variable (T : CoreTheory C) {R A B : T.Family Γ} {R' A' B' : T.Family Δ}

theorem boxGuard_pull (er : T.univ.sub R (T.size.lift σ) = R')
    (ea : T.univ.sub A (T.size.lift σ) = A') (eb : T.univ.sub B (T.size.lift σ) = B') :
    Pull σ (T.boxGuard R A B) (T.boxGuard R' A' B') := by
  let X := T.guardPi R A B
  let Y := T.guardPi R' A' B'
  let π := @C.fst Γ X
  let ρ := @C.fst Δ Y
  let h := T.guardPi_sub er ea eb
  let δ := C.liftAs σ _ _ h
  have lift {L : T.Family Γ} {L' : T.Family Δ} (e : T.univ.sub L (T.size.lift σ) = L') :
      T.univ.sub (T.univ.sub L (T.size.lift π)) (T.size.lift δ) =
        T.univ.sub L' (T.size.lift ρ) :=
    family_triangle (C.liftAs_fst _ _ _ h) (by
      subst L'
      exact (family_triangle (T := T) (A := L) (ρ := σ) (δ := ρ) rfl rfl).symm)
  have hv := ((Pull.liftVar h).castL (T.guardPi_sub (σ := π)
    (R := R) (A := A) (B := B) rfl rfl rfl)).castR
    (T.guardPi_sub (σ := ρ) (R := R') (A := A') (B := B') rfl rfl rfl)
  have hp := T.guardAll_sub (lift er) (lift ea) (lift eb) hv
  exact Pull.lam h (T.hom_sub (T.all_sub (T.arr_code_sub er ea)) (T.all_sub (T.arr_code_sub er eb)))
    ((hp.castL (T.boxGuardTarget_sub R A B π).symm).castR (T.boxGuardTarget_sub R' A' B' ρ).symm)

theorem partialBox_pull (ea : T.univ.sub A (T.size.lift σ) = A')
    (eb : T.univ.sub B (T.size.lift σ) = B') :
    Pull (T.size.lift σ) (T.partialBox A B) (T.partialBox A' B') :=
  ((T.boxGuard_pull (T.size.boundCode_sub T.sizeSubstitution σ) (T.subInner ea)
    (T.subInner eb)).castL _).castR _

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
