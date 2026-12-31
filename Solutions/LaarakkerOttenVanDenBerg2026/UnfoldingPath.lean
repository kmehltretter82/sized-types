import Solutions.LaarakkerOttenVanDenBerg2026.GuardComputation

/-! # The new unfolding witness determined by a comparison -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) (A : C.Ty (C.ext Γ (T.size.type Γ)))
abbrev sectionsTy := T.products.pi (T.size.type Γ) A
abbrev boundTy := T.size.bounded T.products T.functions A
abbrev recStepTy := T.products.pi (T.size.type Γ) (T.functions.arr (T.boundTy A) A)
abbrev restricted (x : C.Tm Γ (T.sectionsTy A)) := T.size.restrict T.products T.functions x
abbrev eqTy (f : C.Tm Γ (T.recStepTy A)) (x : C.Tm Γ (T.sectionsTy A)) :=
  T.size.fixedPointEquation T.products T.functions A f x

variable (f : C.Tm Γ (T.recStepTy A)) (x y : C.Tm Γ (T.sectionsTy A))
abbrev innerTerm := C.tmSub (T.products.unlam x) T.size.inner
abbrev compareTy := T.products.homotopyType T.identities x y
abbrev boundInput := T.guardInput (T.size.type _) T.size.bound (T.innerTerm A x) (T.innerTerm A y)

theorem bound_input : T.boundTy (T.pointPaths A x y) = T.boundInput A x y :=
  congrArg (fun V ↦ T.products.pi (T.size.type (C.ext Γ (T.size.type Γ)))
    (T.functions.arr T.size.bound V)) (T.identities.id_sub _ _ T.size.inner)

def boundArrow : Arr T (T.boundTy (T.pointPaths A x y))
    (T.identities.id (T.boundTy A) (T.restricted A x) (T.restricted A y)) :=
  C.castTm (congrArg (fun V ↦ T.functions.arr V
    (T.identities.id (T.boundTy A) (T.restricted A x) (T.restricted A y)))
    (T.bound_input A x y).symm)
    (T.guardArrowPath _ T.size.bound (T.innerTerm A x) (T.innerTerm A y))

abbrev boundPath (e : C.Tm Γ (T.compareTy A x y)) :=
  T.guardPath (C.castTm (T.bound_input A x y) (T.restricted (T.pointPaths A x y) e))

theorem bound_beta (e : C.Tm Γ (T.compareTy A x y)) :
    T.functions.app (T.boundArrow A x y) (T.restricted (T.pointPaths A x y) e) =
      T.boundPath A x y e := by
  have aux {Λ : C.Ctx} {X X' Y : C.Ty Λ} (h : X = X') (v : Arr T X' Y) (z : C.Tm Λ X) :
      T.functions.app (C.castTm (congrArg (fun V ↦ T.functions.arr V Y) h.symm) v) z =
        T.functions.app v (C.castTm h z) := by cases h; rfl
  unfold boundArrow
  erw [aux (T.bound_input A x y), T.guardArrowPath_beta]

abbrev startPath (p : C.Tm Γ (T.eqTy A f x)) (e : C.Tm Γ (T.compareTy A x y)) :=
  T.concat (T.products.unlam p)
    (T.pathImage (T.products.unlam f) (T.restricted A x) (T.restricted A y) (T.boundPath A x y e))

def update (p : C.Tm Γ (T.eqTy A f x)) (e : C.Tm Γ (T.compareTy A x y)) :
    C.Tm Γ (T.eqTy A f y) :=
  T.products.lam (T.changeStart (T.products.unlam e) (T.startPath A f x y p e))

abbrev refPoint := T.products.lam (T.identities.refl (T.products.unlam x))

theorem bound_refl : Joined T (T.boundPath A x x (T.refPoint A x)) (T.identities.refl _) := by
  have he : C.castTm (T.bound_input A x x)
      (T.restricted (T.pointPaths A x x) (T.refPoint A x)) =
      T.guardFamily (T.size.type _) T.size.bound (T.identities.refl (T.innerTerm A x)) := by
    have aux {Λ : C.Ctx} (X : C.Ty Λ) (G : C.Ty (C.ext Λ X)) {Y Y' : C.Ty (C.ext Λ X)}
        (e : Y = Y') {a : C.Tm _ Y} {b : C.Tm _ Y'} (h : HEq a b) :
        C.castTm (congrArg (fun V ↦ T.products.pi X (T.functions.arr G V)) e)
          (T.guardFamily X G a) = T.guardFamily X G b := by cases e; cases h; rfl
    apply aux _ _ (T.identities.id_sub _ _ T.size.inner)
    unfold refPoint
    erw [T.products.beta]
    exact T.identities.refl_sub _ _
  unfold boundPath
  rw [he]
  exact T.guard_refl _ _ _

theorem concat_change {X : C.Ty Γ} {a b c : C.Tm Γ X} (p : C.Tm Γ (T.identities.id X a b))
    {u v : C.Tm Γ (T.identities.id X b c)} (h : Joined T u v) :
    Joined T (T.concat p u) (T.concat p v) := by
  let I := T.identities
  let π := @C.fst Γ (I.id X b c)
  let d := C.castTm (I.id_sub b c π) C.snd
  let p' := C.castTm (I.id_sub a b π) (C.tmSub p π)
  have aux (w : C.Tm Γ (I.id X b c)) :
      Pull (C.termSub w) (C.castTm (I.id_sub a c π).symm (T.concat p' d)) (T.concat p w) := by
    have wk {Y : C.Ty Γ} (z : C.Tm Γ Y) := (Pull.sub z π).unComp (C.termSub_fst w) (Pull.ident z)
    exact (Pull.concat (wk a) (wk b) (wk c) ((wk p).castL _) ((Pull.varAt w).castL _)).castL _
  exact h.through (aux u) (aux v)

theorem change_path {X : C.Ty Γ} {a b c : C.Tm Γ X} {u v : C.Tm Γ (T.identities.id X a b)}
    (p : C.Tm Γ (T.identities.id X a c)) (h : Joined T u v) :
    Joined T (T.changeStart u p) (T.changeStart v p) := by
  let I := T.identities
  let π := @C.fst Γ (I.id X a b)
  let d := C.castTm (I.id_sub a b π) C.snd
  let p' := C.castTm (I.id_sub a c π) (C.tmSub p π)
  have aux (w : C.Tm Γ (I.id X a b)) :
      Pull (C.termSub w) (C.castTm (I.id_sub b c π).symm (T.changeStart d p')) (T.changeStart w p) := by
    have wk {Y : C.Ty Γ} (z : C.Tm Γ Y) := (Pull.sub z π).unComp (C.termSub_fst w) (Pull.ident z)
    exact (Pull.changeStart (wk a) (wk b) (wk c) ((Pull.varAt w).castL _) ((wk p).castL _)).castL _
  exact h.through (aux u) (aux v)

theorem update_refl (p : C.Tm Γ (T.eqTy A f x)) :
    Joined T (T.update A f x x p (T.refPoint A x)) p := by
  have h := (T.bound_refl A x).ap (T.apArrow (T.products.unlam f) _ _)
  erw [T.apArrow_app, T.apArrow_app] at h
  unfold pathImage at h
  erw [InternalPath.ap_refl] at h
  have r := T.concat_change (T.products.unlam p) h
  erw [T.concat_refl] at r
  apply T.pi_join
  unfold update refPoint
  erw [T.products.beta, T.products.beta, T.change_refl]
  exact r

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
