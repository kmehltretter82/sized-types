import Solutions.LaarakkerOttenVanDenBerg2026.ProductAction

/-! # Proposition 4, bounded existential quantification is functorial -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) {A B D : T.Family Γ}

abbrev dia (A : T.Family Γ) := T.size.diamond T.small T.ex A
abbrev under (A : T.Family Γ) := T.productCode T.size.boundCode (T.univ.sub A T.size.inner)
abbrev underMap (f : C.Tm _ (T.hom A B)) :=
  T.onProduct T.size.boundCode _ _ (SmallHom.sub T.univ T.functions f T.size.inner)
abbrev diaMap (f : C.Tm _ (T.hom A B)) :=
  T.ex.map T.functions (T.under A) (T.under B) (T.underMap f)

theorem dia_id (A : T.Family Γ) :
    Joined T (T.diaMap (A := A) (B := A) (T.functions.identity _))
      (T.functions.identity _) := by
  have e := (Pull.small (U := T.univ) (X := A) (Y := A)
    (T.functions.identity (T.univ.el A)) T.size.inner).unique
    (Pull.identity _ (T.univ.el_sub _ _))
  unfold diaMap underMap
  rw [e, T.product_id]
  exact T.exists_identity _

theorem dia_comp (g : C.Tm _ (T.hom B D)) (f : C.Tm _ (T.hom A B)) :
    Joined T (T.diaMap (T.functions.compose g f))
      (T.functions.compose (T.diaMap g) (T.diaMap f)) := by
  have e := (Pull.small (T.functions.compose g f) T.size.inner).unique
    ((Pull.small g _).compose (Pull.small f _) (T.univ.el_sub _ _) (T.univ.el_sub _ _) (T.univ.el_sub _ _))
  unfold diaMap underMap
  rw [e, T.product_comp]
  exact T.exists_comp _ _ _ _ _

theorem at_diamond (f : C.Tm Γ (T.shom A B)) :
    T.atSize (Sized.diamondMap T.size T.functions T.small T.all T.functionProducts T.ex f) =
      T.diaMap (T.atSize f) :=
  Sized.eval_ofAt _ _ _ _ T.functionProducts (T.diaMap (T.atSize f))

theorem at_comp (g : C.Tm Γ (T.shom B D)) (f : C.Tm Γ (T.shom A B)) :
    T.atSize (T.scomp g f) = T.functions.compose (T.atSize g) (T.atSize f) :=
  Sized.eval_ofAt _ _ _ _ T.functionProducts _

theorem at_id (A : T.Family Γ) :
    T.atSize (Sized.identity T.size T.functions T.small T.all T.functionProducts A) =
      T.functions.identity (T.univ.el A) :=
  Sized.eval_ofAt _ _ _ _ T.functionProducts _

theorem diamond_laws (Γ : C.Ctx) : Sized.DiamondFunctorLaws T Γ := by
  constructor
  · intro A
    apply T.shom_path
    erw [T.at_diamond, T.at_id, T.at_id]
    exact T.dia_id _
  · intro A B D g f
    apply T.shom_path
    erw [T.at_diamond, T.at_comp, T.at_comp, T.at_diamond, T.at_diamond]
    exact T.dia_comp _ _

theorem subInner {A' : T.Family Δ} (e : T.univ.sub A (T.size.lift σ) = A') :
    T.univ.sub (T.univ.sub A T.size.inner) (T.size.lift (T.size.lift σ)) =
      T.univ.sub A' T.size.inner := by
  rw [T.univ.sub_comp, T.size.inner_lift, ← T.univ.sub_comp, e]

theorem subUnder {A' : T.Family Δ} (e : T.univ.sub A (T.size.lift σ) = A') :
    T.univ.sub (T.under A) (T.size.lift (T.size.lift σ)) = T.under A' :=
  T.product_sub (T.size.boundCode_sub T.sizeSubstitution σ) (T.subInner e)

theorem subDia {A' : T.Family Δ} (e : T.univ.sub A (T.size.lift σ) = A') :
    T.univ.sub (T.dia A) (T.size.lift σ) = T.dia A' :=
  (T.exSubstitution.code_sub _ _).trans (congrArg T.ex.code (T.subUnder e))

end CoreTheory

theorem Pull.diamond {A B : T.Family Γ} {A' B' : T.Family Δ}
    {f : C.Tm _ (T.hom A B)} {f' : C.Tm _ (T.hom A' B')}
    (h : Pull (T.size.lift σ) f f') (ea : T.univ.sub A (T.size.lift σ) = A')
    (eb : T.univ.sub B (T.size.lift σ) = B') :
    Pull (T.size.lift σ) (T.diaMap f) (T.diaMap f') :=
  Pull.ex_map T.exTermSubstitution (T.subUnder ea) (T.subUnder eb)
    (Pull.product (T.size.boundCode_sub T.sizeSubstitution σ) (T.subInner ea) (T.subInner eb)
      ((Pull.small _ _).unComp (T.size.inner_lift σ) (h.comp (Pull.small _ _))))

end LaarakkerOttenVanDenBerg2026.V2.Theory
