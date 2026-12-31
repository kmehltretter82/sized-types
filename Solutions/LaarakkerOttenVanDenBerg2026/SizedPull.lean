import Solutions.LaarakkerOttenVanDenBerg2026.ArrowLaws

/-! # Reindexing size-indexed arrows and their pointwise composition -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C)

abbrev Family (Γ : C.Ctx) := T.univ.Code (C.ext Γ (T.size.type Γ))
abbrev hom (A B : T.univ.Code Γ) := T.functions.arr (T.univ.el A) (T.univ.el B)
abbrev shom (A B : T.Family Γ) := T.univ.el (Sized.homCode T.size T.small T.all A B)
abbrev atSize {A B : T.Family Γ} (f : C.Tm Γ (T.shom A B)) :=
  Sized.eval T.size T.functions T.small T.all T.functionProducts f
abbrev absorb {A B : T.Family Γ} (f : C.Tm _ (T.hom A B)) :=
  Sized.ofAt T.size T.functions T.small T.all T.functionProducts f
abbrev scomp {A B D : T.Family Γ} (g : C.Tm Γ (T.shom B D)) (f : C.Tm Γ (T.shom A B)) :=
  Sized.compose T.size T.functions T.small T.all T.functionProducts g f
abbrev constantMap {A B : T.univ.Code Γ} (f : C.Tm Γ (T.hom A B)) :=
  T.absorb (SmallHom.sub T.univ T.functions f (@C.fst Γ (T.size.type Γ)))
abbrev exMap {A B : T.Family Γ} (f : C.Tm Γ (T.shom A B)) :=
  T.ex.map T.functions A B (T.atSize f)

theorem shom_sub {A B : T.Family Γ} {A' B' : T.Family Δ}
    (ea : T.univ.sub A (T.size.lift σ) = A') (eb : T.univ.sub B (T.size.lift σ) = B') :
    C.tySub (T.shom A B) σ = T.shom A' B' := by
  subst A' B'
  exact Sized.homType_sub _ _ _ T.smallSubstitution T.allSubstitution _ _ _

theorem hom_sub {A B : T.univ.Code Γ} {A' B' : T.univ.Code Δ}
    (ea : T.univ.sub A σ = A') (eb : T.univ.sub B σ = B') :
    C.tySub (T.hom A B) σ = T.hom A' B' :=
  arrTy T (Universe.decode ea) (Universe.decode eb)

theorem shom_path {A B : T.Family Γ} {a b : C.Tm Γ (T.shom A B)}
    (h : Joined T (T.atSize a) (T.atSize b)) : Joined T a b :=
  Joined.all (T.restore_path (T.small.el_arrow T.functionProducts A B) h)

end CoreTheory

namespace Pull

theorem small {U : Universe C} {F : FunctionTypes C} {X Y : U.Code Γ}
    (f : SmallHom U F X Y) (σ : C.Sub Δ Γ) : Pull σ f (SmallHom.sub U F f σ) :=
  (sub _ _).castR _

variable {A B D : T.Family Γ} {A' B' D' : T.Family Δ}

theorem evalSize {f : C.Tm Γ (T.shom A B)} {f' : C.Tm Δ (T.shom A' B')}
    (h : Pull σ f f') (ea : T.univ.sub A (T.size.lift σ) = A')
    (eb : T.univ.sub B (T.size.lift σ) = B') :
    Pull (T.size.lift σ) (T.atSize f) (T.atSize f') := by
  have e := (T.small.arrow_sub T.smallSubstitution A B (T.size.lift σ)).trans
    (congrArg₂ T.small.arrow ea eb)
  exact ((T.all_natural e f f' h).castL (T.small.el_arrow T.functionProducts _ _)).castR (T.small.el_arrow T.functionProducts _ _)

theorem absorb {f : C.Tm _ (T.hom A B)} {f' : C.Tm _ (T.hom A' B')}
    (ea : T.univ.sub A (T.size.lift σ) = A') (eb : T.univ.sub B (T.size.lift σ) = B')
    (h : Pull (T.size.lift σ) f f') :
    Pull σ (T.absorb f) (T.absorb f') := by
  have e := (T.small.arrow_sub T.smallSubstitution A B (T.size.lift σ)).trans
    (congrArg₂ T.small.arrow ea eb)
  exact inverse _ _ (T.shom_sub ea eb) (T.all_natural e)
    ((h.castL (T.small.el_arrow T.functionProducts A B).symm).castR
      (T.small.el_arrow T.functionProducts A' B').symm)

theorem scomp {f : C.Tm Γ (T.shom A B)} {f' : C.Tm Δ (T.shom A' B')}
    {g : C.Tm Γ (T.shom B D)} {g' : C.Tm Δ (T.shom B' D')}
    (hg : Pull σ g g') (hf : Pull σ f f')
    (ea : T.univ.sub A (T.size.lift σ) = A') (eb : T.univ.sub B (T.size.lift σ) = B')
    (ed : T.univ.sub D (T.size.lift σ) = D') :
    Pull σ (T.scomp g f) (T.scomp g' f') :=
  absorb ea ed ((hg.evalSize eb ed).compose (hf.evalSize ea eb)
    (Universe.decode ea) (Universe.decode eb) (Universe.decode ed))

end Pull
end LaarakkerOttenVanDenBerg2026.V2.Theory
