import Solutions.LaarakkerOttenVanDenBerg2026.InductiveFunctoriality
import Solutions.LaarakkerOttenVanDenBerg2026.FixedPoint

/-! # The action of a partial recursive family on a bounded existential

The map supplied for a smaller size may depend on the bound proof.
Apply it to the second coordinate with the actual proof from the first.
-/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) (R A B : T.univ.Code Γ)
abbrev guarded := T.functions.arr (T.univ.el R) (T.hom A B)

def guardedProduct (f : C.Tm Γ (T.guarded R A B)) :
    C.Tm Γ (T.functions.arr (T.productTy R A) (T.productTy R B)) :=
  let π := @C.fst Γ (T.productTy R A)
  let r := T.left R A π C.snd
  let a := T.right R A π C.snd
  let k := C.castTm (T.functions.arr_sub _ _ π) (T.functions.app (T.functions.sub f π) r)
  T.functions.lam (T.coords R B π r (T.functions.app k a))

theorem guarded_sub {R' A' B' : T.univ.Code Δ} {f : C.Tm Γ (T.guarded R A B)}
    {f' : C.Tm Δ (T.guarded R' A' B')} (er : T.univ.sub R σ = R')
    (ea : T.univ.sub A σ = A') (eb : T.univ.sub B σ = B') (h : Pull σ f f') :
    Pull σ (T.guardedProduct R A B f) (T.guardedProduct R' A' B' f') := by
  have ex := Universe.decode (T.product_sub er ea)
  have ey := Universe.decode (T.product_sub er eb)
  obtain ⟨hl, hr⟩ := Pull.product_components (T := T) er ea
  have hk := ((h.liftFn ex).app hl (Pull.lifted ex (T.hom_sub ea eb))).castL
    (T.functions.arr_sub _ _ _)
  have hv := (hk.castR (T.functions.arr_sub _ _ _)).app hr
    (Pull.lifted ex (Universe.decode eb))
  exact Pull.lam ex ey (Pull.coords (Pull.lifted ex ey) hl hv)

theorem guarded_const (f : C.Tm Γ (T.hom A B)) :
    T.guardedProduct R A B (T.functions.constFn (T.univ.el R) f) = T.onProduct R A B f := by
  let π := @C.fst Γ (T.productTy R A)
  let r := T.left R A π C.snd
  let a := T.right R A π C.snd
  have e : T.functions.app (T.functions.sub (T.functions.constFn (T.univ.el R) f) π) r =
      C.tmSub f π :=
    (Pull.evalSub T.functions _ _).unique (Pull.sub f π).over
  apply FunctionTypes.ext
  have h := T.product_at R A B π r a f
  rw [T.coords_eta] at h
  unfold guardedProduct
  erw [T.functions.generic_beta, e, h]
  rfl

abbrev guardPi (R A B : T.Family Γ) := T.products.pi (T.size.type Γ) (T.guarded R A B)

abbrev guardMap (R A B : T.Family Γ) (f : C.Tm Γ (T.guardPi R A B)) :=
  T.ex.map T.functions (T.productCode R A) (T.productCode R B)
    (T.guardedProduct R A B (T.products.unlam f))

theorem guardPi_sub {R A B : T.Family Γ} {R' A' B' : T.Family Δ}
    (er : T.univ.sub R (T.size.lift σ) = R') (ea : T.univ.sub A (T.size.lift σ) = A')
    (eb : T.univ.sub B (T.size.lift σ) = B') :
    C.tySub (T.guardPi R A B) σ = T.guardPi R' A' B' :=
  (T.size.pi_sub T.products _ σ).trans (congrArg (T.products.pi _)
    (arrTy T (Universe.decode er) (T.hom_sub ea eb)))

theorem guardMap_sub {R A B : T.Family Γ} {R' A' B' : T.Family Δ}
    (er : T.univ.sub R (T.size.lift σ) = R') (ea : T.univ.sub A (T.size.lift σ) = A')
    (eb : T.univ.sub B (T.size.lift σ) = B') {f : C.Tm Γ (T.guardPi R A B)}
    {f' : C.Tm Δ (T.guardPi R' A' B')} (hf : Pull σ f f') :
    Pull σ (T.guardMap R A B f) (T.guardMap R' A' B' f') := by
  have he := arrTy T (Universe.decode er) (T.hom_sub ea eb)
  have h := T.size.unlam_subst T.products σ he hf.tm
  exact Pull.ex_map T.exTermSubstitution (T.product_sub er ea) (T.product_sub er eb)
    (T.guarded_sub R A B er ea eb ⟨he,h⟩)

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
