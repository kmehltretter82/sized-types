import Solutions.LaarakkerOttenVanDenBerg2026.GuardedAction

/-! # Internalizing the guarded action and computing it on a restriction -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) (R A B : T.Family Γ)

abbrev guardTarget :=
  T.hom (T.ex.code (T.productCode R A)) (T.ex.code (T.productCode R B))

theorem guardTarget_sub (σ : C.Sub Δ Γ) :
    C.tySub (T.guardTarget R A B) σ = T.guardTarget (T.univ.sub R (T.size.lift σ))
      (T.univ.sub A (T.size.lift σ)) (T.univ.sub B (T.size.lift σ)) :=
  T.ex_hom_sub (T.product_sub rfl rfl) (T.product_sub rfl rfl)

def guardArrow : Arr T (T.guardPi R A B) (T.guardTarget R A B) :=
  let π := @C.fst Γ (T.guardPi R A B)
  let r := T.univ.sub R (T.size.lift π)
  let a := T.univ.sub A (T.size.lift π)
  let b := T.univ.sub B (T.size.lift π)
  let x := C.castTm (T.guardPi_sub (R := R) (A := A) (B := B) (σ := π) rfl rfl rfl) C.snd
  T.functions.lam (C.castTm (T.guardTarget_sub R A B π).symm (T.guardMap r a b x))

theorem guardArrow_beta (x : C.Tm Γ (T.guardPi R A B)) :
    T.functions.app (T.guardArrow R A B) x = T.guardMap R A B x := by
  let π := @C.fst Γ (T.guardPi R A B)
  have e (D : T.Family Γ) := family_triangle (ρ := π) (C.termSub_fst x) (T.family_id D)
  have hx := (Pull.varAt x).castL (T.guardPi_sub (σ := π) (R := R) (A := A) (B := B) rfl rfl rfl)
  have hp := T.guardMap_sub (e R) (e A) (e B) hx
  exact eq_of_heq ((T.functions.beta _ x).trans (hp.castL (T.guardTarget_sub R A B π).symm).tm)

abbrev partialHom := T.size.bounded T.products T.functions (T.hom A B)

theorem partial_ty :
    T.partialHom A B = T.guardPi T.size.boundCode (T.univ.sub A T.size.inner)
      (T.univ.sub B T.size.inner) :=
  congrArg (fun V ↦ T.products.pi (T.size.type (C.ext Γ (T.size.type Γ)))
    (T.functions.arr T.size.bound V)) (SmallHom.type_sub T.univ T.functions A B T.size.inner)

def mapPartial :
    C.Tm _ (T.functions.arr (T.partialHom A B) (T.hom (T.dia A) (T.dia B))) :=
  C.castTm (congrArg (fun V ↦ T.functions.arr V (T.hom (T.dia A) (T.dia B)))
    (T.partial_ty A B).symm)
    (T.guardArrow T.size.boundCode (T.univ.sub A T.size.inner) (T.univ.sub B T.size.inner))

theorem restrictions (h : C.Tm Γ (T.products.pi (T.size.type Γ) (T.hom A B))) :
    C.castTm (T.partial_ty A B) (T.size.restrict T.products T.functions h) =
      T.products.lam (T.functions.constFn T.size.bound
        (SmallHom.sub T.univ T.functions (T.products.unlam h) T.size.inner)) := by
  have aux {Λ : C.Ctx} (X : C.Ty Λ) (G : C.Ty (C.ext Λ X)) {Y Y' : C.Ty (C.ext Λ X)}
      (e : Y = Y') (a : C.Tm _ Y) :
      C.castTm (congrArg (fun V ↦ T.products.pi X (T.functions.arr G V)) e)
        (T.products.lam (T.functions.constFn G a)) =
          T.products.lam (T.functions.constFn G (C.castTm e a)) := by cases e; rfl
  exact aux _ _ (SmallHom.type_sub T.univ T.functions A B T.size.inner) _

theorem partial_beta (h : C.Tm Γ (T.products.pi (T.size.type Γ) (T.hom A B))) :
    T.functions.app (T.mapPartial A B) (T.size.restrict T.products T.functions h) =
      T.diaMap (T.products.unlam h) := by
  have aux {Λ : C.Ctx} {X X' Y : C.Ty Λ} (e : X = X') (v : Arr T X' Y) (x : C.Tm Λ X) :
      T.functions.app (C.castTm (congrArg (fun V ↦ T.functions.arr V Y) e.symm) v) x =
        T.functions.app v (C.castTm e x) := by cases e; rfl
  unfold mapPartial
  erw [aux (T.partial_ty A B), T.guardArrow_beta, T.restrictions]
  unfold guardMap
  erw [T.products.beta, T.guarded_const]

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
