import Solutions.LaarakkerOttenVanDenBerg2026.TotalRetract

/-! # Reindexing the recursive fold equation -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) {R A B : T.Family Γ} {R' A' B' : T.Family Δ}

theorem guardArrow_pull (er : T.univ.sub R (T.size.lift σ) = R')
    (ea : T.univ.sub A (T.size.lift σ) = A') (eb : T.univ.sub B (T.size.lift σ) = B') :
    Pull σ (T.guardArrow R A B) (T.guardArrow R' A' B') := by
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
  have hp := T.guardMap_sub (lift er) (lift ea) (lift eb) hv
  exact Pull.lam h (T.ex_hom_sub (T.product_sub er ea) (T.product_sub er eb))
    ((hp.castL (T.guardTarget_sub R A B π).symm).castR (T.guardTarget_sub R' A' B' ρ).symm)

theorem mapPartial_pull (ea : T.univ.sub A (T.size.lift σ) = A')
    (eb : T.univ.sub B (T.size.lift σ) = B') :
    Pull (T.size.lift σ) (T.mapPartial A B) (T.mapPartial A' B') :=
  ((T.guardArrow_pull (T.size.boundCode_sub T.sizeSubstitution σ) (T.subInner ea)
    (T.subInner eb)).castL _).castR _

theorem partial_sub (ea : T.univ.sub A (T.size.lift σ) = A')
    (eb : T.univ.sub B (T.size.lift σ) = B') :
    C.tySub (T.partialHom A B) (T.size.lift σ) = T.partialHom A' B' :=
  (T.size.bounded_sub T.products T.functions T.sizeSubstitution _ _).trans
    (congrArg (T.size.bounded T.products T.functions) (T.hom_sub ea eb))

theorem codeLift {L : T.univ.Code Γ} {L' : T.univ.Code Δ} {X : C.Ty Γ} {X' : C.Ty Δ}
    (e : C.tySub X σ = X') (k : T.univ.sub L σ = L') :
    T.univ.sub (T.univ.sub L C.fst) (C.liftAs σ X X' e) = T.univ.sub L' C.fst := by
  rw [T.univ.sub_comp, C.liftAs_fst, ← T.univ.sub_comp, k]

variable (D : WildEndofunctor T.univ T.functions T.identities Γ)
    (M N : Sized.AlgebraOver T D σ) (τ : C.Sub Θ Δ)

theorem stepArrow_pull {n : C.Tm _ (T.inverseStructure D M)}
    {n' : C.Tm _ (T.inverseStructure D (M.sub τ))}
    (hn : Pull (T.size.lift τ) n n') :
    Pull (T.size.lift τ) (T.stepArrow D M N n) (T.stepArrow D (M.sub τ) (N.sub τ) n') := by
  let δ := T.size.lift τ
  let π := @C.fst _ (T.partialHom M.carrier N.carrier)
  let π' := @C.fst _ (T.partialHom (M.sub τ).carrier (N.sub τ).carrier)
  let k := C.comp σ (@C.fst Δ (T.size.type Δ))
  let k' := C.comp (C.comp σ τ) (@C.fst Θ (T.size.type Θ))
  have ea : T.univ.sub M.carrier δ = (M.sub τ).carrier := rfl
  have eb : T.univ.sub N.carrier δ = (N.sub τ).carrier := rfl
  have e := T.partial_sub ea eb
  have ex := T.subDia ea
  have ey := T.subDia eb
  have ek : C.comp k δ = k' := size_base rfl T
  have eu := ((T.mapPartial_pull ea eb).liftFn e).app (Pull.liftVar e)
    (Pull.lifted e (T.hom_sub ex ey))
  have hv := (eu.castL (SmallHom.type_sub T.univ T.functions _ _ π)).castR
    (SmallHom.type_sub T.univ T.functions _ _ π')
  have he : C.comp (C.comp k π) (C.liftAs δ _ _ e) = C.comp k' π' := by
    rw [C.assoc, C.liftAs_fst, ← C.assoc, ek]
  have hm := T.map_at D he (T.codeLift e ex) (T.codeLift e ey) hv
  have hw := ((hm.castL (T.hom_sub (D.obj_sub k _ π) (D.obj_sub k _ π)).symm).castR
    (T.hom_sub (D.obj_sub k' _ π') (D.obj_sub k' _ π')).symm)
  have hx := T.obj_at D ek ex
  have hy := T.obj_at D ek ey
  have h₁ := ((hw.castL (T.functions.arr_sub _ _ π)).castR (T.functions.arr_sub _ _ π')).compose
    (hn.liftFn e) (Pull.lifted e (Universe.decode ea))
    (Pull.lifted e (Universe.decode hx)) (Pull.lifted e (Universe.decode hy))
  have h₂ := (((T.sized_pull N τ).evalSize hy eb).liftFn e).compose h₁
    (Pull.lifted e (Universe.decode ea)) (Pull.lifted e (Universe.decode hy))
    (Pull.lifted e (Universe.decode eb))
  exact Pull.lam e (T.hom_sub ea eb) ((h₂.castL _).castR _)

theorem foldStep_pull {n : C.Tm _ (T.inverseStructure D M)}
    {n' : C.Tm _ (T.inverseStructure D (M.sub τ))}
    (hn : Pull (T.size.lift τ) n n') :
    Pull τ (T.foldStep D M N n) (T.foldStep D (M.sub τ) (N.sub τ) n') := by
  have h := T.stepArrow_pull D M N τ hn
  exact ⟨(T.size.pi_sub T.products _ τ).trans (congrArg (T.products.pi _) h.ty),
    T.size.lam_subst T.products τ h.ty h.tm⟩

abbrev foldEqs (n : C.Tm _ (T.inverseStructure D M)) :=
  T.size.equations T.products T.functions T.sizeSubstitution
    (T.foldFamily D M N) (T.foldStep D M N n)

theorem foldEqs_at {n : C.Tm _ (T.inverseStructure D M)}
    {n' : C.Tm _ (T.inverseStructure D (M.sub τ))}
    (hn : Pull (T.size.lift τ) n n')
    {x : C.Tm Θ (C.tySub (T.foldPi D M N) τ)} {x' : C.Tm Θ (T.foldPi D (M.sub τ) (N.sub τ))}
    (hx : HEq x x') :
    C.tySub (T.foldEqs D M N n) (C.pair τ x) =
      T.size.fixedPointEquation T.products T.functions (T.foldFamily D (M.sub τ) (N.sub τ))
        (T.foldStep D (M.sub τ) (N.sub τ) n') x' := by
  let π := @C.fst Δ (T.foldPi D M N)
  let X := T.foldFamily D M N
  let s := T.foldStep D M N n
  have e := T.hom_sub (A := M.carrier) (B := N.carrier) (σ := T.size.lift τ) rfl rfl
  have ek : C.tySub (C.tySub X (T.size.lift π)) (T.size.lift (C.pair τ x)) =
      T.foldFamily D (M.sub τ) (N.sub τ) := by
    rw [C.tySub_comp, T.size.lift_comp, C.pair_fst]; exact e
  have hs := ((Pull.sub s π).unComp (C.pair_fst τ x) (T.foldStep_pull D M N τ hn)).castL
    (T.size.step_sub T.products T.functions T.sizeSubstitution X π)
  have hu := (Pull.var τ x).castL (T.size.pi_sub T.products X π)
  exact T.size.equation_subst T.products T.functions T.sizeSubstitution _ ek hs.tm (hu.tm.trans hx)

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
