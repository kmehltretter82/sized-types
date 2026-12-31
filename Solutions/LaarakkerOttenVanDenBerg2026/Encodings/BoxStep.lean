import Solutions.LaarakkerOttenVanDenBerg2026.Encodings.BoxGuard

/-! Recursion for the full sized coalgebra square. -/
namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ Λ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) (D : WildEndofunctor T.univ T.functions T.identities Γ)
    {σ : C.Sub Δ Γ} (A B : Sized.CoalgebraOver T D σ)

abbrev outInverse := T.hom (D.obj (C.comp σ C.fst) (T.boxObj B.carrier)) B.carrier
abbrev coFamily := T.hom A.carrier B.carrier
abbrev coPi := T.products.pi (T.size.type Δ) (T.coFamily D A B)

def coStepArrow (n : C.Tm _ (T.outInverse D B)) :
    Arr T (T.partialHom A.carrier B.carrier) (T.coFamily D A B) :=
  let π := @C.fst _ (T.partialHom A.carrier B.carrier)
  let k := C.comp σ (@C.fst Δ (T.size.type Δ))
  let X := T.boxObj A.carrier
  let Y := T.boxObj B.carrier
  let u := T.functions.app (T.functions.sub (T.partialBox A.carrier B.carrier) π) C.snd
  let h := C.castTm (SmallHom.type_sub T.univ T.functions X Y π) u
  let m := D.map (C.comp k π) _ _ h
  let e := T.hom_sub (D.obj_sub k X π) (D.obj_sub k Y π)
  let v := C.castTm e.symm m
  let w := C.castTm (T.functions.arr_sub _ _ π) v
  T.functions.lam (C.castTm (T.functions.arr_sub _ _ π).symm
    (T.functions.compose (T.functions.sub (n) π)
      (T.functions.compose w (T.functions.sub (T.atSize A.structureMap) π))))

abbrev unfoldCo (n : C.Tm _ (T.outInverse D B))
    (h : C.Tm _ (T.hom (T.boxObj A.carrier) (T.boxObj B.carrier))) :=
  T.functions.compose (n)
    (T.functions.compose (D.map (C.comp σ C.fst) _ _ h) (T.atSize A.structureMap))

theorem coStep_app (n : C.Tm _ (T.outInverse D B))
    (x : C.Tm _ (T.partialHom A.carrier B.carrier)) :
    T.functions.app (T.coStepArrow D A B n) x =
      T.unfoldCo D A B n (T.functions.app (T.partialBox A.carrier B.carrier) x) := by
  let π := @C.fst _ (T.partialHom A.carrier B.carrier)
  let k := C.comp σ (@C.fst Δ (T.size.type Δ))
  let u := T.partialBox A.carrier B.carrier
  have ty (X : C.Ty (C.ext Δ (T.size.type Δ))) := C.tySub_fst_termSub X x
  have code (X : T.Family Δ) : T.univ.sub (T.univ.sub X π) (C.termSub x) = X := by
    rw [T.univ.sub_comp, C.termSub_fst, T.univ.sub_id]
  have fn {V W : C.Ty (C.ext Δ (T.size.type Δ))} (f : Arr T V W) :
      Pull (C.termSub x) (T.functions.sub f π) f :=
    (Pull.fn _ _).unComp (C.termSub_fst _) (Pull.ident _)
  have he : C.comp (C.comp k π) (C.termSub x) = k := by
    rw [C.assoc, C.termSub_fst, C.comp_id]
  have hu := (fn u).app (Pull.varAt x) (ty _)
  have hm := T.map_at D he (code (T.boxObj A.carrier)) (code (T.boxObj B.carrier))
    (hu.castL (SmallHom.type_sub T.univ T.functions _ _ π))
  have hw := (hm.castL (T.hom_sub (D.obj_sub k _ π) (D.obj_sub k _ π)).symm).castL
    (T.functions.arr_sub _ _ π)
  have hp := (fn (n)).compose (hw.compose (fn (T.atSize A.structureMap)) (ty _) (ty _) (ty _))
    (ty _) (ty _) (ty _)
  exact eq_of_heq ((T.functions.beta _ x).trans (hp.castL (T.functions.arr_sub _ _ π).symm).tm)

def coStep (n : C.Tm _ (T.outInverse D B)) :=
  T.products.lam (T.coStepArrow D A B n)

variable {D} in
theorem sizedCo_pull (M : Sized.CoalgebraOver T D σ) (τ : C.Sub Θ Δ) :
    Pull τ M.structureMap (M.sub τ).structureMap :=
  ((Pull.sub _ _).castR (Sized.homType_sub _ _ _ T.smallSubstitution T.allSubstitution _ _ _)).castR _

variable (D : WildEndofunctor T.univ T.functions T.identities Γ)
    (M N : Sized.CoalgebraOver T D σ) (τ : C.Sub Θ Δ)

theorem coStepArrow_pull {n : C.Tm _ (T.outInverse D N)}
    {n' : C.Tm _ (T.outInverse D (N.sub τ))}
    (hn : Pull (T.size.lift τ) n n') :
    Pull (T.size.lift τ) (T.coStepArrow D M N n) (T.coStepArrow D (M.sub τ) (N.sub τ) n') := by
  let δ := T.size.lift τ
  let π := @C.fst _ (T.partialHom M.carrier N.carrier)
  let π' := @C.fst _ (T.partialHom (M.sub τ).carrier (N.sub τ).carrier)
  let k := C.comp σ (@C.fst Δ (T.size.type Δ))
  let k' := C.comp (C.comp σ τ) (@C.fst Θ (T.size.type Θ))
  have ea : T.univ.sub M.carrier δ = (M.sub τ).carrier := rfl
  have eb : T.univ.sub N.carrier δ = (N.sub τ).carrier := rfl
  have e := T.partial_sub ea eb
  have ex := T.subBox ea
  have ey := T.subBox eb
  have ek : C.comp k δ = k' := size_base rfl T
  have eu := ((T.partialBox_pull ea eb).liftFn e).app (Pull.liftVar e)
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
    (((T.sizedCo_pull M τ).evalSize ea hx).liftFn e) (Pull.lifted e (Universe.decode ea))
    (Pull.lifted e (Universe.decode hx)) (Pull.lifted e (Universe.decode hy))
  have h₂ := (hn.liftFn e).compose h₁
    (Pull.lifted e (Universe.decode ea)) (Pull.lifted e (Universe.decode hy))
    (Pull.lifted e (Universe.decode eb))
  exact Pull.lam e (T.hom_sub ea eb) ((h₂.castL _).castR _)

theorem coStep_pull {n : C.Tm _ (T.outInverse D N)}
    {n' : C.Tm _ (T.outInverse D (N.sub τ))}
    (hn : Pull (T.size.lift τ) n n') :
    Pull τ (T.coStep D M N n) (T.coStep D (M.sub τ) (N.sub τ) n') := by
  have h := T.coStepArrow_pull D M N τ hn
  exact ⟨(T.size.pi_sub T.products _ τ).trans (congrArg (T.products.pi _) h.ty),
    T.size.lam_subst T.products τ h.ty h.tm⟩

abbrev coEqs (n : C.Tm _ (T.outInverse D N)) :=
  T.size.equations T.products T.functions T.sizeSubstitution
    (T.coFamily D M N) (T.coStep D M N n)

theorem coEqs_at {n : C.Tm _ (T.outInverse D N)}
    {n' : C.Tm _ (T.outInverse D (N.sub τ))}
    (hn : Pull (T.size.lift τ) n n')
    {x : C.Tm Θ (C.tySub (T.coPi D M N) τ)} {x' : C.Tm Θ (T.coPi D (M.sub τ) (N.sub τ))}
    (hx : HEq x x') :
    C.tySub (T.coEqs D M N n) (C.pair τ x) =
      T.size.fixedPointEquation T.products T.functions (T.coFamily D (M.sub τ) (N.sub τ))
        (T.coStep D (M.sub τ) (N.sub τ) n') x' := by
  let π := @C.fst Δ (T.coPi D M N)
  let X := T.coFamily D M N
  let s := T.coStep D M N n
  have e := T.hom_sub (A := M.carrier) (B := N.carrier) (σ := T.size.lift τ) rfl rfl
  have ek : C.tySub (C.tySub X (T.size.lift π)) (T.size.lift (C.pair τ x)) =
      T.coFamily D (M.sub τ) (N.sub τ) := by
    rw [C.tySub_comp, T.size.lift_comp, C.pair_fst]; exact e
  have hs := ((Pull.sub s π).unComp (C.pair_fst τ x) (T.coStep_pull D M N τ hn)).castL
    (T.size.step_sub T.products T.functions T.sizeSubstitution X π)
  have hu := (Pull.var τ x).castL (T.size.pi_sub T.products X π)
  exact T.size.equation_subst T.products T.functions T.sizeSubstitution _ ek hs.tm (hu.tm.trans hx)

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
