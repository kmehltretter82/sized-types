import Solutions.LaarakkerOttenVanDenBerg2026.GuardedStep

/-! # The fold into a sized algebra

At size i the recursively supplied arrows for j < i give a map on
bounded existentials. Apply the functor to that map and compose with
the inverse of the source structure and the target structure.
-/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) (D : WildEndofunctor T.univ T.functions T.identities Γ)
    {σ : C.Sub Δ Γ} (A B : Sized.AlgebraOver T D σ)

abbrev inverseStructure := T.hom A.carrier (T.algebraSource D σ A.carrier)
abbrev foldFamily := T.hom A.carrier B.carrier
abbrev foldPi := T.products.pi (T.size.type Δ) (T.foldFamily D A B)

def stepArrow (n : C.Tm _ (T.inverseStructure D A)) :
    Arr T (T.partialHom A.carrier B.carrier) (T.foldFamily D A B) :=
  let π := @C.fst _ (T.partialHom A.carrier B.carrier)
  let k := C.comp σ (@C.fst Δ (T.size.type Δ))
  let X := T.dia A.carrier
  let Y := T.dia B.carrier
  let u := T.functions.app (T.functions.sub (T.mapPartial A.carrier B.carrier) π) C.snd
  let h := C.castTm (SmallHom.type_sub T.univ T.functions X Y π) u
  let m := D.map (C.comp k π) _ _ h
  let e := T.hom_sub (D.obj_sub k X π) (D.obj_sub k Y π)
  let v := C.castTm e.symm m
  let w := C.castTm (T.functions.arr_sub _ _ π) v
  T.functions.lam (C.castTm (T.functions.arr_sub _ _ π).symm
    (T.functions.compose (T.functions.sub (T.atSize B.structureMap) π)
      (T.functions.compose w (T.functions.sub n π))))

abbrev unfoldFold (n : C.Tm _ (T.inverseStructure D A))
    (h : C.Tm _ (T.hom (T.dia A.carrier) (T.dia B.carrier))) :=
  T.functions.compose (T.atSize B.structureMap)
    (T.functions.compose (D.map (C.comp σ C.fst) _ _ h) n)

theorem step_app (n : C.Tm _ (T.inverseStructure D A))
    (x : C.Tm _ (T.partialHom A.carrier B.carrier)) :
    T.functions.app (T.stepArrow D A B n) x =
      T.unfoldFold D A B n (T.functions.app (T.mapPartial A.carrier B.carrier) x) := by
  let π := @C.fst _ (T.partialHom A.carrier B.carrier)
  let k := C.comp σ (@C.fst Δ (T.size.type Δ))
  let u := T.mapPartial A.carrier B.carrier
  have ty (X : C.Ty (C.ext Δ (T.size.type Δ))) := C.tySub_fst_termSub X x
  have code (X : T.Family Δ) : T.univ.sub (T.univ.sub X π) (C.termSub x) = X := by
    rw [T.univ.sub_comp, C.termSub_fst, T.univ.sub_id]
  have fn {V W : C.Ty (C.ext Δ (T.size.type Δ))} (f : Arr T V W) :
      Pull (C.termSub x) (T.functions.sub f π) f :=
    (Pull.fn _ _).unComp (C.termSub_fst _) (Pull.ident _)
  have he : C.comp (C.comp k π) (C.termSub x) = k := by
    rw [C.assoc, C.termSub_fst, C.comp_id]
  have hu := (fn u).app (Pull.varAt x) (ty _)
  have hm := T.map_at D he (code (T.dia A.carrier)) (code (T.dia B.carrier))
    (hu.castL (SmallHom.type_sub T.univ T.functions _ _ π))
  have hw := (hm.castL (T.hom_sub (D.obj_sub k _ π) (D.obj_sub k _ π)).symm).castL
    (T.functions.arr_sub _ _ π)
  have hp := (fn (T.atSize B.structureMap)).compose (hw.compose (fn n) (ty _) (ty _) (ty _))
    (ty _) (ty _) (ty _)
  exact eq_of_heq ((T.functions.beta _ x).trans (hp.castL (T.functions.arr_sub _ _ π).symm).tm)

def foldStep (n : C.Tm _ (T.inverseStructure D A)) :=
  T.products.lam (T.stepArrow D A B n)

abbrev foldSection (n : C.Tm _ (T.inverseStructure D A)) :=
  T.recursion.fix (T.foldFamily D A B) (T.foldStep D A B n)

theorem fold_beta (n : C.Tm _ (T.inverseStructure D A)) :
    let f := T.products.unlam (T.foldSection D A B n)
    Joined T f (T.unfoldFold D A B n (T.diaMap f)) := by
  let p := T.products.unlam (T.recursion.beta (T.foldFamily D A B) (T.foldStep D A B n))
  have e := T.step_app D A B n (T.size.restrict T.products T.functions (T.foldSection D A B n))
  rw [T.partial_beta] at e
  exact ⟨C.castTm (congrArg (T.identities.id _ _)
    ((congrArg (fun w ↦ T.functions.app w (T.size.restrict T.products T.functions
      (T.foldSection D A B n))) (T.products.beta _)).trans e)) p⟩

theorem fold_morphism {n : C.Tm _ (T.inverseStructure D A)}
    (p : Joined T (T.functions.compose n (T.atSize A.structureMap)) (T.functions.identity _)) :
    T.sizedSquare A B (T.absorb (T.products.unlam (T.foldSection D A B n))) := by
  let f := T.products.unlam (T.foldSection D A B n)
  let m := T.atSize A.structureMap
  let k := T.atSize B.structureMap
  let g := D.map (C.comp σ C.fst) _ _ (T.diaMap f)
  have he := (T.fold_beta D A B n).pre m
  unfold unfoldFold at he
  erw [T.functions.assoc, T.functions.assoc] at he
  have hp := p.post g
  erw [T.functions.comp_id] at hp
  apply T.shom_path
  erw [T.at_comp, T.at_comp, T.at_liftDia]
  have e : T.atSize (T.absorb f) = f := Sized.eval_ofAt _ _ _ _ T.functionProducts _
  erw [e]
  exact he.trans (hp.post k)

theorem pack_morphism {f : C.Tm Δ (T.shom A.carrier B.carrier)}
    (p : T.sizedSquare A B f) :
    ∃ z : C.Tm Δ (Sized.AlgebraOver.homType A B), T.sums.fst z = f := by
  have e : C.comp σ C.id = σ := C.comp_id _
  have aux {ρ : C.Sub Δ Γ} (h : C.comp σ C.id = ρ) (M N : Sized.AlgebraOver T D ρ)
      (g : C.Tm Δ (T.shom M.carrier N.carrier))
      (ea : T.univ.sub A.carrier (T.size.lift C.id) = M.carrier)
      (eb : T.univ.sub B.carrier (T.size.lift C.id) = N.carrier)
      (ha : Pull C.id A.structureMap M.structureMap) (hb : Pull C.id B.structureMap N.structureMap)
      (hg : HEq f g) (k : T.sizedSquare M N g) :
      Nonempty (C.Tm Δ (C.tySub (T.sizedBody A B) (C.termSub f))) := by
    subst ρ
    exact (T.sized_at A B ea eb ha hb ((C.castTm_heq _ _).trans hg)).mpr k
  obtain ⟨b⟩ := aux e A B f (T.family_id _) (T.family_id _) (Pull.ident _) (Pull.ident _) HEq.rfl p
  exact ⟨T.sums.pair f b, T.sums.fst_pair _ _⟩

theorem fold_exists {n : C.Tm _ (T.inverseStructure D A)}
    (p : Joined T (T.functions.compose n (T.atSize A.structureMap)) (T.functions.identity _)) :
    Nonempty (C.Tm Δ (Sized.AlgebraOver.homType A B)) :=
  (T.pack_morphism D A B (T.fold_morphism D A B p)).elim fun z _ ↦ ⟨z⟩

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
