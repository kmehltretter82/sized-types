import Solutions.LaarakkerOttenVanDenBerg2026.MorphismLift

/-! # Specializing the ordinary and sized algebra-morphism square types -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) {D : WildEndofunctor T.univ T.functions T.identities Γ}
    {τ : C.Sub Θ Δ}

theorem square_iff {X : C.Ty Δ} {Y : C.Ty Θ}
    {x y : C.Tm Δ X} {a b : C.Tm Θ Y} (h : Pull τ x a) (k : Pull τ y b) :
    Nonempty (C.Tm Θ (C.tySub (T.identities.id X x y) τ)) ↔ Joined T a b := by
  rw [Pull.idTy T.identities h k]; rfl

variable (A B : AlgebraOver D σ)

abbrev algebraBody : C.Ty (C.ext Δ (T.hom A.carrier B.carrier)) :=
  let π := @C.fst Δ (T.hom A.carrier B.carrier)
  let f := C.castTm (SmallHom.type_sub T.univ T.functions A.carrier B.carrier π) C.snd
  T.identities.id _ (T.functions.compose f (A.sub π).structureMap)
    (T.functions.compose (B.sub π).structureMap
      (D.map (C.comp σ π) (A.sub π).carrier (B.sub π).carrier f))

def square (f : C.Tm Δ (T.hom A.carrier B.carrier)) : Prop :=
  Joined T (T.functions.compose f A.structureMap)
    (T.functions.compose B.structureMap (D.map σ A.carrier B.carrier f))

theorem algebra_pull (τ : C.Sub Θ Δ) : Pull τ A.structureMap (A.sub τ).structureMap :=
  (Pull.small _ _).castR _

theorem algebra_at {A' B' : AlgebraOver D (C.comp σ τ)}
    (ea : T.univ.sub A.carrier τ = A'.carrier) (eb : T.univ.sub B.carrier τ = B'.carrier)
    (ha : Pull τ A.structureMap A'.structureMap) (hb : Pull τ B.structureMap B'.structureMap)
    {x : C.Tm Θ (C.tySub (T.hom A.carrier B.carrier) τ)}
    {f : C.Tm Θ (T.hom A'.carrier B'.carrier)} (hx : HEq x f) :
    Nonempty (C.Tm Θ (C.tySub (T.algebraBody A B) (C.pair τ x))) ↔ T.square A' B' f := by
  let π := @C.fst Δ (T.hom A.carrier B.carrier)
  have he : C.comp (C.comp σ π) (C.pair τ x) = C.comp σ τ := by rw [C.assoc, C.pair_fst]
  have la := (T.sub_over ea (rfl : C.tySub (T.hom A.carrier B.carrier) τ = _) x)
  have lb := (T.sub_over eb (rfl : C.tySub (T.hom A.carrier B.carrier) τ = _) x)
  have hf : Pull (C.pair τ x) C.snd f :=
    ⟨(C.tySub_fst_pair _ _ _ _).trans (T.hom_sub ea eb), (C.pair_snd _ _).trans hx⟩
  have hf' := hf.castL (SmallHom.type_sub T.univ T.functions A.carrier B.carrier π)
  have h1 := (T.algebra_pull A π).unComp (C.pair_fst τ x) ha
  have h2 := (T.algebra_pull B π).unComp (C.pair_fst τ x) hb
  have da := Universe.decode (T.obj_at D he la)
  exact T.square_iff
    (hf'.compose h1 da (Universe.decode la) (Universe.decode lb))
    (h2.compose (T.map_at D he la lb hf') da (Universe.decode (T.obj_at D he lb)) (Universe.decode lb))

abbrev liftDia (D : WildEndofunctor T.univ T.functions T.identities Γ)
    (σ : C.Sub Δ Γ) {X Y : T.Family Δ} (f : C.Tm Δ (T.shom X Y)) :=
  Sized.liftMapOver T D σ
    (Sized.diamondMap T.size T.functions T.small T.all T.functionProducts T.ex f)

theorem at_liftDia (σ : C.Sub Δ Γ) {X Y : T.Family Δ} (f : C.Tm Δ (T.shom X Y)) :
    T.atSize (T.liftDia D σ f) =
      D.map (C.comp σ C.fst) (T.dia X) (T.dia Y) (T.diaMap (T.atSize f)) := by
  unfold liftDia Sized.liftMapOver atSize
  erw [Sized.eval_ofAt]
  exact congrArg (D.map (C.comp σ C.fst) (T.dia X) (T.dia Y)) (T.at_diamond f)

variable (M N : Sized.AlgebraOver T D σ)

abbrev sizedBody : C.Ty (C.ext Δ (T.shom M.carrier N.carrier)) :=
  let π := @C.fst Δ (T.shom M.carrier N.carrier)
  let f := C.castTm (Sized.homType_sub _ _ _ T.smallSubstitution T.allSubstitution
    M.carrier N.carrier π) C.snd
  T.identities.id _ (T.scomp f (M.sub π).structureMap)
    (T.scomp (N.sub π).structureMap (T.liftDia D (C.comp σ π) f))

def sizedSquare (f : C.Tm Δ (T.shom M.carrier N.carrier)) : Prop :=
  Joined T (T.scomp f M.structureMap)
    (T.scomp N.structureMap (T.liftDia D σ f))

theorem sized_pull (τ : C.Sub Θ Δ) : Pull τ M.structureMap (M.sub τ).structureMap :=
  ((Pull.sub _ _).castR (Sized.homType_sub _ _ _ T.smallSubstitution T.allSubstitution _ _ _)).castR _

theorem size_base {ρ : C.Sub Θ Γ} (e : C.comp σ τ = ρ) (T : CoreTheory C) :
    C.comp (C.comp σ (@C.fst Δ (T.size.type Δ))) (T.size.lift τ) = C.comp ρ C.fst := by
  rw [C.assoc, T.size.lift_fst, ← C.assoc, e]

theorem liftDia_at {ρ : C.Sub Θ Γ} (e : C.comp σ τ = ρ)
    {X Y : T.Family Δ} {X' Y' : T.Family Θ}
    (ea : T.univ.sub X (T.size.lift τ) = X') (eb : T.univ.sub Y (T.size.lift τ) = Y')
    {f : C.Tm Δ (T.shom X Y)} {f' : C.Tm Θ (T.shom X' Y')} (hf : Pull τ f f') :
    Pull τ (T.liftDia D σ f) (T.liftDia D ρ f') := by
  have he := size_base e T
  have hd := (hf.evalSize ea eb).diamond ea eb
  have hp := T.map_at D he (T.subDia ea) (T.subDia eb) hd
  rw [← T.at_liftDia, ← T.at_liftDia] at hp
  have hu := Pull.absorb (T.obj_at D he (T.subDia ea)) (T.obj_at D he (T.subDia eb)) hp
  unfold absorb atSize at hu
  erw [Sized.ofAt_eval, Sized.ofAt_eval] at hu
  exact hu

theorem sized_at {M' N' : Sized.AlgebraOver T D (C.comp σ τ)}
    (ea : T.univ.sub M.carrier (T.size.lift τ) = M'.carrier)
    (eb : T.univ.sub N.carrier (T.size.lift τ) = N'.carrier)
    (ha : Pull τ M.structureMap M'.structureMap) (hb : Pull τ N.structureMap N'.structureMap)
    {x : C.Tm Θ (C.tySub (T.shom M.carrier N.carrier) τ)}
    {f : C.Tm Θ (T.shom M'.carrier N'.carrier)} (hx : HEq x f) :
    Nonempty (C.Tm Θ (C.tySub (T.sizedBody M N) (C.pair τ x))) ↔ T.sizedSquare M' N' f := by
  let π := @C.fst Δ (T.shom M.carrier N.carrier)
  have he : C.comp (C.comp σ π) (C.pair τ x) = C.comp σ τ := by rw [C.assoc, C.pair_fst]
  have la := family_triangle (ρ := π) (C.pair_fst τ x) ea
  have lb := family_triangle (ρ := π) (C.pair_fst τ x) eb
  have hf : Pull (C.pair τ x) C.snd f :=
    ⟨(C.tySub_fst_pair _ _ _ _).trans (T.shom_sub ea eb), (C.pair_snd _ _).trans hx⟩
  have hf' := hf.castL (Sized.homType_sub _ _ _ T.smallSubstitution T.allSubstitution _ _ π)
  have h1 := (T.sized_pull M π).unComp (C.pair_fst τ x) ha
  have h2 := (T.sized_pull N π).unComp (C.pair_fst τ x) hb
  have da := T.obj_at D (size_base he T) (T.subDia la)
  have db := T.obj_at D (size_base he T) (T.subDia lb)
  exact T.square_iff (hf'.scomp h1 da la lb)
    (h2.scomp (T.liftDia_at (D := D) he la lb hf') da db lb)

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
