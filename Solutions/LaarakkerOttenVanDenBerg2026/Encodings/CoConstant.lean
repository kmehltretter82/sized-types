import Solutions.LaarakkerOttenVanDenBerg2026.Encodings.Limit

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ Λ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) {D : WildEndofunctor T.univ T.functions T.identities Γ}
    {τ : C.Sub Θ Δ} (A B : CoalgebraOver D σ)

abbrev ordinaryBody : C.Ty (C.ext Δ (T.hom A.carrier B.carrier)) :=
  let π := @C.fst Δ (T.hom A.carrier B.carrier)
  let f := C.castTm (SmallHom.type_sub T.univ T.functions A.carrier B.carrier π) C.snd
  T.identities.id _ (T.functions.compose (B.sub π).structureMap f)
    (T.functions.compose (D.map (C.comp σ π) (A.sub π).carrier (B.sub π).carrier f)
      (A.sub π).structureMap)

def ordinarySquare (f : C.Tm Δ (T.hom A.carrier B.carrier)) : Prop :=
  Joined T (T.functions.compose B.structureMap f)
    (T.functions.compose (D.map σ A.carrier B.carrier f) A.structureMap)

theorem ordinary_pull (τ : C.Sub Θ Δ) : Pull τ A.structureMap (A.sub τ).structureMap :=
  (Pull.small _ _).castR _

theorem ordinary_body_at {A' B' : CoalgebraOver D (C.comp σ τ)}
    (ea : T.univ.sub A.carrier τ = A'.carrier) (eb : T.univ.sub B.carrier τ = B'.carrier)
    (ha : Pull τ A.structureMap A'.structureMap) (hb : Pull τ B.structureMap B'.structureMap)
    {x : C.Tm Θ (C.tySub (T.hom A.carrier B.carrier) τ)}
    {f : C.Tm Θ (T.hom A'.carrier B'.carrier)} (hx : HEq x f) :
    C.tySub (T.ordinaryBody A B) (C.pair τ x) =
      T.identities.id _ (T.functions.compose B'.structureMap f)
        (T.functions.compose (D.map (C.comp σ τ) _ _ f) A'.structureMap) :=

  let π := @C.fst Δ (T.hom A.carrier B.carrier)
  have he : C.comp (C.comp σ π) (C.pair τ x) = C.comp σ τ := by rw [C.assoc, C.pair_fst]
  have la := (T.sub_over ea (rfl : C.tySub (T.hom A.carrier B.carrier) τ = _) x)
  have lb := (T.sub_over eb (rfl : C.tySub (T.hom A.carrier B.carrier) τ = _) x)
  have hf : Pull (C.pair τ x) C.snd f :=
    ⟨(C.tySub_fst_pair _ _ _ _).trans (T.hom_sub ea eb), (C.pair_snd _ _).trans hx⟩
  have hf' := hf.castL (SmallHom.type_sub T.univ T.functions A.carrier B.carrier π)
  have h1 := (T.ordinary_pull A π).unComp (C.pair_fst τ x) ha
  have h2 := (T.ordinary_pull B π).unComp (C.pair_fst τ x) hb
  have da := Universe.decode (T.obj_at D he la)
  Pull.idTy T.identities
    (h2.compose hf' (Universe.decode la) (Universe.decode lb) (Universe.decode (T.obj_at D he lb)))
    ((T.map_at D he la lb hf').compose h1 (Universe.decode la) da (Universe.decode (T.obj_at D he lb)))



abbrev atCo := (A.sub (@C.fst Δ (T.size.type Δ))).structureMap

theorem at_const_co :
    T.atSize (constantCoalgebra T D A).structureMap =
      T.functions.compose (D.map (C.comp σ C.fst) _ _ (insert T A.carrier)) (T.atCo A) :=
  Sized.eval_ofAt _ _ _ _ T.functionProducts _

theorem const_co_pull (τ : C.Sub Θ Δ) :
    Pull τ (constantCoalgebra T D A).structureMap (constantCoalgebra T D (A.sub τ)).structureMap :=
  let π := @C.fst Δ (T.size.type Δ)
  let π' := @C.fst Θ (T.size.type Θ)
  have he := size_base (σ := σ) (τ := τ) rfl T
  have ea := T.weaken_size A.carrier τ
  have ha := (T.ordinary_pull A π).unComp (T.size.lift_fst τ)
    ((T.ordinary_pull A τ).comp (T.ordinary_pull _ π'))
  have hx := T.map_at D he ea (T.subBox ea) (T.insert_sub rfl)
  have ed := T.obj_at D he (T.subBox ea)
  Pull.absorb ea ed (hx.compose ha (Universe.decode ea)
    (Universe.decode (T.obj_at D he ea)) (Universe.decode ed))

theorem square_at_co {f : C.Tm Δ (T.hom A.carrier B.carrier)} (h : T.ordinarySquare A B f) :
    T.ordinarySquare (A.sub (@C.fst Δ (T.size.type Δ))) (B.sub C.fst) (T.weaken f) :=
  let π := @C.fst Δ (T.size.type Δ)
  have ha := T.ordinary_pull A π
  have hb := T.ordinary_pull B π
  have hf := Pull.small f π
  have da := Universe.decode (D.obj_sub σ A.carrier π)
  have db := Universe.decode (D.obj_sub σ B.carrier π)
  Joined.reindex h
    (hb.compose hf (T.univ.el_sub _ _) (T.univ.el_sub _ _) db)
    ((T.map_at D rfl rfl rfl hf).compose ha (T.univ.el_sub _ _) da db)


theorem insert_natural {X Y : T.univ.Code Γ} (f : C.Tm Γ (T.hom X Y)) :
    T.functions.compose (T.boxAt (T.weaken f)) (insert T X) =
      T.functions.compose (insert T Y) (T.weaken f) :=
  have k : T.up (T.weaken f) = T.functions.compose (repeatAll T Y) f :=
    T.down_inj ((T.down_up _).trans (((T.down_pre _ _).trans
      ((congrArg (fun z ↦ T.functions.compose z (T.weaken f))
        (T.down_up (T.functions.identity (T.univ.el (T.fixSize Y))))).trans
        (T.functions.id_comp _))).symm))
  (T.insert_comp _).trans ((congrArg (T.functions.compose (T.psi (T.fixSize Y)))
    ((congrArg T.weaken k).trans (T.weaken_comp _ _))).trans (T.functions.assoc _ _ _).symm)

theorem const_co_square {f : C.Tm Δ (T.hom A.carrier B.carrier)} (h : T.ordinarySquare A B f) :
    T.coSquare (constantCoalgebra T D A) (constantCoalgebra T D B) (T.constantMap f) :=
  let π := @C.fst Δ (T.size.type Δ)
  let k := C.comp σ π
  let m := D.map k _ _ (insert T B.carrier)
  let a := T.atCo A
  let b := T.atCo B
  let u := T.weaken f
  let l := D.map k _ _ (T.boxAt u)
  have h₁ := Joined.post (T.square_at_co A B h) m
  have h₂ := T.wild_comp D k (insert T B.carrier) u
  have h₃ := T.wild_comp D k (T.boxAt u) (insert T A.carrier)
  have hx := (h₂.symm.trans ((Joined.of_eq (congrArg (D.map k _ _)
    (T.insert_natural f).symm)).trans h₃)).pre a
  have e : T.atSize (T.constantMap f) = u := Sized.eval_ofAt _ _ _ _ T.functionProducts _
  have p := (Joined.of_eq (T.functions.assoc m b u)).trans
    (h₁.trans ((Joined.of_eq (T.functions.assoc m (D.map k _ _ u) a).symm).trans
      (hx.trans (Joined.of_eq (T.functions.assoc l _ a)))))
  T.shom_path ((Joined.of_eq ((T.at_comp _ _).trans
    (congrArg₂ T.functions.compose (T.at_const_co B) e))).trans
      (p.trans (Joined.of_eq ((T.at_comp _ _).trans (congrArg₂ T.functions.compose
        ((T.at_liftBox (D := D) σ _).trans (congrArg (fun z ↦ D.map k _ _ (T.boxAt z)) e))
        (T.at_const_co A))).symm)))

theorem const_co_lift :
    Nonempty (C.Tm Δ (constantCoalgebraMorphismLiftType T D A B)) :=
  ArrowLifting.lift T (D := T.ordinaryBody A B)
    (E := T.coBody (constantCoalgebra T D A) (constantCoalgebra T D B))
    (constantArrowAction T A.carrier B.carrier) fun {_} τ x p ↦
    let f := C.castTm (SmallHom.type_sub T.univ T.functions A.carrier B.carrier τ) x
    have e := T.ordinary_body_at A B (A' := A.sub τ) (B' := B.sub τ) rfl rfl
      (T.ordinary_pull A τ) (T.ordinary_pull B τ) (x := x) (f := f) (C.castTm_heq _ _).symm
    have h : T.ordinarySquare (A.sub τ) (B.sub τ) f := p.elim fun z ↦ ⟨C.castTm e z⟩
    have u := T.constant_unary (A := A.carrier) (B := B.carrier) (σ := τ) rfl rfl
    have v := u.eval (SmallHom.type_sub _ _ _ _ _) (T.shom_sub (T.weaken_size _ _) (T.weaken_size _ _))
      (Pull.fn _ τ) ((Pull.ident x).castR (SmallHom.type_sub _ _ _ _ τ))
      ((C.tySub_id _).trans (T.shom_sub (T.weaken_size _ τ) (T.weaken_size _ τ)))
    have eq := T.co_body_at (constantCoalgebra T D A) (constantCoalgebra T D B)
      (M' := constantCoalgebra T D (A.sub τ)) (N' := constantCoalgebra T D (B.sub τ))
      (T.weaken_size A.carrier τ) (T.weaken_size B.carrier τ) (T.const_co_pull A τ) (T.const_co_pull B τ)
      (x := T.functions.app (T.functions.sub (constantArrowAction T A.carrier B.carrier) τ) x)
      (f := T.constantMap f) ((C.tmSub_id _).symm.trans v.tm)
    (T.const_co_square _ _ h).elim fun z ↦ ⟨C.castTm eq.symm z⟩

theorem constant_coalgebra_lift : T.ConstantCoalgebraLift :=
  fun _ _ _ _ A B ↦ T.const_co_lift A B

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
