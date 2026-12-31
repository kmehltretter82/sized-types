import Solutions.LaarakkerOttenVanDenBerg2026.Extraction

/-! # Lemma 8, constant size indexing lifts full algebra morphisms -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) (D : WildEndofunctor T.univ T.functions T.identities Γ)
    (A B : AlgebraOver D σ)

abbrev algebraAtSize := (A.sub (@C.fst Δ (T.size.type Δ))).structureMap

theorem at_constant :
    T.atSize (constantAlgebra T D A).structureMap =
      T.functions.compose (T.algebraAtSize D A)
        (D.map (C.comp σ C.fst) _ _ (extract T A.carrier)) :=
  Sized.eval_ofAt _ _ _ _ T.functionProducts _

theorem constant_pull (τ : C.Sub Θ Δ) :
    Pull τ (constantAlgebra T D A).structureMap (constantAlgebra T D (A.sub τ)).structureMap := by
  let π := @C.fst Δ (T.size.type Δ)
  let π' := @C.fst Θ (T.size.type Θ)
  have he := size_base (σ := σ) (τ := τ) rfl T
  have ea := T.weaken_size A.carrier τ
  have ha := (T.algebra_pull A π).unComp (T.size.lift_fst τ)
    ((T.algebra_pull A τ).comp (T.algebra_pull _ π'))
  have hx := T.map_at D he (T.subDia ea) ea (T.extract_pull rfl)
  have ed := T.obj_at D he (T.subDia ea)
  exact Pull.absorb ed ea (ha.compose hx (Universe.decode ed)
    (Universe.decode (T.obj_at D he ea)) (Universe.decode ea))

theorem square_at_size {f : C.Tm Δ (T.hom A.carrier B.carrier)} (h : T.square A B f) :
    T.square (A.sub (@C.fst Δ (T.size.type Δ))) (B.sub C.fst) (T.weaken f) := by
  let π := @C.fst Δ (T.size.type Δ)
  have ha := T.algebra_pull A π
  have hb := T.algebra_pull B π
  have hf := Pull.small f π
  have da := Universe.decode (D.obj_sub σ A.carrier π)
  have db := Universe.decode (D.obj_sub σ B.carrier π)
  exact Joined.reindex h
    (hf.compose ha da (T.univ.el_sub _ _) (T.univ.el_sub _ _))
    (hb.compose (T.map_at D rfl rfl rfl hf) da db (T.univ.el_sub _ _))

theorem constant_square {f : C.Tm Δ (T.hom A.carrier B.carrier)} (h : T.square A B f) :
    T.sizedSquare (constantAlgebra T D A) (constantAlgebra T D B) (T.constantMap f) := by
  let π := @C.fst Δ (T.size.type Δ)
  let k := C.comp σ π
  have h1 := Joined.pre (T.square_at_size D A B h) (D.map k _ _ (extract T A.carrier))
  have h2 := T.wild_comp D k (T.weaken f) (extract T A.carrier)
  have h3 := T.map_path D k (T.extract_natural f)
  have h4 := T.wild_comp D k (extract T B.carrier) (T.diaMap (T.weaken f))
  have hx := (h2.symm.trans (h3.trans h4)).post (T.algebraAtSize D B)
  erw [T.functions.assoc, T.functions.assoc] at h1
  apply T.shom_path
  erw [T.at_comp, T.at_comp, T.at_constant, T.at_constant, T.at_liftDia]
  have e : T.atSize (T.constantMap f) = T.weaken f := Sized.eval_ofAt _ _ _ _ T.functionProducts _
  erw [e, T.functions.assoc (T.algebraAtSize D B)]
  exact h1.trans hx

theorem constant_lift :
    Nonempty (C.Tm Δ (constantAlgebraMorphismLiftType T D A B)) := by
  refine ArrowLifting.lift T (D := T.algebraBody A B)
    (E := T.sizedBody (constantAlgebra T D A) (constantAlgebra T D B))
    (constantArrowAction T A.carrier B.carrier) ?_
  intro Θ τ x p
  let f := C.castTm (SmallHom.type_sub T.univ T.functions A.carrier B.carrier τ) x
  have h := (T.algebra_at A B rfl rfl (T.algebra_pull A τ) (T.algebra_pull B τ)
    (x := x) (f := f) (C.castTm_heq _ _).symm).mp p
  have u := T.constant_unary (A := A.carrier) (B := B.carrier) (σ := τ) rfl rfl
  have v := u.eval (SmallHom.type_sub _ _ _ _ _) (T.shom_sub (T.weaken_size _ _) (T.weaken_size _ _))
    (Pull.fn _ τ) ((Pull.ident x).castR (SmallHom.type_sub _ _ _ _ τ))
    ((C.tySub_id _).trans (T.shom_sub (T.weaken_size _ τ) (T.weaken_size _ τ)))
  exact (T.sized_at _ _ (T.weaken_size A.carrier τ) (T.weaken_size B.carrier τ)
    (T.constant_pull D A τ) (T.constant_pull D B τ)
    ((C.tmSub_id _).symm.trans v.tm)).mpr (T.constant_square D _ _ h)

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
