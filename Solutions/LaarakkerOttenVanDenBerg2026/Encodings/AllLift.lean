import Solutions.LaarakkerOttenVanDenBerg2026.Encodings.AllCan

/-! Universal quantification transports the full coalgebra morphism. -/
namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ Λ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) (D : WildEndofunctor T.univ T.functions T.identities Γ)
    (M N : Sized.CoalgebraOver T D σ)

def universalCo (v : C.Tm Δ (T.allInvTy D σ M.carrier)) : CoalgebraOver D σ where
  carrier := T.all.code M.carrier
  structureMap := T.functions.compose v (T.allMap (T.atSize M.structureMap))

theorem universal_pull {τ : C.Sub Θ Δ}
    {a : C.Tm Δ (T.allInvTy D σ M.carrier)}
    {b : C.Tm Θ (T.allInvTy D (C.comp σ τ) (M.sub τ).carrier)}
    (h : Pull τ a b) :
    Pull τ (T.universalCo D M a).structureMap (T.universalCo D (M.sub τ) b).structureMap :=
  have ea := Sized.liftBox_sub T D σ M.carrier τ
  have eb := T.obj_at D (σ := σ) (τ := τ) rfl (T.all_sub (A := M.carrier) rfl)
  have ex := Universe.decode (T.all_sub ea)
  have ey := Universe.decode eb
  have em := T.all_pull rfl ea ((T.sizedCo_pull M τ).evalSize rfl ea)
  h.compose em (Universe.decode (T.all_sub (A := M.carrier) (σ := τ) rfl)) ex ey

theorem universal_square {f : C.Tm Δ (T.shom M.carrier N.carrier)}
    (p : T.coSquare M N f)
    {a : C.Tm Δ (T.allInvTy D σ M.carrier)} {b : C.Tm Δ (T.allInvTy D σ N.carrier)}
    (ha : T.CancelsUpToPath (T.canAll D σ M.carrier) a)
    (hb : T.CancelsUpToPath (T.canAll D σ N.carrier) b) :
    T.ordinarySquare (T.universalCo D M a) (T.universalCo D N b) (T.allMap (T.atSize f)) :=
  let v := T.atSize f
  let g := T.atSize M.structureMap
  let k := T.atSize N.structureMap
  let m := D.map (C.comp σ C.fst) _ _ (T.boxAt v)
  let d := D.map σ _ _ (T.allMap v)
  have he := (T.at_comp (T.liftBox D σ f) M.structureMap).trans
    (congrArg (fun z ↦ T.functions.compose z g) (T.at_liftBox (D := D) σ f))
  have hs := (Joined.of_eq (T.at_comp N.structureMap f).symm).trans
    ((T.eval_path p).trans (Joined.of_eq he))
  have q := (Joined.of_eq (T.all_composition k v).symm).trans
    ((T.all_path hs).trans (Joined.of_eq (T.all_composition m g)))
  have r := T.inverse_natural ha hb (T.canAll_natural D σ M.carrier N.carrier v)
  (Joined.of_eq (T.functions.assoc b (T.allMap k) (T.allMap v))).trans
    ((q.post b).trans ((Joined.of_eq (T.functions.assoc b (T.allMap m) (T.allMap g)).symm).trans
      ((r.symm.pre (T.allMap g)).trans (Joined.of_eq (T.functions.assoc d a (T.allMap g))))))

theorem universal_lift (h : C.Tm Δ (T.weakAll D σ)) :
    Nonempty (C.Tm Δ (allMorphismLiftType T D h M N)) :=
  ArrowLifting.lift T (D := T.coBody M N)
    (E := T.ordinaryBody (allCoalgebra T D h M) (allCoalgebra T D h N))
    (allArrowAction T M.carrier N.carrier) fun {_} τ x p ↦
    let e := T.sizedTy M.carrier N.carrier τ
    let f := C.castTm e x
    have q := T.co_body_at M N (M' := M.sub τ) (N' := N.sub τ) rfl rfl
      (T.sizedCo_pull M τ) (T.sizedCo_pull N τ) (x := x) (f := f) (C.castTm_heq _ _).symm
    have k : T.coSquare (M.sub τ) (N.sub τ) f := p.elim fun z ↦ ⟨C.castTm q z⟩
    have u := T.all_unary (A := M.carrier) (B := N.carrier) (σ := τ) rfl rfl
    have w := T.hom_sub (T.all_sub (A := M.carrier) (σ := τ) rfl) (T.all_sub (A := N.carrier) rfl)
    have v := u.eval e w (Pull.fn _ τ) ((Pull.ident x).castR e) ((C.tySub_id _).trans w)
    (T.specialized_all D σ M.carrier h τ).elim fun a ha ↦
    (T.specialized_all D σ N.carrier h τ).elim fun b hb ↦
    have eq := T.ordinary_body_at (allCoalgebra T D h M) (allCoalgebra T D h N)
      (A' := T.universalCo D (M.sub τ) a) (B' := T.universalCo D (N.sub τ) b)
      (T.allSubstitution.code_sub _ _) (T.allSubstitution.code_sub _ _)
      (T.universal_pull D M ha.1) (T.universal_pull D N hb.1)
      (x := T.functions.app (T.functions.sub (allArrowAction T M.carrier N.carrier) τ) x)
      (f := T.allMap (T.atSize f)) ((C.tmSub_id _).symm.trans v.tm)
    (T.universal_square D _ _ k ha.2 hb.2).elim fun z ↦ ⟨C.castTm eq.symm z⟩

theorem universal_coalgebra_lift : T.UniversalCoalgebraLift :=
  fun _ _ F _ h A B ↦ T.universal_lift F A B h

theorem co_infrastructure : T.CoinductiveInfrastructure :=
  T.coinductive_infrastructure_iff.mpr ⟨T.sized_terminal, T.constant_coalgebra_lift,
    T.universal_coalgebra_lift⟩

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
