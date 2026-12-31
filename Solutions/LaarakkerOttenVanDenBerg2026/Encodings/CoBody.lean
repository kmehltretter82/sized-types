import Solutions.LaarakkerOttenVanDenBerg2026.Encodings.PostSquare

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ Λ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) (D : WildEndofunctor T.univ T.functions T.identities Γ)

theorem post_pull {R X Y : T.univ.Code Γ} {R' X' Y' : T.univ.Code Δ}
    (er : T.univ.sub R σ = R') (ex : T.univ.sub X σ = X') (ey : T.univ.sub Y σ = Y')
    {f : C.Tm Γ (T.hom X Y)} {f' : C.Tm Δ (T.hom X' Y')} (hf : Pull σ f f') :
    Pull σ (T.postMap R X Y f) (T.postMap R' X' Y' f') :=
  have k : Pull σ (T.functions.constFn (T.univ.el R) f) (T.functions.constFn (T.univ.el R') f') :=
    Pull.lam (Universe.decode er) (T.hom_sub ex ey) ((Pull.sub _ _).unComp
      (C.liftAs_fst _ _ _ (Universe.decode er)) (hf.comp (Pull.sub _ _)))
  (T.guardedFn_const R X Y f) ▸ (T.guardedFn_const R' X' Y' f') ▸ T.guardedFn_sub R X Y er ex ey k

theorem box_pull {A B : T.Family Γ} {A' B' : T.Family Δ}
    (ea : T.univ.sub A (T.size.lift σ) = A') (eb : T.univ.sub B (T.size.lift σ) = B')
    {f : C.Tm _ (T.hom A B)} {f' : C.Tm _ (T.hom A' B')} (hf : Pull (T.size.lift σ) f f') :
    Pull (T.size.lift σ) (T.boxAt f) (T.boxAt f') :=
  let er := T.size.boundCode_sub T.sizeSubstitution σ
  have h := (Pull.small f T.size.inner).unComp (T.size.inner_lift σ) (hf.comp (Pull.small f' T.size.inner))
  T.all_pull (T.arr_code_sub er (T.subInner ea)) (T.arr_code_sub er (T.subInner eb))
    (T.post_pull er (T.subInner ea) (T.subInner eb) h)

abbrev liftBox (σ : C.Sub Δ Γ) {X Y : T.Family Δ} (f : C.Tm Δ (T.shom X Y)) :=
  Sized.liftMapOver T D σ (T.boxArrow f)

variable {D}
theorem at_liftBox (σ : C.Sub Δ Γ) {X Y : T.Family Δ} (f : C.Tm Δ (T.shom X Y)) :
    T.atSize (T.liftBox D σ f) =
      D.map (C.comp σ C.fst) (T.boxObj X) (T.boxObj Y) (T.boxAt (T.atSize f)) :=
  (Sized.eval_ofAt _ _ _ _ T.functionProducts _).trans
    (congrArg (D.map (C.comp σ C.fst) (T.boxObj X) (T.boxObj Y)) (T.at_box f))

variable (M N : Sized.CoalgebraOver T D σ)
abbrev coBody : C.Ty (C.ext Δ (T.shom M.carrier N.carrier)) :=
  let π := @C.fst Δ (T.shom M.carrier N.carrier)
  let f := C.castTm (Sized.homType_sub _ _ _ T.smallSubstitution T.allSubstitution
    M.carrier N.carrier π) C.snd
  T.identities.id _ (T.scomp (N.sub π).structureMap f)
    (T.scomp (T.liftBox D (C.comp σ π) f) (M.sub π).structureMap)

def coSquare (f : C.Tm Δ (T.shom M.carrier N.carrier)) : Prop :=
  Joined T (T.scomp N.structureMap f) (T.scomp (T.liftBox D σ f) M.structureMap)

variable {τ : C.Sub Θ Δ}
theorem liftBox_at {ρ : C.Sub Θ Γ} (e : C.comp σ τ = ρ)
    {X Y : T.Family Δ} {X' Y' : T.Family Θ}
    (ea : T.univ.sub X (T.size.lift τ) = X') (eb : T.univ.sub Y (T.size.lift τ) = Y')
    {f : C.Tm Δ (T.shom X Y)} {f' : C.Tm Θ (T.shom X' Y')} (hf : Pull τ f f') :
    Pull τ (T.liftBox D σ f) (T.liftBox D ρ f') := by
  have he := size_base e T
  have hd := T.box_pull ea eb (hf.evalSize ea eb)
  have hp := T.map_at D he (T.subBox ea) (T.subBox eb) hd
  rw [← T.at_liftBox, ← T.at_liftBox] at hp
  have hu := Pull.absorb (T.obj_at D he (T.subBox ea)) (T.obj_at D he (T.subBox eb)) hp
  unfold absorb atSize at hu
  erw [Sized.ofAt_eval, Sized.ofAt_eval] at hu
  exact hu

theorem co_body_at {M' N' : Sized.CoalgebraOver T D (C.comp σ τ)}
    (ea : T.univ.sub M.carrier (T.size.lift τ) = M'.carrier)
    (eb : T.univ.sub N.carrier (T.size.lift τ) = N'.carrier)
    (ha : Pull τ M.structureMap M'.structureMap) (hb : Pull τ N.structureMap N'.structureMap)
    {x : C.Tm Θ (C.tySub (T.shom M.carrier N.carrier) τ)}
    {f : C.Tm Θ (T.shom M'.carrier N'.carrier)} (hx : HEq x f) :
    C.tySub (T.coBody M N) (C.pair τ x) =
      T.identities.id _ (T.scomp N'.structureMap f)
        (T.scomp (T.liftBox D (C.comp σ τ) f) M'.structureMap) :=

  let π := @C.fst Δ (T.shom M.carrier N.carrier)
  have he : C.comp (C.comp σ π) (C.pair τ x) = C.comp σ τ := by rw [C.assoc, C.pair_fst]
  have la := family_triangle (ρ := π) (C.pair_fst τ x) ea
  have lb := family_triangle (ρ := π) (C.pair_fst τ x) eb
  have hf : Pull (C.pair τ x) C.snd f :=
    ⟨(C.tySub_fst_pair _ _ _ _).trans (T.shom_sub ea eb), (C.pair_snd _ _).trans hx⟩
  have hf' := hf.castL (Sized.homType_sub _ _ _ T.smallSubstitution T.allSubstitution _ _ π)
  have h1 := (T.sizedCo_pull M π).unComp (C.pair_fst τ x) ha
  have h2 := (T.sizedCo_pull N π).unComp (C.pair_fst τ x) hb
  have da := T.obj_at D (size_base he T) (T.subBox la)
  have db := T.obj_at D (size_base he T) (T.subBox lb)
  Pull.idTy T.identities (h2.scomp hf' la lb db)
    ((T.liftBox_at (D := D) he la lb hf').scomp h1 la da db)



end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
