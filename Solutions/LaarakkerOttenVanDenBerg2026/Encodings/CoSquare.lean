import Solutions.LaarakkerOttenVanDenBerg2026.Encodings.CoTranspose

/-! Comparing the two sides of the coalgebra equation. -/
namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ Λ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) {X Y : T.univ.Code Γ} {A V : T.Family Γ}

theorem pack_pre {e : T.fixSize Y = V}
    {f : C.Tm Γ (T.hom X Y)} {f' : C.Tm _ (T.hom (T.fixSize X) V)}
    (g : C.Tm _ (T.hom V A)) (hf : Pull C.fst f f') :
    T.functions.compose (T.packAll e g) f = T.up (T.functions.compose g f') :=
  match V, e with
  | _, rfl =>
    have k : T.weaken f = f' := (Pull.small _ _).unique hf
    T.down_inj ((T.down_pre (T.up g) f).trans
      ((congrArg₂ T.functions.compose (T.down_up g) k).trans (T.down_up _).symm))

variable (D : WildEndofunctor T.univ T.functions T.identities Γ)
    (M : Sized.CoalgebraOver T D σ) (B : CoalgebraOver D σ)
    (y : C.Tm Δ (T.shom (T.fixSize B.carrier) M.carrier))

theorem uniform_left {v : C.Tm Δ (T.allInvTy D σ M.carrier)}
    (p : T.CancelsUpToPath (T.canAll D σ M.carrier) v) :
    Joined T (T.functions.compose (T.canAll D σ M.carrier)
      (T.functions.compose (T.universalCo D M v).structureMap (T.uniformOut y)))
      (T.uniformOut (T.scomp M.structureMap y)) :=
  let f := T.uniformOut y
  let m := T.allMap (T.atSize M.structureMap)
  let u := T.canAll D σ M.carrier
  have he := (congrArg (T.functions.compose u) (T.functions.assoc v m f)).trans
    (T.functions.assoc u v (T.functions.compose m f)).symm
  have k := (p.2.pre (T.functions.compose m f)).trans (Joined.of_eq (T.functions.id_comp _))
  have s : T.functions.compose m f = T.uniformOut (T.scomp M.structureMap y) :=
    T.down_inj ((T.down_post f (T.atSize M.structureMap)).trans
      ((congrArg (T.functions.compose (T.atSize M.structureMap)) (T.down_up (T.atSize y))).trans
        ((T.at_comp M.structureMap y).symm.trans (T.down_up _).symm)))
  (Joined.of_eq he).trans (k.trans (Joined.of_eq s))

theorem uniform_right :
    Joined T (T.functions.compose (T.canAll D σ M.carrier)
      (T.functions.compose (D.map σ _ _ (T.uniformOut y)) B.structureMap))
      (T.uniformOut (T.scomp (T.liftBox D σ y) (constantCoalgebra T D B).structureMap)) :=
  let π := @C.fst Δ (T.size.type Δ)
  let k := C.comp σ π
  let Y := T.all.code M.carrier
  let a := T.atCo B
  let v := T.atSize y
  let t := T.weaken (T.uniformOut y)
  let m := D.map k _ _ (T.boxAt v)
  let i := D.map k _ _ (insert T B.carrier)
  let g := D.map k _ _ (T.psi M.carrier)
  let d := D.map k _ _ t
  have h := T.map_at D (σ := σ) (τ := π) rfl rfl rfl (Pull.small (T.uniformOut y) π)
  have q := h.compose (T.ordinary_pull B π) (T.univ.el_sub _ _)
    (Universe.decode (D.obj_sub σ _ π)) (Universe.decode (D.obj_sub σ _ π))
  have he := T.pack_pre (e := D.obj_sub σ Y π) g q
  have z := (T.wild_comp D k (T.psi M.carrier) t).symm.trans
    ((Joined.of_eq (congrArg (D.map k _ _) (T.insert_comp v).symm)).trans
      (T.wild_comp D k (T.boxAt v) (insert T B.carrier)))
  have l := (T.at_comp (T.liftBox D σ y) (constantCoalgebra T D B).structureMap).trans
    (congrArg₂ T.functions.compose (T.at_liftBox (D := D) σ y) (T.at_const_co B))
  have w := (Joined.of_eq (T.functions.assoc g d a).symm).trans
    ((z.pre a).trans (Joined.of_eq ((T.functions.assoc m i a).trans l.symm)))
  (Joined.of_eq he).trans (T.up_path w)

theorem uniform_square {v : C.Tm Δ (T.allInvTy D σ M.carrier)}
    (p : T.CancelsUpToPath (T.canAll D σ M.carrier) v) :
    T.Retract (T.identities.id _
      (T.functions.compose (T.universalCo D M v).structureMap (T.uniformOut y))
      (T.functions.compose (D.map σ _ _ (T.uniformOut y)) B.structureMap))
      (T.identities.id _ (T.scomp M.structureMap y)
        (T.scomp (T.liftBox D σ y) (constantCoalgebra T D B).structureMap)) :=
  T.co_transpose_retract _ _ p.1 _ _ _ _ (T.uniform_left D M B y p) (T.uniform_right D M B y)


theorem universal_sub {v : C.Tm Δ (T.allInvTy D σ M.carrier)}
    (p : T.CancelsUpToPath (T.canAll D σ M.carrier) v) (τ : C.Sub Θ Δ) :
    ∃ w : C.Tm Θ (T.allInvTy D (C.comp σ τ) (M.sub τ).carrier),
      Pull τ (T.universalCo D M v).structureMap (T.universalCo D (M.sub τ) w).structureMap ∧
      T.CancelsUpToPath (T.canAll D (C.comp σ τ) (M.sub τ).carrier) w :=
  have ea := Sized.liftBox_sub T D σ M.carrier τ
  have eb := T.obj_at D (σ := σ) (τ := τ) rfl (T.all_sub (A := M.carrier) rfl)
  have ex := Universe.decode eb
  have ey := Universe.decode (T.all_sub ea)
  have hv := (Pull.sub v τ).castR (T.hom_sub (T.all_sub ea) eb)
  have he := size_base (σ := σ) (τ := τ) rfl T
  have hd := T.map_at D he (T.sub_fixed (T.all_sub rfl)) (T.subBox rfl) (T.psi_sub (A := M.carrier) rfl)
  have hc : Pull τ (T.canAll D σ M.carrier) (T.canAll D (C.comp σ τ) (M.sub τ).carrier) :=
    T.pack_sub eb ea hd
  ⟨_, T.universal_pull D M hv,
    p.1.reindex (hv.compose hc ex ey ex) (Pull.identity _ ex),
    p.2.reindex (hc.compose hv ey ex ey) (Pull.identity _ ey)⟩

theorem universal_center {v : C.Tm Δ (T.allInvTy D σ M.carrier)}
    (p : T.CancelsUpToPath (T.canAll D σ M.carrier) v)
    (h : T.HasCenter (Sized.CoalgebraOver.homType (constantCoalgebra T D B) M)) :
    T.HasCenter (CoalgebraOver.homType T.sums B (T.universalCo D M v)) :=
  let X := T.hom B.carrier (T.all.code M.carrier)
  let Y := T.shom (T.fixSize B.carrier) M.carrier
  let π := @C.fst Δ Y
  let y := C.castTm (T.coAdjTy M.carrier B.carrier π) C.snd
  let x := T.allDisplay M.carrier B.carrier
  let N := constantCoalgebra T D B
  (T.universal_sub D M p π).elim fun w hw ↦
    have e := T.ordinary_body_at B (T.universalCo D M v) (A' := B.sub π)
      (B' := T.universalCo D (M.sub π) w) rfl (T.allSubstitution.code_sub _ _)
      (T.ordinary_pull B π) hw.1 (x := x) (f := T.uniformOut y) (C.castTm_heq _ _)
    have k := T.co_body_at N M (M' := constantCoalgebra T D (B.sub π)) (N' := M.sub π)
      (T.sub_fixed rfl) rfl (T.const_co_pull B π) (T.sizedCo_pull M π)
      (x := C.snd) (f := y) (C.castTm_heq _ _).symm
    have l := ((C.tySub_id (T.coBody N M)).symm.trans
      (congrArg (C.tySub (T.coBody N M)) (C.pair_fst_snd Y).symm)).trans k
    T.sigma_descend (X := X) (Y := Y) (D := T.ordinaryBody B (T.universalCo D M v))
      (E := T.coBody N M) (C.pair π x) (C.pair_fst _ _) (T.all_cover _ _)
      (e.symm ▸ l.symm ▸ T.uniform_square D (M.sub π) (B.sub π) y hw.2) h

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
