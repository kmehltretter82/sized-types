import Solutions.LaarakkerOttenVanDenBerg2026.Encodings.Transpose

/-! Transport of the algebra equation through the existential adjunction. -/
namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ Λ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) {A : T.Family Γ} {A' : T.Family Δ}
    {B W : T.univ.Code Γ} {B' W' : T.univ.Code Δ}

variable {L : T.Family Γ}

theorem collect_comp (g : C.Tm _ (T.hom L (T.fixSize B))) (f : C.Tm _ (T.hom A L)) :
    Joined T (T.collect (X := B) rfl (T.functions.compose g f))
      (T.functions.compose (T.collect (X := B) rfl g) (T.ex.map T.functions A L f)) :=
  let u := T.functions.identity (T.univ.el B)
  let v := T.functions.identity (T.univ.el (T.fixSize B))
  have p : Pull C.fst u v := Pull.identity _ (T.univ.el_sub _ _)
  (Joined.of_eq (T.functions.id_comp _).symm).trans
    (T.collect_natural p (Joined.of_eq (T.functions.id_comp (T.functions.compose g f))))

theorem ord_comp (y : C.Tm Γ (T.shom L (T.fixSize B))) (f : C.Tm Γ (T.shom A L)) :
    Joined T (T.toOrd (T.scomp y f)) (T.functions.compose (T.toOrd y) (T.exMap f)) :=
  (Joined.of_eq (congrArg (fun z ↦ T.collect (X := B) rfl z) (T.at_comp y f))).trans
    (T.collect_comp (T.atSize y) (T.atSize f))

theorem ord_forget (y : C.Tm Γ (T.shom A (T.fixSize B))) :
    Joined T (T.toOrd y) (T.functions.compose (forgetSize T B) (T.exMap y)) :=
  let i := T.functions.identity (T.univ.el (T.fixSize B))
  have e : T.collect (X := B) (A := T.fixSize B) rfl i = forgetSize T B :=
    congrArg (T.ex.recursor T.functions _ B)
      (congrArg (C.castTm (T.branchTy (T.fixSize B) (X := B) rfl))
        (T.functions.id_at C.fst C.snd))
  (Joined.of_eq (congrArg (fun z ↦ T.collect (X := B) rfl z)
    (T.functions.id_comp (T.atSize y)).symm)).trans
      ((T.collect_comp i (T.atSize y)).trans
        (Joined.of_eq (congrArg (fun z ↦ T.functions.compose z (T.exMap y)) e)))

theorem ord_drop (y : C.Tm Γ (T.shom A (T.fixSize B))) :
    Joined T (T.functions.compose (T.weaken (T.toOrd y)) (T.dropBound A))
      (T.functions.compose (extract T B) (T.diaMap (T.atSize y))) :=
  let π := @C.fst Γ (T.size.type Γ)
  have k := (T.ord_forget y).reindex (Pull.small _ π) (Pull.small _ π)
  have h := (k.trans (Joined.of_eq (T.weaken_comp _ _))).pre (T.dropBound A)
  have p := (T.drop_natural (T.atSize y)).post (T.weaken (forgetSize T B))
  h.trans ((Joined.of_eq (T.functions.assoc _ _ _)).trans
    (p.trans (Joined.of_eq (T.functions.assoc _ _ _).symm)))


variable (D : WildEndofunctor T.univ T.functions T.identities Γ)
    (M : Sized.AlgebraOver T D σ) (N : AlgebraOver D σ)
    (y : C.Tm Δ (T.shom M.carrier (T.fixSize N.carrier)))

theorem ord_left {v : C.Tm Δ (T.inverseTy D M.carrier σ)}
    (p : T.CancelsUpToPath (T.canonical D σ M.carrier) v) :
    Joined T (T.functions.compose
      (T.functions.compose (T.toOrd y) (T.quantified D M v).structureMap)
      (T.canonical D σ M.carrier)) (T.toOrd (T.scomp y M.structureMap)) :=
  let f := T.toOrd y
  let m := T.exMap M.structureMap
  let u := T.canonical D σ M.carrier
  have e := (T.functions.assoc f (T.functions.compose m v) u).trans
    (congrArg (T.functions.compose f) (T.functions.assoc m v u))
  have k := (p.1.post m).trans (Joined.of_eq (T.functions.comp_id m))
  (Joined.of_eq e).trans ((k.post f).trans (T.ord_comp y M.structureMap).symm)

theorem ord_step :
    Joined T (T.functions.compose
      (T.functions.compose (T.algebraAtSize D N) (D.map (C.comp σ C.fst) _ _ (T.weaken (T.toOrd y))))
      (D.map (C.comp σ C.fst) _ _ (T.dropBound M.carrier)))
      (T.functions.compose (T.atSize (constantAlgebra T D N).structureMap)
        (T.atSize (T.liftDia D σ y))) :=
  let k := C.comp σ (@C.fst Δ (T.size.type Δ))
  let a := T.algebraAtSize D N
  let m := D.map k _ _ (extract T N.carrier)
  let d := D.map k _ _ (T.diaMap (T.atSize y))
  have h₁ := T.wild_comp D k (T.weaken (T.toOrd y)) (T.dropBound M.carrier)
  have h₂ := T.map_path D k (T.ord_drop y)
  have h₃ := T.wild_comp D k (extract T N.carrier) (T.diaMap (T.atSize y))
  have he := (congrArg₂ T.functions.compose (T.at_constant D N)
    (T.at_liftDia (D := D) σ y)).trans (T.functions.assoc a m d)
  (Joined.of_eq (T.functions.assoc _ _ _)).trans
    (((h₁.symm.trans (h₂.trans h₃)).post a).trans (Joined.of_eq he.symm))

theorem ord_right :
    Joined T (T.functions.compose
      (T.functions.compose N.structureMap (D.map σ _ _ (T.toOrd y))) (T.canonical D σ M.carrier))
      (T.toOrd (T.scomp (constantAlgebra T D N).structureMap (T.liftDia D σ y))) :=
  let π := @C.fst Δ (T.size.type Δ)
  have hf := T.map_at D (σ := σ) (τ := π) rfl rfl rfl (Pull.small (T.toOrd y) π)
  have hg := (T.algebra_pull N π).compose hf
    (Universe.decode (D.obj_sub σ _ π)) (Universe.decode (D.obj_sub σ _ π)) (T.univ.el_sub _ _)
  (T.collect_natural hg (T.ord_step D M N y)).trans
    (T.ord_comp (constantAlgebra T D N).structureMap (T.liftDia D σ y)).symm

theorem ord_square {v : C.Tm Δ (T.inverseTy D M.carrier σ)}
    (p : T.CancelsUpToPath (T.canonical D σ M.carrier) v) :
    T.Retract (T.identities.id _
      (T.functions.compose (T.toOrd y) (T.quantified D M v).structureMap)
      (T.functions.compose N.structureMap (D.map σ _ _ (T.toOrd y))))
      (T.identities.id _ (T.scomp y M.structureMap)
        (T.scomp (constantAlgebra T D N).structureMap (T.liftDia D σ y))) :=
  T.transpose_retract _ _ p.2 _ _ _ _ (T.ord_left D M N y p) (T.ord_right D M N y)

end CoreTheory

namespace CoreTheory
variable (T : CoreTheory C) {D : WildEndofunctor T.univ T.functions T.identities Γ}
    {τ : C.Sub Θ Δ} (A B : AlgebraOver D σ) (M N : Sized.AlgebraOver T D σ)

theorem algebra_body_at {A' B' : AlgebraOver D (C.comp σ τ)}
    (ea : T.univ.sub A.carrier τ = A'.carrier) (eb : T.univ.sub B.carrier τ = B'.carrier)
    (ha : Pull τ A.structureMap A'.structureMap) (hb : Pull τ B.structureMap B'.structureMap)
    {x : C.Tm Θ (C.tySub (T.hom A.carrier B.carrier) τ)}
    {f : C.Tm Θ (T.hom A'.carrier B'.carrier)} (hx : HEq x f) :
    C.tySub (T.algebraBody A B) (C.pair τ x) =
      T.identities.id _ (T.functions.compose f A'.structureMap)
        (T.functions.compose B'.structureMap (D.map (C.comp σ τ) _ _ f)) :=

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
  Pull.idTy T.identities
    (hf'.compose h1 da (Universe.decode la) (Universe.decode lb))
    (h2.compose (T.map_at D he la lb hf') da (Universe.decode (T.obj_at D he lb)) (Universe.decode lb))

theorem sized_body_at {M' N' : Sized.AlgebraOver T D (C.comp σ τ)}
    (ea : T.univ.sub M.carrier (T.size.lift τ) = M'.carrier)
    (eb : T.univ.sub N.carrier (T.size.lift τ) = N'.carrier)
    (ha : Pull τ M.structureMap M'.structureMap) (hb : Pull τ N.structureMap N'.structureMap)
    {x : C.Tm Θ (C.tySub (T.shom M.carrier N.carrier) τ)}
    {f : C.Tm Θ (T.shom M'.carrier N'.carrier)} (hx : HEq x f) :
    C.tySub (T.sizedBody M N) (C.pair τ x) =
      T.identities.id _ (T.scomp f M'.structureMap)
        (T.scomp N'.structureMap (T.liftDia D (C.comp σ τ) f)) :=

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
  Pull.idTy T.identities (hf'.scomp h1 da la lb)
    (h2.scomp (T.liftDia_at (D := D) he la lb hf') da db lb)



theorem quantified_sub (D : WildEndofunctor T.univ T.functions T.identities Γ)
    (M : Sized.AlgebraOver T D σ) {v : C.Tm Δ (T.inverseTy D M.carrier σ)}
    (p : T.CancelsUpToPath (T.canonical D σ M.carrier) v) (τ : C.Sub Θ Δ) :
    ∃ w : C.Tm Θ (T.inverseTy D (M.sub τ).carrier (C.comp σ τ)),
      Pull τ (T.quantified D M v).structureMap (T.quantified D (M.sub τ) w).structureMap ∧
      T.CancelsUpToPath (T.canonical D (C.comp σ τ) (M.sub τ).carrier) w :=
  have ea := Sized.liftDiamond_sub T D σ M.carrier τ
  have eb := T.obj_at D (σ := σ) (τ := τ) rfl (T.sub_ex (L := M.carrier) rfl)
  have ex := Universe.decode (T.sub_ex ea)
  have ey := Universe.decode eb
  have hv := (Pull.sub v τ).castR (T.hom_sub eb (T.sub_ex ea))
  have em := Pull.ex_map T.exTermSubstitution ea rfl ((T.sized_pull M τ).evalSize ea rfl)
  have he := size_base (σ := σ) (τ := τ) rfl T
  have hd := T.map_at D he (T.subDia rfl) (T.sub_fixed (T.sub_ex rfl)) (T.drop_sub M.carrier rfl)
  have hc : Pull τ (T.canonical D σ M.carrier) (T.canonical D (C.comp σ τ) (M.sub τ).carrier) :=
    T.collect_sub ea eb hd
  ⟨_, em.compose hv ey ex (Pull.exTy T.exSubstitution rfl),
    p.1.reindex (hv.compose hc ex ey ex) (Pull.identity _ ex),
    p.2.reindex (hc.compose hv ey ex ey) (Pull.identity _ ey)⟩

theorem quantified_center (D : WildEndofunctor T.univ T.functions T.identities Γ)
    (M : Sized.AlgebraOver T D σ) (B : AlgebraOver D σ)
    {v : C.Tm Δ (T.inverseTy D M.carrier σ)}
    (p : T.CancelsUpToPath (T.canonical D σ M.carrier) v)
    (h : T.HasCenter (Sized.AlgebraOver.homType M (constantAlgebra T D B))) :
    T.HasCenter (AlgebraOver.homType T.sums (T.quantified D M v) B) :=
  let X := T.hom (T.ex.code M.carrier) B.carrier
  let Y := T.shom M.carrier (T.fixSize B.carrier)
  let π := @C.fst Δ Y
  let y := C.castTm (T.adjTy M.carrier B.carrier π) C.snd
  let x := T.ordDisplay M.carrier B.carrier
  let N := constantAlgebra T D B
  (T.quantified_sub D M p π).elim fun w hw ↦
    have e := T.algebra_body_at (T.quantified D M v) B (A' := T.quantified D (M.sub π) w)
      (B' := B.sub π) (T.exSubstitution.code_sub _ _) rfl hw.1 (T.algebra_pull B π)
      (x := x) (f := T.toOrd y) (C.castTm_heq _ _)
    have k := T.sized_body_at M N (M' := M.sub π) (N' := constantAlgebra T D (B.sub π))
      rfl (T.sub_fixed rfl) (T.sized_pull M π) (T.constant_pull D B π)
      (x := C.snd) (f := y) (C.castTm_heq _ _).symm
    have l := ((C.tySub_id (T.sizedBody M N)).symm.trans
      (congrArg (C.tySub (T.sizedBody M N)) (C.pair_fst_snd Y).symm)).trans k
    T.sigma_descend (X := X) (Y := Y) (D := T.algebraBody (T.quantified D M v) B)
      (E := T.sizedBody M N) (C.pair π x) (C.pair_fst _ _) (T.ord_cover _ _)
      (e.symm ▸ l.symm ▸ T.ord_square D (M.sub π) (B.sub π) y hw.2) h

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
