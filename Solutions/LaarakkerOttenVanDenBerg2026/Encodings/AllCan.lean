import Solutions.LaarakkerOttenVanDenBerg2026.Encodings.CoConstant

/-! The canonical comparison for a wild functor and its naturality. -/
namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ Λ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) {X Y : T.univ.Code Γ} {A B : T.Family Γ}

theorem up_path {f g : C.Tm _ (T.hom (T.fixSize X) A)} (p : Joined T f g) :
    Joined T (T.up f) (T.up g) :=
  have k := (p.reindex (Pull.fn _ C.fst) (Pull.fn _ C.fst)).applyTo C.snd
  Joined.funext (T.restore_path (T.allTy_sub A C.fst)
    (Joined.all (k.reindex (T.up_pull f) (T.up_pull g))))

theorem down_reflect {f g : C.Tm Γ (T.hom X (T.all.code A))}
    (p : Joined T (T.down f) (T.down g)) : Joined T f g :=
  (Joined.of_eq (T.up_down f).symm).trans ((T.up_path p).trans (Joined.of_eq (T.up_down g)))

theorem all_path {f g : C.Tm _ (T.hom A B)} (p : Joined T f g) :
    Joined T (T.allMap f) (T.allMap g) :=
  let π := @C.fst Γ (T.univ.el (T.all.code A))
  let a := T.look A π C.snd
  have k := (p.reindex (Pull.small _ (T.size.lift π)) (Pull.small _ _)).applyTo a
  Joined.funext (T.restore_path (T.allTy_sub B π) (Joined.all
    ((Joined.of_eq (T.all_at f π C.snd)).trans (k.trans (Joined.of_eq (T.all_at g π C.snd).symm)))))

abbrev packAll {U : T.Family Γ} (e : T.fixSize X = U) (f : C.Tm _ (T.hom U A)) :=
  T.up (C.castTm (congrArg (fun V ↦ T.hom V A) e).symm f)

theorem pack_sub {U : T.Family Γ} {U' A' : T.Family Δ} {X' : T.univ.Code Δ}
    {e : T.fixSize X = U} {e' : T.fixSize X' = U'}
    {f : C.Tm _ (T.hom U A)} {f' : C.Tm _ (T.hom U' A')}
    (ex : T.univ.sub X σ = X') (ea : T.univ.sub A (T.size.lift σ) = A')
    (h : Pull (T.size.lift σ) f f') : Pull σ (T.packAll e f) (T.packAll e' f') :=
  T.up_sub ex ea ((h.castL _).castR _)

theorem pack_step {U V : T.Family Γ} {ex : T.fixSize X = U} {ey : T.fixSize Y = V}
    {a : C.Tm _ (T.hom U A)} {b : C.Tm _ (T.hom V B)}
    {f : C.Tm Γ (T.hom X Y)} {f' : C.Tm _ (T.hom U V)} {g : C.Tm _ (T.hom A B)}
    (hf : Pull C.fst f f')
    (p : Joined T (T.functions.compose g a) (T.functions.compose b f')) :
    Joined T (T.functions.compose (T.allMap g) (T.packAll ex a))
      (T.functions.compose (T.packAll ey b) f) :=
  match U, V, ex, ey with
  | _, _, rfl, rfl =>
    have e : T.weaken f = f' := (Pull.small _ _).unique hf
    have h := (T.down_post (T.up a) g).trans (congrArg (T.functions.compose g) (T.down_up a))
    have k := (T.down_pre (T.up b) f).trans (congrArg₂ T.functions.compose (T.down_up b) e)
    T.down_reflect ((Joined.of_eq h).trans (p.trans (Joined.of_eq k.symm)))

variable (D : WildEndofunctor T.univ T.functions T.identities Γ) (σ : C.Sub Δ Γ)
    (M N : T.Family Δ)

abbrev coTarget := D.obj (C.comp σ (@C.fst Δ (T.size.type Δ))) (T.boxObj M)
abbrev coSource := D.obj σ (T.all.code M)
abbrev canAll := T.packAll (D.obj_sub σ (T.all.code M) C.fst)
  (D.map (C.comp σ C.fst) _ _ (T.psi M))
abbrev allInvTy := T.hom (T.all.code (T.coTarget D σ M)) (T.coSource D σ M)

theorem canAll_natural (f : C.Tm _ (T.hom M N)) :
    Joined T (T.functions.compose (T.allMap (D.map (C.comp σ C.fst) _ _ (T.boxAt f)))
      (T.canAll D σ M))
      (T.functions.compose (T.canAll D σ N) (D.map σ _ _ (T.allMap f))) :=
  let k := C.comp σ (@C.fst Δ (T.size.type Δ))
  have p := T.wild_comp D k (T.boxAt f) (T.psi M)
  have q := T.wild_comp D k (T.psi N) (T.weaken (T.allMap f))
  have h := T.map_at D (σ := σ) (τ := @C.fst Δ (T.size.type Δ)) rfl rfl rfl
    (Pull.small (T.allMap f) C.fst)
  T.pack_step h (p.symm.trans ((Joined.of_eq (congrArg (D.map k _ _) (T.psi_natural f))).trans q))


abbrev weakAll := WeakCommutation.allType T.size T.functions T.small T.identityElimination
  T.all T.sizeSubstitution T.smallSubstitution T.allSubstitution (D.toInternalFunctorData.reindex σ)

abbrev specAll (h : C.Tm Δ (T.weakAll D σ)) : C.Tm Δ (T.allInvTy D σ M) :=
  C.castTm (congrArg (fun X ↦ T.hom (T.all.code (T.coTarget D σ M)) X)
    (congrArg (fun ρ ↦ D.obj ρ (T.all.code M)) (C.comp_id σ)))
    (allInverse T (D.toInternalFunctorData.reindex σ) h M)

theorem specialized_all (h : C.Tm Δ (T.weakAll D σ)) (τ : C.Sub Θ Δ) :
    let M' := T.univ.sub M (T.size.lift τ)
    ∃ v : C.Tm Θ (T.allInvTy D (C.comp σ τ) M'),
      Pull τ (T.specAll D σ M h) v ∧
        T.CancelsUpToPath (T.canAll D (C.comp σ τ) M') v :=
  let δ := C.comp (T.spec M) τ
  let π := @C.fst Δ (T.fam (Δ := Δ))
  let p := C.comp σ (C.comp π (@C.fst _ (T.size.type _)))
  let q := C.comp σ (C.comp π C.id)
  have e := T.spec_base σ M τ
  have es : C.comp p (T.size.lift δ) = C.comp (C.comp σ τ) C.fst :=
    (congrArg (fun z ↦ C.comp z (T.size.lift δ)) (C.assoc σ π _).symm).trans (size_base e T)
  have et : C.comp q δ = C.comp σ τ :=
    (congrArg (fun z ↦ C.comp (C.comp σ z) δ) (C.comp_id π)).trans e
  have eg := T.generic_spec M (τ := τ) rfl
  have eu := T.obj_at D et (T.all_sub eg)
  have ev := T.obj_at D es (T.subBox eg)
  let inv := T.sums.fst (T.products.unlam h)
  have hi := (Pull.sub inv δ).castR (T.hom_sub (T.all_sub ev) eu)
  have hm := T.map_at D es (T.sub_fixed (T.all_sub eg)) (T.subBox eg) (T.psi_sub eg)
  have ew : T.fixSize (D.obj q (T.all.code (T.gen (Δ := Δ)))) =
      D.obj p (T.fixSize (T.all.code T.gen)) :=
    (D.obj_sub q _ C.fst).trans (congrArg (fun s ↦ D.obj s _)
      ((C.assoc σ (C.comp π C.id) _).trans (congrArg (C.comp σ)
        (congrArg (fun z ↦ C.comp z C.fst) (C.comp_id π)))))
  have hc := T.pack_sub (e := ew) (e' := D.obj_sub (C.comp σ τ) (T.all.code _) C.fst) eu ev hm
  ⟨_, ((Pull.sub inv (T.spec M)).unComp rfl hi).castL _ |>.castL _,
    T.inverse_sub (T.products.unlam h) (Universe.decode eu) (Universe.decode (T.all_sub ev)) hc hi⟩

variable {σ}

theorem all_parameter (h : T.WeaklyCommutesAll D) {A : T.Family Γ} {A' : T.Family Δ}
    (ea : T.univ.sub A (T.size.lift σ) = A') :
    ∃ v : C.Tm Δ (T.allInvTy D σ A'),
      Pull σ (allInverse T D.toInternalFunctorData h A) v ∧
        T.CancelsUpToPath (T.canAll D σ A') v :=
  let π := @C.fst Γ (T.fam (Δ := Γ))
  let δ := C.comp (T.spec A) σ
  have eg := T.generic_spec A ea
  have e : C.comp π δ = σ := by rw [← C.assoc, SizedFamily.extend_fst, C.id_comp]
  have es := size_base e T
  have et : C.comp (C.comp π C.id) δ = σ := by rw [C.comp_id, e]
  have eu := T.obj_at D et (T.all_sub eg)
  have ev := T.obj_at D es (T.subBox eg)
  have hm := T.map_at D es (T.sub_fixed (T.all_sub eg)) (T.subBox eg) (T.psi_sub eg)
  have ew : T.fixSize (D.obj (C.comp π C.id) (T.all.code (T.gen (Δ := Γ)))) =
      D.obj (C.comp π C.fst) (T.fixSize (T.all.code T.gen)) := by
    rw [fixSize, D.obj_sub, C.comp_id]
  have hc : Pull δ (T.genericAllMap D.toInternalFunctorData) (T.canAll D σ A') :=
    T.pack_sub (e := ew) (e' := D.obj_sub σ (T.all.code A') C.fst) eu ev hm
  let k := T.products.unlam h
  have hv := (Pull.sub (T.sums.fst k) δ).castR (T.hom_sub (T.all_sub ev) eu)
  have ee := SizedFamily.generic_sub_extend T.size T.products C.id A
  have a := T.obj_at D (T.spec_fst A) (T.all_sub ee)
  have b := T.all_sub (T.obj_at D (T.spec_size A) (T.subBox ee))
  ⟨_, ((Pull.sub (T.sums.fst k) (T.spec A)).castR (T.hom_sub b a)).unComp rfl hv,
    T.inverse_sub k (Universe.decode eu) (Universe.decode (T.all_sub ev)) hc hv⟩


end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
