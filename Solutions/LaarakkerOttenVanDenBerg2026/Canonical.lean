import Solutions.LaarakkerOttenVanDenBerg2026.Collect

/-! # Naturality of the canonical map out of the existential algebra -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) (D : WildEndofunctor T.univ T.functions T.identities Γ)
    (σ : C.Sub Δ Γ) (A B : T.Family Δ)

abbrev algebraSource := D.obj (C.comp σ (@C.fst Δ (T.size.type Δ))) (T.dia A)
abbrev algebraTarget := D.obj σ (T.ex.code A)
abbrev canonical := T.collect (D.obj_sub σ (T.ex.code A) C.fst)
  (D.map (C.comp σ C.fst) _ _ (T.dropBound A))

theorem can_natural (f : C.Tm Δ (T.shom A B)) :
    Joined T (T.functions.compose (D.map σ _ _ (T.exMap f)) (T.canonical D σ A))
      (T.functions.compose (T.canonical D σ B) (T.exMap (T.liftDia D σ f))) := by
  let k := C.comp σ (@C.fst Δ (T.size.type Δ))
  let p := T.atSize f
  have h₁ := T.wild_comp D k (T.weaken (T.exMap f)) (T.dropBound A)
  have h₂ := T.map_path D k (T.drop_natural p)
  have h₃ := T.wild_comp D k (T.dropBound B) (T.diaMap p)
  have hg := T.map_at D (σ := σ) (τ := @C.fst Δ (T.size.type Δ)) rfl rfl rfl
    (Pull.small (T.exMap f) C.fst)
  unfold exMap atSize
  have he := T.at_liftDia (D := D) σ f
  unfold atSize at he
  erw [he]
  exact T.collect_natural hg (h₁.symm.trans (h₂.trans h₃))

abbrev fam := SizedFamily.type T.size T.products Δ
abbrev gen := SizedFamily.generic T.size T.products (Γ := Δ)
abbrev spec := SizedFamily.extend T.size T.products C.id A

abbrev weakType := WeakCommutation.existsType T.size T.functions T.small
  T.identityElimination T.ex (D.toInternalFunctorData.reindex σ)

abbrev genericCan :=
  WeakCommutation.existsCan T.size T.functions T.small T.ex
    ((D.toInternalFunctorData.reindex σ).reindex C.fst) (T.gen (Δ := Δ))

abbrev specInverse (h : C.Tm Δ (T.weakType D σ)) :
    C.Tm Δ (T.hom (T.algebraTarget D σ A) (T.ex.code (T.algebraSource D σ A))) :=
  C.castTm (congrArg (fun X ↦ T.hom X (T.ex.code (T.algebraSource D σ A)))
    (congrArg (fun ρ ↦ D.obj ρ (T.ex.code A)) (C.comp_id σ)))
    (existsInverse T (D.toInternalFunctorData.reindex σ) h A)

theorem generic_spec {τ : C.Sub Θ Δ} {A' : T.Family Θ} (ea : T.univ.sub A (T.size.lift τ) = A') :
    T.univ.sub (T.gen (Δ := Δ)) (T.size.lift (C.comp (T.spec A) τ)) = A' := by
  have e := family_triangle (T := T) (ρ := T.spec A) (δ := τ) rfl
    (show T.univ.sub (T.gen (Δ := Δ)) (T.size.lift (C.comp (T.spec A) τ)) = _ from rfl)
  erw [SizedFamily.generic_sub_extend] at e
  exact e.symm.trans ea

theorem spec_base (τ : C.Sub Θ Δ) :
    C.comp (C.comp σ (@C.fst Δ (T.fam (Δ := Δ)))) (C.comp (T.spec A) τ) = C.comp σ τ := by
  rw [C.assoc, ← C.assoc C.fst, SizedFamily.extend_fst, C.id_comp]

theorem can_pull {τ : C.Sub Θ Δ} {A' : T.Family Θ} (ea : T.univ.sub A (T.size.lift τ) = A') :
    Pull (C.comp (T.spec A) τ) (T.genericCan D σ) (T.canonical D (C.comp σ τ) A') := by
  let π := @C.fst Δ (T.fam (Δ := Δ))
  let δ := C.comp (T.spec A) τ
  have eg := T.generic_spec A ea
  have e := T.spec_base σ A τ
  have es : C.comp (C.comp σ (C.comp π C.fst)) (T.size.lift δ) =
      C.comp (C.comp σ τ) C.fst := by
    rw [← C.assoc σ π, size_base e T]
  have et : C.comp (C.comp σ (C.comp π C.id)) δ = C.comp σ τ := by
    rw [C.comp_id]; exact e
  have eu := T.obj_at D et (T.sub_ex eg)
  have ev := T.obj_at D es (T.subDia eg)
  have hm := T.map_at D es (T.subDia eg) (T.sub_fixed (T.sub_ex eg)) (T.drop_sub _ eg)
  apply T.collect_sub ev eu hm
  unfold fixSize
  rw [D.obj_sub, C.comp_id, C.assoc]

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
