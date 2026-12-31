import Solutions.LaarakkerOttenVanDenBerg2026.Encodings.CoSquare

/-! Terminality for the specified ordinary coinductive encoding. -/
namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ Λ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

open EncodingFixpoints
namespace CoreTheory
variable (T : CoreTheory C) (D : WildEndofunctor T.univ T.functions T.identities Γ)

abbrev nuOrd (h : T.WeaklyCommutesAll D) (σ : C.Sub Δ Γ) : CoalgebraOver D σ :=
  C.id_comp σ ▸ (nuCoalgebra T D h).over.sub σ

theorem nu_sized_sub (σ : C.Sub Δ Γ) :
    T.univ.sub (T.nuSized D).carrier (T.size.lift σ) = (T.nuOver D σ).carrier ∧
    Pull σ (T.nuSized D).structureMap (T.nuOver D σ).structureMap :=
  (show ∀ {ρ : C.Sub Δ Γ} (e : C.comp C.id σ = ρ),
    let M : Sized.CoalgebraOver T D ρ := e ▸ (T.nuSized D).sub σ
    T.univ.sub (T.nuSized D).carrier (T.size.lift σ) = M.carrier ∧
    Pull σ (T.nuSized D).structureMap M.structureMap from
      fun {_} e ↦ match e with | rfl => ⟨rfl, T.sizedCo_pull (T.nuSized D) σ⟩) (C.id_comp σ)

theorem nu_ord_sub (h : T.WeaklyCommutesAll D) (σ : C.Sub Δ Γ) :
    T.univ.sub (nuCoalgebra T D h).carrier σ = (T.nuOrd D h σ).carrier ∧
    Pull σ (nuCoalgebra T D h).structureMap (T.nuOrd D h σ).structureMap :=
  (show ∀ {ρ : C.Sub Δ Γ} (e : C.comp C.id σ = ρ),
    let M : CoalgebraOver D ρ := e ▸ (nuCoalgebra T D h).over.sub σ
    T.univ.sub (nuCoalgebra T D h).carrier σ = M.carrier ∧
    Pull σ (nuCoalgebra T D h).structureMap M.structureMap from
      fun {_} e ↦ match e with | rfl => ⟨rfl, T.ordinary_pull (nuCoalgebra T D h).over σ⟩) (C.id_comp σ)

theorem coalg_equal {A B : CoalgebraOver D σ} (e : A.carrier = B.carrier)
    (k : HEq A.structureMap B.structureMap) : A = B :=
  match A, B, e, k with | ⟨_,_⟩, ⟨_,_⟩, rfl, HEq.rfl => rfl



theorem nu_center (h : T.WeaklyCommutesAll D) (B : CoalgebraOver D σ) :
    T.HasCenter (CoalgebraOver.homType T.sums B (T.nuOrd D h σ)) :=
  let M := T.nuOver D σ
  let m := (T.nuSized D).carrier
  have ha := T.nu_sized_sub D σ
  have hb := T.nu_ord_sub D h σ
  (T.all_parameter D h ha.1).elim fun v hv ↦
    have ed := T.obj_at D (size_base (σ := C.id) (τ := σ) (C.id_comp σ) T) (T.subBox ha.1)
    have he := T.obj_at D (σ := @C.fst Γ (T.size.type Γ)) (τ := T.size.lift σ)
      (T.size.lift_fst σ) (T.subBox ha.1)
    have hd : D.obj (C.comp C.id (@C.fst Γ (T.size.type Γ))) (T.boxObj m) =
        D.obj C.fst (T.boxObj m) := by rw [C.id_comp]
    let r := T.decodeArrow (sizedNu_path T D)
    have hr : T.atSize (T.nuSized D).structureMap =
        C.castTm (congrArg (fun X ↦ T.hom m X) hd).symm r :=
      Sized.eval_ofAt _ _ _ _ T.functionProducts _
    have ht : Pull (T.size.lift σ) r (T.atSize M.structureMap) :=
      (show Pull (T.size.lift σ) (C.castTm (congrArg (fun X ↦ T.hom m X) hd).symm r)
        (T.atSize M.structureMap) from hr ▸ ha.2.evalSize ha.1 ed).ofCastL
    have hp := T.all_pull ha.1 he ht
    have k := hv.1.compose hp (Universe.decode (T.all_sub ha.1))
      (Universe.decode (T.all_sub he)) (Universe.decode (T.obj_at D (C.id_comp σ) (T.all_sub ha.1)))
    have eq := T.coalg_equal D (A := T.nuOrd D h σ) (B := T.universalCo D M v)
      (hb.1.symm.trans (T.all_sub ha.1)) (hb.2.tm.symm.trans k.tm)
    (congrArg (fun L ↦ T.HasCenter (CoalgebraOver.homType T.sums B L)) eq).mpr
      (T.universal_center D M B hv.2
        (T.sized_co_contract D _ M (T.nu_over_inverse D σ)))

theorem nu_terminal : T.NuTerminal :=
  fun _ F h ↦ (T.nu_center F h F.genericCoalgebra).elim fun c ↦
    ⟨T.products.lam (T.products.lam c)⟩

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
