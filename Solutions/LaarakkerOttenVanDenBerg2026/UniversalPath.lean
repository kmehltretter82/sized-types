import Solutions.LaarakkerOttenVanDenBerg2026.ConstantExistential

/-! # Extensionality of small universal quantification

The small universal quantifier and the large dependent product have the
same sections. To lift a path, internalize the map from the large product
to the small one and apply it to the path given by function extensionality.
-/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory.CoreTheory
open InternalPath
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ : C.Ctx} (T : CoreTheory C)
    (D : T.univ.Code (C.ext Γ (T.size.type Γ)))

theorem allTy_sub (σ : C.Sub Δ Γ) :
    C.tySub (T.univ.el (T.all.code D)) σ =
      T.univ.el (T.all.code (T.univ.sub D (T.size.lift σ))) :=
  (T.univ.el_sub _ _).trans (congrArg T.univ.el (T.allSubstitution.code_sub _ _))

theorem all_ext (a b : C.Tm Γ (T.univ.el (T.all.code D)))
    (p : C.Tm _ (T.identities.id _ (T.all.unlam a) (T.all.unlam b))) :
    Nonempty (C.Tm Γ (T.identities.id _ a b)) := by
  let X := T.products.pi (T.size.type Γ) (T.univ.el D)
  let π := @C.fst Γ X
  let D' := T.univ.sub D (T.size.lift π)
  let e := (T.size.pi_sub T.products (T.univ.el D) π).trans
    (congrArg (T.products.pi (T.size.type (C.ext Γ X))) (T.univ.el_sub D (T.size.lift π)))
  let u := T.products.unlam (C.castTm e C.snd)
  let v := C.castTm (T.allTy_sub D π).symm (T.all.lam u)
  let f := T.functions.lam v
  have compute (x : C.Tm Γ (T.univ.el (T.all.code D))) :
      T.functions.app f (T.products.lam (T.all.unlam x)) = x := by
    let t := T.products.lam (T.all.unlam x)
    let σ := C.termSub t
    have ed : T.univ.sub D' (T.size.lift σ) = D := by
      have es : C.comp (T.size.lift π) (T.size.lift σ) = C.id := by
        apply T.size.hom_ext
        · rw [← C.assoc, T.size.lift_fst, C.assoc, T.size.lift_fst, ← C.assoc,
            C.termSub_fst, C.id_comp, C.comp_id]
        · rw [← T.size.sub_comp, T.size.generic_sub_lift, T.size.generic_sub_lift, T.size.sub_id]
      dsimp only [D']
      rw [T.univ.sub_comp, es]
      exact eq_of_heq ((C.castTm_heq _ _).trans (C.tmSub_id D))
    have h := (Pull.varAt t).castL e
    have hk : C.tySub (T.univ.el D') (C.liftAs σ _ _ (T.size.type_sub σ)) =
        T.univ.el D := by
      rw [T.size.liftAs_eq_lift]
      exact (T.univ.el_sub _ _).trans (congrArg T.univ.el ed)
    have hu := h.eval (P := T.products) (T.size.type_sub σ) hk
    rw [T.size.liftAs_eq_lift] at hu
    change Pull _ u (T.products.unlam (T.products.lam (T.all.unlam x))) at hu
    rw [T.products.beta] at hu
    have ht := Pull.inverse _ _ ((T.allTy_sub D' σ).trans
      (congrArg (fun z ↦ T.univ.el (T.all.code z)) ed)) (T.all_natural ed) hu
    change Pull σ (T.all.lam u) (T.all.lam (T.all.unlam x)) at ht
    rw [T.all.eta] at ht
    exact eq_of_heq ((T.functions.beta v t).trans (ht.castL (T.allTy_sub D π).symm).tm)
  have q : C.Tm Γ (T.identities.id X (T.products.lam (T.all.unlam a))
      (T.products.lam (T.all.unlam b))) :=
    T.funext.funextApply (T.products.lam (by rw [T.products.beta, T.products.beta]; exact p))
  have r := ap T.functions T.identities T.identityElimination f q
  rw [compute, compute] at r
  exact ⟨r⟩

theorem restore_path {X Y : C.Ty Γ} {a b : C.Tm Γ X} (e : X = Y)
    (p : Nonempty (C.Tm Γ (T.identities.id Y (C.castTm e a) (C.castTm e b)))) :
    Nonempty (C.Tm Γ (T.identities.id X a b)) := by
  cases e
  exact p

variable (A : T.univ.Code Γ)
abbrev constantAll := T.univ.el (T.all.code (T.univ.sub A (@C.fst Γ (T.size.type Γ))))

theorem fixed_sub (σ : C.Sub Δ Γ) :
    C.tySub (T.constantAll A) σ = T.constantAll (T.univ.sub A σ) :=
  (T.allTy_sub _ σ).trans (congrArg (fun z ↦ T.univ.el (T.all.code z)) (T.weaken_size A σ))

theorem fixed_body (σ : C.Sub Δ Γ) :
    C.tySub (C.tySub (T.univ.el A) σ) (@C.fst Δ (T.size.type Δ)) =
      T.univ.el (T.univ.sub (T.univ.sub A σ) C.fst) :=
  (congrArg (fun z ↦ C.tySub z C.fst) (T.univ.el_sub A σ)).trans (T.univ.el_sub _ _)

def castSections {X Y : C.Ty Γ} (e : X = Y) : C.Tm Γ X ≃ C.Tm Γ Y :=
  ⟨C.castTm e, C.castTm e.symm, by cases e; intro; rfl, by cases e; intro; rfl⟩

def expandAll (σ : C.Sub Δ Γ) :
    C.Tm Δ (C.tySub (T.constantAll A) σ) ≃
      C.Tm (C.ext Δ (T.size.type Δ)) (C.tySub (C.tySub (T.univ.el A) σ) C.fst) :=
  (castSections (T.fixed_sub A σ)).trans <|
    (T.allSections _).trans (castSections (T.fixed_body A σ).symm)

theorem expand_ext (σ : C.Sub Δ Γ) (a b : C.Tm Δ (C.tySub (T.constantAll A) σ))
    (p : C.Tm _ (T.identities.id _ (T.expandAll A σ a) (T.expandAll A σ b))) :
    Nonempty (C.Tm Δ (T.identities.id _ a b)) :=
  T.restore_path (T.fixed_sub A σ) (T.all_ext _ _ _
    (T.restore_path (T.fixed_body A σ).symm ⟨p⟩).some)

theorem expand_natural {Θ : C.Ctx} {σ : C.Sub Δ Γ} {τ : C.Sub Θ Δ} {ρ : C.Sub Θ Γ}
    (e : C.comp σ τ = ρ) (a : C.Tm Δ (C.tySub (T.constantAll A) σ))
    (b : C.Tm Θ (C.tySub (T.constantAll A) ρ)) (h : Pull τ a b) :
    Pull (T.size.lift τ) (T.expandAll A σ a) (T.expandAll A ρ b) := by
  have he := (T.univ.sub_comp A σ τ).trans (congrArg (T.univ.sub A) e)
  have he' := (T.weaken_size (T.univ.sub A σ) τ).trans
    (congrArg (fun z ↦ T.univ.sub z (@C.fst Θ (T.size.type Θ))) he)
  exact ((T.all_natural he' _ _ ((h.castL (T.fixed_sub A σ)).castR
    (T.fixed_sub A ρ))).castL (T.fixed_body A σ).symm).castR (T.fixed_body A ρ).symm

end LaarakkerOttenVanDenBerg2026.V2.Theory.CoreTheory
