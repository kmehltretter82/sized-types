import Solutions.LaarakkerOttenVanDenBerg2026.PathInduction

/-! # Invertibility of the prescribed sized structure and existence of the initial fold -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) (D : WildEndofunctor T.univ T.functions T.identities Γ)

def Invertible {X Y : C.Ty Γ} (f : Arr T X Y) : Prop :=
  ∃ g : Arr T Y X, T.CancelsUpToPath f g

theorem invertible_sub {X Y : C.Ty Γ} {X' Y' : C.Ty Δ}
    {f : Arr T X Y} {f' : Arr T X' Y'} (h : T.Invertible f)
    (ex : C.tySub X σ = X') (ey : C.tySub Y σ = Y') (hf : Pull σ f f') : T.Invertible f' := by
  obtain ⟨g, l, r⟩ := h
  have hg := (Pull.sub g σ).castR (arrTy T ey ex)
  exact ⟨_, l.reindex (hg.compose hf ex ey ex) (Pull.identity _ ex),
    r.reindex (hf.compose hg ey ex ey) (Pull.identity _ ey)⟩

abbrev muSized := EncodingFixpoints.sizedMuAlgebra T D
abbrev structureInv (A : Sized.AlgebraOver T D σ) := T.Invertible (T.atSize A.structureMap)

theorem structureInv_sub (A : Sized.AlgebraOver T D σ) (h : T.structureInv D A)
    (τ : C.Sub Θ Δ) : T.structureInv D (A.sub τ) := by
  have ea := Sized.liftDiamond_sub T D σ A.carrier τ
  exact T.invertible_sub h (Universe.decode ea) (T.univ.el_sub _ _)
    ((T.sized_pull A τ).evalSize ea rfl)

theorem mu_inverse : T.structureInv D (T.muSized D) := by
  let p := EncodingFixpoints.sizedMu_path T D
  let m := (T.muSized D).carrier
  have hd : D.obj (C.comp C.id (@C.fst Γ (T.size.type Γ))) (T.dia m) =
      D.obj C.fst (T.dia m) := by rw [C.id_comp]
  let f := C.castTm (congrArg (fun X ↦ T.hom X m) hd).symm (T.reverseArrow p)
  have he : T.atSize (T.muSized D).structureMap = f := Sized.eval_ofAt _ _ _ _ T.functionProducts f
  unfold structureInv
  rw [he]
  have hi := T.decode_inverse p
  have h : T.Invertible (T.reverseArrow p) := ⟨_, hi.2, hi.1⟩
  exact T.invertible_sub (σ := C.id) h ((C.tySub_id _).trans (congrArg T.univ.el hd.symm))
    (C.tySub_id _) ((Pull.ident _).castR _)

abbrev muOver (σ : C.Sub Δ Γ) : Sized.AlgebraOver T D σ :=
  C.id_comp σ ▸ (T.muSized D).sub σ

theorem mu_over_inverse (σ : C.Sub Δ Γ) : T.structureInv D (T.muOver D σ) :=
  (show ∀ {ρ : C.Sub Δ Γ} (h : C.comp C.id σ = ρ),
    T.structureInv D (h ▸ (T.muSized D).sub σ) from by
      rintro _ rfl
      exact T.structureInv_sub D _ (T.mu_inverse D) σ) (C.id_comp σ)

theorem morphism_to (B : Sized.AlgebraOver T D σ) :
    Nonempty (C.Tm Δ (Sized.AlgebraOver.homType (T.muOver D σ) B)) := by
  obtain ⟨_, h, _⟩ := T.mu_over_inverse D σ
  exact T.fold_exists D _ B h

abbrev foldType :=
  T.products.pi (SizedFamily.type T.size T.products Γ)
    (T.products.pi (Sized.algebraStructureType T D)
      (Sized.AlgebraOver.homType (T.muOver D (C.comp C.fst C.fst)) (Sized.genericAlgebra T D)))

theorem sized_fold : Nonempty (C.Tm Γ (T.foldType D)) := by
  obtain ⟨z⟩ := T.morphism_to D (Sized.genericAlgebra T D)
  exact ⟨T.products.lam (T.products.lam z)⟩

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
