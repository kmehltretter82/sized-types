import Solutions.LaarakkerOttenVanDenBerg2026.Encodings.CoBody

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ Λ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

open EncodingFixpoints
namespace CoreTheory
variable (T : CoreTheory C)
variable (D : WildEndofunctor T.univ T.functions T.identities Γ)
    (M N : Sized.CoalgebraOver T D σ)

theorem coEq_type (n : C.Tm _ (T.outInverse D N))
    (x : C.Tm Δ (T.shom M.carrier N.carrier)) :
    T.size.fixedPointEquation T.products T.functions (T.coFamily D M N)
      (T.coStep D M N n) (T.widen x) =
    T.products.homotopyType T.identities (T.widen x)
      (T.widen (T.scomp (T.absorb n) (T.scomp (T.liftBox D σ x) M.structureMap))) := by
  unfold SizeRules.fixedPointEquation DependentProducts.homotopyType coStep widen
  erw [T.products.beta (T.coStepArrow D M N n), T.coStep_app, T.partialBox_beta, T.products.beta, T.products.beta,
    T.at_comp, T.at_comp, T.at_liftBox]
  have e : T.atSize (T.absorb n) = n := Sized.eval_ofAt _ _ _ _ T.functionProducts _
  erw [e]
  rfl

theorem coSolution_retract (n : C.Tm _ (T.outInverse D N))
    (h : T.CancelsUpToPath (T.atSize N.structureMap) n) :
    T.Retract (Sized.CoalgebraOver.homType M N)
      (T.Solutions (T.coFamily D M N) (T.coStep D M N n)) := by
  let π := @C.fst Δ (T.shom M.carrier N.carrier)
  let δ := T.size.lift π
  let x := C.castTm (T.sizedTy M.carrier N.carrier π) C.snd
  have ea := Sized.liftBox_sub T D σ N.carrier π
  have em := (T.sizedCo_pull N π).evalSize rfl ea
  have ey := Universe.decode ea
  have ex := T.univ.el_sub N.carrier δ
  have hn := (Pull.sub n δ).castR (arrTy T ey ex)
  have hk := h.1.reindex (hn.compose em ex ey ex) (Pull.identity _ ex)
  have hl := h.2.reindex (em.compose hn ey ex ey) (Pull.identity _ ey)
  refine T.total_retract (D := T.coBody M N) (E := T.coEqs D M N n)
    (T.forwardHom _ _) (T.backwardHom _ _) (C.pair_fst _ _) (C.pair_fst _ _)
    (T.backward_forward _ _) ?_ (T.forward_backward _ _)
  have e := T.coEqs_at D M N π hn (x' := T.widen x)
    (x := C.castTm (T.wideTy M.carrier N.carrier π).symm (T.widen x)) (C.castTm_heq _ _)
  erw [T.coEq_type D (M.sub π) (N.sub π) _ x] at e
  unfold forwardHom
  erw [e]
  exact T.co_square_retract x (N.sub π).structureMap
    (T.scomp (T.liftBox D (C.comp σ π) x) (M.sub π).structureMap) _ ⟨hk, hl⟩


abbrev nuSized := EncodingFixpoints.sizedNuCoalgebra T D
abbrev coStructureInv (A : Sized.CoalgebraOver T D σ) := T.Invertible (T.atSize A.structureMap)

theorem coStructureInv_sub (A : Sized.CoalgebraOver T D σ) (h : T.coStructureInv D A)
    (τ : C.Sub Θ Δ) : T.coStructureInv D (A.sub τ) := by
  have ea := Sized.liftBox_sub T D σ A.carrier τ
  exact T.invertible_sub h (T.univ.el_sub _ _) (Universe.decode ea)
    ((T.sizedCo_pull A τ).evalSize rfl ea)

theorem nu_inverse : T.coStructureInv D (T.nuSized D) := by
  let p := EncodingFixpoints.sizedNu_path T D
  let m := (T.nuSized D).carrier
  have hd : D.obj (C.comp C.id (@C.fst Γ (T.size.type Γ))) (T.boxObj m) =
      D.obj C.fst (T.boxObj m) := by rw [C.id_comp]
  let f := C.castTm (congrArg (fun X ↦ T.hom m X) hd).symm (T.decodeArrow p)
  have he : T.atSize (T.nuSized D).structureMap = f := Sized.eval_ofAt _ _ _ _ T.functionProducts f
  unfold coStructureInv
  rw [he]
  have hi := T.decode_inverse p
  have h : T.Invertible (T.decodeArrow p) := ⟨_, hi.1, hi.2⟩
  exact T.invertible_sub (σ := C.id) h (C.tySub_id _)
    ((C.tySub_id _).trans (congrArg T.univ.el hd.symm)) ((Pull.ident _).castR _)

abbrev nuOver (σ : C.Sub Δ Γ) : Sized.CoalgebraOver T D σ :=
  C.id_comp σ ▸ (T.nuSized D).sub σ

theorem nu_over_inverse (σ : C.Sub Δ Γ) : T.coStructureInv D (T.nuOver D σ) :=
  (show ∀ {ρ : C.Sub Δ Γ} (h : C.comp C.id σ = ρ),
    T.coStructureInv D (h ▸ (T.nuSized D).sub σ) from by
      rintro _ rfl
      exact T.coStructureInv_sub D _ (T.nu_inverse D) σ) (C.id_comp σ)


theorem sized_co_contract (h : T.coStructureInv D N) :
    Nonempty (C.Tm Δ (contractible T.products T.sums T.identities
      (Sized.CoalgebraOver.homType M N))) :=
  h.elim fun n hn ↦ (T.coSolution_retract D M N n hn).contract (T.lemma_1 _ _)

theorem sized_terminal : T.SizedTerminal :=
  fun _ F ↦ (T.sized_co_contract F (Sized.genericCoalgebra T F) _ (T.nu_over_inverse F _)).elim
    fun k ↦ ⟨T.products.lam (T.products.lam k)⟩

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
