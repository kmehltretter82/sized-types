import Solutions.LaarakkerOttenVanDenBerg2026.Diamond

/-! # Specializing the two generic wild functor laws -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) (D : WildEndofunctor T.univ T.functions T.identities Γ)
    {τ : C.Sub Θ Δ} {ρ : C.Sub Θ Γ} {A B : T.univ.Code Δ} {A' B' : T.univ.Code Θ}

theorem obj_at (e : C.comp σ τ = ρ) (ea : T.univ.sub A τ = A') :
    T.univ.sub (D.obj σ A) τ = D.obj ρ A' :=
  (D.obj_sub _ _ _).trans (congrArg₂ D.obj e ea)

theorem map_at (e : C.comp σ τ = ρ)
    (ea : T.univ.sub A τ = A') (eb : T.univ.sub B τ = B')
    {f : C.Tm Δ (T.hom A B)} {f' : C.Tm Θ (T.hom A' B')} (hf : Pull τ f f') :
    Pull τ (D.map σ A B f) (D.map ρ A' B' f') :=
  ⟨T.hom_sub (T.obj_at D e ea) (T.obj_at D e eb),
    (C.castTm_heq _ _).symm.trans ((D.map_sub σ A B f τ).trans
      (D.map_congr e ea eb ((C.castTm_heq _ _).trans hf.tm)))⟩

theorem map_path (σ : C.Sub Δ Γ) {f g : C.Tm Δ (T.hom A B)} (p : Joined T f g) :
    Joined T (D.map σ A B f) (D.map σ A B g) := by
  let π := @C.fst Δ (T.hom A B)
  let a := T.univ.sub A π
  let b := T.univ.sub B π
  let t := C.castTm (SmallHom.type_sub T.univ T.functions A B π) C.snd
  let u := D.map (C.comp σ π) a b t
  have e := T.hom_sub (D.obj_sub σ A π) (D.obj_sub σ B π)
  have aux (x : C.Tm Δ (T.hom A B)) :
      Pull (C.termSub x) (C.castTm e.symm u) (D.map σ A B x) := by
    have h : C.comp (C.comp σ π) (C.termSub x) = σ := by
      rw [C.assoc, C.termSub_fst, C.comp_id]
    have k (X : T.univ.Code Δ) : T.univ.sub (T.univ.sub X π) (C.termSub x) = X := by
      rw [T.univ.sub_comp, C.termSub_fst, T.univ.sub_id]
    exact (T.map_at D h (k A) (k B) ((Pull.varAt x).castL _)).castL e.symm
  exact p.through (aux f) (aux g)

theorem wild_id (σ : C.Sub Δ Γ) (A : T.univ.Code Δ) :
    Joined T (D.map σ A A (T.functions.identity _)) (T.functions.identity _) := by
  have e := T.univ.extend_fst σ A
  have ea := T.univ.generic_sub_extend σ A
  exact (show Joined T _ _ from ⟨D.map_id⟩).reindex
    (T.map_at D e ea ea (Pull.identity _ (Universe.decode ea)))
    (Pull.identity _ (Universe.decode (T.obj_at D e ea)))

open GenericComposition

theorem sub_over {X : T.univ.Code Δ} {X' : T.univ.Code Θ}
    (e : T.univ.sub X τ = X') {Y : C.Ty Δ} {V : C.Ty Θ}
    (h : C.tySub Y τ = V) (v : C.Tm Θ V) :
    T.univ.sub (T.univ.sub X C.fst) (extend τ h v) = X' := by
  rw [T.univ.sub_comp, extend, C.pair_fst, e]

theorem wild_comp (σ : C.Sub Δ Γ) {L : T.univ.Code Δ}
    (g : C.Tm Δ (T.hom B L)) (f : C.Tm Δ (T.hom A B)) :
    Joined T (D.map σ A L (T.functions.compose g f))
      (T.functions.compose (D.map σ B L g) (D.map σ A B f)) := by
  let δ := GenericArrow.codesSub T.univ Γ σ A B
  let ε := T.univ.extend δ L
  have ha : T.univ.sub (firstCode T.univ Γ) ε = A := by
    rw [firstCode, T.univ.sub_comp, T.univ.extend_fst, GenericArrow.domain_sub]
  have hb : T.univ.sub (middleCode T.univ Γ) ε = B := by
    rw [middleCode, T.univ.sub_comp, T.univ.extend_fst, GenericArrow.codomain_sub]
  have hl := T.univ.generic_sub_extend δ L
  let ef := T.hom_sub ha hb
  let eg := T.hom_sub (T.sub_over hb ef f) (T.sub_over hl ef f)
  let θ := extend (extend ε ef f) eg g
  have ea : T.univ.sub (source T.univ T.functions Γ) θ = A :=
    T.sub_over (T.sub_over ha ef f) eg g
  have eb : T.univ.sub (middle T.univ T.functions Γ) θ = B :=
    T.sub_over (T.sub_over hb ef f) eg g
  have el : T.univ.sub (target T.univ T.functions Γ) θ = L :=
    T.sub_over (T.sub_over hl ef f) eg g
  have e : C.comp (projection T.univ T.functions Γ) θ = σ := by
    unfold projection
    dsimp only [θ, ε, extend]
    erw [C.assoc, C.pair_fst, C.assoc, C.pair_fst, C.assoc, T.univ.extend_fst, GenericArrow.base_sub]
  have hf : Pull θ (first T.univ T.functions Γ) f :=
    (((newest ef f).castL _).over).castL _
  have hg : Pull θ (second T.univ T.functions Γ) g := (newest eg g).castL _
  exact (show Joined T _ _ from ⟨D.map_comp⟩).reindex
    (T.map_at D e ea el (hg.compose hf (Universe.decode ea) (Universe.decode eb) (Universe.decode el)))
    ((T.map_at D e eb el hg).compose (T.map_at D e ea eb hf)
      (Universe.decode (T.obj_at D e ea)) (Universe.decode (T.obj_at D e eb))
      (Universe.decode (T.obj_at D e el)))

theorem at_lift_diamond {X Y : T.Family Γ} (f : C.Tm Γ (T.shom X Y)) :
    T.atSize (Sized.liftDiamondMap T D f) = D.map C.fst (T.dia X) (T.dia Y)
      (T.diaMap (T.atSize f)) := by
  change T.atSize (T.absorb (D.map C.fst _ _ (T.atSize
    (Sized.diamondMap T.size T.functions T.small T.all T.functionProducts T.ex f)))) = _
  rw [T.at_diamond]
  exact Sized.eval_ofAt _ _ _ _ T.functionProducts _

theorem lifted_diamond_laws : Sized.LiftDiamondFunctorLaws T D := by
  constructor
  · intro X
    apply T.shom_path
    erw [T.at_lift_diamond, T.at_id, T.at_id]
    exact (T.map_path D C.fst (T.dia_id X)).trans (T.wild_id D _ _)
  · intro X Y W g f
    apply T.shom_path
    erw [T.at_lift_diamond, T.at_comp, T.at_comp, T.at_lift_diamond, T.at_lift_diamond]
    exact (T.map_path D C.fst (T.dia_comp (T.atSize g) (T.atSize f))).trans (T.wild_comp D _ _ _)

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
