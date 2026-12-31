import Solutions.LaarakkerOttenVanDenBerg2026.SizeIndependence

/-! # Proposition 3, existential quantification of a fixed small type -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence Parametricity CoreTheory
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ : C.Ctx} {A B : C.Ty Γ} {σ : C.Sub Δ Γ}

theorem FunctionTypes.generic_beta (F : FunctionTypes C)
    (b : C.Tm (C.ext Γ A) (C.tySub B C.fst)) :
    F.app (F.sub (F.lam b) C.fst) C.snd = b := by
  have e := F.beta_sub b C.fst C.snd
  rw [C.pair_fst_snd] at e
  exact eq_of_heq (e.trans (C.tmSub_id _))

namespace ParametricTheory
variable (T : ParametricTheory C)

/-- The constructor takes a value and a size, in that order. Projecting
the value and choosing size zero are inverse up to homotopy. -/
theorem forget_size (sa : T.toCoreTheory.Small A) (sb : T.toCoreTheory.Small B)
    (i : C.Sub (C.ext (C.ext Γ A) (T.size.type (C.ext Γ A))) (C.ext Γ B))
    (h : T.toCoreTheory.Extends i) (e : C.comp C.fst i = C.comp C.fst C.fst) :
    T.HasTypeEquivalence B A := by
  let X := C.ext Γ A
  let π := @C.fst Γ A
  let d := @C.fst X (T.size.type X)
  let ρ := C.comp π d
  let x := C.castTm (C.tySub_comp A π d) (C.tmSub C.snd d)
  let y := C.castTm ((C.tySub_comp B C.fst i).trans (congrArg (C.tySub B) e)) (C.tmSub C.snd i)
  have ex : Pull d C.snd x := (Pull.sub _ _).castR _
  have ei : i = C.pair ρ y := C.pair_unique _ _ _ e (C.castTm_heq _ _).symm
  rw [ei] at h
  obtain ⟨f, hf⟩ := h.arrow sa x
  let z := C.termSub (T.size.zero (Γ := X))
  have ez : C.comp d z = C.id := C.termSub_fst _
  have er : C.comp ρ z = π := by
    dsimp only [ρ]
    rw [C.assoc, ez, C.comp_id]
  obtain ⟨b, hb⟩ := Pull.factor er y
  let g := T.functions.lam b
  have hg : T.functions.app (T.functions.sub g π) C.snd = b := T.functions.generic_beta b
  have k : Cancels T.functions g f := by
    have u := Pull.app_sub f er hb
    rw [hf] at u
    unfold Cancels
    rw [hg]
    exact u.unique (ex.unComp ez (Pull.ident C.snd))
  let v := C.castTm (C.tySub_comp B π d).symm y
  have pv : Pull z v b := hb.castL _
  have py : Pull C.id v v := Pull.ident v
  have pg := Pull.app_sub g (show C.comp π d = ρ from rfl) ex
  rw [hg] at pg
  have pe : C.comp d (C.comp z d) = d := by rw [← C.assoc, ez, C.id_comp]
  have pc := (pv.comp pg).castR (C.tySub_comp B π d).symm
  obtain ⟨p⟩ := T.size_independent (sb.sub π) v pe (C.comp_id d) pc py
  have pf := (Pull.fn f C.fst).unComp (C.pair_fst ρ y) (Pull.fn f ρ)
  have eg := (Pull.fn g C.fst).unComp (C.pair_fst ρ y) (Pull.fn g ρ)
  have u := pf.app (Pull.var ρ y) (C.tySub_fst_pair _ _ _ _)
  rw [hf] at u
  have l := (eg.app u (C.tySub_fst_pair _ _ _ _)).castR (C.tySub_comp B π d).symm
  have r := (Pull.var ρ y).castR (C.tySub_comp B π d).symm
  obtain ⟨w, _⟩ := h ((sb.sub C.fst).path _ _) (Pull.idTy T.identities l r) p
  exact adjust T.sums T.identitySubstitution T.products k w

theorem constant_existential (A : T.univ.Code Γ) :
    T.HasTypeEquivalence
      (T.univ.el (T.ex.code (T.univ.sub A (@C.fst Γ (T.size.type Γ))))) (T.univ.el A) := by
  let D := T.univ.sub A (@C.fst Γ (T.size.type Γ))
  have hi := (Extends.existential (T := T.toCoreTheory) D).comp
    (Extends.of_iso _ (interchange_inverse T.size A) (inverse_interchange T.size A))
  refine T.forget_size ⟨_, rfl⟩ ⟨_, rfl⟩ _ hi ?_
  rw [← C.assoc, ExistentialSizeQuantifier.pairSub, C.pair_fst, C.assoc,
    interchangeInverse_fst, interchangeSizeMap, T.size.extend_fst]

end ParametricTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
