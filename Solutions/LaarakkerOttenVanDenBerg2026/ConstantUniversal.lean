import Solutions.LaarakkerOttenVanDenBerg2026.UniversalPath

/-! # Proposition 3, universal quantification of a fixed small type -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence CoreTheory
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ : C.Ctx}

namespace CoreTheory
variable (T : CoreTheory C) (A : T.univ.Code Γ)

/-- Constant abstraction at a fixed small type. -/
def constantArrow :
    C.Tm Γ (T.functions.arr (T.univ.el A) (T.constantAll A)) :=
  T.functions.lam ((T.expandAll A C.fst).symm (C.tmSub C.snd C.fst))

theorem constant_app (σ : C.Sub Δ Γ) (x : C.Tm Δ (C.tySub (T.univ.el A) σ)) :
    T.expandAll A σ (T.functions.app (T.functions.sub (T.constantArrow A) σ) x) =
      C.tmSub x C.fst := by
  let δ := C.pair σ x
  let b := (T.expandAll A C.fst).symm (C.tmSub (@C.snd Γ (T.univ.el A)) C.fst)
  have h : Pull δ b (T.functions.app (T.functions.sub (T.constantArrow A) σ) x) :=
    ⟨C.tySub_fst_pair _ _ _ _, (T.functions.beta_sub b σ x).symm⟩
  have hc := T.expand_natural A (C.pair_fst σ x) _ _ h
  dsimp only [b] at hc
  rw [Equiv.apply_symm_apply] at hc
  exact hc.unique ((Pull.sub _ _).unComp (T.size.lift_fst δ)
    ((Pull.var σ x).comp (Pull.sub x C.fst)))

abbrev atZero (Γ : C.Ctx) := T.size.extend (@C.id Γ) T.size.zero

theorem zero_lift (σ : C.Sub Δ Γ) :
    C.comp (T.size.lift σ) (T.atZero Δ) = C.comp (T.atZero Γ) σ := by
  apply T.size.hom_ext
  · unfold atZero
    rw [← C.assoc, ← C.assoc, T.size.lift_fst, C.assoc,
      T.size.extend_fst, T.size.extend_fst, C.id_comp, C.comp_id]
  · unfold atZero
    rw [← T.size.sub_comp, ← T.size.sub_comp, T.size.generic_sub_lift,
      T.size.generic_sub_extend, T.size.generic_sub_extend, T.sizeSubstitution.zero_sub]

end CoreTheory

namespace ParametricTheory
variable (T : ParametricTheory C)

theorem constant_universal (A : T.univ.Code Γ) :
    T.HasTypeEquivalence (T.constantAll A) (T.univ.el A) := by
  let X := T.univ.el A
  let Y := T.constantAll A
  let π := @C.fst Γ Y
  let z := T.atZero (C.ext Γ Y)
  let d := @C.fst (C.ext Γ Y) (T.size.type _)
  let t := T.expandAll A π C.snd
  have ez : C.comp d z = C.id := T.size.extend_fst _ _
  let b := C.castTm ((C.tySub_comp _ d z).trans
    ((congrArg (C.tySub (C.tySub X π)) ez).trans (C.tySub_id _))) (C.tmSub t z)
  have hb : Pull z t b := (Pull.sub t z).castR _
  let f := T.functions.lam b
  let g := T.constantArrow A
  have k : Cancels T.functions g f := by
    let ρ := @C.fst Γ X
    let x := @C.snd Γ X
    let a := T.functions.app (T.functions.sub g ρ) x
    let δ := C.pair ρ a
    have hu := T.expand_natural A (C.pair_fst ρ a) _ _ (Pull.var ρ a)
    dsimp only [a, g] at hu
    rw [T.constant_app] at hu
    have hx := (Pull.sub x (@C.fst _ (T.size.type _))).unComp
      (T.size.extend_fst C.id T.size.zero) (Pull.ident x)
    have hv := hb.unComp (T.zero_lift δ).symm (hu.comp hx)
    exact eq_of_heq ((T.functions.beta_sub b ρ a).trans hv.tm)
  have pe : C.comp d (C.comp z d) = d := by rw [← C.assoc, ez, C.id_comp]
  have sm : T.toCoreTheory.Small X := ⟨A, rfl⟩
  obtain ⟨p⟩ := T.size_independent (sm.sub π) t pe (C.comp_id d)
    (hb.comp (Pull.sub b d)) (Pull.ident t)
  have he := T.constant_app A π b
  rw [← he] at p
  obtain ⟨w⟩ := T.expand_ext A π (T.functions.app (T.functions.sub g π) b) C.snd p
  refine adjust T.sums T.identitySubstitution T.products k ?_
  unfold homotopyBody
  rw [T.functions.generic_beta]
  exact w

theorem proposition_3 : T.toCoreTheory.ConstantQuantifierEquivalences :=
  fun _ A ↦ ⟨T.constant_existential A, T.constant_universal A⟩

end ParametricTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
