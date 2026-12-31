import Solutions.LaarakkerOttenVanDenBerg2026.SquareRetract
import Solutions.LaarakkerOttenVanDenBerg2026.SumExistential

/-! # Retracts of dependent sums

The base change is an isomorphism of extended contexts. Over it we
only require a retraction up to internal paths on the second components.
-/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CwF
variable (C : CwF.{u,v,w,t}) {Γ Δ : C.Ctx} {X Y : C.Ty Γ}

def body (i : C.Sub Δ (C.ext Γ X)) {σ : C.Sub Δ Γ} (e : C.comp C.fst i = σ) :
    C.Tm Δ (C.tySub X σ) :=
  C.castTm ((C.tySub_comp X C.fst i).trans (congrArg (C.tySub X) e)) (C.tmSub C.snd i)

theorem body_pull (i : C.Sub Δ (C.ext Γ X)) {σ : C.Sub Δ Γ} (e : C.comp C.fst i = σ) :
    Pull i C.snd (C.body i e) := (Pull.sub _ _).castR _

theorem pair_body (i : C.Sub Δ (C.ext Γ X)) {σ : C.Sub Δ Γ} (e : C.comp C.fst i = σ) :
    C.pair σ (C.body i e) = i := (C.pair_unique _ _ _ e (C.body_pull i e).tm).symm

end CwF

namespace CoreTheory
variable (T : CoreTheory C) {X Y : C.Ty Γ} {D : C.Ty (C.ext Γ X)} {E : C.Ty (C.ext Γ Y)}

theorem display_retract (i : C.Sub (C.ext Γ X) (C.ext Γ Y))
    (j : C.Sub (C.ext Γ Y) (C.ext Γ X))
    (ei : C.comp C.fst i = C.fst) (ej : C.comp C.fst j = C.fst)
    (h : Joined T (C.body (C.comp j i) (by rw [← C.assoc, ej, ei])) C.snd) :
    T.Retract X Y := by
  refine ⟨T.functions.lam (C.body i ei), T.functions.lam (C.body j ej), Joined.funext ?_⟩
  rw [T.functions.comp_at, T.functions.generic_beta, T.functions.id_at]
  have hb := (Pull.evalSub T.functions (C.body j ej) (C.body i ei)).changeSub (C.pair_body i ei)
  rw [((C.body_pull j ej).comp hb).unique (C.body_pull _ _)]
  exact h

abbrev applySub {U V : C.Ty Δ} (f : Arr T U V) :=
  C.pair C.fst (T.functions.app (T.functions.sub f C.fst) C.snd)

theorem applySub_comp {U V W : C.Ty Δ} (g : Arr T V W) (f : Arr T U V) :
    C.comp (T.applySub g) (T.applySub f) = T.applySub (T.functions.compose g f) := by
  unfold applySub
  rw [T.functions.comp_at]
  apply C.pair_unique
  · rw [← C.assoc, C.pair_fst, C.pair_fst]
  · exact ((Pull.var _ _).comp
      (Pull.app_sub g (C.pair_fst _ _) (Pull.var _ _))).tm

theorem total_retract (i : C.Sub (C.ext Γ X) (C.ext Γ Y))
    (j : C.Sub (C.ext Γ Y) (C.ext Γ X)) (ei : C.comp C.fst i = C.fst)
    (ej : C.comp C.fst j = C.fst) (e : C.comp j i = C.id)
    (h : T.Retract D (C.tySub E i)) (k : C.comp i j = C.id) :
    T.Retract (T.sums.sigma X D) (T.sums.sigma Y E) := by
  obtain ⟨f,g,p⟩ := h
  obtain ⟨a, ha, ka⟩ := T.sums.split_iso X D T.sumSubstitution
  obtain ⟨b, hb, kb⟩ := T.sums.split_iso Y E T.sumSubstitution
  let s := T.sums.split X D
  let t := T.sums.split Y E
  let l := C.lift i E
  have he : C.tySub (C.tySub E i) j = E := by rw [C.tySub_comp, k, C.tySub_id]
  let r := C.liftAs j _ _ he
  have hl : C.comp r l = C.id := C.liftAs_section e he rfl
  let u := C.comp b (C.comp l (C.comp (T.applySub f) s))
  let v := C.comp a (C.comp (T.applySub g) (C.comp r t))
  have base {R : C.Ty Γ} {S : C.Ty (C.ext Γ R)}
      (w : C.Sub (C.ext (C.ext Γ R) S) (C.ext Γ (T.sums.sigma R S)))
      (hw : C.comp (T.sums.split R S) w = C.id) :
      C.comp C.fst w = C.comp C.fst C.fst :=
    (congrArg (fun z ↦ C.comp z w) (T.sums.split_base R S).symm).trans
      (by rw [C.assoc, hw, C.comp_id])
  have eu : C.comp C.fst u = C.fst := by
    dsimp only [u,l,applySub,s]
    rw [← C.assoc, base b hb, C.assoc, ← C.assoc C.fst (C.lift i E),
      C.lift_fst, ← C.assoc, ← C.assoc C.fst i, ei, C.assoc, ← C.assoc C.fst (C.pair _ _),
      C.pair_fst, ← C.assoc, T.sums.split_base]
  have ev : C.comp C.fst v = C.fst := by
    dsimp only [v,r,applySub,t]
    rw [← C.assoc, base a ha, C.assoc, ← C.assoc C.fst (C.pair _ _), C.pair_fst,
      ← C.assoc C.fst (C.liftAs j _ _ he), C.liftAs_fst, ← C.assoc, ← C.assoc, ej,
      C.assoc, ← C.assoc, T.sums.split_base]
  apply T.display_retract u v eu ev
  have vu : C.comp v u = C.comp a (C.comp (T.applySub (T.functions.compose g f)) s) := by
    dsimp only [v,u]
    rw [C.assoc, C.assoc, C.assoc, ← C.assoc t b, hb, C.id_comp, ← C.assoc r l,
      hl, C.id_comp, ← C.assoc (T.applySub g), T.applySub_comp]
  let π := @C.fst _ D
  let V := T.sums.sigma X D
  let b₀ := C.castTm (C.tySub_comp V C.fst π).symm (C.body a (base a ha))
  let m := T.applySub (T.functions.compose g f)
  have hc := (p.reindex (Pull.fn _ π) (Pull.fn _ π)).applyTo C.snd
  rw [T.functions.id_at] at hc
  have ht := hc.ap (T.functions.sub (T.functions.lam b₀) π)
  have h₁ := Pull.evalSub T.functions b₀ (T.functions.app
    (T.functions.sub (T.functions.compose g f) π) C.snd)
  rw [T.functions.generic_beta] at ht
  have l₁ := (C.body_pull a (base a ha)).comp h₁.ofCastL
  have l₂ := C.body_pull (C.comp v u) (show C.comp C.fst (C.comp v u) = C.fst by
    rw [← C.assoc, ev, eu])
  have l₃ := l₁.unComp (show C.comp (C.comp a m) s = C.comp v u by rw [C.assoc, vu]) l₂
  have l₄ := (C.body_pull a (base a ha)).castR (C.tySub_comp V C.fst π).symm
  exact ht.reindex l₃ (l₄.unComp ka (Pull.ident C.snd))

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
