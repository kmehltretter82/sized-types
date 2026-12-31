import Solutions.LaarakkerOttenVanDenBerg2026.Encodings.Terminal
import Solutions.LaarakkerOttenVanDenBerg2026.Encodings.Interchange

/-! Compare maps into a universal type by evaluating at the fresh size. -/
namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ Λ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) {A : T.Family Γ} {X : T.univ.Code Γ}
open Parametricity

abbrev expose (A : T.Family Γ) :=
  let π := @C.fst Γ (T.univ.el (T.all.code A))
  C.pair (T.size.lift π) (C.castTm (T.univ.el_sub A (T.size.lift π)).symm (T.look A π C.snd))

theorem expose_pull {i : C.Sub Δ (C.ext Γ (T.univ.el (T.all.code A)))}
    (e : C.comp C.fst i = σ) {x : C.Tm Δ (C.tySub (T.univ.el (T.all.code A)) σ)}
    (h : Pull i C.snd x) :
    Pull (C.comp (T.expose A) (T.size.lift i)) C.snd (T.look A σ x) :=
  let π := @C.fst Γ (T.univ.el (T.all.code A))
  have k := T.all_natural (family_triangle (ρ := π) (T := T) (A := A) e rfl) _ _
    ((h.castL (T.allTy_sub A π)).castR (T.allTy_sub A σ))
  (Pull.var _ _).comp (k.castL (T.univ.el_sub A (T.size.lift π)).symm)

theorem expose_inj (A : T.Family Γ) {i j : C.Sub Δ (C.ext Γ (T.univ.el (T.all.code A)))}
    (e : C.comp C.fst i = C.comp C.fst j)
    (k : C.comp (T.expose A) (T.size.lift i) = C.comp (T.expose A) (T.size.lift j)) : i = j :=
  have hi := T.expose_pull e (C.body_pull i e)
  have hj := T.expose_pull (σ := C.comp C.fst j) rfl (C.body_pull j rfl)
  have p := T.look_injective A _ ((hi.changeSub k).unique hj)
  (C.pair_body _ e).symm.trans ((congrArg (C.pair _) p).trans (C.pair_body _ _))

theorem expose_pack {U : T.Family Γ} (e : T.fixSize X = U)
    (f : C.Tm _ (T.hom U A)) :
    C.comp (T.expose A) (T.size.lift (T.applySub (T.packAll e f))) =
      C.comp (T.applySub f) (C.comp (C.castExt (congrArg T.univ.el e)) (interchangeInverse T.size X)) :=
  match U, e with
  | _, rfl =>
    let g := T.up f
    let π := @C.fst Γ (T.univ.el X)
    let s := interchangeInverse T.size X
    have eq : C.comp (T.expose A) (T.size.lift (T.applySub g)) = C.comp (T.applySub f) s :=
      C.sub_ext (by erw [← C.assoc, C.pair_fst, T.size.lift_comp, C.pair_fst,
        ← C.assoc, C.pair_fst, interchangeInverse_fst]
                    rfl)
        ((T.expose_pull (C.pair_fst π (T.plug g)) (Pull.var π (T.plug g))).tm.trans
          (((Pull.var _ (T.plug f)).comp (T.up_pull f)).tm.symm))
    eq.trans (congrArg (C.comp (T.applySub f)) (C.id_comp s).symm)

theorem test_diagram {U V : C.Ty Θ} {P Q Y : C.Ty Γ}
    {i : C.Sub (C.ext Θ U) (C.ext Γ P)} {j : C.Sub (C.ext Θ V) (C.ext Γ Q)}
    (f : Arr T P Y) (m : Arr T Q Y) (g : Arr T U V) (hm : T.Invertible m) (hg : T.Invertible g)
    (hi : T.Extends i) (hj : T.Extends j)
    (δ : C.Sub Θ Γ) (ej : C.comp C.fst j = C.comp δ C.fst)
    (e : C.comp (T.applySub f) i = C.comp (T.applySub m) (C.comp j (T.applySub g)))
    (sx : T.Small P) (sy : T.Small Y) : T.Invertible f :=
  T.invertible_test f (fun {Z} sz ↦
    let sm := sz.sub (@C.fst Γ Y)
    have er : C.tySub (C.tySub (C.tySub Z C.fst) (T.applySub m)) j = C.tySub (C.tySub Z δ) C.fst :=
      (congrArg (fun z ↦ C.tySub z j) (C.tySub_fst_pair Y Z C.fst (T.plug m))).trans
        ((C.tySub_comp _ _ _).trans ((congrArg (C.tySub Z) ej).trans (C.tySub_comp _ _ _).symm))
    have l : T.Restriction (T.applySub g) (C.tySub (C.tySub (C.tySub Z C.fst) (T.applySub m)) j) :=
      er.symm ▸ T.restrict_arrow hg
    have d := (T.restrict_arrow hm).comp ((hj.restrict (sm.sub _)).comp l)
    Restriction.cancel (e.symm ▸ d) (hi.restrict (sm.sub _))) sx sy
end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
