import Solutions.LaarakkerOttenVanDenBerg2026.AlgebraSquare

/-! # Internal paths between composites and recursors -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace FunctionTypes
variable (F : FunctionTypes C) {X Y Z D : C.Ty Γ}

theorem assoc (h : C.Tm Γ (F.arr Z D)) (g : C.Tm Γ (F.arr Y Z)) (f : C.Tm Γ (F.arr X Y)) :
    F.compose (F.compose h g) f = F.compose h (F.compose g f) := by
  apply FunctionTypes.ext
  rw [F.comp_at, F.comp_at, F.comp_at, F.comp_at]

theorem comp_id (f : C.Tm Γ (F.arr X Y)) : F.compose f (F.identity X) = f := by
  apply FunctionTypes.ext
  rw [F.comp_at, F.id_at]

theorem id_comp (f : C.Tm Γ (F.arr X Y)) : F.compose (F.identity Y) f = f := by
  apply FunctionTypes.ext
  rw [F.comp_at, F.id_at]

end FunctionTypes

namespace Joined
variable {X Y Z : C.Ty Γ} {f f' : Arr T X Y} {g g' : Arr T Y Z}

theorem applyTo (hf : Joined T f f') (x : C.Tm Γ X) :
    Joined T (T.functions.app f x) (T.functions.app f' x) := by
  let π := @C.fst Γ (T.functions.arr X Y)
  let d := T.functions.app (C.castTm (T.functions.arr_sub X Y π) C.snd) (C.tmSub x π)
  have aux (u : Arr T X Y) : Pull (C.termSub u) d (T.functions.app u x) :=
    ((Pull.varAt u).castL _).app ((Pull.sub x π).unComp (C.termSub_fst u) (Pull.ident x))
      (C.tySub_fst_termSub Y u)
  exact hf.through (aux f) (aux f')

theorem compose (hg : Joined T g g') (hf : Joined T f f') :
    Joined T (T.functions.compose g f) (T.functions.compose g' f') := by
  have law (v : Arr T Y Z) (u : Arr T X Y) :
      T.functions.app (T.functions.app (functionComposition T X Y Z) v) u = T.functions.compose v u :=
    function_binary T (C.tySub_id X) (C.tySub_id Y) (C.tySub_id Z) _ (Pull.ident _) v u
  rw [← law, ← law]
  exact ((hg.ap (functionComposition T X Y Z)).applyTo f).trans (hf.ap _)

theorem pre (h : Joined T g g') (f : Arr T X Y) :
    Joined T (T.functions.compose g f) (T.functions.compose g' f) :=
  h.compose (of_eq rfl)

theorem post (h : Joined T f f') (g : Arr T Y Z) :
    Joined T (T.functions.compose g f) (T.functions.compose g f') :=
  (of_eq rfl).compose h

theorem quantify {A B : T.Family Γ} {f g : C.Tm Γ (T.shom A B)}
    (h : Joined T f g) : Joined T (T.exMap f) (T.exMap g) := by
  have e := (T.exists_unary (T.family_id A) (T.family_id B)).atId
  have k := h.ap (existsArrowAction T A B)
  rw [e, e] at k
  exact k

end Joined

namespace CoreTheory
open ExistentialSizeQuantifier
variable (T : CoreTheory C) {A B : T.Family Γ}

abbrev graph (f : C.Tm _ (T.hom A B)) :=
  C.pair C.fst (T.functions.app (T.functions.sub f C.fst) C.snd)

theorem graph_base (f : C.Tm _ (T.hom A B)) :
    C.comp (ExistentialSizeQuantifier.base B) (T.graph f) = ExistentialSizeQuantifier.base A := by
  unfold ExistentialSizeQuantifier.base graph
  rw [C.assoc, C.pair_fst]

theorem rec_square {Y Z : T.univ.Code Γ}
    (f : C.Tm _ (T.hom A B)) (g : C.Tm Γ (T.hom Y Z))
    (u : C.Tm _ (C.tySub (T.univ.el Y) (ExistentialSizeQuantifier.base A)))
    (v : C.Tm _ (C.tySub (T.univ.el Z) (ExistentialSizeQuantifier.base B)))
    {w : C.Tm _ (C.tySub (T.univ.el Z) (ExistentialSizeQuantifier.base A))}
    (hw : Pull (T.graph f) v w)
    (p : Joined T (T.functions.app (T.functions.sub g (ExistentialSizeQuantifier.base A)) u) w) :
    Joined T (T.functions.compose g (T.ex.recursor T.functions A Y u))
      (T.functions.compose (T.ex.recursor T.functions B Z v) (T.ex.map T.functions A B f)) := by
  apply Joined.on_generators (Extends.existential A) ⟨_, rfl⟩
  rw [T.functions.comp_at, T.functions.comp_at, T.ex.rec_beta, T.ex.map_beta]
  have h := Pull.app_sub (T.ex.recursor T.functions B Z v) (T.graph_base f)
    (T.ex.pairAt_pull B C.fst (T.functions.app (T.functions.sub f C.fst) C.snd))
  rw [T.ex.rec_beta] at h
  rw [h.unique hw]
  exact p

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
