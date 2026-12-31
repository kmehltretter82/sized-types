import Solutions.LaarakkerOttenVanDenBerg2026.FoldUniqueness
import Solutions.LaarakkerOttenVanDenBerg2026.Contraction

/-! # Retracts in the contextual theory and contractibility -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}
namespace CoreTheory
variable (T : CoreTheory C) {X Y Z : C.Ty Γ}

def SplitMono (f : Arr T X Y) :=
  ∃ g : Arr T Y X, Joined T (T.functions.compose g f) (T.functions.identity X)

def Retract (X Y : C.Ty Γ) : Prop := ∃ f : Arr T X Y, T.SplitMono f

namespace SplitMono
variable {T} {f : Arr T X Y} {g : Arr T Y Z}

theorem trans (h : T.SplitMono f) (k : T.SplitMono g) :
    T.SplitMono (T.functions.compose g f) := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨s, hs⟩ := k
  have hp := (hs.pre f).post r
  rw [T.functions.id_comp] at hp
  refine ⟨T.functions.compose r s, ?_⟩
  rw [T.functions.assoc, ← T.functions.assoc s g f]
  exact hp.trans hr

theorem path {g : Arr T X Y} (h : T.SplitMono f) (p : Joined T f g) : T.SplitMono g := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r, (p.symm.post r).trans hr⟩

theorem of_id (T : CoreTheory C) (X : C.Ty Γ) : T.SplitMono (T.functions.identity X) :=
  ⟨_, Joined.of_eq (T.functions.comp_id (T.functions.identity X))⟩

end SplitMono

namespace Retract
variable {T}
theorem ident (T : CoreTheory C) (X : C.Ty Γ) : T.Retract X X := ⟨_, SplitMono.of_id T X⟩

theorem trans (h : T.Retract X Y) (k : T.Retract Y Z) : T.Retract X Z := by
  obtain ⟨_, hf⟩ := h
  obtain ⟨_, hg⟩ := k
  exact ⟨_, hf.trans hg⟩

theorem sub {X' Y' : C.Ty Δ} (h : T.Retract X Y)
    (ex : C.tySub X σ = X') (ey : C.tySub Y σ = Y') : T.Retract X' Y' := by
  obtain ⟨f,g,p⟩ := h
  have hf := (Pull.sub f σ).castR (arrTy T ex ey)
  have hg := (Pull.sub g σ).castR (arrTy T ey ex)
  exact ⟨_, _, p.reindex (hg.compose hf ex ey ex) (Pull.identity _ ex)⟩

theorem contract (h : T.Retract X Y)
    (k : Nonempty (C.Tm Γ (contractible T.products T.sums T.identities Y))) :
    Nonempty (C.Tm Γ (contractible T.products T.sums T.identities X)) := by
  obtain ⟨f,g,p⟩ := h
  obtain ⟨z⟩ := k
  let c := T.sums.fst z
  let d := T.functions.app g c
  let u := T.products.unlam (C.castTm (T.contractible_at c) (T.sums.snd z))
  let π := @C.fst Γ X
  let a := T.functions.app (T.functions.sub f π) C.snd
  have e := (Pull.idTy T.identities ((Pull.sub c C.fst).unComp
    (C.pair_fst π a) (Pull.sub c π)) (Pull.var π a))
  have left : Joined T (C.tmSub c π) a :=
    ⟨C.castTm e (C.tmSub u (C.pair π a))⟩
  have right := (p.reindex (Pull.fn _ π) (Pull.fn _ π)).applyTo C.snd
  rw [T.functions.comp_at, T.functions.id_at] at right
  have path : Joined T (C.tmSub d π) C.snd := by
    unfold d
    rw [T.functions.app_sub]
    exact (left.ap (T.functions.sub g π)).trans right
  obtain ⟨q⟩ := path
  exact ⟨T.sums.pair d (C.castTm (T.contractible_at d).symm (T.products.lam q))⟩

end Retract

abbrev splitType (f : Arr T X Y) :=
  let G := T.functions.arr Y X
  let π := @C.fst Γ G
  let g := C.castTm (T.functions.arr_sub Y X π) C.snd
  T.sums.sigma G (T.identities.id _
    (T.functions.compose g (T.functions.sub f π)) (T.functions.identity (C.tySub X π)))

theorem split_at {X' Y' : C.Ty Δ} {f : Arr T X Y} {f' : Arr T X' Y'}
    (ex : C.tySub X σ = X') (ey : C.tySub Y σ = Y') (hf : Pull σ f f') :
    C.tySub (T.splitType f) σ = T.splitType f' := by
  have eg := arrTy T ey ex
  have hg := ((Pull.liftVar eg).castL (T.functions.arr_sub _ _ _)).castR (T.functions.arr_sub _ _ _)
  have kx := Pull.lifted eg ex
  have he := Pull.idTy T.identities
    (hg.compose (hf.liftFn eg) kx (Pull.lifted eg ey) kx) (Pull.identity _ kx)
  unfold splitType
  rw [T.sums.sigma_sub_as _ _ _ _ eg, he]

theorem split_iff (f : Arr T X Y) : Nonempty (C.Tm Γ (T.splitType f)) ↔ T.SplitMono f := by
  let G := T.functions.arr Y X
  let π := @C.fst Γ G
  let l := C.castTm (T.functions.arr_sub Y X π) C.snd
  let D := T.identities.id _ (T.functions.compose l (T.functions.sub f π))
    (T.functions.identity (C.tySub X π))
  have e (g : Arr T Y X) : C.tySub D (C.termSub g) =
      T.identities.id _ (T.functions.compose g f) (T.functions.identity X) :=
    Pull.idTy T.identities
      (((Pull.varAt g).castL _).compose ((Pull.fn f π).unComp (C.termSub_fst g) (Pull.ident f))
        (C.tySub_fst_termSub X g) (C.tySub_fst_termSub Y g) (C.tySub_fst_termSub X g))
      (Pull.identity _ (C.tySub_fst_termSub X g))
  constructor
  · rintro ⟨z⟩
    exact ⟨_, ⟨C.castTm (e (T.sums.fst z)) (T.sums.snd z)⟩⟩
  · rintro ⟨g, ⟨p⟩⟩
    exact ⟨T.sums.pair g (C.castTm (e g).symm p)⟩

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
