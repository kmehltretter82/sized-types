import Solutions.LaarakkerOttenVanDenBerg2026.Encodings.Initial

/-! Mapping out of a context of generators. Both extension and detection of
paths are stable under composition. This also handles a fibre equivalence. -/
namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ Λ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) {X Y : C.Ty Γ} {s : C.Sub Δ Γ} {r : C.Sub Θ Δ}

structure Restriction (s : C.Sub Δ Γ) (X : C.Ty Γ) : Prop where
  extend : ∀ b : C.Tm Δ (C.tySub X s), ∃ a : C.Tm Γ X, Joined T (C.tmSub a s) b
  detect : ∀ {a b : C.Tm Γ X}, Joined T (C.tmSub a s) (C.tmSub b s) → Joined T a b

variable {T}
theorem Restriction.comp (h : T.Restriction s X) (k : T.Restriction r (C.tySub X s)) :
    T.Restriction (C.comp s r) X :=
  have u (a : C.Tm Γ X) : Pull C.id (C.tmSub (C.tmSub a s) r) (C.tmSub a (C.comp s r)) :=
    ((Pull.sub a s).comp (Pull.sub _ r)).align (Pull.sub a _)
  ⟨fun b ↦ (k.extend (C.castTm (C.tySub_comp X s r).symm b)).elim fun c hc ↦
    (h.extend c).elim fun a ha ↦ ⟨a, ((ha.reindex (Pull.sub _ r) (Pull.sub _ r)).trans hc).reindex
      (u a) ((Pull.ident b).castL _)⟩,
   fun {a b} p ↦ h.detect (k.detect (p.back (u a) (u b)))⟩

theorem Extends.restrict (h : T.Extends s) (sm : T.Small X) : T.Restriction s X :=
  ⟨fun b ↦ (h sm rfl b).elim fun a ha ↦ ⟨a, Joined.of_eq ((Pull.sub a s).unique ha)⟩,
   fun {a b} p ↦ p.elim fun q ↦ (h (sm.path a b)
     (Pull.idTy T.identities (Pull.sub _ _) (Pull.sub _ _)) q).elim fun z _ ↦ ⟨z⟩⟩

variable (T)
abbrev plug (f : Arr T X Y) :=
  T.functions.app (T.functions.sub f C.fst) C.snd

theorem plug_comp {Z : C.Ty Γ} (g : Arr T Y Z) (f : Arr T X Y) :
    Pull (T.applySub f) (T.plug g) (T.plug (T.functions.compose g f)) :=
  (congrArg (Pull (T.applySub f) (T.plug g)) (T.functions.comp_at g f C.fst C.snd)).mpr
    (Pull.app_sub g (C.pair_fst _ _) (Pull.var _ _))

theorem plug_refl (X : C.Ty Γ) : T.plug (T.functions.identity X) = C.snd :=
  T.functions.id_at _ _

theorem restrict_arrow {Z : C.Ty Γ} {f : Arr T X Y} (h : T.Invertible f) :
    T.Restriction (T.applySub f) (C.tySub Z C.fst) :=
  h.elim fun g hg ↦
    have round {U V : C.Ty Γ} (m : Arr T U V) (n : Arr T V U)
        (k : Joined T (T.functions.compose n m) (T.functions.identity _))
        (b : C.Tm _ (C.tySub Z (@C.fst Γ U))) :
        Joined T (T.plug (T.functions.compose (T.functions.compose (T.functions.lam b) n) m)) b :=
      let l := T.functions.lam b
      have p := (Joined.of_eq (T.functions.assoc l n m)).trans
        ((k.post l).trans (Joined.of_eq (T.functions.comp_id l)))
      ((p.reindex (Pull.fn _ C.fst) (Pull.fn _ C.fst)).applyTo C.snd).trans
        (Joined.of_eq (T.functions.generic_beta b))
    ⟨fun b ↦
       let e := C.tySub_fst_pair Y Z C.fst (T.plug f)
       let a := C.castTm e b
       let z := T.plug (T.functions.compose (T.functions.lam a) g)
       ⟨z, (round f g hg.1 a).back
         ((Pull.sub z _).align (T.plug_comp _ f)) ((Pull.ident b).castR e)⟩,
     fun {a b} p ↦
       have q (z : C.Tm _ (C.tySub Z (@C.fst Γ Y))) :=
         (Pull.sub z (T.applySub f)).align
           (show Pull (T.applySub f) z (T.plug (T.functions.compose (T.functions.lam z) f))
             from (congrArg (Pull (T.applySub f) z) (T.functions.comp_at _ _ C.fst C.snd)).mpr
               (Pull.evalSub T.functions z (T.plug f)))
       have k := (p.reindex (q a) (q b)).reindex (T.plug_comp _ g) (T.plug_comp _ g)
       (round g f hg.2 a).symm.trans (k.trans (round g f hg.2 b))⟩


theorem invertible_test (f : Arr T X Y)
    (test : ∀ {Z : C.Ty Γ}, T.Small Z → T.Restriction (T.applySub f) (C.tySub Z C.fst))
    (sx : T.Small X) (sy : T.Small Y) : T.Invertible f :=
  let e := C.tySub_fst_pair Y X C.fst (T.plug f)
  (test sx).extend (C.castTm e.symm C.snd) |>.elim fun b hb ↦
    let g := T.functions.lam b
    have pb : Pull (T.applySub f) b (T.plug (T.functions.compose g f)) :=
      (congrArg (Pull (T.applySub f) b) (T.functions.comp_at g f C.fst C.snd)).mpr
        (Pull.evalSub T.functions b (T.plug f))
    have l := hb.reindex ((Pull.sub _ _).align pb) ((Pull.ident _).castL e.symm)
    have h := l.ap (T.functions.sub f C.fst)
    have w : Joined T (T.plug (T.functions.compose (T.functions.compose f g) f)) (T.plug f) :=
      (Joined.of_eq ((congrArg T.plug (T.functions.assoc f g f)).trans
        (T.functions.comp_at f _ C.fst C.snd))).trans h
    have d := (test sy).detect (w.back
      ((Pull.sub _ _).align (T.plug_comp (T.functions.compose f g) f))
      ((Pull.sub _ _).align (Pull.var _ (T.plug f))))
    ⟨g, Joined.funext (l.trans (Joined.of_eq (T.plug_refl X).symm)),
      Joined.funext (d.trans (Joined.of_eq (T.plug_refl Y).symm))⟩

variable {T} in
theorem Restriction.cancel {s : C.Sub Δ Γ} {r : C.Sub Θ Δ} {X : C.Ty Γ}
    (h : T.Restriction (C.comp s r) X) (k : T.Restriction r (C.tySub X s)) :
    T.Restriction s X :=
  have u (a : C.Tm Γ X) : Pull C.id (C.tmSub (C.tmSub a s) r) (C.tmSub a (C.comp s r)) :=
    ((Pull.sub a s).comp (Pull.sub _ r)).align (Pull.sub a _)
  ⟨fun b ↦ (h.extend (C.castTm (C.tySub_comp X s r) (C.tmSub b r))).elim fun a ha ↦
    ⟨a, k.detect (ha.back (u a) ((Pull.ident _).castR _))⟩,
   fun {a b} p ↦ h.detect ((p.reindex (Pull.sub _ r) (Pull.sub _ r)).reindex (u a) (u b))⟩

theorem fiber_test {U V : C.Ty Θ} {i : C.Sub Δ (C.ext Γ X)}
    {j : C.Sub (C.ext Θ V) (C.ext Γ Y)} {k : C.Sub Δ (C.ext Θ U)}
    (f : Arr T X Y) (g : Arr T U V) (h : T.Invertible g)
    (hi : T.Extends i) (hj : T.Extends j) (hk : T.Extends k)
    (δ : C.Sub Θ Γ) (ej : C.comp C.fst j = C.comp δ C.fst)
    (e : C.comp (T.applySub f) i = C.comp j (C.comp (T.applySub g) k))
    (sx : T.Small X) (sy : T.Small Y) : T.Invertible f :=
  T.invertible_test f (fun {Z} sz ↦
    let sm := sz.sub (@C.fst Γ Y)
    have er : C.tySub (C.tySub Z C.fst) j = C.tySub (C.tySub Z δ) C.fst :=
      (C.tySub_comp _ _ _).trans ((congrArg (C.tySub Z) ej).trans (C.tySub_comp _ _ _).symm)
    have m : T.Restriction (T.applySub g) (C.tySub (C.tySub Z C.fst) j) :=
      er.symm ▸ T.restrict_arrow h
    have d := (hj.restrict sm).comp (m.comp (hk.restrict ((sm.sub j).sub _)))
    Restriction.cancel (e.symm ▸ d) (hi.restrict (sm.sub _))) sx sy
end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
