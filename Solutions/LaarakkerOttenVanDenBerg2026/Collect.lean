import Solutions.LaarakkerOttenVanDenBerg2026.ConstantLift

/-! # Naturality for arrows defined by elimination of the size witness -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) {A B : T.Family Γ}
    {X Y : T.univ.Code Γ} {U V : T.Family Γ}

theorem branchTy (A : T.Family Γ) (e : T.fixSize X = U) :
    C.tySub (T.univ.el U) (@C.fst _ (T.univ.el A)) =
      C.tySub (T.univ.el X) (T.two A) := by
  subst U
  exact T.weakenTy X

abbrev branch (e : T.fixSize X = U) (k : C.Tm _ (T.hom A U)) :=
  C.castTm (T.branchTy A e) (T.functions.app (T.functions.sub k C.fst) C.snd)

abbrev collect (e : T.fixSize X = U) (k : C.Tm _ (T.hom A U)) :=
  T.ex.recursor T.functions A X (T.branch e k)

theorem collect_sub {A' U' : T.Family Δ} {X' : T.univ.Code Δ}
    {e : T.fixSize X = U} {e' : T.fixSize X' = U'}
    {k : C.Tm _ (T.hom A U)} {k' : C.Tm _ (T.hom A' U')}
    (ea : T.univ.sub A (T.size.lift σ) = A') (ex : T.univ.sub X σ = X')
    (hk : Pull (T.size.lift σ) k k') :
    Pull σ (T.collect e k) (T.collect e' k') := by
  have eu : T.univ.sub U (T.size.lift σ) = U' := by
    subst U U'; exact T.sub_fixed ex
  have ha := Universe.decode ea
  have h := (hk.liftFn ha).app (Pull.liftVar ha) (Pull.lifted ha (Universe.decode eu))
  apply Pull.ex_rec T.exTermSubstitution ea ex
  rw [T.univ.liftElAs_eq_liftAs]
  exact (h.castL (T.branchTy _ e)).castR (T.branchTy _ e')

theorem collect_natural {e : T.fixSize X = U} {d : T.fixSize Y = V}
    {k : C.Tm _ (T.hom A U)} {l : C.Tm _ (T.hom B V)}
    {f : C.Tm _ (T.hom A B)} {g : C.Tm Γ (T.hom X Y)} {g' : C.Tm _ (T.hom U V)}
    (hg : Pull C.fst g g')
    (p : Joined T (T.functions.compose g' k) (T.functions.compose l f)) :
    Joined T (T.functions.compose g (T.collect e k))
      (T.functions.compose (T.collect d l) (T.ex.map T.functions A B f)) := by
  let π := @C.fst _ (T.univ.el A)
  let δ := T.graph f
  obtain ⟨w, hw⟩ := Pull.factor (T.graph_base f) (T.branch d l)
  apply T.rec_square f g (T.branch e k) (T.branch d l) hw
  have l₁ := (Pull.fn g (T.two A)).unComp (C.comp_id _) (hg.comp (Pull.fn g' π))
  have l₂ := l₁.app ((Pull.ident (T.branch e k)).ofCastR)
    ((C.tySub_id _).trans (T.branchTy A d).symm)
  have r₁ := Pull.app_sub l (C.pair_fst _ _) (Pull.var π
    (T.functions.app (T.functions.sub f π) C.snd))
  have r₂ := hw.align (r₁.castL (T.branchTy B d))
  have s := (p.reindex (Pull.fn _ π) (Pull.fn _ π)).applyTo C.snd
  rw [T.functions.comp_at, T.functions.comp_at] at s
  exact s.back l₂ r₂

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
