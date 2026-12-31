import Solutions.LaarakkerOttenVanDenBerg2026.Encodings.Expose

/-! Interchange size and dependent pair variables in the two comparison maps. -/
namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ Λ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

open Parametricity
namespace Poly
variable (T : CoreTheory C) (A : T.univ.Code Γ)

variable (B : T.univ.Code (C.ext Γ (T.univ.el A)))
    {B' : T.univ.Code (C.ext _ (T.univ.el (T.fixSize A)))}

theorem split_weaken
    (eb : T.univ.sub B (T.univ.liftEl (@C.fst Γ (T.size.type Γ)) A) = B')
    (_e : T.fixSize (T.small.sigma A B) = T.small.sigma (T.fixSize A) B')
    (i : C.Sub Δ (C.ext Γ (carrier T A B))) {δ : C.Sub Θ Δ}
    (j : C.Sub Θ (C.ext _ (carrier T (T.fixSize A) B')))
    (k : C.comp C.fst (C.comp i δ) = C.comp C.fst (C.comp C.fst j))
    (p : HEq (C.tmSub C.snd (C.comp i δ)) (C.tmSub C.snd j)) :
    let x := C.comp (T.small.sigmaSplit A B) (C.comp i δ)
    let y := C.comp (T.small.sigmaSplit (T.fixSize A) B') j
    C.comp C.fst x = C.comp (T.univ.liftEl C.fst A) (C.comp C.fst y) ∧
      HEq (C.tmSub C.snd x) (C.tmSub C.snd y) :=
  let γ := C.comp C.fst j
  let z := C.body j (σ := γ) rfl
  let a := label T (T.fixSize A) B' γ z
  let b := value T (T.fixSize A) B' γ z
  have he := (C.pair_body j (σ := γ) rfl).symm.trans
    (congrArg (C.pair γ) (packed_eta T _ _ γ z).symm)
  have hc := (congrArg (C.comp (T.small.sigmaSplit (T.fixSize A) B')) he).trans
    (split_packed T _ _ γ a b)
  have h := split_after T A B eb a b (C.comp i δ) k
    (p.trans ((C.body_pull j (σ := γ) rfl).tm.trans (heq_of_eq (packed_eta T _ _ γ z).symm)))
  ⟨h.1.trans (congrArg (C.comp _) ((congrArg (C.comp C.fst) hc).trans (C.pair_fst _ _)).symm),
    h.2.trans ((Pull.var _ b).changeSub hc.symm).tm.symm⟩

abbrev invSwap := interchangeInverse T.size A

theorem undo (eb : T.univ.sub B (T.univ.liftEl (@C.fst Γ (T.size.type Γ)) A) = B') :
    T.univ.sub B' (invSwap T A) = T.fixSize B :=
  (congrArg (fun z ↦ T.univ.sub z _) eb.symm).trans
    ((T.univ.sub_comp _ _ _).trans (congrArg (T.univ.sub B) (interchange_liftEl_inverse T.size A)))

abbrev movePair (eb : T.univ.sub B (T.univ.liftEl (@C.fst Γ (T.size.type Γ)) A) = B') :=
  C.comp (T.univ.liftElAs (invSwap T A) B' _ (undo T A B eb)) (interchangeInverse T.size B)

theorem split_move
    (eb : T.univ.sub B (T.univ.liftEl (@C.fst Γ (T.size.type Γ)) A) = B')
    (e : T.fixSize (T.small.sigma A B) = T.small.sigma (T.fixSize A) B')
    (i : C.Sub (C.ext _ (T.univ.el B)) (C.ext Γ (carrier T A B)))
    (hi : C.comp (T.small.sigmaSplit A B) i = C.id) :
    C.comp (T.small.sigmaSplit (T.fixSize A) B')
      (C.comp (C.castExt (congrArg T.univ.el e))
        (C.comp (interchangeInverse T.size (T.small.sigma A B)) (T.size.lift i))) =
      movePair T A B eb :=
  let O := T.small.sigma A B
  let π := @C.fst _ (T.size.type (C.ext _ (T.univ.el B)))
  let d := C.comp (interchangeInverse T.size O) (T.size.lift i)
  let c := congrArg T.univ.el e
  let j := C.comp (C.castExt c) d
  let y := C.comp (T.small.sigmaSplit (T.fixSize A) B') j
  let ρ := C.comp (invSwap T A) (T.size.lift (@C.fst _ (T.univ.el B)))
  have ed : C.comp C.fst d = T.size.lift (C.comp C.fst i) :=
    (C.assoc _ _ _).symm.trans ((congrArg (fun z ↦ C.comp z (T.size.lift i))
      (interchangeInverse_fst T.size O)).trans (T.size.lift_comp _ _))
  have p : Pull (C.castExt c) C.snd C.snd :=
    ⟨(C.tySub_comp _ _ _).trans ((congrArg (C.tySub _) (C.castExt_fst c)).trans
      (congrArg (fun V ↦ C.tySub V C.fst) c).symm), C.castExt_snd c⟩
  have hj : C.comp C.fst j = T.size.lift (C.comp C.fst i) :=
    (C.assoc _ _ _).symm.trans ((congrArg (fun z ↦ C.comp z d) (C.castExt_fst c)).trans ed)
  have hj' : HEq (C.tmSub C.snd (C.comp i π)) (C.tmSub C.snd j) :=
    have hu : Pull (interchangeInverse T.size O) C.snd
        (C.tmSub (@C.snd Γ (T.univ.el O)) (@C.fst _ (T.size.type _))) :=
      ⟨interchangeInverse_snd_type T.size O, interchangeInverse_snd T.size O⟩
    have hv := (Pull.sub (@C.snd Γ (T.univ.el O)) C.fst).unComp
      (T.size.lift_fst i) (Pull.sub _ (C.comp i π))
    (p.comp (hu.comp hv)).tm.symm
  have k : C.comp C.fst (C.comp i π) = C.comp C.fst (C.comp C.fst j) := by
    rw [hj, T.size.lift_fst, C.assoc]
  have z := split_weaken T A B eb e i j k hj'
  have hx : C.comp (T.small.sigmaSplit A B) (C.comp i π) = π :=
    (C.assoc _ _ _).symm.trans ((congrArg (fun z ↦ C.comp z π) hi).trans (C.id_comp _))
  have hz : C.comp (T.univ.liftEl C.fst A) (C.comp C.fst y) = C.comp C.fst π :=
    z.1.symm.trans (congrArg (C.comp C.fst) hx)
  have he : C.comp C.fst (movePair T A B eb) = ρ := by
    erw [movePair, ← C.assoc, T.univ.liftElAs_fst, C.assoc, interchangeInverse_fst]
    rfl
  have ha : C.comp (interchange T.size A) (C.comp C.fst y) = T.size.lift C.fst :=
    T.size.hom_ext (by erw [← C.assoc, interchange_fst, hz, T.size.lift_fst])
      (by erw [← T.size.sub_comp, generic_sub_interchange, T.size.sub_comp, ← C.assoc,
        show C.comp (C.comp C.fst C.fst) y = C.comp C.fst j from
          (C.assoc _ _ _).symm.trans (congrArg (fun z ↦ C.comp z j)
            (T.small.sigmaSplit_base (T.fixSize A) B')), hj, T.size.generic_sub_lift,
        T.size.generic_sub_lift])
  have hy : C.comp C.fst y = ρ :=
    (C.id_comp _).symm.trans ((congrArg (fun s ↦ C.comp s (C.comp C.fst y))
      (inverse_interchange T.size A).symm).trans ((C.assoc _ _ _).trans (congrArg (C.comp _) ha)))
  have hb : Pull (interchangeInverse T.size B) C.snd (C.tmSub C.snd π) :=
    ⟨interchangeInverse_snd_type T.size B, interchangeInverse_snd T.size B⟩
  C.sub_ext (hy.trans he.symm)
    (z.2.symm.trans (((Pull.sub C.snd _).changeSub hx.symm).tm.trans
      (((Pull.liftElVar (undo T A B eb)).comp hb).tm.symm)))



theorem lift_apply {U V : T.univ.Code Γ} {U' V' : T.univ.Code Δ}
    (eu : T.univ.sub U σ = U') (ev : T.univ.sub V σ = V')
    {f : C.Tm Γ (T.hom U V)} {g : C.Tm Δ (T.hom U' V')} (h : Pull σ f g) :
    C.comp (T.applySub f) (T.univ.liftElAs σ _ _ eu) =
      C.comp (T.univ.liftElAs σ _ _ ev) (T.applySub g) :=
  C.sub_ext (by erw [← C.assoc, C.pair_fst, T.univ.liftElAs_fst, ← C.assoc C.fst,
      T.univ.liftElAs_fst, C.assoc, C.pair_fst])
    (((Pull.var _ _).comp (T.plug_natural eu ev h)).tm.trans
      (((Pull.liftElVar ev).comp (Pull.var _ (T.plug g))).tm.symm))

theorem lift_cast {U : T.univ.Code Γ} {V W : T.univ.Code Δ}
    (e : T.univ.sub U σ = V) (k : T.univ.sub U σ = W) (p : W = V) :
    C.comp (T.univ.liftElAs σ _ _ e) (C.castExt (congrArg T.univ.el p)) =
      T.univ.liftElAs σ _ _ k :=
  match V, p with | _, rfl => C.comp_id _

end Poly
end LaarakkerOttenVanDenBerg2026.V2.Theory
