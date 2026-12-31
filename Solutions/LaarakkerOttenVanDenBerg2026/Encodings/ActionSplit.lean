import Solutions.LaarakkerOttenVanDenBerg2026.Encodings.SplitAll

/-! Compute the polynomial action after splitting the dependent pair. -/
namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ Λ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

open Parametricity
namespace Poly
variable (T : CoreTheory C) (A : T.univ.Code Γ)

variable (B : T.univ.Code (C.ext Γ (T.univ.el A))) (X Y : T.univ.Code Γ)
abbrev childMap (f : C.Tm Γ (T.hom X Y)) :=
  T.postMap B (T.univ.sub X C.fst) (T.univ.sub Y C.fst)
    (SmallHom.sub T.univ T.functions f C.fst)

theorem child_piece (f : C.Tm Γ (T.hom X Y)) :
    HEq (T.plug (childMap T A B X Y f)) (piece T A B X Y f) :=
  let π := @C.fst _ (T.univ.el (slots T A B X))
  let ρ := @C.fst Γ (T.univ.el A)
  let g := SmallHom.sub T.univ T.functions f ρ
  let a := C.castTm (T.arrAt B (T.univ.sub X ρ) π) C.snd
  have h := (Pull.small f ρ).unComp (τ := π) rfl (Pull.fn f (base T A B X))
  have p := (Pull.fn g π).align h
  have q : Pull C.id a (second T A B X) := ((Pull.ident C.snd).castL _).castR _
  have l := p.compose q (C.tySub_id _)
    ((C.tySub_id _).trans (T.earlier (Y := X) (σ := ρ) rfl))
    ((C.tySub_id _).trans (T.earlier (Y := Y) (σ := ρ) rfl))
  (C.castTm_heq _ _).symm.trans ((heq_of_eq (T.post_at B _ _ g π C.snd)).trans
    ((C.tmSub_id _).symm.trans (l.tm.trans ((C.castTm_heq _ _).symm.trans (C.castTm_heq _ _).symm))))

theorem split_action (f : C.Tm Γ (T.hom X Y)) :
    C.comp (T.small.sigmaSplit A (slots T A B Y)) (T.applySub (action T A B X Y f)) =
      C.comp (T.applySub (childMap T A B X Y f)) (T.small.sigmaSplit A (slots T A B X)) :=
  let b := piece T A B X Y f
  let a := first T A B X
  let δ := base T A B X
  let split := T.small.sigmaSplit A (slots T A B X)
  let out := T.small.sigmaSplit A (slots T A B Y)
  let u := T.applySub (action T A B X Y f)
  let v := T.applySub (childMap T A B X Y f)
  (pack_iso T A (slots T A B X)).elim fun i hi ↦
    have hu : C.comp u i = C.pair δ (packed T A (slots T A B Y) δ a b) :=
      C.pair_unique _ _ _ ((C.assoc _ _ _).symm.trans
        ((congrArg (fun z ↦ C.comp z i) (C.pair_fst _ _)).trans hi.2.1))
        (((Pull.var _ _).comp (Pull.sub _ i)).tm.trans (action_generator T A B X Y f i hi.2.2.1))
    have ev : C.pair (C.pair δ a) b = v :=
      C.pair_unique _ _ _ ((C.pair_fst _ _).trans (first_pair T A B X))
        ((C.pair_snd _ _).trans (child_piece T A B X Y f).symm)
    have h : C.comp (C.comp out u) i = v :=
      (C.assoc _ _ _).trans ((congrArg (C.comp out) hu).trans
        ((split_packed T _ _ δ a b).trans ev))
    (C.comp_id _).symm.trans ((congrArg (C.comp _) hi.2.2.2.symm).trans
      ((C.assoc _ _ _).symm.trans (congrArg (fun z ↦ C.comp z split) h)))


variable (H : T.Family (C.ext Γ (T.univ.el A)))
abbrev totalAll := T.small.sigma (T.fixSize A) (T.univ.sub H (interchange T.size A))
abbrev allSum := allSigmaMap T.size T.functions T.small T.all T.allSubstitution A H

theorem swap_back {W : T.univ.Code (C.ext _ (T.univ.el (T.fixSize A)))}
    (e : T.univ.sub H (interchange T.size A) = W) :
    T.univ.sub W (invSwap T A) = H :=
  (congrArg (fun z ↦ T.univ.sub z _) e.symm).trans
    ((T.univ.sub_comp _ _ _).trans ((congrArg (T.univ.sub H) (interchange_inverse T.size A)).trans
      (T.univ.sub_id H)))

theorem split_sum
    (j : C.Sub (C.ext _ (T.univ.el (T.all.code H))) (C.ext Γ (carrier T A (T.all.code H))))
    (ej : C.comp C.fst j = C.comp C.fst C.fst)
    (hj : C.comp (T.small.sigmaSplit A (T.all.code H)) j = C.id) :
    C.comp (T.small.sigmaSplit (T.fixSize A) (T.univ.sub H (interchange T.size A)))
      (C.comp (T.expose (totalAll T A H)) (T.size.lift (C.comp (T.applySub (allSum T A H)) j))) =
    C.comp (T.univ.liftElAs (invSwap T A) _ _ (swap_back T A H rfl)) (T.expose H) :=
  let pA := @C.fst Γ (T.univ.el A)
  let ph := @C.fst (C.ext Γ (T.univ.el A)) (T.univ.el (T.all.code H))
  let σ := C.comp pA ph
  let σsize := T.size.lift σ
  let ρ := C.comp (interchangeInverse T.size A) (T.size.lift ph)
  have hρ : C.comp C.fst ρ = σsize :=
    (C.assoc _ _ _).symm.trans ((congrArg (fun z ↦ C.comp z (T.size.lift ph))
      (interchangeInverse_fst T.size A)).trans (T.size.lift_comp pA ph))
  let a := C.castTm ((C.tySub_comp (T.univ.el (T.univ.sub A C.fst)) C.fst ρ).trans
    (congrArg (C.tySub (T.univ.el (T.univ.sub A C.fst))) hρ)) (C.tmSub C.snd ρ)
  have hpair : C.pair σsize a = ρ :=
    (C.pair_unique σsize a ρ hρ (C.castTm_heq _ _).symm).symm
  have hswap : C.comp (interchange T.size A) (C.pair σsize a) = T.size.lift ph :=
    (congrArg (C.comp _) hpair).trans ((C.assoc _ _ _).symm.trans
      ((congrArg (fun z ↦ C.comp z _) (interchange_inverse T.size A)).trans (C.id_comp _)))
  have hin : C.tySub (T.univ.el (T.all.code H)) ph = T.univ.el (T.all.code (T.univ.sub H (T.size.lift ph))) :=
    (T.univ.el_sub (T.all.code H) ph).trans (congrArg T.univ.el (T.allSubstitution.code_sub H ph))
  let value := T.all.unlam (C.castTm hin C.snd)
  have hvalue : T.univ.el (T.univ.sub H (T.size.lift ph)) =
      C.tySub (T.univ.el (T.univ.sub H (interchange T.size A))) (C.pair σsize a) := by
    exact (T.univ.el_sub H (T.size.lift ph)).symm.trans
      ((congrArg (C.tySub (T.univ.el H)) hswap.symm).trans
        ((C.tySub_comp (T.univ.el H) (interchange T.size A) (C.pair σsize a)).symm.trans
          (congrArg (fun X => C.tySub X (C.pair σsize a))
            (T.univ.el_sub H (interchange T.size A)))))
  let D := T.small.sigma (T.univ.sub A C.fst) (T.univ.sub H (interchange T.size A))
  let body := T.small.sigmaPairAt (T.univ.sub A C.fst) (T.univ.sub H (interchange T.size A))
    σsize a (C.castTm hvalue value)
  let quantified := T.all.lam (C.castTm (T.univ.el_sub D σsize) body)
  have hout : C.tySub (T.univ.el (T.all.code D)) σ = T.univ.el (T.all.code (T.univ.sub D σsize)) :=
    (T.univ.el_sub (T.all.code D) σ).trans (congrArg T.univ.el (T.allSubstitution.code_sub D σ))
  let branch := C.castTm hout.symm quantified
  let m := allSum T A H
  let split := T.small.sigmaSplit A (T.all.code H)
  let outTy := (C.tySub_comp (T.univ.el (T.all.code D)) σ split).trans
    (congrArg (C.tySub _) (T.small.sigmaSplit_base A (T.all.code H)))
  let b := C.castTm outTy (C.tmSub branch split)
  have he : T.plug m = b := T.functions.generic_beta b
  let n := C.comp (T.applySub m) j
  have hn : Pull n C.snd branch :=
    (Pull.var _ (T.plug m)).comp (he.symm ▸ ((Pull.sub branch split).unComp hj (Pull.ident branch)).castL outTy)
  have en : C.comp C.fst n = σ :=
    (C.assoc _ _ _).symm.trans ((congrArg (fun z ↦ C.comp z j) (C.pair_fst _ _)).trans ej)
  have hi := T.expose_pull en hn
  have hv : T.look D σ branch = C.castTm (T.univ.el_sub D σsize) body :=
    (congrArg T.all.unlam (show C.castTm hout branch = quantified from
      eq_of_heq ((C.castTm_heq _ _).trans (C.castTm_heq _ _)))).trans (T.all.beta _)
  let t := C.comp (T.expose D) (T.size.lift n)
  have ht : t = C.pair σsize body :=
    C.pair_unique _ _ _ (by erw [← C.assoc, C.pair_fst, T.size.lift_comp, en])
      (hi.tm.trans ((heq_of_eq hv).trans (C.castTm_heq _ _)))
  let d := C.comp (T.univ.liftElAs (invSwap T A) _ _ (swap_back T A H rfl)) (T.expose H)
  have hd : d = C.pair (C.pair σsize a) (C.castTm hvalue value) :=
    C.pair_unique _ _ _ (by erw [← C.assoc, T.univ.liftElAs_fst, C.assoc, C.pair_fst, hpair])
      (((Pull.liftElVar (swap_back T A H rfl)).comp (Pull.var _ _)).tm.trans
        ((C.castTm_heq _ _).trans (C.castTm_heq _ _).symm))
  (congrArg (C.comp (T.small.sigmaSplit (T.fixSize A) (T.univ.sub H (interchange T.size A)))) ht).trans
    ((split_packed T _ _ σsize a _).trans hd.symm)


theorem expose_down {X : T.univ.Code Γ} {U : T.Family Γ}
    (f : C.Tm Γ (T.hom X (T.all.code U))) :
    C.comp (T.expose U) (T.size.lift (T.applySub f)) =
      C.comp (T.applySub (T.down f)) (interchangeInverse T.size X) :=
  have k := T.expose_pack (X := X) rfl (T.down f)
  (congrArg (fun z ↦ C.comp (T.expose U) (T.size.lift (T.applySub z))) (T.up_down f).symm).trans
    (k.trans (congrArg (C.comp _) (C.id_comp _)))

theorem all_diagram {Q W : T.univ.Code (C.ext _ (T.univ.el (T.fixSize A)))}
    (eq : T.univ.sub B (T.univ.liftEl (@C.fst Γ (T.size.type Γ)) A) = Q)
    (ew : T.univ.sub H (interchange T.size A) = W)
    (e : T.fixSize (T.small.sigma A B) = T.small.sigma (T.fixSize A) Q)
    (f : C.Tm _ (T.hom (T.small.sigma (T.fixSize A) Q) (T.small.sigma (T.fixSize A) W)))
    (d : C.Tm _ (T.hom Q W)) (g : C.Tm _ (T.hom B (T.all.code H)))
    (k : C.comp (T.small.sigmaSplit (T.fixSize A) W) (T.applySub f) =
      C.comp (T.applySub d) (T.small.sigmaSplit (T.fixSize A) Q))
    (p : Pull (invSwap T A) d (T.down g)) (hg : T.Invertible g)
    (hm : T.Invertible (allSum T A H)) :
    T.Invertible (T.packAll e f) :=
  match W, ew with
  | _, rfl =>
  (pack_iso T A B).elim fun i hi ↦
  (pack_iso T A (T.all.code H)).elim fun j hj ↦
    let r := T.univ.liftElAs (invSwap T A) _ _ (swap_back T A H rfl)
    let m := allSum T A H
    let t := C.comp (T.applySub (T.packAll e f)) i
    let v := C.comp (T.applySub m) (C.comp j (T.applySub g))
    let σ := C.comp (@C.fst Γ (T.univ.el A)) (@C.fst _ (T.univ.el B))
    have ht : C.comp C.fst t = σ :=
      (C.assoc _ _ _).symm.trans ((congrArg (fun z ↦ C.comp z i) (C.pair_fst _ _)).trans hi.2.1)
    have hv : C.comp C.fst v = σ := by
      erw [← C.assoc, C.pair_fst, ← C.assoc, hj.2.1, C.assoc, C.pair_fst]
    let out := T.small.sigmaSplit (T.fixSize A) (T.univ.sub H (interchange T.size A))
    let D := totalAll T A H
    let L := C.comp (T.expose D) (T.size.lift t)
    let R := C.comp (T.expose D) (T.size.lift v)
    have a : C.comp out (C.comp (T.expose D) (T.size.lift (C.comp (T.applySub (T.packAll e f)) i))) = C.comp (T.applySub d) (movePair T A B eq) := by
      erw [← T.size.lift_comp, ← C.assoc (T.expose D), T.expose_pack, C.assoc (T.applySub f),
        C.assoc (C.castExt _), ← C.assoc out, k, C.assoc (T.applySub d), split_move T A B eq e i hi.2.2.1]
    have b : C.comp out (C.comp (T.expose D) (T.size.lift (C.comp (T.applySub m) (C.comp j (T.applySub g))))) = C.comp (T.applySub d) (movePair T A B eq) := by
      erw [← C.assoc (T.applySub m), ← T.size.lift_comp, ← C.assoc (T.expose D), ← C.assoc out,
        split_sum T A H j hj.2.1 hj.2.2.1, C.assoc r, expose_down,
        ← C.assoc r, ← lift_apply T (undo T A B eq) (swap_back T A H rfl) p, C.assoc]
    have hLR : L = R :=
      (pack_iso T (T.fixSize A) (T.univ.sub H (interchange T.size A))).elim fun w hw ↦
        (C.id_comp _).symm.trans ((congrArg (fun z ↦ C.comp z L) hw.2.2.2.symm).trans
          ((C.assoc _ _ _).trans ((congrArg (C.comp w) (a.trans b.symm)).trans
            ((C.assoc _ _ _).symm.trans ((congrArg (fun z ↦ C.comp z R) hw.2.2.2).trans (C.id_comp _))))))
    T.test_diagram _ _ _ hm hg hi.1 hj.1 C.fst hj.2.1
      (T.expose_inj D (ht.trans hv.symm) hLR) ⟨_,rfl⟩ ⟨_,rfl⟩

end Poly
end LaarakkerOttenVanDenBerg2026.V2.Theory
