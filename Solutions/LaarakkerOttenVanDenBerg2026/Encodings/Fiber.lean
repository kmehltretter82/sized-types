import Solutions.LaarakkerOttenVanDenBerg2026.Encodings.Bound

/-! Specialization of the parametric product axiom to an independent codomain. -/
namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ Λ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

open Parametricity
namespace CoreTheory
variable (T : CoreTheory C) (R : T.univ.Code Γ) (A : T.Family Γ)
abbrev argFamily := T.univ.sub A (T.size.lift (@C.fst Γ (T.univ.el R)))
abbrev argBase := @C.fst _ (T.univ.el (T.fixSize R))
abbrev innerFamily := T.univ.sub (T.argFamily R A) (T.size.lift (T.univ.liftEl (@C.fst Γ (T.size.type Γ)) R))
abbrev argBound := boundedExAt T.size T.small T.ex (T.size.sub (T.size.generic Γ) (T.argBase R))
  (T.innerFamily R A)
abbrev argMap := boundedAtToExists T.size T.functions T.small T.ex
    (T.size.sub (T.size.generic Γ) (T.argBase R)) (T.innerFamily R A)
abbrev inputFam := T.small.pi (T.fixSize R) (T.argBound R A)
abbrev outputCode := T.small.pi R (T.ex.code (T.argFamily R A))

theorem arg_eq :
    T.univ.sub A (T.size.lift (C.comp C.fst (T.argBase R))) = T.innerFamily R A :=
  ((T.univ.sub_comp _ _ _).trans (congrArg (T.univ.sub A) ((T.size.lift_comp _ _).trans
    (congrArg T.size.lift (T.univ.liftEl_fst (@C.fst Γ (T.size.type Γ)) R))))).symm

theorem input_eq : T.inputFam R A = T.small.arrow (T.fixSize R) (T.dia A) :=
  congrArg (T.small.pi _) (T.dia_at A (T.arg_eq R A)).symm

theorem output_eq : T.outputCode R A = T.small.arrow R (T.ex.code A) :=
  congrArg (T.small.pi _) (T.exSubstitution.code_sub A C.fst).symm

theorem constant_pi {R Y : T.univ.Code Γ} {D : T.univ.Code (C.ext Γ (T.univ.el R))}
    (e : T.univ.sub Y C.fst = D) (σ : C.Sub Δ Γ) :
    C.tySub (T.univ.el D) (C.lift σ (T.univ.el R)) = C.tySub (C.tySub (T.univ.el Y) σ) C.fst :=
  (congrArg (fun Z ↦ C.tySub Z _) (Universe.decode e).symm).trans
    ((C.tySub_comp _ _ _).trans ((congrArg (C.tySub _) (C.lift_fst _ _)).trans
      (C.tySub_comp _ _ _).symm))

theorem read_pi {R Y : T.univ.Code Γ} {D : T.univ.Code (C.ext Γ (T.univ.el R))}
    (e : T.univ.sub Y C.fst = D) (σ : C.Sub Δ Γ)
    (f : C.Tm Δ (C.tySub (T.univ.el (T.small.pi R D)) σ))
    (x : C.Tm Δ (C.tySub (T.univ.el R) σ)) :
    Pull C.id (T.functions.app (C.castTm (T.toArr R D σ (T.constant_pi e σ)) f) x)
      (T.small.piAppAt R D σ f x) :=
  ⟨(C.tySub_id _).trans ((C.tySub_fst_pair _ _ σ x).symm.trans
      (congrArg (fun Z ↦ C.tySub Z _) (Universe.decode e))),
    (C.tmSub_id _).trans (T.pi_app R D σ (T.constant_pi e σ) f x).symm⟩

abbrev pf := @C.fst _ (T.univ.el (T.inputFam R A))

theorem earlier {Y : T.univ.Code Γ} {Z : T.univ.Code Δ} {τ : C.Sub Θ Δ}
    (e : T.univ.sub Y σ = Z) :
    C.tySub (T.univ.el Z) τ = C.tySub (T.univ.el Y) (C.comp σ τ) :=
  (congrArg (fun W ↦ C.tySub W τ) (Universe.decode e).symm).trans (C.tySub_comp _ _ _)

abbrev branchInput :=
  (congrArg (fun X ↦ C.tySub (T.univ.el X) (T.pf R A)) (T.input_eq R A)).trans
    ((T.arrAt (T.fixSize R) (T.dia A) (T.pf R A)).trans (congrArg (fun X ↦ T.functions.arr X _)
      (T.earlier (Y := R) (σ := @C.fst Γ (T.size.type Γ)) rfl)))

abbrev piInput := C.castTm (T.branchInput R A) C.snd
abbrev piDrop := C.castTm (congrArg (T.functions.arr (C.tySub (T.univ.el (T.dia A)) (T.pf R A)))
    (T.earlier (Y := T.ex.code A) (σ := @C.fst Γ (T.size.type Γ)) (τ := T.pf R A) rfl))
  (T.functions.sub (T.dropBound A) (T.pf R A))

abbrev piBranch := existsPiBranch T.size T.functions T.small T.ex T.exSubstitution R (T.argFamily R A)


theorem branch_calc : HEq (T.piBranch R A)
    (T.functions.compose (T.piDrop R A) (T.piInput R A)) :=
  let π := @C.fst Γ (T.size.type Γ)
  let p := T.pf R A
  let s := C.comp π p
  let q := @C.fst _ (C.tySub (T.univ.el R) s)
  let t := C.comp p q
  let b := T.dia_at A (T.arg_eq R A)
  let d := T.piDrop R A
  let g := T.piInput R A
  have hx : C.tySub (T.univ.el (T.fixSize R)) t = C.tySub (C.tySub (T.univ.el R) s) q :=
    (T.earlier (Y := R) (σ := π) rfl).trans
      ((congrArg (C.tySub _) (C.assoc π p q).symm).trans (C.tySub_comp _ _ _).symm)
  let x := C.castTm hx.symm C.snd
  let f := C.castTm (C.tySub_comp (T.univ.el (T.inputFam R A)) p q) (C.tmSub C.snd q)
  let ρ := C.pair t x
  let z := T.small.piAppAt (T.fixSize R) (T.argBound R A) t f x
  let out := T.functions.app (T.functions.sub (T.argMap R A) ρ) z
  have hf := ((Pull.sub C.snd q).castL (T.branchInput R A)).castR
    (C.tySub_comp (T.univ.el (T.inputFam R A)) p q)
  have hg := (Pull.fn g q).align (hf.castR (T.toArr _ _ t (T.constant_pi b t)))
  have ha := hg.app ((Pull.ident _).castR hx.symm)
    ((C.tySub_id _).trans (C.tySub_comp (T.univ.el (T.dia A)) p q))
  have hz : Pull C.id (T.functions.app (T.functions.sub g q) C.snd) z :=
    (ha.comp (T.read_pi b t f x)).changeSub (C.comp_id _)
  have hd : Pull p (T.dropBound A) d := (Pull.fn _ _).castR _
  have hr := hd.comp (Pull.fn d q)
  have he := (T.drop_at A (T.arg_eq R A)).comp (Pull.fn (T.argMap R A) ρ)
  have h := hr.align (he.changeSub (C.pair_fst _ _))
  have eq := T.earlier (τ := ρ) (T.sub_ex (T.arg_eq R A))
  have eo : C.tySub (T.univ.el (T.ex.code (T.innerFamily R A))) ρ =
      C.tySub (C.tySub (T.univ.el (T.ex.code A)) s) q :=
    eq.trans ((congrArg (C.tySub _) (by
      rw [C.assoc, C.pair_fst, ← C.assoc π p q])).trans (C.tySub_comp _ _ _).symm)
  have hv := h.app hz ((C.tySub_id _).trans eo.symm)
  have e := T.constant_pi (R := R) (T.exSubstitution.code_sub A C.fst) s
  let body := C.castTm (eo.trans e.symm) out
  have hw : C.castTm e body = T.plug (T.functions.compose d g) :=
    eq_of_heq ((C.castTm_heq _ _).trans ((C.castTm_heq _ _).trans
      (hv.tm.symm.trans ((C.tmSub_id _).trans
        (heq_of_eq (T.functions.comp_at d g q C.snd).symm)))))
  (T.pi_abs R _ s e body).trans
    (heq_of_eq ((congrArg T.functions.lam hw).trans (T.functions.eta _)))


abbrev underArrow := T.small.arrow (T.fixSize R) (T.dia A)
abbrev exArrow := T.small.arrow R (T.ex.code A)
abbrev branchMap := T.postMap (T.fixSize R) (T.dia A) (T.fixSize (T.ex.code A)) (T.dropBound A)
abbrev fiberMap := T.collect (T.small.arrow_sub T.smallSubstitution R (T.ex.code A) C.fst)
    (T.branchMap R A)

abbrev branchArrow {H : T.Family Γ} (e : H = T.underArrow R A) :=
  let p := @C.fst _ (T.univ.el H)
  let w := C.castTm ((congrArg (fun Z ↦ C.tySub (T.univ.el Z) p) e).trans
    (T.arrAt (T.fixSize R) (T.dia A) p)) C.snd
  T.functions.compose (T.functions.sub (T.dropBound A) p) w

theorem branch_arrow : HEq (T.piBranch R A) (T.branchArrow R A (T.input_eq R A)) :=
  let π := @C.fst Γ (T.size.type Γ)
  let p := T.pf R A
  let w := C.castTm ((congrArg (fun Z ↦ C.tySub (T.univ.el Z) p) (T.input_eq R A)).trans
    (T.arrAt (T.fixSize R) (T.dia A) p)) C.snd
  have a : Pull C.id (T.functions.sub (T.dropBound A) p) (T.piDrop R A) :=
    (Pull.ident _).castR _
  have b : Pull C.id w (T.piInput R A) := ((Pull.ident C.snd).castL _).castR _
  have k := a.compose b ((C.tySub_id _).trans (T.earlier (Y := R) (σ := π) rfl))
    (C.tySub_id _) ((C.tySub_id _).trans (T.earlier (Y := T.ex.code A) (σ := π) rfl))
  (T.branch_calc R A).trans (k.tm.symm.trans (C.tmSub_id _))

theorem rec_invertible {H : T.Family Γ} {O : T.univ.Code Γ}
    (ei : H = T.underArrow R A) (eo : O = T.exArrow R A)
    (b : C.Tm _ (C.tySub (T.univ.el O) (T.two H)))
    (e : HEq b (T.branchArrow R A ei))
    (h : T.Invertible (T.ex.recursor T.functions H O b)) :
    T.Invertible (T.fiberMap R A) :=
  match H, O, ei, eo with
  | _, _, rfl, rfl =>
    let p := @C.fst _ (T.univ.el (T.underArrow R A))
    let l := T.small.arrow_sub T.smallSubstitution R (T.ex.code A) C.fst
    have q : b = T.branch l (T.branchMap R A) :=
      eq_of_heq (e.trans ((heq_of_eq (T.post_at (T.fixSize R) (T.dia A)
        (T.fixSize (T.ex.code A)) (T.dropBound A) p C.snd).symm).trans
          ((C.castTm_heq _ _).trans (C.castTm_heq _ _).symm)))
    (congrArg (fun a ↦ T.Invertible (T.ex.recursor T.functions _ _ a)) q).mp h

theorem fiber_invertible (h : ParametricityAxioms T.functions T.products T.sums
    T.identities T.identityElimination T.univ T.small T.size T.ex T.all
    T.sizeSubstitution T.smallSubstitution T.allSubstitution T.exSubstitution) :
    T.Invertible (T.fiberMap R A) :=
  T.rec_invertible R A (T.input_eq R A) (T.output_eq R A) (T.piBranch R A)
    (T.branch_arrow R A)
    ((T.inverse_iff_equiv _).mpr ⟨h.existsPi R (T.argFamily R A)⟩)

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
