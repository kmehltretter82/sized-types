import Solutions.LaarakkerOttenVanDenBerg2026.Encodings.Restriction

/-! Relate the two presentations of bounded existential elimination. -/
namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ Λ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

open Parametricity
namespace CoreTheory
variable (T : CoreTheory C) (A : T.Family Γ) {A' : T.Family Δ}
    {δ : C.Sub Δ (C.ext Γ (T.size.type Γ))}

abbrev guardAt (i : C.Tm Δ (T.size.type Δ)) :=
  T.size.le (T.size.succ (T.size.generic Δ)) (T.size.sub i C.fst)

theorem guardAt_sub (δ : C.Sub Δ (C.ext Γ (T.size.type Γ))) :
    T.univ.sub T.size.boundCode (T.size.lift δ) =
      T.guardAt (T.size.sub (T.size.generic Γ) δ) := by
  rw [SizeRules.boundCode, T.sizeSubstitution.le_sub, T.sizeSubstitution.succ_sub,
      T.size.generic_sub_lift, T.size.sub_comp, T.size.lift_fst, ← T.size.sub_comp]

theorem inner_sub (e : T.univ.sub A (T.size.lift (C.comp C.fst δ)) = A') :
    T.univ.sub (T.univ.sub A T.size.inner) (T.size.lift δ) = A' :=
  (T.univ.sub_comp _ _ _).trans ((congrArg (T.univ.sub A)
    (T.size.lift_comp C.fst δ)).trans e)

theorem dia_at (e : T.univ.sub A (T.size.lift (C.comp C.fst δ)) = A') :
    T.univ.sub (T.dia A) δ =
      boundedExAt T.size T.small T.ex (T.size.sub (T.size.generic Γ) δ) A' :=
  T.sub_ex (T.product_sub (T.guardAt_sub δ) (T.inner_sub A e))

theorem drop_at (e : T.univ.sub A (T.size.lift (C.comp C.fst δ)) = A') :
    Pull δ (T.dropBound A) (boundedAtToExists T.size T.functions T.small T.ex
      (T.size.sub (T.size.generic Γ) δ) A') :=
  let i := T.size.sub (T.size.generic Γ) δ
  let R := T.guardAt i
  let D := T.productCode R A'
  let π := @C.fst _ (T.univ.el D)
  have ea := T.inner_sub A e
  have ed := T.product_sub (T.guardAt_sub δ) ea
  let l := T.univ.liftElAs _ _ _ ed
  have he : C.comp (T.innerBase A) l = C.comp (T.size.lift (C.comp C.fst δ)) π :=
    (C.assoc _ _ _).trans ((congrArg (C.comp T.size.inner)
      (T.univ.liftElAs_fst _ _ _ ed)).trans ((C.assoc _ _ _).symm.trans
        (congrArg (fun z ↦ C.comp z π) (T.size.lift_comp C.fst δ))))
  have hf := Pull.forget (T.guardAt_sub δ) ea (T := T)
  have hp := (Pull.fn (T.payloadMap A) (T.payloadBase A)).unComp
    (T.univ.liftElAs_fst _ _ _ ed) (hf.comp (Pull.fn _ π))
  have hk : C.tySub (C.tySub (T.univ.el (T.univ.sub A T.size.inner)) (T.payloadBase A)) l =
      C.tySub (T.univ.el A') π := by
    rw [C.tySub_comp, T.univ.liftElAs_fst, ← C.tySub_comp, Universe.decode ea]
  have hu := (hp.app (Pull.liftElVar ed) hk).castL (T.payloadTy A)
  have ho := Pull.ex_pairAt T.exTermSubstitution e he hu
  have eq := (T.univ.sub_comp (T.ex.code A) C.fst δ).trans (T.sub_ex e)
  Pull.ex_rec T.exTermSubstitution ed eq (ho.castL (T.outputTy A))


variable (R : T.univ.Code Γ) (D : T.univ.Code (C.ext Γ (T.univ.el R))) (σ : C.Sub Δ Γ)
    {Y : C.Ty Δ}

abbrev toArr (e : C.tySub (T.univ.el D) (C.lift σ (T.univ.el R)) = C.tySub Y C.fst) :=
  (congrArg (fun Z ↦ C.tySub Z σ) (T.small.el_pi R D)).trans
    ((T.products.pi_sub _ _ _).trans ((congrArg (T.products.pi _) e).trans
      (T.functionProducts.arr_eq _ _).symm))

theorem pi_abs (e : C.tySub (T.univ.el D) (C.lift σ (T.univ.el R)) = C.tySub Y C.fst)
    (b : C.Tm _ (C.tySub (T.univ.el D) (C.lift σ (T.univ.el R)))) :
    HEq (T.small.piAbsAt R D σ b) (T.functions.lam (C.castTm e b)) :=
  have k {X : C.Ty Δ} {U V : C.Ty (C.ext Δ X)}
      (h : U = V) (x : C.Tm _ U) : HEq (T.products.lam x) (T.products.lam (C.castTm h x)) :=
    match h with | rfl => HEq.rfl
  (C.castTm_heq _ _).trans ((C.castTm_heq _ _).trans
    ((k e b).trans (T.functionProducts.lam_eq _).symm))

theorem pi_app (e : C.tySub (T.univ.el D) (C.lift σ (T.univ.el R)) = C.tySub Y C.fst)
    (f : C.Tm Δ (C.tySub (T.univ.el (T.small.pi R D)) σ))
    (x : C.Tm Δ (C.tySub (T.univ.el R) σ)) :
    HEq (T.small.piAppAt R D σ f x) (T.functions.app (C.castTm (T.toArr R D σ e) f) x) :=
  let X := C.tySub (T.univ.el R) σ
  let g := C.castTm (T.toArr R D σ e) f
  let a := C.castTm (T.products.pi_sub _ _ σ)
    (C.castTm (congrArg (fun Z ↦ C.tySub Z σ) (T.small.el_pi R D)) f)
  have k {U V : C.Ty (C.ext Δ X)} (h : U = V)
      {u : C.Tm Δ (T.products.pi X U)} {v : C.Tm Δ (T.products.pi X V)} (p : HEq u v) :
      HEq (T.products.unlam u) (T.products.unlam v) :=
    match V, h, v, p with | _, rfl, _, HEq.rfl => HEq.rfl
  have p := k e (u := a) (v := T.products.lam (T.plug g))
    ((C.castTm_heq _ _).trans ((C.castTm_heq _ _).trans ((C.castTm_heq _ _).symm.trans
      ((heq_of_eq (T.functions.eta g).symm).trans (T.functionProducts.lam_eq _)))))
  have q := p.trans (heq_of_eq (T.products.beta _))
  have β := (T.functions.beta (T.plug g) x).symm.trans
    (heq_of_eq (congrArg (fun z ↦ T.functions.app z x) (T.functions.eta g)))
  (C.castTm_heq _ _).trans ((C.tmSub_heq e q (C.termSub x)).trans β)


end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
