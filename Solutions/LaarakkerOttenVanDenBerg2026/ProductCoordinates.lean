import Solutions.LaarakkerOttenVanDenBerg2026.ExistentialLaws
import Solutions.LaarakkerOttenVanDenBerg2026.SumContext

/-! # Coordinates of a small binary product over an arbitrary substitution -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) (R A : T.univ.Code Γ)
abbrev productCode := T.small.sigma R (T.univ.sub A C.fst)
abbrev productTy := T.univ.el (T.productCode R A)

theorem product_sub {R A : T.univ.Code Γ} {R' A' : T.univ.Code Δ}
    (er : T.univ.sub R σ = R') (ea : T.univ.sub A σ = A') :
    T.univ.sub (T.productCode R A) σ = T.productCode R' A' := by
  unfold productCode
  rw [T.small.sigma_sub_as T.smallSubstitution _ _ _ _ er, T.univ.sub_comp,
    T.univ.liftElAs_fst, ← T.univ.sub_comp, ea]

theorem product_decode (σ : C.Sub Δ Γ) :
    C.tySub (T.productTy R A) σ =
      T.sums.sigma (C.tySub (T.univ.el R) σ) (C.tySub (C.tySub (T.univ.el A) σ) C.fst) := by
  unfold productTy productCode
  erw [T.small.el_sigma, T.sums.sigma_sub, ← T.univ.el_sub, C.tySub_comp, C.lift_fst, C.tySub_comp]

def left (σ : C.Sub Δ Γ) (p : C.Tm Δ (C.tySub (T.productTy R A) σ)) :=
  T.sums.fst (C.castTm (T.product_decode R A σ) p)

def right (σ : C.Sub Δ Γ) (p : C.Tm Δ (C.tySub (T.productTy R A) σ)) :=
  C.castTm (C.tySub_fst_termSub _ _) (T.sums.snd (C.castTm (T.product_decode R A σ) p))

theorem second_eq (σ : C.Sub Δ Γ) (r : C.Tm Δ (C.tySub (T.univ.el R) σ)) :
    C.tySub (T.univ.el (T.univ.sub A C.fst)) (C.pair σ r) = C.tySub (T.univ.el A) σ := by
  erw [← T.univ.el_sub, C.tySub_fst_pair]

def coords (σ : C.Sub Δ Γ) (r : C.Tm Δ (C.tySub (T.univ.el R) σ))
    (x : C.Tm Δ (C.tySub (T.univ.el A) σ)) :=
  T.small.sigmaPairAt R (T.univ.sub A C.fst) σ r (C.castTm (T.second_eq R A σ r).symm x)

end CoreTheory

namespace DependentSums
variable {S : DependentSums C} {X Y : C.Ty Γ} {D D' : C.Ty (C.ext Γ X)}

theorem component_cast (e : D = D') (p : C.Tm Γ (S.sigma X D)) :
    S.fst (C.castTm (congrArg (S.sigma X) e) p) = S.fst p ∧
    HEq (S.snd (C.castTm (congrArg (S.sigma X) e) p)) (S.snd p) := by
  cases e; exact ⟨rfl, HEq.rfl⟩

theorem pair_ext {p q : C.Tm Γ (S.sigma X D)}
    (e : S.fst p = S.fst q) (h : HEq (S.snd p) (S.snd q)) : p = q := by
  have aux {a b : C.Tm Γ X} {u : C.Tm Γ (C.tySub D (C.termSub a))}
      {v : C.Tm Γ (C.tySub D (C.termSub b))} (ha : a = b) (hu : HEq u v) :
      S.pair a u = S.pair b v := by
    subst b; cases hu; rfl
  exact (S.eta p).symm.trans ((aux e h).trans (S.eta q))

end DependentSums

namespace CoreTheory
variable (T : CoreTheory C) (R A : T.univ.Code Γ)

theorem decode_coords (σ : C.Sub Δ Γ) (r : C.Tm Δ (C.tySub (T.univ.el R) σ))
    (x : C.Tm Δ (C.tySub (T.univ.el A) σ)) :
    T.left R A σ (T.coords R A σ r x) = r ∧ T.right R A σ (T.coords R A σ r x) = x := by
  let B := T.univ.sub A (@C.fst Γ (T.univ.el R))
  let y := C.castTm (T.second_eq R A σ r).symm x
  let b := C.castTm (DependentSums.second_ty _ (T.univ.el B) σ r).symm y
  have e : C.tySub (T.univ.el B) (C.lift σ (T.univ.el R)) =
      C.tySub (C.tySub (T.univ.el A) σ) C.fst := by
    dsimp only [B]
    erw [← T.univ.el_sub, C.tySub_comp, C.lift_fst, C.tySub_comp]
  let p := T.sums.pair r b
  have hp : C.castTm (T.product_decode R A σ) (T.coords R A σ r x) =
      C.castTm (congrArg (T.sums.sigma _) e) p :=
    eq_of_heq ((C.castTm_heq _ _).trans ((C.castTm_heq _ _).trans
      ((C.castTm_heq _ _).trans (C.castTm_heq _ _).symm)))
  obtain ⟨h, k⟩ := DependentSums.component_cast e p
  unfold left right
  have aux {X : C.Ty Δ} {D : C.Ty (C.ext Δ X)}
      {u v : C.Tm Δ (T.sums.sigma X D)} (e : u = v) : HEq (T.sums.snd u) (T.sums.snd v) := by
    cases e; rfl
  exact ⟨(congrArg T.sums.fst hp).trans (h.trans (T.sums.fst_pair _ _)),
    eq_of_heq ((C.castTm_heq _ _).trans ((aux hp).trans
      (k.trans ((T.sums.snd_pair _ _).trans ((C.castTm_heq _ _).trans (C.castTm_heq _ _))))))⟩

theorem coords_eta (σ : C.Sub Δ Γ) (p : C.Tm Δ (C.tySub (T.productTy R A) σ)) :
    T.coords R A σ (T.left R A σ p) (T.right R A σ p) = p := by
  obtain ⟨e, h⟩ := T.decode_coords R A σ (T.left R A σ p) (T.right R A σ p)
  unfold left at e
  unfold right at h
  have k := DependentSums.pair_ext e
    ((C.castTm_heq _ _).symm.trans ((heq_of_eq h).trans (C.castTm_heq _ _)))
  exact eq_of_heq ((C.castTm_heq _ _).symm.trans ((heq_of_eq k).trans (C.castTm_heq _ _)))

end CoreTheory

namespace Pull
variable {Λ : C.Ctx} {τ : C.Sub Θ Δ} {ρ : C.Sub Θ Λ}
    {R A : T.univ.Code Γ} {R' A' : T.univ.Code Λ}
    {p : C.Tm Δ (C.tySub (T.productTy R A) σ)}
    {p' : C.Tm Θ (C.tySub (T.productTy R' A') ρ)}

theorem coordinates (h : Pull τ p p')
    (er : C.tySub (C.tySub (T.univ.el R) σ) τ = C.tySub (T.univ.el R') ρ)
    (ea : C.tySub (C.tySub (T.univ.el A) σ) τ = C.tySub (T.univ.el A') ρ) :
    Pull τ (T.left R A σ p) (T.left R' A' ρ p') ∧
    Pull τ (T.right R A σ p) (T.right R' A' ρ p') := by
  obtain ⟨hl, hr⟩ := DependentSums.projections T.sumSubstitution
    ((h.castL (T.product_decode _ _ _)).castR (T.product_decode _ _ _)) er (lifted er ea)
  exact ⟨hl, ea, (C.tmSub_heq (C.tySub_fst_termSub _ _).symm (C.castTm_heq _ _) τ).trans
    (hr.trans (C.castTm_heq _ _).symm)⟩

theorem coords {r : C.Tm Δ (C.tySub (T.univ.el R) σ)} {r' : C.Tm Θ (C.tySub (T.univ.el R') ρ)}
    {x : C.Tm Δ (C.tySub (T.univ.el A) σ)} {x' : C.Tm Θ (C.tySub (T.univ.el A') ρ)}
    (e : C.tySub (C.tySub (T.productTy R A) σ) τ = C.tySub (T.productTy R' A') ρ)
    (hr : Pull τ r r') (hx : Pull τ x x') :
    Pull τ (T.coords R A σ r x) (T.coords R' A' ρ r' x') := by
  let z := T.coords R A σ r x
  let q := C.castTm e (C.tmSub z τ)
  have hq : Pull τ z q := (sub _ _).castR _
  obtain ⟨l, k⟩ := coordinates hq hr.ty hx.ty
  dsimp only [z] at l k
  rw [(T.decode_coords _ _ _ _ _).1] at l
  rw [(T.decode_coords _ _ _ _ _).2] at k
  rw [hr.unique l, hx.unique k, T.coords_eta]
  exact hq

end Pull
end LaarakkerOttenVanDenBerg2026.V2.Theory
