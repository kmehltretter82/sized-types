import Solutions.LaarakkerOttenVanDenBerg2026.Composition

/-! # Lemma 8, the prescribed action on underlying arrows -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) {A B D : T.univ.Code Γ} {A' B' : T.univ.Code Δ}

theorem constant_unary (ea : T.univ.sub A σ = A') (eb : T.univ.sub B σ = B') :
    Unary T σ (constantArrowAction T A B)
      (fun f : C.Tm Δ (T.hom A' B') ↦ T.constantMap f) := by
  intro v hv f
  let e := T.hom_sub ea eb
  let π := @C.fst Γ (T.hom A B)
  let δ := extend σ e f
  have ea' := family_triangle (T := T) (ρ := π) (δ := δ) (C.pair_fst _ _)
    ((T.weaken_size A σ).trans (congrArg (fun z ↦ T.univ.sub z (@C.fst Δ (T.size.type Δ))) ea))
  have eb' := family_triangle (T := T) (ρ := π) (δ := δ) (C.pair_fst _ _)
    ((T.weaken_size B σ).trans (congrArg (fun z ↦ T.univ.sub z (@C.fst Δ (T.size.type Δ))) eb))
  rw [T.weaken_size A π] at ea'
  rw [T.weaken_size B π] at eb'
  have hf := (newest e f).castL (SmallHom.type_sub T.univ T.functions A B π)
  have he := (Pull.small _ C.fst).unComp (T.size.lift_fst δ) (hf.comp (Pull.small f C.fst))
  have h := Pull.absorb (T := T) ea' eb' he
  have et (X : T.univ.Code Γ) (Y : T.univ.Code Δ) (hx : T.univ.sub X σ = Y) :
      T.univ.sub (T.univ.sub X C.fst) (T.size.lift σ) = T.univ.sub Y C.fst :=
    (T.weaken_size X σ).trans (congrArg (fun z ↦ T.univ.sub z C.fst) hx)
  exact (hv.beta e (T.shom_sub (et _ _ ea) (et _ _ eb)) f).ofCastL.unique h

theorem constant_composition (g : C.Tm Γ (T.hom B D)) (f : C.Tm Γ (T.hom A B)) :
    T.constantMap (T.functions.compose g f) = T.scomp (T.constantMap g) (T.constantMap f) := by
  unfold constantMap scomp Sized.compose absorb
  rw [Sized.eval_ofAt, Sized.eval_ofAt]
  exact congrArg (Sized.ofAt _ _ _ _ T.functionProducts)
    ((Pull.small _ _).unique ((Pull.small g _).compose (Pull.small f _)
      (T.univ.el_sub _ _) (T.univ.el_sub _ _) (T.univ.el_sub _ _)))

theorem constant_laws : T.ConstantArrowLaws := by
  constructor
  · intro Γ A
    unfold constantIdentityType identityType
    rw [(T.constant_unary (T.univ.sub_id A) (T.univ.sub_id A)).atId]
    have he := (Pull.small (U := T.univ) (X := A) (Y := A)
      (T.functions.identity (T.univ.el A)) (@C.fst Γ (T.size.type Γ))).unique
      (Pull.identity _ (T.univ.el_sub _ _))
    unfold constantMap
    rw [he]
    exact ⟨T.identities.refl _⟩
  · intro Γ A B D
    apply compose_law
    let σ := twice (T.hom B D) (T.hom A B)
    have h (X Y : T.univ.Code Γ) := T.shom_sub (T.weaken_size X σ) (T.weaken_size Y σ)
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, SmallHom.type_sub _ _ A B σ,
      SmallHom.type_sub _ _ B D σ, SmallHom.type_sub _ _ A D σ, h A B, h B D, h A D,
      T.constant_unary rfl rfl, T.constant_unary rfl rfl, T.constant_unary rfl rfl,
      function_binary T (T.univ.el_sub A σ) (T.univ.el_sub B σ) (T.univ.el_sub D σ),
      sized_binary (T.weaken_size A σ) (T.weaken_size B σ) (T.weaken_size D σ),
      fun g f ↦ Joined.of_eq (T.constant_composition g f)⟩

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
