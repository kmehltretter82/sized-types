import Solutions.LaarakkerOttenVanDenBerg2026.ConstantAction

/-! # Proposition 10, the prescribed action on underlying arrows -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) {A B D : T.Family Γ} {A' B' : T.Family Δ}

theorem ex_hom_sub (ea : T.univ.sub A (T.size.lift σ) = A')
    (eb : T.univ.sub B (T.size.lift σ) = B') :
    C.tySub (T.hom (T.ex.code A) (T.ex.code B)) σ = T.hom (T.ex.code A') (T.ex.code B') :=
  arrTy T (Pull.exTy T.exSubstitution ea) (Pull.exTy T.exSubstitution eb)

theorem exists_unary (ea : T.univ.sub A (T.size.lift σ) = A')
    (eb : T.univ.sub B (T.size.lift σ) = B') :
    Unary T σ (existsArrowAction T A B)
      (fun f : C.Tm Δ (T.shom A' B') ↦ T.exMap f) := by
  intro v hv f
  let e := T.shom_sub ea eb
  let π := @C.fst Γ (T.shom A B)
  let δ := extend σ e f
  have ea' := family_triangle (ρ := π) (δ := δ) (C.pair_fst _ _) ea
  have eb' := family_triangle (ρ := π) (δ := δ) (C.pair_fst _ _) eb
  have hf := (newest e f).castL (Sized.homType_sub _ _ _ T.smallSubstitution T.allSubstitution A B π)
  have he := Pull.ex_map T.exTermSubstitution ea' eb' (hf.evalSize ea' eb')
  exact (hv.beta e (T.ex_hom_sub ea eb) f).ofCastL.unique he

theorem exMap_comp (g : C.Tm Γ (T.shom B D)) (f : C.Tm Γ (T.shom A B)) :
    Joined T (T.exMap (T.scomp g f)) (T.functions.compose (T.exMap g) (T.exMap f)) := by
  unfold exMap atSize scomp Sized.compose
  rw [Sized.eval_ofAt]
  exact T.exists_comp _ _ _ _ _

theorem family_id (A : T.Family Γ) : T.univ.sub A (T.size.lift C.id) = A := by
  have e : T.size.lift (@C.id Γ) = C.id := by
    apply T.size.hom_ext
    · rw [T.size.lift_fst, C.id_comp, C.comp_id]
    · rw [T.size.generic_sub_lift, T.size.sub_id]
  rw [e, T.univ.sub_id]

theorem exists_laws : T.ExistsArrowLaws := by
  constructor
  · intro Γ A
    unfold existsIdentityType identityType
    rw [(T.exists_unary (T.family_id A) (T.family_id A)).atId]
    unfold exMap atSize Sized.identity
    rw [Sized.eval_ofAt]
    exact T.exists_identity _
  · intro Γ A B D
    apply compose_law
    let σ := twice (T.shom B D) (T.shom A B)
    have h (X Y : T.Family Γ) := Sized.homType_sub T.size T.small T.all
      T.smallSubstitution T.allSubstitution X Y σ
    have e (X : T.Family Γ) := Pull.exTy T.exSubstitution (σ := σ) (A := X) rfl
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, h A B, h B D, h A D,
      arrTy T (e A) (e B), arrTy T (e B) (e D), arrTy T (e A) (e D),
      T.exists_unary rfl rfl, T.exists_unary rfl rfl, T.exists_unary rfl rfl,
      sized_binary rfl rfl rfl, function_binary T (e A) (e B) (e D),
      fun g f ↦ T.exMap_comp g f⟩

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
