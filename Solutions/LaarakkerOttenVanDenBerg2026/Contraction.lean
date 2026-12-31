import Solutions.LaarakkerOttenVanDenBerg2026.FixedPoint

/-! # Reduction of the internal contraction to paths between sections -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx}

namespace SizeRules
variable {U : Universe C} {I : IdentityTypes C} (Z : SizeRules C U I)

theorem lift_comp (σ : C.Sub Δ Γ) (τ : C.Sub Θ Δ) :
    C.comp (Z.lift σ) (Z.lift τ) = Z.lift (C.comp σ τ) := by
  apply Z.hom_ext
  · rw [← C.assoc, Z.lift_fst, C.assoc, Z.lift_fst, Z.lift_fst, C.assoc]
  · rw [← Z.sub_comp, Z.generic_sub_lift, Z.generic_sub_lift, Z.generic_sub_lift]

end SizeRules

namespace DependentSums
variable (S : DependentSums C)

theorem sigma_sub_as (A : C.Ty Γ) (B : C.Ty (C.ext Γ A))
    (σ : C.Sub Δ Γ) (A' : C.Ty Δ) (h : C.tySub A σ = A') :
    C.tySub (S.sigma A B) σ = S.sigma A' (C.tySub B (C.liftAs σ A A' h)) := by
  subst A'
  exact S.sigma_sub A B σ

end DependentSums

namespace CoreTheory
variable (T : CoreTheory C) (A : C.Ty (C.ext Γ (T.size.type Γ)))
    (f : C.Tm Γ (T.products.pi (T.size.type Γ)
      (T.functions.arr (T.size.bounded T.products T.functions A) A)))

abbrev stepAt (σ : C.Sub Δ Γ) :=
  C.castTm (T.size.step_sub T.products T.functions T.sizeSubstitution A σ) (C.tmSub f σ)

theorem solutions_sub (σ : C.Sub Δ Γ) :
    C.tySub (T.Solutions A f) σ =
      T.Solutions (C.tySub A (T.size.lift σ)) (T.stepAt A f σ) := by
  let X := T.products.pi (T.size.type Γ) A
  let Y := T.products.pi (T.size.type Δ) (C.tySub A (T.size.lift σ))
  have h : C.tySub X σ = Y := T.size.pi_sub T.products A σ
  let τ := C.liftAs σ X Y h
  have hx : C.tySub (C.tySub A (T.size.lift (@C.fst Γ X))) (T.size.lift τ) =
      C.tySub (C.tySub A (T.size.lift σ)) (T.size.lift (@C.fst Δ Y)) := by
    rw [C.tySub_comp, C.tySub_comp, T.size.lift_comp, T.size.lift_comp, C.liftAs_fst]
  unfold Solutions SizeRules.fixedPointSolutions
  rw [T.sums.sigma_sub_as _ _ σ Y h]
  refine congrArg (T.sums.sigma Y) (T.size.equation_subst T.products T.functions
    T.sizeSubstitution τ hx ?_ ?_)
  · have e := C.tmSub_comp f C.fst τ
    rw [C.liftAs_fst] at e
    exact (C.tmSub_heq (T.size.step_sub T.products T.functions T.sizeSubstitution
      A (@C.fst Γ X)).symm (C.castTm_heq _ _) τ).trans (e.trans
      ((C.tmSub_comp f σ C.fst).symm.trans
        ((C.tmSub_heq (T.size.step_sub T.products T.functions T.sizeSubstitution A σ)
          (C.castTm_heq _ _).symm C.fst).trans (C.castTm_heq _ _).symm)))
  · exact (C.tmSub_heq (T.size.pi_sub T.products A (@C.fst Γ X)).symm
      (C.castTm_heq _ _) τ).trans
      ((C.liftAs_snd σ X Y h).trans (C.castTm_heq _ _).symm)

theorem contractible_at {X : C.Ty Γ} (x : C.Tm Γ X) :
    C.tySub (T.products.pi (C.tySub X C.fst)
      (T.identities.id (C.tySub (C.tySub X C.fst) C.fst)
        (C.tmSub C.snd C.fst) C.snd)) (C.termSub x) =
    T.products.pi X (T.identities.basedPath x) := by
  let σ := C.termSub x
  have h : C.tySub (C.tySub X C.fst) σ = X := C.tySub_fst_termSub _ _
  let τ := C.liftAs σ (C.tySub X C.fst) X h
  have ht : C.tySub (C.tySub (C.tySub X C.fst) C.fst) τ = C.tySub X C.fst := by
    rw [C.tySub_comp, C.liftAs_fst, ← C.tySub_comp, h]
  have e := C.tmSub_comp C.snd C.fst τ
  rw [C.liftAs_fst] at e
  rw [T.products.pi_sub_as _ _ _ X h, T.identities.id_sub]
  exact congrArg (T.products.pi X) (T.identities.id_congr ht
    (e.trans ((C.tmSub_comp C.snd σ C.fst).symm.trans
      (C.tmSub_heq h (C.termSub_snd x) C.fst))) (C.liftAs_snd _ _ _ _))

/-- A path between arbitrary solutions in each context gives the full
internal contraction, by using the generic solution as second endpoint. -/
theorem contractible_of_paths
    (paths : ∀ {Ξ : C.Ctx} (D : C.Ty (C.ext Ξ (T.size.type Ξ)))
      (g : C.Tm Ξ (T.products.pi (T.size.type Ξ)
        (T.functions.arr (T.size.bounded T.products T.functions D) D)))
      (x y : C.Tm Ξ (T.Solutions D g)),
      Nonempty (C.Tm Ξ (T.identities.id (T.Solutions D g) x y))) :
    Nonempty (C.Tm Γ (contractible T.products T.sums T.identities (T.Solutions A f))) := by
  let c := T.center A f
  let σ := @C.fst Γ (T.Solutions A f)
  have he := T.solutions_sub A f σ
  obtain ⟨p⟩ := paths _ (T.stepAt A f σ) (C.castTm he (C.tmSub c σ)) (C.castTm he C.snd)
  let q : C.Tm _ (T.identities.basedPath c) :=
    C.castTm (T.identities.id_congr he (C.castTm_heq _ _).symm (C.castTm_heq _ _).symm).symm p
  exact ⟨T.sums.pair c (C.castTm (T.contractible_at c).symm (T.products.lam q))⟩

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
