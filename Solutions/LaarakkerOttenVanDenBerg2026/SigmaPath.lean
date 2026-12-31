import Definitions.Def_LaarakkerOttenVanDenBerg2026_TheoryRevision2

/-! # Lifting paths through dependent sums -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ : C.Ctx}

namespace DependentSums
variable (S : DependentSums C)

theorem pair_congr {X X' : C.Ty Γ} {Y : C.Ty (C.ext Γ X)} {Y' : C.Ty (C.ext Γ X')}
    (hx : X = X') (hy : C.tySub Y (C.castExt hx.symm) = Y')
    {a : C.Tm Γ X} {a' : C.Tm Γ X'}
    {b : C.Tm Γ (C.tySub Y (C.termSub a))} {b' : C.Tm Γ (C.tySub Y' (C.termSub a'))}
    (ha : HEq a a') (hb : HEq b b') : HEq (S.pair a b) (S.pair a' b') := by
  cases hx
  simp only [CwF.castExt, C.tySub_id] at hy
  cases hy
  cases ha
  cases hb
  rfl

variable (X : C.Ty Γ) (Y : C.Ty (C.ext Γ X))

abbrev base : C.Sub (C.ext (C.ext Γ X) Y) Γ := C.comp C.fst C.fst

def first : C.Tm (C.ext (C.ext Γ X) Y) (C.tySub X (base X Y)) :=
  C.castTm (C.tySub_comp X C.fst C.fst) (C.tmSub C.snd C.fst)

theorem split_base_id : C.pair (base X Y) (first X Y) = C.fst :=
  (C.pair_unique _ _ _ rfl (C.castTm_heq _ _).symm).symm

theorem second_type :
    C.tySub (C.tySub Y (C.lift (base X Y) X)) (C.termSub (first X Y)) =
      C.tySub Y C.fst := by
  rw [C.tySub_comp, C.lift_termSub, split_base_id]

def genericPair : C.Tm (C.ext (C.ext Γ X) Y) (C.tySub (S.sigma X Y) (base X Y)) :=
  C.castTm (S.sigma_sub X Y _).symm
    (S.pair (first X Y) (C.castTm (second_type X Y).symm C.snd))

end DependentSums


namespace DependentSums
variable (S : DependentSums C) (SS : DependentSumSubstitution S)

theorem second_natural {X : C.Ty Γ} {Y : C.Ty (C.ext Γ X)} (a : C.Tm Γ X)
    (σ : C.Sub Δ Γ) :
    C.tySub (C.tySub Y (C.termSub a)) σ =
      C.tySub (C.tySub Y (C.lift σ X)) (C.termSub (C.tmSub a σ)) := by
  rw [C.tySub_comp, C.tySub_comp, C.lift_termSub]
  apply congrArg (C.tySub Y)
  apply C.pair_unique
  · rw [← C.assoc, C.termSub_fst, C.id_comp]
  · exact (C.tmSub_comp C.snd (C.termSub a) σ).symm.trans
      (C.tmSub_heq (C.tySub_fst_termSub _ _) (C.termSub_snd a) σ)

variable {X : C.Ty Γ} {Y : C.Ty (C.ext Γ X)} (a : C.Tm Γ X)
    (b : C.Tm Γ (C.tySub Y (C.termSub a)))

abbrev both : C.Sub Γ (C.ext (C.ext Γ X) Y) := C.pair (C.termSub a) b

theorem base_both : C.comp (base X Y) (both a b) = C.id := by
  rw [base, C.assoc, both, C.pair_fst, C.termSub_fst]

theorem first_both : HEq (C.tmSub (first X Y) (both a b)) a := by
  have he := C.tmSub_comp C.snd C.fst (both a b)
  rw [both, C.pair_fst] at he
  exact (C.tmSub_heq (C.tySub_comp X C.fst (@C.fst _ Y)).symm
    (C.castTm_heq _ _) _).trans (he.trans (C.termSub_snd a))

include SS in
theorem genericPair_at : HEq (C.tmSub (S.genericPair X Y) (both a b)) (S.pair a b) := by
  let u := first X Y
  let v := C.castTm (second_type X Y).symm C.snd
  let σ := both a b
  have hu : C.tySub (C.tySub X (base X Y)) σ = X := by
    rw [C.tySub_comp, base_both, C.tySub_id]
  have hv := second_natural (Y := C.tySub Y (C.lift (base X Y) X)) u σ
  have he := SS.pair_sub u v σ (C.castTm hv (C.tmSub v σ)) (C.castTm_heq _ _).symm
  refine (C.tmSub_heq (S.sigma_sub X Y (base X Y)) (C.castTm_heq _ _) σ).trans
    (he.trans (S.pair_congr hu ?_ (first_both a b) ?_))
  · rw [C.tySub_comp, C.tySub_comp, ← C.assoc,
      C.lift_section _ _ (base_both a b) X hu, C.tySub_id]
  · exact (C.castTm_heq _ _).trans
      ((C.tmSub_heq (second_type X Y) (C.castTm_heq _ _) σ).trans (C.pair_snd _ _))
end DependentSums


namespace CoreTheory
open DependentSums
variable (T : CoreTheory C) {X : C.Ty Γ} {Y : C.Ty (C.ext Γ X)}
    (z : C.Tm Γ (T.sums.sigma X Y))

def pathToPair : C.Ty (C.ext (C.ext Γ X) Y) :=
  T.identities.id (C.tySub (T.sums.sigma X Y) (DependentSums.base X Y))
    (C.tmSub z (DependentSums.base X Y)) (T.sums.genericPair X Y)

def pathFiber (a : C.Tm Γ X) := C.tySub (T.pathToPair z) (C.lift (C.termSub a) Y)

theorem pathFiber_at (a : C.Tm Γ X) (b : C.Tm Γ (C.tySub Y (C.termSub a))) :
    C.tySub (T.pathFiber z a) (C.termSub b) =
      T.identities.id (T.sums.sigma X Y) z (T.sums.pair a b) := by
  have he := C.tmSub_comp z (DependentSums.base X Y) (both a b)
  rw [base_both] at he
  rw [pathFiber, C.tySub_comp, C.lift_termSub, pathToPair, T.identities.id_sub]
  exact T.identities.id_congr
    ((C.tySub_comp _ _ _).trans ((congrArg (C.tySub _) (base_both a b)).trans (C.tySub_id _)))
    (he.trans (C.tmSub_id z)) (T.sums.genericPair_at T.sumSubstitution a b)

theorem fiber_at_snd : C.tySub (T.pathFiber z (T.sums.fst z)) (C.termSub (T.sums.snd z)) =
    T.identities.id _ z z := by
  rw [T.pathFiber_at, T.sums.eta]

/-- Lift a path from the first projection of z. The resulting section
includes both the new second component and a path to the new pair. -/
def liftFirst {a : C.Tm Γ X} (p : C.Tm Γ (T.identities.id X (T.sums.fst z) a)) :
    C.Tm Γ (T.sums.sigma (C.tySub Y (C.termSub a)) (T.pathFiber z a)) :=
  C.castTm (T.sums.sigma_sub Y (T.pathToPair z) (C.termSub a))
    (InternalPath.transport T.identities T.identityElimination
      (T.sums.sigma Y (T.pathToPair z)) p
      (C.castTm (T.sums.sigma_sub Y (T.pathToPair z) (C.termSub (T.sums.fst z))).symm
        (T.sums.pair (T.sums.snd z) (C.castTm (T.fiber_at_snd z).symm (T.identities.refl z)))))

/-- Once the transported component agrees with the target component, the
two dependent pairs are connected. This uses no identity reflection. -/
def pairPath (w : C.Tm Γ (T.sums.sigma X Y))
    (p : C.Tm Γ (T.identities.id X (T.sums.fst z) (T.sums.fst w)))
    (q : C.Tm Γ (T.identities.id (C.tySub Y (C.termSub (T.sums.fst w)))
      (T.sums.fst (T.liftFirst z p)) (T.sums.snd w))) :
    C.Tm Γ (T.identities.id _ z w) :=
  C.castTm ((T.pathFiber_at z (T.sums.fst w) (T.sums.snd w)).trans
    (congrArg (T.identities.id _ z) (T.sums.eta w)))
    (InternalPath.transport T.identities T.identityElimination (T.pathFiber z (T.sums.fst w))
      q (T.sums.snd (T.liftFirst z p)))

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
