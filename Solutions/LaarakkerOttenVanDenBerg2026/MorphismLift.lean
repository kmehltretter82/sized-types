import Solutions.LaarakkerOttenVanDenBerg2026.WildAction

/-! # Lifting a specified arrow action to sigma types of morphisms -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace ArrowLifting
variable (T : CoreTheory C) {H K X Y : C.Ty Γ}

theorem certify (u : Arr T H X) (v : Arr T K Y) (a : Arr T X Y) (l : Arr T H K)
    (e : T.functions.app (T.functions.sub v C.fst)
      (T.functions.app (T.functions.sub l C.fst) C.snd) =
        T.functions.app (T.functions.sub a C.fst)
          (T.functions.app (T.functions.sub u C.fst) C.snd)) :
    Nonempty (C.Tm Γ (liftType T H K X Y u v a)) := by
  let L := T.functions.arr H K
  let p := @C.fst Γ L
  let τ := C.termSub l
  have eh := C.tySub_fst_termSub H l
  have ek := C.tySub_fst_termSub K l
  have ex := C.tySub_fst_termSub X l
  have ey := C.tySub_fst_termSub Y l
  have h {A B : C.Ty Γ} (f : Arr T A B) : Pull τ (T.functions.sub f p) f :=
    (Pull.fn _ _).unComp (C.termSub_fst _) (Pull.ident _)
  have hl := (Pull.varAt l).castL (T.functions.arr_sub _ _ _)
  have left := ((h v).liftFn eh).app
    ((hl.liftFn eh).app (Pull.liftVar eh) (Pull.lifted eh ek)) (Pull.lifted eh ey)
  have right := ((h a).liftFn eh).app
    (((h u).liftFn eh).app (Pull.liftVar eh) (Pull.lifted eh ex)) (Pull.lifted eh ey)
  refine ⟨T.sums.pair l (C.castTm
    ((T.products.pi_sub_as _ _ _ _ eh).trans
      (congrArg (T.products.pi H) (Pull.idTy T.identities left right))).symm
    (T.products.lam ?_))⟩
  rw [e]
  exact T.identities.refl _

theorem projection_at {B : C.Ty (C.ext Γ X)} (σ : C.Sub Δ Γ)
    (z : C.Tm Δ (C.tySub (T.sums.sigma X B) σ)) :
    T.functions.app (T.functions.sub (firstProjection T X B) σ) z =
      T.sums.fst (C.castTm (T.sums.sigma_sub X B σ) z) := by
  let π := @C.fst Γ (T.sums.sigma X B)
  have h := ((Pull.var σ z).castL (T.sums.sigma_sub X B π)).castR (T.sums.sigma_sub X B σ)
  have ex := C.tySub_fst_pair _ X σ z
  have eb : C.tySub (C.tySub B (C.lift π X)) (C.liftAs (C.pair σ z) _ _ ex) =
      C.tySub B (C.lift σ X) := by
    rw [C.tySub_comp, C.lift_triangle X (C.pair_fst σ z)]
  exact (Pull.evalSub T.functions _ z).unique
    (DependentSums.projections T.sumSubstitution h ex eb).1

theorem lift {D : C.Ty (C.ext Γ X)} {E : C.Ty (C.ext Γ Y)} (a : Arr T X Y)
    (h : ∀ {Δ : C.Ctx} (σ : C.Sub Δ Γ) (x : C.Tm Δ (C.tySub X σ)),
      Nonempty (C.Tm Δ (C.tySub D (C.pair σ x))) →
      Nonempty (C.Tm Δ (C.tySub E (C.pair σ (T.functions.app (T.functions.sub a σ) x))))) :
    Nonempty (C.Tm Γ (liftType T _ _ _ _
      (firstProjection T X D) (firstProjection T Y E) a)) := by
  let π := @C.fst Γ (T.sums.sigma X D)
  let z := C.castTm (T.sums.sigma_sub X D π) C.snd
  let x := T.sums.fst z
  let y := T.functions.app (T.functions.sub a π) x
  obtain ⟨p⟩ := h π x ⟨C.castTm (DependentSums.second_ty X D π x) (T.sums.snd z)⟩
  let w := T.sums.pair y (C.castTm (DependentSums.second_ty Y E π y).symm p)
  let l := T.functions.lam (C.castTm (T.sums.sigma_sub Y E π).symm w)
  apply certify T _ _ _ l
  dsimp only [l]
  rw [T.functions.generic_beta, projection_at T, projection_at T]
  have hw : C.castTm (T.sums.sigma_sub Y E π)
      (C.castTm (T.sums.sigma_sub Y E π).symm w) = w :=
    eq_of_heq ((C.castTm_heq _ _).trans (C.castTm_heq _ _))
  rw [hw]
  exact T.sums.fst_pair _ _

end ArrowLifting
end LaarakkerOttenVanDenBerg2026.V2.Theory
