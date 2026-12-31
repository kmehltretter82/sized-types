import Solutions.LaarakkerOttenVanDenBerg2026.SolutionPaths

/-! # Lemma 1, contractibility including the unfolding proof -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) (A : C.Ty (C.ext Γ (T.size.type Γ)))
    (f : C.Tm Γ (T.recStepTy A))

theorem solution_path (z w : C.Tm Γ (T.Solutions A f)) : Joined T z w := by
  let x := T.sums.fst z
  let y := T.sums.fst w
  let p := T.equation A f z
  let q := T.equation A f w
  let e := T.pointComparison A f x y p q
  let r := T.funext.funextApply (f := x) (g := y) e
  have he := T.pointwise_funext x y e
  have hp := (T.update_congr A f x y p he).trans (T.update_comparison A f x y p q)
  have hk := hp.cast (T.size.equations_at T.products T.functions T.sizeSubstitution A f y).symm
  have hq : T.inFiber A f y q = T.sums.snd w :=
    eq_of_heq ((C.castTm_heq _ _).trans (C.castTm_heq _ _))
  have hs := T.pair_congr_right (D := T.eqs A f) y (hk.trans (Joined.of_eq hq))
  exact (T.updated_pair A f z y r).trans (hs.trans (Joined.of_eq (T.sums.eta w)))

theorem lemma_1 : Nonempty (C.Tm Γ (contractible T.products T.sums T.identities
    (T.size.fixedPointSolutions T.products T.functions T.sums T.sizeSubstitution A f))) :=
  T.contractible_of_paths A f fun D g z w ↦ T.solution_path D g z w

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
