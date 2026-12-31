import Solutions.LaarakkerOttenVanDenBerg2026.UnfoldingPull
import Solutions.LaarakkerOttenVanDenBerg2026.SigmaPath

/-! # Congruence of the new unfolding witness and computation of the comparison -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) (A : C.Ty (C.ext Γ (T.size.type Γ)))
    (f : C.Tm Γ (T.recStepTy A)) (x y : C.Tm Γ (T.sectionsTy A))
    (p : C.Tm Γ (T.eqTy A f x)) (q : C.Tm Γ (T.eqTy A f y))

abbrev secAt (σ : C.Sub Δ Γ) :=
  C.castTm (T.size.pi_sub T.products A σ) (C.tmSub x σ)

abbrev eqAt (σ : C.Sub Δ Γ) :=
  C.castTm (Pull.equation (T := T) (A := A) (σ := σ) rfl
    (show Pull σ f (T.stepAt A f σ) from (Pull.sub _ _).castR _)
    (show Pull σ x (T.secAt A x σ) from (Pull.sub _ _).castR _)) (C.tmSub p σ)

theorem rel_ty (σ : C.Sub Δ Γ) :
    C.tySub (T.compareTy A x y) σ =
      T.compareTy (C.tySub A (T.size.lift σ)) (T.secAt A x σ) (T.secAt A y σ) :=
  (T.size.pi_sub _ _ _).trans (congrArg (T.products.pi _) (Pull.point_ty (T := T)
    (σ := σ) (A := A) rfl ((Pull.sub x σ).castR _) ((Pull.sub y σ).castR _)))

theorem update_congr {u v : C.Tm Γ (T.compareTy A x y)} (h : Joined T u v) :
    Joined T (T.update A f x y p u) (T.update A f x y p v) := by
  let π := @C.fst Γ (T.compareTy A x y)
  let A' := C.tySub A (T.size.lift π)
  let d := T.update A' (T.stepAt A f π) (T.secAt A x π) (T.secAt A y π)
    (T.eqAt A f x p π) (C.castTm (T.rel_ty A x y π) C.snd)
  have he := Pull.equation (T := T) (A := A) (σ := π) rfl
    (show Pull π f (T.stepAt A f π) from (Pull.sub _ _).castR _)
    (show Pull π y (T.secAt A y π) from (Pull.sub _ _).castR _)
  have aux (w : C.Tm Γ (T.compareTy A x y)) :
      Pull (C.termSub w) (C.castTm he.symm d) (T.update A f x y p w) := by
    have e : C.tySub A' (T.size.lift (C.termSub w)) = A := by
      dsimp only [A']
      rw [C.tySub_comp, T.size.lift_comp, C.termSub_fst]
      exact (congrArg (C.tySub A) (show T.size.lift C.id = C.id from by
        apply T.size.hom_ext
        · rw [T.size.lift_fst, C.id_comp, C.comp_id]
        · rw [T.size.generic_sub_lift, T.size.sub_id])).trans (C.tySub_id _)
    have wk {M : C.Ty Γ} (z : C.Tm Γ M) :=
      (Pull.sub z π).unComp (C.termSub_fst w) (Pull.ident z)
    exact (Pull.update e ((wk f).castL _) ((wk x).castL _) ((wk y).castL _) ((wk p).castL _)
      ((Pull.varAt w).castL _)).castL he.symm
  exact h.through (aux u) (aux v)

abbrev compareStep : C.Tm Γ (T.recStepTy (T.pointPaths A x y)) :=
  T.products.lam (T.shiftPath (T.products.unlam f) (T.products.unlam p)
    (T.products.unlam q) (T.boundArrow A x y))

abbrev pointComparison := T.recursion.fix (T.pointPaths A x y) (T.compareStep A f x y p q)

theorem update_comparison :
    Joined T (T.update A f x y p (T.pointComparison A f x y p q)) q := by
  let e := T.pointComparison A f x y p q
  let d := T.startPath A f x y p e
  have he := T.products.unlam (T.recursion.beta _ (T.compareStep A f x y p q))
  unfold compareStep at he
  erw [T.products.beta, T.shift_beta, T.bound_beta] at he
  have hp := T.change_path d (show Joined T (T.products.unlam e)
    (T.concat d (InternalPath.symm T.identities T.identityElimination (T.products.unlam q))) from ⟨he⟩)
  apply T.pi_join
  unfold update
  erw [T.products.beta]
  exact hp.trans (T.square_cancel _ d)

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
