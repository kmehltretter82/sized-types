import Solutions.LaarakkerOttenVanDenBerg2026.UnfoldingCongruence

/-! # The commuting square gives a path of complete fixed points -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}
open DependentSums InternalPath
namespace CoreTheory
variable (T : CoreTheory C) {X : C.Ty Γ} {D : C.Ty (C.ext Γ X)}
    (z : C.Tm Γ (T.sums.sigma X D))

theorem pair_congr_right (x : C.Tm Γ X) {p q : C.Tm Γ (C.tySub D (C.termSub x))}
    (h : Joined T p q) : Joined T (T.sums.pair x p) (T.sums.pair x q) := by
  let δ := C.lift (C.termSub x) D
  have e : C.comp (DependentSums.base X D) δ = C.fst := by
    rw [DependentSums.base, C.assoc, C.lift_fst, ← C.assoc, C.termSub_fst, C.id_comp]
  have aux (w : C.Tm Γ (C.tySub D (C.termSub x))) :
      Pull (C.termSub w) (C.castTm ((C.tySub_comp _ _ δ).trans
        (congrArg (C.tySub _) e)) (C.tmSub (T.sums.genericPair X D) δ)) (T.sums.pair x w) := by
    have hu : Pull (both x w) (T.sums.genericPair X D) (T.sums.pair x w) :=
      ⟨by rw [C.tySub_comp, base_both, C.tySub_id], T.sums.genericPair_at T.sumSubstitution x w⟩
    exact ((Pull.sub _ _).unComp (C.lift_termSub _ _ _) hu).castL _
  exact h.through (aux p) (aux q)

theorem pair_induct {a : C.Tm Γ X}
    (m : C.Tm _ (C.tySub D (@C.fst _ (T.identities.basedPath (T.sums.fst z)))))
    {b : C.Tm Γ (C.tySub D (C.termSub (T.sums.fst z)))}
    {c : C.Tm Γ (C.tySub D (C.termSub a))}
    (p : C.Tm Γ (T.identities.id X (T.sums.fst z) a))
    (h₀ : Pull (T.identities.pathSub _ _ (T.identities.refl (T.sums.fst z))) m b)
    (h₁ : Pull (T.identities.pathSub _ _ p) m c) (hb : Joined T (T.sums.snd z) b) :
    Joined T z (T.sums.pair a c) := by
  let I := T.identities
  let x := T.sums.fst z
  let M := C.tySub (T.pathToPair z) (C.pair C.fst m)
  have aux {y : C.Tm Γ X} (q : C.Tm Γ (I.id X x y))
      {d : C.Tm Γ (C.tySub D (C.termSub y))} (h : Pull (I.pathSub x y q) m d) :
      C.tySub M (I.pathSub _ _ q) =
      I.id _ z (T.sums.pair y d) := by
    have e : C.comp (C.pair C.fst m) (I.pathSub _ _ q) = both y d := by
      apply C.pair_unique
      · erw [← C.assoc, C.pair_fst, I.pathSub_fst]
      · exact ((Pull.var _ _).comp h).tm
    dsimp only [M]
    erw [C.tySub_comp, e]
    exact (show C.tySub (T.pathFiber z y) (C.termSub d) =
      C.tySub (T.pathToPair z) (both y d) by
        rw [pathFiber, C.tySub_comp, C.lift_termSub]).symm.trans (T.pathFiber_at z y d)
  apply T.path_induction p (aux (I.refl x) h₀) (aux p h₁)
  have k := T.pair_congr_right _ hb
  rw [T.sums.eta] at k
  exact k


variable (A : C.Ty (C.ext Γ (T.size.type Γ))) (f : C.Tm Γ (T.recStepTy A))
    (s : C.Tm Γ (T.Solutions A f))

abbrev eqs := T.size.equations T.products T.functions T.sizeSubstitution A f
abbrev inFiber (x : C.Tm Γ (T.sectionsTy A)) (p : C.Tm Γ (T.eqTy A f x)) :=
  C.castTm (T.size.equations_at T.products T.functions T.sizeSubstitution A f x).symm p

theorem updated_pair (y : C.Tm Γ (T.sectionsTy A))
    (p : C.Tm Γ (T.identities.id (T.sectionsTy A) (T.sums.fst s) y)) :
    Joined T s (T.sums.pair y (T.inFiber A f y
      (T.update A f (T.sums.fst s) y (T.equation A f s)
        (happlyTerm T.products T.identities T.identityElimination p)))) := by
  let I := T.identities
  let P := T.products
  let x := T.sums.fst s
  let h := T.equation A f s
  let X := T.sectionsTy A
  let π := @C.fst Γ X
  let ρ := @C.fst _ (I.basedPath x)
  let δ := I.proj x
  let A' := C.tySub A (T.size.lift δ)
  let f' := T.stepAt A f δ
  let x' := T.secAt A x δ
  let e := T.size.pi_sub P A δ
  let y' := C.castTm e (I.endpoint x)
  let h' := T.eqAt A f x h δ
  let q := C.castTm (I.id_congr e (C.castTm_heq _ _).symm (C.castTm_heq _ _).symm :
    I.id _ (I.start x) (I.endpoint x) = I.id _ x' y') (I.witness x)
  let m := T.update A' f' x' y' h' (happlyTerm P I T.identityElimination q)
  have eA : C.tySub (C.tySub A (T.size.lift π)) (T.size.lift ρ) = A' := by
    rw [C.tySub_comp, T.size.lift_comp]; rfl
  have ef : Pull ρ (T.stepAt A f π) f' :=
    (((Pull.sub f π).unComp rfl (Pull.sub f δ)).castL _).castR _
  have ey : Pull ρ (C.castTm (T.size.pi_sub P A π) C.snd) y' :=
    (((Pull.sub C.snd ρ).castL _).castR _).castR _
  have em : C.tySub (T.eqs A f) ρ = T.eqTy A' f' y' :=
    Pull.equation eA ef ey
  have aux {w : C.Tm Γ X} (r : C.Tm Γ (I.id X x w)) :
      Pull (I.pathSub x w r) (C.castTm em.symm m)
        (T.inFiber A f w (T.update A f x w h (happlyTerm P I T.identityElimination r))) := by
    let τ := I.pathSub x w r
    have eδ := I.proj_at x r
    have k : C.tySub A' (T.size.lift τ) = A := by
      dsimp only [A']
      erw [C.tySub_comp, T.size.lift_retract δ τ eδ, C.tySub_id]
    have wk {M : C.Ty Γ} (z : C.Tm Γ M) := (Pull.sub z δ).unComp eδ (Pull.ident z)
    have hx : Pull τ x' x := (I.start_at x r).castL e
    have hy : Pull τ y' w := (I.endpoint_at x r).castL e
    have hr : Pull τ q r := (I.witness_at x r).castL _
    have ht : C.tySub A' (C.liftAs τ _ _ (T.size.type_sub τ)) = A := by
      rw [T.size.liftAs_eq_lift]; exact k
    have hp := Pull.happlyTerm_sub T.identitySubstitution (T.size.type_sub τ) ht hx hy hr
    exact ((Pull.update k ((wk f).castL _) hx hy ((wk h).castL _) hp).castL _).castR _
  apply T.pair_induct s _ p (aux (I.refl x)) (aux p)
  erw [happlyTerm_refl]
  have u := (T.update_refl A f x h).symm.cast
    (T.size.equations_at T.products T.functions T.sizeSubstitution A f x).symm
  have he : T.inFiber A f x h = T.sums.snd s :=
    eq_of_heq ((C.castTm_heq _ _).trans (C.castTm_heq _ _))
  exact (Joined.of_eq he.symm).trans u

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
