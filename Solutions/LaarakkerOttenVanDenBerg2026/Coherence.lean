import Solutions.LaarakkerOttenVanDenBerg2026.SigmaPath
import Solutions.LaarakkerOttenVanDenBerg2026.Contraction

/-! # The coherence obligation in Lemma 1

The recursive comparison is already a path between the two underlying
sections. The remaining endpoint is an equality between unfolding proofs.
-/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory.CoreTheory
universe u v w t
variable {C : CwF.{u,v,w,t}} (T : CoreTheory C)
    {Γ : C.Ctx} (A : C.Ty (C.ext Γ (T.size.type Γ)))
    (f : C.Tm Γ (T.products.pi (T.size.type Γ)
      (T.functions.arr (T.size.bounded T.products T.functions A) A)))
    (x y : C.Tm Γ (T.Solutions A f))

def movedWitness :=
  T.sums.fst (T.liftFirst x (T.comparisonPath A f (T.sums.fst x) (T.sums.fst y)
    (T.equation A f x) (T.equation A f y)))

abbrev equationFiber (z : C.Tm Γ (T.Solutions A f)) :=
  C.tySub (T.size.equations T.products T.functions T.sizeSubstitution A f)
    (C.termSub (T.sums.fst z))

def EquationCoherence : Prop :=
  Nonempty (C.Tm Γ (T.identities.id (T.equationFiber A f y) (T.movedWitness A f x y)
    (T.sums.snd y)))

theorem contraction_of_coherence
    (coherence : ∀ {Ξ : C.Ctx} (D : C.Ty (C.ext Ξ (T.size.type Ξ)))
      (g : C.Tm Ξ (T.products.pi (T.size.type Ξ)
        (T.functions.arr (T.size.bounded T.products T.functions D) D)))
      (z w : C.Tm Ξ (T.Solutions D g)), T.EquationCoherence D g z w) :
    Nonempty (C.Tm Γ (contractible T.products T.sums T.identities
      (T.size.fixedPointSolutions T.products T.functions T.sums T.sizeSubstitution A f))) :=
  T.contractible_of_paths A f fun D g z w ↦
    (coherence D g z w).elim fun h ↦
      ⟨T.pairPath z w (T.comparisonPath D g _ _ (T.equation D g z) (T.equation D g w)) h⟩

/-- A special case for interpretations with unique identity proofs. This
hypothesis is extra and is not part of the abstract mission statement. -/
theorem contraction_of_unique_paths
    (uniq : ∀ {Ξ : C.Ctx} {X : C.Ty Ξ} {a b : C.Tm Ξ X}
      (p q : C.Tm Ξ (T.identities.id X a b)), p = q) :
    Nonempty (C.Tm Γ (contractible T.products T.sums T.identities (T.Solutions A f))) := by
  apply T.contraction_of_coherence
  intro Ξ D g z w
  have he := T.size.equations_at T.products T.functions T.sizeSubstitution D g (T.sums.fst w)
  have hp : Subsingleton (C.Tm Ξ (T.equationFiber D g w)) := by
    unfold equationFiber
    rw [he]
    exact ⟨fun p q ↦ (T.products.eta p).symm.trans
      ((congrArg T.products.lam (uniq (T.products.unlam p) (T.products.unlam q))).trans
        (T.products.eta q))⟩
  have e : T.movedWitness D g z w = T.sums.snd w := hp.elim _ _
  exact ⟨e ▸ T.identities.refl (T.movedWitness D g z w)⟩

end LaarakkerOttenVanDenBerg2026.V2.Theory.CoreTheory
