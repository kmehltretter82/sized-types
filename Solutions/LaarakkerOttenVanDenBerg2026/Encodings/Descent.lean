import Solutions.LaarakkerOttenVanDenBerg2026.Encodings.Structure

/-! Transfer contractibility by extending a contraction along a context map.
An extension need only exist. In particular no judgmental eta rule for
the existential quantifier is required. -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ Λ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CwF

def Covers (s : C.Sub Δ Γ) : Prop :=
  ∀ M : C.Ty Γ, C.Tm Δ (C.tySub M s) → Nonempty (C.Tm Γ M)

theorem Covers.comp {s : C.Sub Δ Γ} {i : C.Sub Θ Δ} (h : Covers s) (k : Covers i) :
    Covers (C.comp s i) :=
  fun M z ↦ (k _ (C.castTm (C.tySub_comp M s i).symm z)).elim (h M)

theorem Covers.iso {s : C.Sub Δ Γ} {j : C.Sub Γ Δ} (e : C.comp s j = C.id) : Covers s :=
  fun M z ↦ ⟨C.castTm ((C.tySub_comp _ _ _).trans
    ((congrArg (C.tySub M) e).trans (C.tySub_id _))) (C.tmSub z j)⟩

theorem Covers.lift (P : DependentProducts C) {s : C.Sub Δ Γ} (h : Covers s) (D : C.Ty Γ) :
    Covers (C.lift s D) :=
  fun M z ↦ (h (P.pi D M) (C.castTm (P.pi_sub D M s).symm (P.lam z))).elim
    (fun p ↦ ⟨P.unlam p⟩)

end CwF

namespace CoreTheory
variable (T : CoreTheory C) {X Y : C.Ty Γ}

theorem cover_section {s : C.Sub Δ (C.ext Γ X)} (j : C.Sub (C.ext Γ X) Δ)
    (e : C.comp C.fst (C.comp s j) = C.fst)
    (k : Joined T (C.body (C.comp s j) e) C.snd) : CwF.Covers s :=
  fun M z ↦
    let h := (C.tySub_comp M s j).trans
      (congrArg (C.tySub M) (C.pair_body _ e).symm)
    let w := C.castTm h (C.tmSub z j)
    let g := (congrArg (C.tySub M) (C.pair_fst_snd X)).trans (C.tySub_id M)
    k.elim fun p ↦ (move T.identityElimination M p w).elim fun u ↦ ⟨C.castTm g u⟩

abbrev HasCenter (X : C.Ty Γ) := Nonempty (C.Tm Γ (contractible T.products T.sums T.identities X))

theorem descend (s : C.Sub (C.ext Γ Y) (C.ext Γ X)) (e : C.comp C.fst s = C.fst)
    (k : CwF.Covers s) (hy : T.HasCenter Y) : T.HasCenter X :=
  hy.elim fun z ↦
    let c := T.sums.fst z
    let f := T.functions.lam (C.body s e)
    let d := T.functions.app f c
    let π := @C.fst Γ Y
    have hc : Joined T (C.tmSub c π) C.snd :=
      ⟨T.products.unlam (C.castTm (T.contractible_at c) (T.sums.snd z))⟩
    have hv : Pull s C.snd (T.functions.app (T.functions.sub f π) C.snd) :=
      (T.functions.generic_beta (C.body s e)).symm ▸ C.body_pull s e
    have h : Pull s (C.tmSub d C.fst) (T.functions.app (T.functions.sub f π) (C.tmSub c π)) :=
      (Pull.sub d C.fst).unComp e ((T.functions.app_sub f c π) ▸ Pull.sub d π)
    let ty := Pull.idTy T.identities h hv
    (hc.ap (T.functions.sub f π)).elim fun p ↦
      (k (T.identities.basedPath d) (C.castTm ty.symm p)).elim fun u ↦
        ⟨T.sums.pair d (C.castTm (T.contractible_at d).symm (T.products.lam u))⟩


theorem sigma_descend {D : C.Ty (C.ext Γ X)} {E : C.Ty (C.ext Γ Y)}
    (s : C.Sub (C.ext Γ Y) (C.ext Γ X)) (es : C.comp C.fst s = C.fst)
    (cov : CwF.Covers s) (r : T.Retract (C.tySub D s) E)
    (h : T.HasCenter (T.sums.sigma Y E)) : T.HasCenter (T.sums.sigma X D) :=
  (T.sums.split_iso X D T.sumSubstitution).elim fun i hi ↦
  (T.sums.split_iso Y (C.tySub D s) T.sumSubstitution).elim fun j hj ↦
    let l := C.lift s D
    let t := T.sums.split Y (C.tySub D s)
    have base : C.comp C.fst i = C.comp C.fst C.fst :=
      (congrArg (fun z ↦ C.comp z i) (T.sums.split_base X D).symm).trans
        (by rw [C.assoc, hi.1, C.comp_id])
    have e : C.comp C.fst (C.comp i (C.comp l t)) = C.fst := by
      rw [← C.assoc, base, C.assoc, ← C.assoc C.fst l, C.lift_fst, ← C.assoc,
        ← C.assoc C.fst s, es, C.assoc, ← C.assoc, T.sums.split_base]
    have r' : T.Retract (T.sums.sigma Y (C.tySub D s)) (T.sums.sigma Y E) :=
      T.total_retract C.id C.id (C.comp_id _) (C.comp_id _) (C.comp_id _)
        ((C.tySub_id E).symm ▸ r) (C.comp_id _)
    T.descend _ e ((CwF.Covers.iso hi.2).comp
      ((cov.lift T.products D).comp (CwF.Covers.iso hj.1))) (r'.contract h)
end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
