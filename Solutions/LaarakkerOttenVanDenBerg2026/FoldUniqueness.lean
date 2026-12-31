import Solutions.LaarakkerOttenVanDenBerg2026.SizedSections

/-! # The underlying arrow of any sized algebra morphism is the fold -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) (D : WildEndofunctor T.univ T.functions T.identities Γ)
    (A B : Sized.AlgebraOver T D σ)

theorem unpack_morphism (z : C.Tm Δ (Sized.AlgebraOver.homType A B)) :
    T.sizedSquare A B (T.sums.fst z) := by
  let f := T.sums.fst z
  have aux {ρ : C.Sub Δ Γ} (h : C.comp σ C.id = ρ) (M N : Sized.AlgebraOver T D ρ)
      (g : C.Tm Δ (T.shom M.carrier N.carrier))
      (ea : T.univ.sub A.carrier (T.size.lift C.id) = M.carrier)
      (eb : T.univ.sub B.carrier (T.size.lift C.id) = N.carrier)
      (ha : Pull C.id A.structureMap M.structureMap) (hb : Pull C.id B.structureMap N.structureMap)
      (hg : HEq f g) : T.sizedSquare M N g := by
    subst ρ
    exact (T.sized_at A B ea eb ha hb ((C.castTm_heq _ _).trans hg)).mp ⟨T.sums.snd z⟩
  exact aux (C.comp_id _) A B f (T.family_id _) (T.family_id _) (Pull.ident _) (Pull.ident _) HEq.rfl

theorem inverse_fold_square {n : C.Tm _ (T.inverseStructure D A)}
    (p : Joined T (T.functions.compose (T.atSize A.structureMap) n) (T.functions.identity _))
    {f : C.Tm Δ (T.shom A.carrier B.carrier)} (h : T.sizedSquare A B f) :
    Joined T (T.atSize f) (T.unfoldFold D A B n (T.diaMap (T.atSize f))) := by
  have e := (T.eval_path h).pre n
  erw [T.at_comp, T.at_comp, T.at_liftDia, T.functions.assoc, T.functions.assoc] at e
  have k := p.post (T.atSize f)
  erw [T.functions.comp_id] at k
  exact k.symm.trans e

theorem fold_solution {n : C.Tm _ (T.inverseStructure D A)}
    (p : Joined T (T.functions.compose (T.atSize A.structureMap) n) (T.functions.identity _))
    (z : C.Tm Δ (Sized.AlgebraOver.homType A B)) :
    ∃ s : C.Tm Δ (T.Solutions (T.foldFamily D A B) (T.foldStep D A B n)),
      T.sums.fst s = T.widen (T.sums.fst z) := by
  let f := T.sums.fst z
  let X := T.foldFamily D A B
  let step := T.foldStep D A B n
  let x := T.widen f
  have k := T.inverse_fold_square D A B p (T.unpack_morphism D A B z)
  have he : T.functions.app (T.products.unlam step) (T.size.restrict T.products T.functions x) =
      T.unfoldFold D A B n (T.diaMap (T.atSize f)) := by
    dsimp only [step, foldStep, x, widen]
    erw [T.products.beta, T.step_app, T.partial_beta, T.products.beta]
  have hx : T.products.unlam x = T.atSize f := T.products.beta _
  have u : Nonempty (C.Tm Δ (T.size.fixedPointEquation T.products T.functions X step x)) := by
    unfold SizeRules.fixedPointEquation
    erw [hx, he]
    exact k.elim fun q ↦ ⟨T.products.lam q⟩
  obtain ⟨q⟩ := u
  let y := C.castTm (T.size.equations_at T.products T.functions T.sizeSubstitution X step x).symm q
  exact ⟨T.sums.pair x y, T.sums.fst_pair _ _⟩

theorem fold_arrow_unique (hi : T.structureInv D A)
    (z w : C.Tm Δ (Sized.AlgebraOver.homType A B)) :
    Joined T (T.sums.fst z) (T.sums.fst w) := by
  obtain ⟨n, _, p⟩ := hi
  obtain ⟨a, ha⟩ := T.fold_solution D A B p z
  obtain ⟨b, hb⟩ := T.fold_solution D A B p w
  have h := T.first_projection_unique (T.foldFamily D A B) (T.foldStep D A B n) a b
  rw [ha, hb] at h
  have e := Joined.ap (T := T) h (T.contractHom A.carrier B.carrier)
  rw [T.contract_app, T.contract_app, T.narrow_widen, T.narrow_widen] at e
  exact e

theorem mu_arrow_unique (B : Sized.AlgebraOver T D σ)
    (z w : C.Tm Δ (Sized.AlgebraOver.homType (T.muOver D σ) B)) :
    Joined T (T.sums.fst z) (T.sums.fst w) :=
  T.fold_arrow_unique D _ B (T.mu_over_inverse D σ) z w

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
