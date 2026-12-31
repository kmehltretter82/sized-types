import Solutions.LaarakkerOttenVanDenBerg2026.StepSubstitution

/-! # The complete sized morphism type retracts from the solution type

This argument keeps the commuting-square proof as a second component,
and transfers the contraction of the entire fixed-point type.
-/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) (A B : T.Family Γ)

abbrev forwardHom :=
  let π := @C.fst Γ (T.shom A B)
  C.pair π (C.castTm (T.wideTy A B π).symm (T.widen (C.castTm (T.sizedTy A B π) C.snd)))

abbrev backwardHom :=
  let π := @C.fst Γ (T.wide A B)
  C.pair π (C.castTm (T.sizedTy A B π).symm (T.narrow (C.castTm (T.wideTy A B π) C.snd)))

theorem backward_forward : C.comp (T.backwardHom A B) (T.forwardHom A B) = C.id := by
  let π := @C.fst Γ (T.shom A B)
  let ρ := @C.fst Γ (T.wide A B)
  have e (D : T.Family Γ) := family_triangle (ρ := ρ) (δ := T.forwardHom A B)
    (C.pair_fst _ _) (show T.univ.sub D (T.size.lift π) = _ from rfl)
  let u := T.widen (C.castTm (T.sizedTy A B π) C.snd)
  have hp := ((Pull.var π (C.castTm (T.wideTy A B π).symm u)).castL (T.wideTy A B ρ)).ofCastR
  have hu := T.narrow_pull (e A) (e B) hp
  dsimp only [u] at hu
  rw [T.narrow_widen] at hu
  apply C.sub_ext
  · rw [← C.assoc, C.pair_fst, C.pair_fst, C.comp_id]
  · exact ((Pull.var _ _).comp ((hu.castL (T.sizedTy A B ρ).symm).ofCastR)).tm.trans
      (C.tmSub_id _).symm

theorem forward_backward : C.comp (T.forwardHom A B) (T.backwardHom A B) = C.id := by
  let π := @C.fst Γ (T.wide A B)
  let ρ := @C.fst Γ (T.shom A B)
  have e (D : T.Family Γ) := family_triangle (ρ := ρ) (δ := T.backwardHom A B)
    (C.pair_fst _ _) (show T.univ.sub D (T.size.lift π) = _ from rfl)
  let u := T.narrow (C.castTm (T.wideTy A B π) C.snd)
  have hp := ((Pull.var π (C.castTm (T.sizedTy A B π).symm u)).castL (T.sizedTy A B ρ)).ofCastR
  have hu := T.widen_pull (e A) (e B) hp
  dsimp only [u] at hu
  rw [T.widen_narrow] at hu
  apply C.sub_ext
  · rw [← C.assoc, C.pair_fst, C.pair_fst, C.comp_id]
  · exact ((Pull.var _ _).comp ((hu.castL (T.wideTy A B ρ).symm).ofCastR)).tm.trans
      (C.tmSub_id _).symm

variable (D : WildEndofunctor T.univ T.functions T.identities Γ)
    (M N : Sized.AlgebraOver T D σ)

theorem foldEq_type (n : C.Tm _ (T.inverseStructure D M))
    (x : C.Tm Δ (T.shom M.carrier N.carrier)) :
    T.size.fixedPointEquation T.products T.functions (T.foldFamily D M N)
      (T.foldStep D M N n) (T.widen x) =
    T.products.homotopyType T.identities (T.widen x)
      (T.widen (T.scomp (T.scomp N.structureMap (T.liftDia D σ x)) (T.absorb n))) := by
  unfold SizeRules.fixedPointEquation DependentProducts.homotopyType foldStep widen
  erw [T.products.beta (T.stepArrow D M N n), T.step_app, T.partial_beta, T.products.beta, T.products.beta,
    T.at_comp, T.at_comp, T.at_liftDia]
  have e : T.atSize (T.absorb n) = n := Sized.eval_ofAt _ _ _ _ T.functionProducts _
  erw [e, T.functions.assoc]
  rfl

theorem solution_retract (n : C.Tm _ (T.inverseStructure D M))
    (h : T.CancelsUpToPath (T.atSize M.structureMap) n) :
    T.Retract (Sized.AlgebraOver.homType M N)
      (T.Solutions (T.foldFamily D M N) (T.foldStep D M N n)) := by
  let π := @C.fst Δ (T.shom M.carrier N.carrier)
  let δ := T.size.lift π
  let x := C.castTm (T.sizedTy M.carrier N.carrier π) C.snd
  have ea := Sized.liftDiamond_sub T D σ M.carrier π
  have em := (T.sized_pull M π).evalSize ea rfl
  have ex := Universe.decode ea
  have ey := T.univ.el_sub M.carrier δ
  have hn := (Pull.sub n δ).castR (arrTy T ey ex)
  have hk := h.1.reindex (hn.compose em ex ey ex) (Pull.identity _ ex)
  have hl := h.2.reindex (em.compose hn ey ex ey) (Pull.identity _ ey)
  refine T.total_retract (D := T.sizedBody M N) (E := T.foldEqs D M N n)
    (T.forwardHom _ _) (T.backwardHom _ _) (C.pair_fst _ _) (C.pair_fst _ _)
    (T.backward_forward _ _) ?_ (T.forward_backward _ _)
  have e := T.foldEqs_at D M N π hn (x' := T.widen x)
    (x := C.castTm (T.wideTy M.carrier N.carrier π).symm (T.widen x)) (C.castTm_heq _ _)
  erw [T.foldEq_type D (M.sub π) (N.sub π) _ x] at e
  unfold forwardHom
  erw [e]
  exact T.square_retract x (M.sub π).structureMap
    (T.scomp (N.sub π).structureMap (T.liftDia D (C.comp σ π) x)) _ ⟨hk, hl⟩

/-- Lemma 1 in the ambient core theory. -/
def UniqueSolutions : Prop :=
  ∀ {Γ : C.Ctx} (X : C.Ty (C.ext Γ (T.size.type Γ)))
    (f : C.Tm Γ (T.products.pi (T.size.type Γ)
      (T.functions.arr (T.size.bounded T.products T.functions X) X))),
    Nonempty (C.Tm Γ (contractible T.products T.sums T.identities (T.Solutions X f)))

theorem sized_hom_contractible (h : T.UniqueSolutions) (hi : T.structureInv D M) :
    Nonempty (C.Tm Δ (contractible T.products T.sums T.identities
      (Sized.AlgebraOver.homType M N))) := by
  obtain ⟨n, hn⟩ := hi
  exact (T.solution_retract D M N n hn).contract (h _ _)

theorem lemma_7_of_lemma_1 (h : T.UniqueSolutions) :
    Nonempty (EncodingFixpoints.sizedMuAlgebra T D).IsInitial := by
  obtain ⟨k⟩ := T.sized_hom_contractible D _ (Sized.genericAlgebra T D) h (T.mu_over_inverse D _)
  exact ⟨T.products.lam (T.products.lam k)⟩

theorem inductive_infrastructure_of_lemma_1 (h : T.UniqueSolutions) :
    T.InductiveInfrastructure :=
  T.infrastructure_of_initiality fun _ F ↦ T.lemma_7_of_lemma_1 F h

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
