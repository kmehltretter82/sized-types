import Solutions.LaarakkerOttenVanDenBerg2026.ExistentialLift

/-! # The functoriality part of the inductive infrastructure -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory.CoreTheory
open QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} (T : CoreTheory C)

theorem inductive_functoriality :
  (∀ Γ : C.Ctx, Sized.DiamondFunctorLaws T Γ) ∧
  (∀ (Γ : C.Ctx) (D : WildEndofunctor T.univ T.functions T.identities Γ),
    Sized.LiftDiamondFunctorLaws T D) ∧
  T.ConstantArrowLaws ∧
  (∀ (Γ Δ : C.Ctx) (D : WildEndofunctor T.univ T.functions T.identities Γ)
    (σ : C.Sub Δ Γ) (A B : AlgebraOver D σ),
    Nonempty (C.Tm Δ (constantAlgebraMorphismLiftType T D A B))) ∧
  T.ExistsArrowLaws ∧
  (∀ (Γ Δ : C.Ctx) (D : WildEndofunctor T.univ T.functions T.identities Γ)
    (σ : C.Sub Δ Γ)
    (h : C.Tm Δ (WeakCommutation.existsType T.size T.functions T.small
      T.identityElimination T.ex (D.toInternalFunctorData.reindex σ)))
    (A B : Sized.AlgebraOver T D σ),
    Nonempty (C.Tm Δ (existsMorphismLiftType T D h A B))) :=
  ⟨T.diamond_laws, fun _ D ↦ T.lifted_diamond_laws D,
    T.constant_laws, fun _ _ D _ A B ↦ T.constant_lift D A B,
    T.exists_laws, fun _ _ D _ h A B ↦ T.exists_lift D A B h⟩

theorem infrastructure_of_initiality
    (initial : ∀ (Γ : C.Ctx) (D : WildEndofunctor T.univ T.functions T.identities Γ),
      Nonempty (EncodingFixpoints.sizedMuAlgebra T D).IsInitial) :
    T.InductiveInfrastructure := by
  obtain ⟨dia, liftDia, rest⟩ := T.inductive_functoriality
  exact ⟨dia, fun Γ D ↦ ⟨liftDia Γ D, initial Γ D⟩, rest⟩

end LaarakkerOttenVanDenBerg2026.V2.Theory.CoreTheory
