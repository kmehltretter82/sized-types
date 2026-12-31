import Definitions.Def_LaarakkerOttenVanDenBerg2026_EncodingRevision2

namespace LaarakkerOttenVanDenBerg2026.V2

universe u v w t
open Theory Theory.QuantifierAdjunction

theorem sized_inductive_functoriality {C : CwF.{u,v,w,t}} (T : CoreTheory C) :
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
    Nonempty (C.Tm Δ (existsMorphismLiftType T D h A B))) := by sorry

end LaarakkerOttenVanDenBerg2026.V2
