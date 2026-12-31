import Solutions.LaarakkerOttenVanDenBerg2026.UniqueFix
import Solutions.LaarakkerOttenVanDenBerg2026.SolutionRetract

/-! # The complete sized inductive infrastructure in the V2 mission -/

namespace LaarakkerOttenVanDenBerg2026.V2
open Theory
universe u v w t

theorem lemma_7_sized_initiality {C : CwF.{u,v,w,t}} (T : ParametricTheory C) :
    ∀ (Γ : C.Ctx) (D : WildEndofunctor T.univ T.functions T.identities Γ),
      Nonempty (EncodingFixpoints.sizedMuAlgebra T.toCoreTheory D).IsInitial :=
  fun _ D ↦ T.toCoreTheory.lemma_7_of_lemma_1 D (fun A f ↦ T.toCoreTheory.lemma_1 A f)

theorem lemmas_7_8_and_prop_10 {C : CwF.{u,v,w,t}} (T : ParametricTheory C) :
    T.toCoreTheory.InductiveInfrastructure :=
  T.toCoreTheory.inductive_infrastructure_of_lemma_1 (fun A f ↦ T.toCoreTheory.lemma_1 A f)

end LaarakkerOttenVanDenBerg2026.V2
