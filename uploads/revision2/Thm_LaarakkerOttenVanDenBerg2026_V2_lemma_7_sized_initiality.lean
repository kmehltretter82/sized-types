import Definitions.Def_LaarakkerOttenVanDenBerg2026_EncodingRevision2

namespace LaarakkerOttenVanDenBerg2026.V2

universe u v w t
open Theory Theory.QuantifierAdjunction

theorem lemma_7_sized_initiality {C : CwF.{u,v,w,t}} (T : ParametricTheory C) :
    ∀ (Γ : C.Ctx) (D : WildEndofunctor T.univ T.functions T.identities Γ),
      Nonempty (EncodingFixpoints.sizedMuAlgebra T.toCoreTheory D).IsInitial := by sorry

end LaarakkerOttenVanDenBerg2026.V2
