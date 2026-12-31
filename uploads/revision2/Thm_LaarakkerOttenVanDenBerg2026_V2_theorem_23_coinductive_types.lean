import Definitions.Def_LaarakkerOttenVanDenBerg2026_EncodingRevision2

namespace LaarakkerOttenVanDenBerg2026.V2

universe u v w t
open Theory

theorem theorem_23_coinductive_types {C : CwF.{u,v,w,t}} (T : ParametricTheory C) :
    T.toCoreTheory.CoinductiveInfrastructure ∧
    (∀ (Γ : C.Ctx) (D : WildEndofunctor T.univ T.functions T.identities Γ)
      (h : T.toCoreTheory.WeaklyCommutesAll D),
      T.toCoreTheory.CoinductiveEncoding D h) ∧
    T.toCoreTheory.PolynomialCoinductiveEncodings := by
  sorry

end LaarakkerOttenVanDenBerg2026.V2
