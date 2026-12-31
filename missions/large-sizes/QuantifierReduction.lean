import Theorems.Thm_LaarakkerOttenVanDenBerg2026_V2_proposition_2
import Theorems.Thm_LaarakkerOttenVanDenBerg2026_V2_proposition_3

open LaarakkerOttenVanDenBerg2026.V2
open Theory
universe u v w t

theorem solution {C : CwF.{u,v,w,t}} :
    (∀ T : CoreTheory C, T.DefinableQuantifierEquivalences) ∧
    (∀ T : ParametricTheory C, T.toCoreTheory.ConstantQuantifierEquivalences) :=
  ⟨proposition_2, proposition_3⟩
