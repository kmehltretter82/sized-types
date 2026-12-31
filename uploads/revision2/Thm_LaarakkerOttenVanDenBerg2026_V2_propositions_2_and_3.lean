import Definitions.Def_LaarakkerOttenVanDenBerg2026_TheoryRevision2

namespace LaarakkerOttenVanDenBerg2026.V2

universe u v w t
open Theory

/-- The two definable interchange equivalences need only the core theory;
the fixed-small-type equivalences hold in the parametric theory. -/
theorem propositions_2_and_3 {C : CwF.{u,v,w,t}} :
    (∀ T : CoreTheory C, T.DefinableQuantifierEquivalences) ∧
    (∀ T : ParametricTheory C, T.toCoreTheory.ConstantQuantifierEquivalences) := by
  sorry

end LaarakkerOttenVanDenBerg2026.V2
