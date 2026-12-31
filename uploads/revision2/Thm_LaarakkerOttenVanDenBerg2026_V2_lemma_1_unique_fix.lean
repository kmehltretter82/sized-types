import Definitions.Def_LaarakkerOttenVanDenBerg2026_TheoryRevision2

namespace LaarakkerOttenVanDenBerg2026.V2

universe u v w t
open Theory

/-- The internal type of fixed points, including their unfolding witnesses,
is contractible. No proof irrelevance for these witnesses is assumed. -/
theorem lemma_1_unique_fix {C : CwF.{u,v,w,t}} (T : CoreTheory C)
    {Γ : C.Ctx} (A : C.Ty (C.ext Γ (T.size.type Γ)))
    (f : C.Tm Γ (T.products.pi (T.size.type Γ)
      (T.functions.arr (T.size.bounded T.products T.functions A) A))) :
    Nonempty (C.Tm Γ (contractible T.products T.sums T.identities
      (T.size.fixedPointSolutions T.products T.functions T.sums T.sizeSubstitution A f))) := by
  sorry

end LaarakkerOttenVanDenBerg2026.V2
