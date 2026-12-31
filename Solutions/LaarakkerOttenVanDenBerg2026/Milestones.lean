import Solutions.LaarakkerOttenVanDenBerg2026.SumExistential
import Solutions.LaarakkerOttenVanDenBerg2026.ConstantUniversal
import Solutions.LaarakkerOttenVanDenBerg2026.UniqueFix

/-! The two early milestones with the same signatures as the Prove2Me goals. -/
namespace LaarakkerOttenVanDenBerg2026.V2

universe u v w t
open Theory

theorem lemma_1_unique_fix {C : CwF.{u,v,w,t}} (T : CoreTheory C)
    {Γ : C.Ctx} (A : C.Ty (C.ext Γ (T.size.type Γ)))
    (f : C.Tm Γ (T.products.pi (T.size.type Γ)
      (T.functions.arr (T.size.bounded T.products T.functions A) A))) :
    Nonempty (C.Tm Γ (contractible T.products T.sums T.identities
      (T.size.fixedPointSolutions T.products T.functions T.sums T.sizeSubstitution A f))) :=
  T.lemma_1 A f

theorem propositions_2_and_3 {C : CwF.{u,v,w,t}} :
    (∀ T : CoreTheory C, T.DefinableQuantifierEquivalences) ∧
    (∀ T : ParametricTheory C, T.toCoreTheory.ConstantQuantifierEquivalences) :=
  ⟨CoreTheory.proposition_2, ParametricTheory.proposition_3⟩

end LaarakkerOttenVanDenBerg2026.V2
