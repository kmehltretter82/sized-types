import Definitions.Def_LaarakkerOttenVanDenBerg2026_ModelRevision2

/-!
The actual categorical assertions of Lemmas 15 and 17 and Proposition 31.
This successor uses the K1 assembly semantics and actual functors/adjunctions.
-/

namespace LaarakkerOttenVanDenBerg2026.V2

open CategoryTheory
universe u

/-- PER–modest equivalence, modest reflection, and modest dependent products. -/
theorem model_category_results :
    Nonempty (PER ≌ Modest.{u}) ∧
    Nonempty (modestReflection.{u} ⊣ modestInclusion.{u}) ∧
    ∀ (A : Assembly.{u}) (B : A.Carrier → Assembly.{u}),
      (∀ a, Assembly.IsModest (B a)) → Assembly.IsModest (Assembly.pi A B) :=
  ⟨⟨liftedPerModestEquivalence⟩, ⟨reflectionAdjunction⟩, Assembly.pi_isModest⟩

end LaarakkerOttenVanDenBerg2026.V2
