import Solutions.LaarakkerOttenVanDenBerg2026.Core
import Solutions.LaarakkerOttenVanDenBerg2026.Parametricity

/-! # The prescribed consistent model of all the large-size rules -/

namespace LaarakkerOttenVanDenBerg2026.V2
open Interpretation

theorem assembly_parametricity :
    ∃ p : Theory.ParametricityAxioms functions products sums identityRules identityElimination
      universeRules smallConstructors sizes existential universal sizeSubstitution
      smallSubstitution universalSubstitution existentialSubstitution,
      Theory.ParametricitySubstitution functions products sums identityRules identityElimination
        universeRules smallConstructors sizes existential universal sizeSubstitution
        smallSubstitution universalSubstitution existentialSubstitution p :=
  ⟨Realization.laws, Realization.laws_natural⟩

noncomputable def assemblyModel : Theory.ParametricTheory cwf.{1} where
  toCoreTheory := assemblyCore
  parametricity := Realization.laws
  parametricitySubstitution := Realization.laws_natural

/-- The entire first conjunct of the mission goal. -/
theorem full_model_soundness : FullModelSoundness :=
  ⟨assemblyModel, assemblyCore_presents, assemblyCore_consistent⟩

end LaarakkerOttenVanDenBerg2026.V2
