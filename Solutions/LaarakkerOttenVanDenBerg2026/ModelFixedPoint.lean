import Solutions.LaarakkerOttenVanDenBerg2026.Model
import Solutions.LaarakkerOttenVanDenBerg2026.Coherence

/-! # The internal fixed-point contraction in the concrete assembly model -/

namespace LaarakkerOttenVanDenBerg2026.V2
open Interpretation Theory

theorem assembly_fixed_point_contraction {Γ : cwf.{1}.Ctx}
    (A : cwf.Ty (cwf.ext Γ (sizes.type Γ)))
    (f : cwf.Tm Γ (products.pi (sizes.type Γ)
      (functions.arr (sizes.bounded products functions A) A))) :
    Nonempty (cwf.Tm Γ (contractible products sums identityRules
      (sizes.fixedPointSolutions products functions sums sizeSubstitution A f))) :=
  assemblyCore.contraction_of_unique_paths A f
    (fun {_ _ _ _} p q ↦ identity_proof_unique p q)

end LaarakkerOttenVanDenBerg2026.V2
