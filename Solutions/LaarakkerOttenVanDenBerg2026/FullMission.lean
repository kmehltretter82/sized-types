import Solutions.LaarakkerOttenVanDenBerg2026.Encodings.Combined
import Solutions.LaarakkerOttenVanDenBerg2026.Model

/-! The complete V2 mission from the concrete assembly model and abstract
encoding proofs. No imports of statement templates are needed. -/
namespace LaarakkerOttenVanDenBerg2026.V2

universe u v w t
open Theory

theorem main_consistency_and_coinductive_encoding :
    Interpretation.FullModelSoundness ∧
    ∀ (C : CwF.{u,v,w,t}) (T : ParametricTheory C),
      T.toCoreTheory.PolynomialInductiveEncodings ∧
      T.toCoreTheory.PolynomialCoinductiveEncodings :=
  ⟨full_model_soundness, Mission.polynomial_encodings⟩

end LaarakkerOttenVanDenBerg2026.V2
