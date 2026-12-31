import Solutions.LaarakkerOttenVanDenBerg2026.Encodings.Theorem11
import Solutions.LaarakkerOttenVanDenBerg2026.Encodings.Theorem23

/-! The abstract half of the main mission statement follows from the
two full proofs. The assembly interpretation is established independently. -/
namespace LaarakkerOttenVanDenBerg2026.V2.Mission

open Theory
universe u v w t

theorem polynomial_encodings :
    ∀ (C : CwF.{u,v,w,t}) (T : ParametricTheory C),
      T.toCoreTheory.PolynomialInductiveEncodings ∧
      T.toCoreTheory.PolynomialCoinductiveEncodings :=
  fun _ T ↦ ⟨(theorem_11_inductive_types T).2, (theorem_23_coinductive_types T).2.2⟩


end LaarakkerOttenVanDenBerg2026.V2.Mission
