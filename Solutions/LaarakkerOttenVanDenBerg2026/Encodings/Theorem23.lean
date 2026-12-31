import Solutions.LaarakkerOttenVanDenBerg2026.Encodings.CoPolynomial

/-! Theorem 23 for the exact Version 2 mission signature. -/
namespace LaarakkerOttenVanDenBerg2026.V2

universe u v w t
open Theory

theorem theorem_23_coinductive_types {C : CwF.{u,v,w,t}} (T : ParametricTheory C) :
    T.toCoreTheory.CoinductiveInfrastructure ∧
    (∀ (Γ : C.Ctx) (D : WildEndofunctor T.univ T.functions T.identities Γ)
      (h : T.toCoreTheory.WeaklyCommutesAll D),
      T.toCoreTheory.CoinductiveEncoding D h) ∧
    T.toCoreTheory.PolynomialCoinductiveEncodings :=
  T.toCoreTheory.theorem_23_iff.mpr
    ⟨⟨T.toCoreTheory.sized_terminal, T.toCoreTheory.constant_coalgebra_lift,
       T.toCoreTheory.universal_coalgebra_lift⟩,
      T.toCoreTheory.nu_terminal, T.toCoreTheory.polynomial_all_iff.mpr T.polynomial_all_comparison⟩

end LaarakkerOttenVanDenBerg2026.V2
