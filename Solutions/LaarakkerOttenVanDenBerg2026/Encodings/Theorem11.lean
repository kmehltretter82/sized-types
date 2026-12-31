import Solutions.LaarakkerOttenVanDenBerg2026.Encodings.Interchange

/-! Theorem 11 for the exact Version 2 mission signature. -/
namespace LaarakkerOttenVanDenBerg2026.V2

universe u v w t
open Theory

/-- The prescribed existential encoding is an initial algebra for every
weakly commuting wild functor, and every polynomial signature supplies the
needed functor and weak-commutation witnesses. -/
theorem theorem_11_inductive_types {C : CwF.{u,v,w,t}} (T : ParametricTheory C) :
    (∀ (Γ : C.Ctx) (D : WildEndofunctor T.univ T.functions T.identities Γ)
      (h : T.toCoreTheory.WeaklyCommutesExists D),
      T.toCoreTheory.InductiveEncoding D h) ∧
    T.toCoreTheory.PolynomialInductiveEncodings :=
  T.toCoreTheory.theorem_11_iff.mpr ⟨T.toCoreTheory.mu_comparison,
    T.toCoreTheory.polynomial_exists_iff.mpr T.polynomial_comparison⟩

end LaarakkerOttenVanDenBerg2026.V2
