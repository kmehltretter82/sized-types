import Solutions.LaarakkerOttenVanDenBerg2026.Recursion
import Solutions.LaarakkerOttenVanDenBerg2026.Extensionality

/-! # The consistent core theory in K1 assemblies -/

namespace LaarakkerOttenVanDenBerg2026.V2.Interpretation
universe u

theorem identitySubstitution : Theory.IdentityEliminationSubstitution
    identityRules.{u} identityElimination where
  elim_sub a M d b p σ d' hd := by
    cases identity_reflect p
    have hp : p = identityRules.refl a := identity_proof_unique _ _
    subst p
    exact hd

theorem baseSubstitution : Theory.BaseTypeSubstitution universeRules.{u} baseTypes where
  emptyElim_sub _ _ := Assembly.Tm.ext fun p ↦ isEmptyElim (show botPER.Quotient from p.2.down)
  unitElim_sub M d σ d' h := by
    cases eq_of_heq h
    exact Assembly.Tm.ext fun _ ↦ rfl
  boolElim_sub M f t σ f' t' hf ht := by
    cases eq_of_heq hf
    cases eq_of_heq ht
    exact Assembly.Tm.ext fun _ ↦ rfl

/-- The concrete rules before the four parametricity axioms. -/
noncomputable def assemblyCore : Theory.CoreTheory cwf.{1} where
  functions := functions
  products := products
  functionProducts := functionProductCompatibility
  sums := sums
  sumSubstitution := sumSubstitution
  identities := identityRules
  identityElimination := identityElimination
  identitySubstitution := identitySubstitution
  univ := universeRules
  small := smallConstructors
  smallSubstitution := smallSubstitution
  base := baseTypes
  baseSubstitution := baseSubstitution
  size := sizes
  sizeSubstitution := sizeSubstitution
  recursion := Recursion.recursion
  recursionSubstitution := Recursion.substitution
  all := universal
  allSubstitution := universalSubstitution
  ex := existential
  exSubstitution := existentialSubstitution
  exTermSubstitution := existentialTermSubstitution
  funext := Extensionality.rule
  funextSubstitution := Extensionality.natural

theorem assemblyCore_presents : PresentsAssemblyModel assemblyCore :=
  ⟨rfl, rfl, rfl, rfl, HEq.rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

theorem assemblyCore_consistent : assemblyCore.IsConsistent := no_closed_empty

/-- All the size and ordinary type formers, before adding parametricity. -/
theorem core_soundness :
    ∃ T : Theory.CoreTheory cwf.{1}, PresentsAssemblyModel T ∧ T.IsConsistent :=
  ⟨assemblyCore, assemblyCore_presents, assemblyCore_consistent⟩

end LaarakkerOttenVanDenBerg2026.V2.Interpretation
