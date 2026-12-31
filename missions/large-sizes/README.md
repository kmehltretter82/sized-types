# Constructing (Co)inductive Types via Large Sizes

This is the V2 formalization of [Laarakker, Otten and van den Berg, FSCD 2026](https://doi.org/10.4230/LIPIcs.FSCD.2026.21).
The [Prove2Me mission](https://prove2.me/missions/Constructing_%28Co%29inductive_Types_via_Large_Sizes_%28Laarakker%2C_Otten_%26_van_den_Berg%2C_FSCD_2026%29) is **open**.

## Reproduce the checked results

From the repository root with the pinned Lean and Mathlib versions, run

```sh
lake exe cache get
lake build Solutions.LaarakkerOttenVanDenBerg2026.Checked
```

[Checked.lean](../../Solutions/LaarakkerOttenVanDenBerg2026/Checked.lean)
prints the axiom closures. The three `Revision2` bundles in [Definitions](../../Definitions)
match the platform definitions. This target imports no open theorem templates.

| Result | Scope |
| --- | --- |
| [Category](../../Solutions/LaarakkerOttenVanDenBerg2026/Category.lean) | Lemmas 15 and 17 and Proposition 31. The PER equivalence, modest reflection adjunction and modest products are proved. |
| [Recursion](../../Solutions/LaarakkerOttenVanDenBerg2026/Recursion.lean) | The guarded step is transported through both represented products with its realizer preserved. Tracked recursion over the countable ordinals gives the computation and substitution laws. |
| [Extensionality](../../Solutions/LaarakkerOttenVanDenBerg2026/Extensionality.lean) | The canonical dependent happly map in the assembly model is a half-adjoint equivalence stable under substitution. Identity reflection is used only in this model. |
| [Core](../../Solutions/LaarakkerOttenVanDenBerg2026/Core.lean) | These operations form a consistent core with all the prescribed interpretations. Prove2Me accepted proof `c03f8995-2bf8-4970-9ae4-5022bfa804b1`. |
| [Bound](../../Solutions/LaarakkerOttenVanDenBerg2026/Bound.lean) | One countable bound suffices for a small family of existential PERs. It gives a uniform tracked isomorphism for the dependent product law, including nonmonotone families. |
| [Quantifiers](../../Solutions/LaarakkerOttenVanDenBerg2026/Quantifiers.lean) | The three remaining PER isomorphisms have uniform trackers, including the partially defined operation that samples a universal section at zero. |
| [Realization](../../Solutions/LaarakkerOttenVanDenBerg2026/Realization.lean) and [Existential](../../Solutions/LaarakkerOttenVanDenBerg2026/Existential.lean) | The four specific maps from the mission definitions act on realizers by the programs proved correct above. |
| [Stable](../../Solutions/LaarakkerOttenVanDenBerg2026/Stable.lean) and [Parametricity](../../Solutions/LaarakkerOttenVanDenBerg2026/Parametricity.lean) | Uniform inverses give internal half-adjoint equivalences, including the coherence witnesses and their substitution laws. Prove2Me accepted proof `8c5d5a0d-fefb-4928-bf77-93f5cfe0cbdd`. |
| [Model](../../Solutions/LaarakkerOttenVanDenBerg2026/Model.lean) | The resulting parametric theory realizes all the prescribed operations and is consistent. This proves the first conjunct of the mission goal. |

To reproduce the standalone Prove2Me solutions from the checked modules, run

```sh
python3 missions/large-sizes/bundle.py core_soundness > /tmp/LargeSizesCore.lean
python3 missions/large-sizes/bundle.py parametricity > /tmp/LargeSizesParametricity.lean
python3 missions/large-sizes/bundle.py proposition_2 > /tmp/LargeSizesProp2.lean
python3 missions/large-sizes/bundle.py proposition_3 > /tmp/LargeSizesProp3.lean
lake env lean -DautoImplicit=false /tmp/LargeSizesProp2.lean
lake env lean -DautoImplicit=false /tmp/LargeSizesProp3.lean
lake env lean -DautoImplicit=false /tmp/LargeSizesCore.lean
lake env lean -DautoImplicit=false /tmp/LargeSizesParametricity.lean
```

## Main theorem

[Main.lean](Main.lean) is the accepted Prove2Me **reduction** `4c7c0f56-907a-446c-af59-620d262a679d`.
It imports platform statements. The [upload templates](../../uploads/revision2)
deliberately have placeholder bodies, even for solved statements. They are separate
from the checked proof build.

The model part combines core soundness with the four canonical parametricity
equivalences and their substitution laws. The abstract part applies the
polynomial corollaries of Theorems 11 and 23. These two theorems are the
remaining open dependencies of this reduction.

The four remaining mission milestones are Lemma 1, the sized
inductive construction (only Lemma 7 remains), Theorem 11 and
Theorem 23. The concrete model's extensional identity proofs cannot be
used to assume proof irrelevance in those abstract theorems.

## Fixed-point uniqueness

[FixedPoint.lean](../../Solutions/LaarakkerOttenVanDenBerg2026/FixedPoint.lean)
constructs the center and the comparison of any two solutions in an arbitrary
core theory. The comparison uses size recursion into the family of pointwise
paths. Its step concatenates the first unfolding, the action of the step
function on the restricted path, and the inverse of the second unfolding.
`comparisonBeta` proves that this comparison satisfies its recursive equation.
`first_projection_unique` identifies the two underlying sections by function
extensionality.

[SigmaPath.lean](../../Solutions/LaarakkerOttenVanDenBerg2026/SigmaPath.lean)
lifts a first-component path to a dependent pair.
[Contraction.lean](../../Solutions/LaarakkerOttenVanDenBerg2026/Contraction.lean)
proves that the fixed-point type is stable under substitution, so a path to
the generic solution suffices for internal contractibility.

The outstanding step in the abstract proof is
[`EquationCoherence`](../../Solutions/LaarakkerOttenVanDenBerg2026/Coherence.lean).
The second component obtained by lifting the comparison must be identified
with the target unfolding witness. The paper's square on page 7 explains
the role of the recursion equation for the comparison. The formal gap is
the passage from that equation to the equality of the transported witnesses.

[ModelFixedPoint.lean](../../Solutions/LaarakkerOttenVanDenBerg2026/ModelFixedPoint.lean)
closes this gap for the K1 assembly model using its proved uniqueness of
identity proofs. The general core theory has no such rule.

## Quantifier interchange

Prove2Me accepted **Proposition 2** in submission
`1a9c7ccc-e03d-4534-a537-87046caedc8f`. Both equivalences hold in every
core theory, including the case of an empty small domain.

* [ProductUniversal.lean](../../Solutions/LaarakkerOttenVanDenBerg2026/ProductUniversal.lean)
  proves the product and universal quantifier law. The section bijection
  commutes with substitution. Applied to generic variables, the bijection
  and its inverse give strictly inverse arrows. Reflexivity supplies both
  homotopies and the computation rule for path induction gives coherence.
* [SumExistential.lean](../../Solutions/LaarakkerOttenVanDenBerg2026/SumExistential.lean)
  proves the sum and existential quantifier law. The two sides have a common
  context of constructor data. [SmallElimination.lean](../../Solutions/LaarakkerOttenVanDenBerg2026/SmallElimination.lean)
  uses elimination into small motives to produce the arrows, homotopies
  and the triangle between paths. This proof uses only `propext`.

## Quantification of a fixed small type

Prove2Me accepted **Proposition 3** in submission
`e1d363d4-18d6-46c3-9fb9-97d36074e613`. The joint milestone for Propositions
2 and 3 is **proved**. Its [reduction](QuantifierReduction.lean)
`d1ab2440-1d1a-4184-bc32-9a4939f85623` has no open dependencies.

[SizeIndependence.lean](../../Solutions/LaarakkerOttenVanDenBerg2026/SizeIndependence.lean)
applies existential parametricity over products to the empty domain.
This gives a path between the results of any two size evaluations in a
fixed small type, even after changing the ambient context. Of the four
parametricity axioms, the proof uses only `existsPi`.

* [ConstantExistential.lean](../../Solutions/LaarakkerOttenVanDenBerg2026/ConstantExistential.lean)
  projects away the size and reinserts zero.
* [ConstantUniversal.lean](../../Solutions/LaarakkerOttenVanDenBerg2026/ConstantUniversal.lean)
  evaluates at zero and constructs a constant section.
  [UniversalPath.lean](../../Solutions/LaarakkerOttenVanDenBerg2026/UniversalPath.lean)
  lifts pointwise paths to the small universal quantifier via function
  extensionality for the large product.

In both cases one inverse law computes strictly. For the other,
[Retraction.lean](../../Solutions/LaarakkerOttenVanDenBerg2026/Retraction.lean)
transports a path together with its triangle witness. This supplies both
half-adjoint equivalences without assuming uniqueness of identity proofs.

## Sized inductive algebras

Prove2Me accepted [the functoriality theorem](../../Solutions/LaarakkerOttenVanDenBerg2026/InductiveFunctoriality.lean)
in submission `40551c93-d4a8-40ba-abc9-ecd327d0241f`. It proves six of the
seven claims in `InductiveInfrastructure` for any core theory. The
[accepted reduction](InductiveReduction.lean) `86f9c38a-f263-4f6c-9592-94ab8fa1a171`
has just one open dependency, Lemma 7.

| Claim | Checked result |
| --- | --- |
| Proposition 4 | [Diamond](../../Solutions/LaarakkerOttenVanDenBerg2026/Diamond.lean) proves the bounded existential identity and composition laws. [WildAction](../../Solutions/LaarakkerOttenVanDenBerg2026/WildAction.lean) specializes the generic laws of a wild functor and proves the laws for the composite. |
| Lemma 8 | [ConstantAction](../../Solutions/LaarakkerOttenVanDenBerg2026/ConstantAction.lean) proves the two internal arrow laws. [ConstantLift](../../Solutions/LaarakkerOttenVanDenBerg2026/ConstantLift.lean) uses naturality of extraction to construct the required square for each full algebra morphism. |
| Proposition 10 | [ExistentialLaws](../../Solutions/LaarakkerOttenVanDenBerg2026/ExistentialLaws.lean) proves both arrow laws. [ExistentialLift](../../Solutions/LaarakkerOttenVanDenBerg2026/ExistentialLift.lean) uses naturality of the canonical map and the inverse selected by the internally quantified weak-commutation witness. |

Both lifts compute the prescribed underlying arrow. The proofs use the internal
identity type throughout. The standalone proof depends only on `propext` and
`Quot.sound`. Reproduce it from the repository root with

```sh
python3 missions/large-sizes/bundle.py sized_inductive_functoriality > /tmp/SizedFunctoriality.lean
lake env lean -DautoImplicit=false /tmp/SizedFunctoriality.lean
```

### Lemma 7 and fixed-point uniqueness

Prove2Me accepted reduction `d5082267-cee1-4fa4-a1af-7d1ebf74d947` of Lemma 7
to Lemma 1. [InitialFold](../../Solutions/LaarakkerOttenVanDenBerg2026/InitialFold.lean)
constructs the fold into every sized target using the actual bound proof
from each existential pair. [FoldUniqueness](../../Solutions/LaarakkerOttenVanDenBerg2026/FoldUniqueness.lean)
identifies the underlying arrows of any two morphisms without assuming Lemma 1.

[SolutionRetract](../../Solutions/LaarakkerOttenVanDenBerg2026/SolutionRetract.lean)
proves that the complete morphism type is a retract of the type of solutions
of the fold equation. This includes the proofs of the commuting squares.
The contraction of the latter type supplied by Lemma 1 therefore suffices.
The local theorem `inductive_infrastructure_of_lemma_1` makes the dependency
an explicit hypothesis. The command below produces the platform reduction
with an import of the mission statement for Lemma 1.

```sh
python3 missions/large-sizes/bundle.py lemma_7_sized_initiality > /tmp/SizedInitial.lean
```
