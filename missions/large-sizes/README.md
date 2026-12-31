# Constructing (Co)inductive Types via Large Sizes

The [Prove2Me mission](https://prove2.me/missions/e8c57344-ae66-46bc-a43b-910ec1a46ca6)
for [Laarakker, Otten and van den Berg, FSCD 2026](https://doi.org/10.4230/LIPIcs.FSCD.2026.21)
was completed on 31 December 2026. All six milestones and the
[main theorem](https://prove2.me/theorems/0b2588d3-ad31-4887-a32a-7431c5782f6a)
are proved.

[FullMission.lean](../../Solutions/LaarakkerOttenVanDenBerg2026/FullMission.lean) combines a consistent assembly
model with polynomial inductive and coinductive encodings in every
parametric theory. The abstract proofs use internal paths, including paths
between witnesses of the algebra and coalgebra equations. They do not
assume uniqueness of identity proofs in the abstract theory.

| Milestone on Prove2Me | Checked Lean proof |
| --- | --- |
| [Lemma 1](https://prove2.me/theorems/c3978ca1-ca83-41fa-83e1-009c927e6428) | [Contractibility of fixed points](../../Solutions/LaarakkerOttenVanDenBerg2026/UniqueFix.lean) |
| [Propositions 2 and 3](https://prove2.me/theorems/f1c966b1-2d31-4dc8-85b6-7b170b3cd92a) | [Quantifier equivalences](../../Solutions/LaarakkerOttenVanDenBerg2026/Milestones.lean) |
| [Lemmas 7 and 8 and Proposition 10](https://prove2.me/theorems/ff58a569-cab4-4ef8-aa22-a728e2e1ea71) | [Sized inductive algebras](../../Solutions/LaarakkerOttenVanDenBerg2026/InductiveInfrastructure.lean) |
| [Theorem 11](https://prove2.me/theorems/11e739f8-4651-4c8a-975e-c38f104fe8ea) | [Inductive types](../../Solutions/LaarakkerOttenVanDenBerg2026/Encodings/Theorem11.lean) |
| [Theorem 23](https://prove2.me/theorems/0f9af43d-988d-42a8-914b-d1627a83d205) | [Coinductive types](../../Solutions/LaarakkerOttenVanDenBerg2026/Encodings/Theorem23.lean) |
| [Lemmas 15 and 17 and Proposition 31](https://prove2.me/theorems/02611dd5-3b5f-45a6-bfe2-bed624d1e492) | [Category of assemblies](../../Solutions/LaarakkerOttenVanDenBerg2026/Category.lean) |

## Reproduce the proofs

The repository retains Lean 4.33.1 and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`, the versions used for the
Prove2Me submissions. For a local check with
[Leap 4.36-0.20](https://github.com/zksecurity/leap/releases/tag/4.36-0.20)
and Python 3.9 or later, run these commands from the repository root.

```sh
python3 missions/large-sizes/bundle.py --check
work=$(mktemp -d)
python3 missions/large-sizes/leap/prepare.py "$work/large-sizes"
cd "$work/large-sizes"
leap build --wfail +Solutions.LaarakkerOttenVanDenBerg2026.Checked
leap lean Solutions/LaarakkerOttenVanDenBerg2026/FullMission.lean
```

[The preparation script](leap/prepare.py) creates a separate project for
Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
It downloads source archives from GitHub and checks their [SHA-256 digests](leap/archives.json).
Use `--archives DIR` to read the same archives offline. The
[compatibility module](leap/Mathlib/Logic/Basic.lean) re-exports the renamed
Mathlib import and proves the old forms of `ULift.ext`, `dif_pos` and `dif_neg`
inside the mission namespace. The three Revision 2 definitions and all
proofs are copied unchanged.

[Checked.lean](../../Solutions/LaarakkerOttenVanDenBerg2026/Checked.lean) prints the axiom dependencies of the six
milestones, the main theorem and intermediate results. The encoding theorems
use only `propext` and `Quot.sound`. The full theorem also uses `Classical.choice`.

## Prove2Me submissions

[Main.lean](Main.lean) is the accepted server reduction
`4c7c0f56-907a-446c-af59-620d262a679d`. It imports the platform statements
for the two assembly results and both encoding theorems. All four have
accepted proofs. The local proof imports their implementations directly.
The [upload templates](../../uploads/revision2) contain placeholders for
the server and stay outside the checked import graph.

The `--check` option compares three generated files against the hashes
of the accepted submissions. To write the individual solutions from
the repository root, run

```sh
python3 missions/large-sizes/bundle.py lemma_1_unique_fix > Lemma1.lean
python3 missions/large-sizes/bundle.py theorem_11_inductive_types > Theorem11.lean
python3 missions/large-sizes/bundle.py theorem_23_coinductive_types > Theorem23.lean
```

Each file declares a top-level `solution` and is intended for separate use.

| Result | Accepted submission |
| --- | --- |
| Lemma 1 | `44311e41-b38e-41a6-b8e8-691aba559419` |
| Theorem 11 | `f9e0fe9a-abe9-4b8c-b083-bde6c965807e` |
| Theorem 23 | `97ab7c78-97b4-4c83-bd90-88ca0af0a55b` |

## Concrete model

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

The bundler also accepts `core_soundness`, `parametricity`,
`proposition_2`, `proposition_3` and `sized_inductive_functoriality`.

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

[SolutionPaths.lean](../../Solutions/LaarakkerOttenVanDenBerg2026/SolutionPaths.lean) transports the unfolding
witness along a change of the underlying section. [UniqueFix.lean](../../Solutions/LaarakkerOttenVanDenBerg2026/UniqueFix.lean)
uses the computation law for the comparison to relate this witness to
the second solution. The resulting path between pairs proves Lemma 1.
[ModelFixedPoint.lean](../../Solutions/LaarakkerOttenVanDenBerg2026/ModelFixedPoint.lean) gives a separate proof
specific to the assembly model.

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
uses Lemma 7, now proved from Lemma 1.

| Claim | Checked result |
| --- | --- |
| Proposition 4 | [Diamond](../../Solutions/LaarakkerOttenVanDenBerg2026/Diamond.lean) proves the bounded existential identity and composition laws. [WildAction](../../Solutions/LaarakkerOttenVanDenBerg2026/WildAction.lean) specializes the generic laws of a wild functor and proves the laws for the composite. |
| Lemma 8 | [ConstantAction](../../Solutions/LaarakkerOttenVanDenBerg2026/ConstantAction.lean) proves the two internal arrow laws. [ConstantLift](../../Solutions/LaarakkerOttenVanDenBerg2026/ConstantLift.lean) uses naturality of extraction to construct the required square for each full algebra morphism. |
| Proposition 10 | [ExistentialLaws](../../Solutions/LaarakkerOttenVanDenBerg2026/ExistentialLaws.lean) proves both arrow laws. [ExistentialLift](../../Solutions/LaarakkerOttenVanDenBerg2026/ExistentialLift.lean) uses naturality of the canonical map and the inverse selected by the internally quantified weak-commutation witness. |

Both lifts compute the prescribed underlying arrow. The proofs use the internal
identity type throughout. The standalone proof depends only on `propext` and `Quot.sound`.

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
[InductiveInfrastructure.lean](../../Solutions/LaarakkerOttenVanDenBerg2026/InductiveInfrastructure.lean)
supplies this proof of Lemma 1 to both Lemma 7 and the joint milestone.

## Theorem 11

[Initial.lean](../../Solutions/LaarakkerOttenVanDenBerg2026/Encodings/Initial.lean) transfers initiality to the
existential encoding. [Transpose.lean](../../Solutions/LaarakkerOttenVanDenBerg2026/Encodings/Transpose.lean)
relates arrows on either side of the adjunction, and
[Square.lean](../../Solutions/LaarakkerOttenVanDenBerg2026/Encodings/Square.lean) transports the full commuting
square. [Interchange.lean](../../Solutions/LaarakkerOttenVanDenBerg2026/Encodings/Interchange.lean) proves that the
polynomial functor satisfies the required weak commutation law for
the specified existential comparison.

## Theorem 23

[SizedTerminal.lean](../../Solutions/LaarakkerOttenVanDenBerg2026/Encodings/SizedTerminal.lean) uses Lemma 1
to contract the type of sized coalgebra morphisms.
[Terminal.lean](../../Solutions/LaarakkerOttenVanDenBerg2026/Encodings/Terminal.lean) transfers terminality to the
universal encoding. [CoPolynomial.lean](../../Solutions/LaarakkerOttenVanDenBerg2026/Encodings/CoPolynomial.lean)
proves the polynomial comparison invertible. The two polynomial results
combine in [Combined.lean](../../Solutions/LaarakkerOttenVanDenBerg2026/Encodings/Combined.lean) to give the abstract
half of the main theorem.
