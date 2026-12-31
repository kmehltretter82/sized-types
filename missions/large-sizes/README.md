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

## Main theorem

[Main.lean](Main.lean) is the accepted Prove2Me **reduction** `4c7c0f56-907a-446c-af59-620d262a679d`.
It imports platform statements. The [upload templates](../../uploads/revision2)
deliberately have placeholder bodies, even for solved statements. They are separate
from the checked proof build.

The model part combines core soundness with the four canonical parametricity
equivalences and their substitution laws. The abstract part applies the
polynomial corollaries of Theorems 11 and 23. A PER isomorphism alone does
not identify an internal canonical map or its reindexing behavior.

The remaining mission milestones are Lemma 1, Propositions 2–3, the sized
inductive construction (Lemmas 7–8 and Proposition 10), Theorem 11 and
Theorem 23. The concrete model's extensional identity proofs cannot be
used to assume proof irrelevance in those abstract theorems.
