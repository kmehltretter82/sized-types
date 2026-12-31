"""Write a standalone Prove2Me solution to stdout from the checked modules."""

import argparse
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PAPER = "LaarakkerOttenVanDenBerg2026"
SOLUTIONS = ROOT / "Solutions" / PAPER
QUANTIFIERS = [
    "Pull", "PathSubstitution", "Equivalence", "Interchange", "Naturality",
    "ProductUniversal", "SmallElimination",
]


def dependencies(root):
    """List local modules in import order, sharing common prerequisites."""
    ordered = []
    prefix = f"import Solutions.{PAPER}."

    def visit(name):
        if name in ordered:
            return
        for line in (SOLUTIONS / f"{name}.lean").read_text().splitlines():
            if line.startswith(prefix):
                visit(line.removeprefix(prefix))
        ordered.append(name)

    visit(root)
    return ordered


PARTS = {
    "lemma_7_sized_initiality": dependencies("SolutionRetract"),
    "sized_inductive_functoriality": dependencies("InductiveFunctoriality"),
    "proposition_2": QUANTIFIERS + ["SumContext", "SumExistential"],
    "proposition_3": QUANTIFIERS + [
        "Retraction", "SizeIndependence", "ConstantExistential", "UniversalPath",
        "ConstantUniversal",
    ],
    "core_soundness": ["Recursion", "Extensionality", "Core"],
    "parametricity": [
        "Extensionality", "Bound", "Quantifiers", "Realization", "Existential",
        "Stable", "Parametricity",
    ],
}
PROOFS = {
    "lemma_7_sized_initiality": (
        "fun _ D ↦ T.toCoreTheory.lemma_7_of_lemma_1 D "
        "(fun A f ↦ lemma_1_unique_fix T.toCoreTheory A f)"
    ),
    "sized_inductive_functoriality": "T.inductive_functoriality",
    "proposition_3": "T.proposition_3",
    "proposition_2": "T.proposition_2",
    "core_soundness": "core_soundness",
    "parametricity": "⟨Realization.laws, Realization.laws_natural⟩",
}


def bundle(name):
    abstract = name not in ("core_soundness", "parametricity")
    theorem = name if abstract else f"assembly_{name}"
    target = ROOT / "uploads" / "revision2" / f"Thm_{PAPER}_V2_{theorem}.lean"
    source = target.read_text()
    preamble, statement = source.split(f"theorem {theorem} ", 1)
    print(preamble.splitlines()[0])
    if name == "lemma_7_sized_initiality":
        print(f"import Theorems.Thm_{PAPER}_V2_lemma_1_unique_fix")
    if abstract:
        print("import Mathlib.Logic.Equiv.Defs")
    for part in PARTS[name]:
        lines = (SOLUTIONS / f"{part}.lean").read_text().splitlines()
        print("\n".join(line for line in lines if not line.startswith("import ")))
    scope = "Theory" if abstract else "Interpretation"
    print(f"\nopen {PAPER}.V2 {PAPER}.V2.{scope}\n")
    if name == "sized_inductive_functoriality":
        print("open Theory.QuantifierAdjunction")
    if abstract:
        print("universe u v w t\n")
    print("theorem solution " + statement.split(":= by sorry")[0] + ":=")
    print("  " + PROOFS[name])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("name", choices=PARTS)
    bundle(parser.parse_args().name)
