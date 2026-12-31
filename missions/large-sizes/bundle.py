"""Write a standalone Prove2Me solution to stdout from the checked modules."""

import argparse
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PAPER = "LaarakkerOttenVanDenBerg2026"
SOLUTIONS = ROOT / "Solutions" / PAPER
QUANTIFIERS = [
    "Pull", "PathSubstitution", "Equivalence", "Interchange", "Naturality",
    "ProductUniversal", "SmallElimination",
]


def module_source(name):
    return (SOLUTIONS / (name.replace(".", "/") + ".lean")).read_text()


def dependencies(root):
    """List local modules in import order, sharing common prerequisites."""
    ordered = []
    prefix = f"import Solutions.{PAPER}."

    def visit(name):
        if name in ordered:
            return
        for line in module_source(name).splitlines():
            if line.startswith(prefix):
                visit(line.removeprefix(prefix))
        ordered.append(name)

    visit(root)
    return ordered


PARTS = {
    "lemmas_7_8_and_prop_10": list(dict.fromkeys(
        dependencies("SolutionRetract") + dependencies("UniqueFix")
    )),
    "lemma_1_unique_fix": dependencies("UniqueFix"),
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
    "lemmas_7_8_and_prop_10": (
        "T.toCoreTheory.inductive_infrastructure_of_lemma_1 "
        "(fun A f ↦ T.toCoreTheory.lemma_1 A f)"
    ),
    "lemma_1_unique_fix": "T.lemma_1 A f",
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


ENCODINGS = {
    "theorem_11_inductive_types": "Encodings.Theorem11",
    "theorem_23_coinductive_types": "Encodings.Theorem23",
}


def encoding_bundle(name):
    """Inline the checked dependencies and rename just the final theorem."""
    parts = dependencies(ENCODINGS[name])
    main = module_source(parts.pop())
    declaration = main.split(f"theorem {name} ", 1)[1].split(f"\nend {PAPER}.V2", 1)[0].strip()
    print(f"import Definitions.Def_{PAPER}_EncodingRevision2")
    print(f"import Definitions.Def_{PAPER}_TheoryRevision2")
    print("import Mathlib.Logic.Equiv.Defs")
    for part in parts:
        lines = module_source(part).splitlines()
        print()
        print("\n".join(line for line in lines if not line.startswith("import ")).strip())
    print(f"\nopen {PAPER}.V2 {PAPER}.V2.Theory\n")
    print("universe u v w t\n")
    print("theorem solution " + declaration)


def bundle(name):
    if name in ENCODINGS:
        return encoding_bundle(name)
    abstract = name not in ("core_soundness", "parametricity")
    theorem = name if abstract else f"assembly_{name}"
    target = ROOT / "uploads" / "revision2" / f"Thm_{PAPER}_V2_{theorem}.lean"
    source = target.read_text()
    preamble, statement = source.split(f"theorem {theorem} ", 1)
    print(preamble.splitlines()[0])
    if name == "lemma_1_unique_fix":
        print(f"import Definitions.Def_{PAPER}_EncodingRevision2")
    if name == "lemma_7_sized_initiality":
        print(f"import Theorems.Thm_{PAPER}_V2_lemma_1_unique_fix")
    if abstract:
        print("import Mathlib.Logic.Equiv.Defs")
    for part in PARTS[name]:
        lines = module_source(part).splitlines()
        print("\n".join(line for line in lines if not line.startswith("import ")))
    scope = "Theory" if abstract else "Interpretation"
    print(f"\nopen {PAPER}.V2 {PAPER}.V2.{scope}\n")
    if name == "sized_inductive_functoriality":
        print("open Theory.QuantifierAdjunction")
    if abstract:
        print("universe u v w t\n")
    print("theorem solution " + statement.split(":= by")[0] + ":=")
    print("  " + PROOFS[name])


def check_accepted():
    """Compare generated proof files to the accepted Prove2Me downloads."""
    digests = {
        "lemma_1_unique_fix": "6368c54701192b259b6dca39aeb86bf31c97dca07cf0a5690b63be988fa09f9d",
        "theorem_11_inductive_types": "dd603bbdcad36185ed540fcb3e92a9813ba247fdd5cf024c48356212ac3854fb",
        "theorem_23_coinductive_types": "8829eab408fdb54246f396e9a7fb524f8305df56759a27540cfe6df4b3a664b8",
    }
    for name, digest in digests.items():
        with redirect_stdout(StringIO()) as output:
            bundle(name)
        data = output.getvalue().encode()
        if sha256(data).hexdigest() != digest:
            raise SystemExit(f"{name} differs from the accepted solution")
        print(f"{name} matches ({len(data):,} bytes)")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("name", nargs="?", choices=[*PARTS, *ENCODINGS])
    mode.add_argument("--check", action="store_true", help=check_accepted.__doc__)
    args = parser.parse_args()
    if args.check:
        check_accepted()
    else:
        bundle(args.name)
