"""Write a standalone Prove2Me solution to stdout from the checked modules."""

import argparse
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PAPER = "LaarakkerOttenVanDenBerg2026"
SOLUTIONS = ROOT / "Solutions" / PAPER
PARTS = {
    "core_soundness": ["Recursion", "Extensionality", "Core"],
    "parametricity": [
        "Extensionality", "Bound", "Quantifiers", "Realization", "Existential",
        "Stable", "Parametricity",
    ],
}
PROOFS = {
    "core_soundness": "core_soundness",
    "parametricity": "⟨Realization.laws, Realization.laws_natural⟩",
}


def bundle(name):
    target = ROOT / "uploads" / "revision2" / f"Thm_{PAPER}_V2_assembly_{name}.lean"
    source = target.read_text()
    preamble, statement = source.split(f"theorem assembly_{name} :", 1)
    print(preamble.splitlines()[0])
    for part in PARTS[name]:
        lines = (SOLUTIONS / f"{part}.lean").read_text().splitlines()
        print("\n".join(line for line in lines if not line.startswith("import ")))
    print(f"\nopen {PAPER}.V2 {PAPER}.V2.Interpretation\n")
    print("theorem solution :" + statement.split(":= by sorry")[0] + ":=")
    print("  " + PROOFS[name])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("name", choices=PARTS)
    bundle(parser.parse_args().name)
