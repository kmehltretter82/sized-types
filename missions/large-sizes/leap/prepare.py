"""Prepare the Large Sizes proof in a new, independent Leap 4.36 workspace."""

import argparse
import hashlib
import io
import json
from pathlib import Path
import re
import tarfile
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
PAPER = "LaarakkerOttenVanDenBerg2026"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
DIGESTS = json.loads((HERE / "archives.json").read_text())


def archive(name, repo, revision, cache):
    filename = name + ".tar.gz"
    if cache is None:
        url = f"https://codeload.github.com/{repo}/tar.gz/{revision}"
        with urlopen(url, timeout=120) as response:
            data = response.read()
    else:
        data = (cache / filename).read_bytes()
    if hashlib.sha256(data).hexdigest() != DIGESTS[filename]:
        raise SystemExit(f"Unexpected digest for {filename}")
    return tarfile.open(fileobj=io.BytesIO(data), mode="r|gz")


def dependencies(cache, dest):
    """Read the pinned Mathlib manifest and index sources without extracting paths."""
    sources = {}
    packages = [("mathlib", "leanprover-community/mathlib4", MATHLIB)]
    for name, repo, revision in packages:
        with archive(name, repo, revision, cache) as files:
            for entry in files:
                if not entry.isfile():
                    continue
                path = entry.name.partition("/")[2]
                if name == "mathlib" and path == "lake-manifest.json":
                    for dep in json.load(files.extractfile(entry))["packages"]:
                        if dep["name"] + ".tar.gz" not in DIGESTS:
                            continue
                        packages.append((dep["name"], dep["url"].removeprefix("https://github.com/"),
                                         dep["rev"]))
                elif path.endswith(".lean"):
                    sources[path] = files.extractfile(entry).read()
                elif name == "proofwidgets" and re.fullmatch(r"widget/js/[\w.-]+\.js", path):
                    (dest / path).parent.mkdir(exist_ok=True, parents=True)
                    (dest / path).write_bytes(files.extractfile(entry).read())
    return sources


def prepare(dest, cache):
    dest.mkdir(parents=True, exist_ok=False)
    sources = dependencies(cache, dest)
    seen = set()
    pending = [f"Solutions.{PAPER}.Checked"]
    while pending:
        mod = pending.pop()
        top = mod.split(".")[0]
        if mod in seen or top in {"Lean", "Init", "Std", "Lake", "Leanc", "LeanChecker"}:
            continue
        seen.add(mod)
        path = mod.replace(".", "/") + ".lean"
        if top in {"Definitions", "Solutions"}:
            data = (REPO / path).read_bytes()
        elif mod == "Mathlib.Logic.Basic":
            data = (HERE / path).read_bytes()
        else:
            data = sources[path]
        (dest / path).parent.mkdir(parents=True, exist_ok=True)
        (dest / path).write_bytes(data)
        header = data.decode().split("/-!", 1)[0]
        pending.extend(re.findall(
            r"^(?:(?:public|private|meta)[ \t]+)*import[ \t]+(?:all[ \t]+)?([A-Z][\w.]+)",
            header, re.MULTILINE))

    config = ['name = "LargeSizesModel"', f'defaultTargets = ["+Solutions.{PAPER}.Checked"]']
    for lib in sorted({mod.split(".")[0] for mod in seen}):
        config.extend(["", "[[lean_lib]]", f'name = "{lib}"'])
        if lib in {"Solutions", "Definitions"}:
            config.append("leanOptions = {autoImplicit = false, maxHeartbeats = 200000, warningAsError = true}")
    (dest / "lakefile.toml").write_text("\n".join(config) + "\n")
    (dest / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n")
    print(f"Prepared {len(seen)} modules in {dest}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path, help="new directory outside the checkout")
    parser.add_argument("--archives", type=Path, help="read the pinned archives from this directory offline")
    args = parser.parse_args()
    if args.destination.resolve().is_relative_to(REPO):
        parser.error("Choose a destination outside the repository")
    prepare(args.destination, args.archives)
