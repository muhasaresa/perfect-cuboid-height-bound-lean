"""Cross-check the manuscript index against the proof modules after a strict build."""
from pathlib import Path
import collections
import re
import subprocess
import sys


HERE = Path(__file__).resolve().parent
DOCS = HERE.parent
EXT = ("Vojta.", "VojtaConjecture.", "Theorems.", "EffectiveMordell.",
       "MordellPlaneCurves.", "CuboidCurves.")


def check(ok, message):
    if not ok:
        raise SystemExit(message)


def paths(file):
    check(re.fullmatch(r"[A-Za-z0-9_/]+\.lean", file) and not file.startswith("/"),
          f"Invalid module file {file}")
    top = file.split("/")[0]
    base = Path(".")
    src = Path(".")
    if top in ("Theorems", "New", "Final"):
        base = Path(".local/abc")
        src = base if top == "Final" else base / "src"
    elif top in ("CuboidCurves", "HeightKernel"):
        base = Path(".local/kernel-sato")
        if top == "CuboidCurves":
            src = base
    return src / file, base / ".lake/build/lib/lean" / Path(file).with_suffix(".olean")


def records(root, files):
    lookup = {}
    for file in files:
        source, obj = paths(file)
        check((root / source).is_file(), f"Missing source {source}")
        check((root / obj).is_file(), f"Missing object {obj}")
        lookup[obj.as_posix()] = file
    out = subprocess.check_output(["lean", "-j1", "--run", str(HERE / "Names.lean"),
                                   *sorted(lookup)], cwd=root, encoding="utf-8")
    found = collections.defaultdict(set)
    kinds = collections.defaultdict(set)
    for line in out.splitlines():
        obj, tag, decl = line.split("\t")
        # In a module with separate public, server and private parts the public
        # proposition can have an axiom-shaped record. Require a concrete entry.
        if tag in {"theorem", "definition", "inductive", "opaque"}:
            found[decl].add(lookup[obj])
            kinds[decl].add(tag)
    return found, kinds


def table():
    rows = []
    for line in (DOCS / "CORRESPONDENCE.md").read_text(encoding="utf-8").splitlines():
        if not line.startswith("|") or line.startswith(("|---", "| Reference ")):
            continue
        ref, _, names, files = [s.strip() for s in line.strip("|").split("|")]
        targets = re.findall(r"\x60([^\x60]+)\x60", names)
        modules = re.findall(r"\x60([^\x60]+)\x60", files)
        check(targets and modules, f"Missing names or modules at {ref}")
        rows.append((ref, targets, modules))
    return rows


def main(root):
    version = subprocess.check_output(["lean", "--version"], encoding="utf-8")
    check("4.36.0" in version and "611c117bfaf7" in version, "Use the pinned Lean 4.36.0 release")
    rows = table()
    files = {f for _, _, fs in rows for f in fs}
    found, kinds = records(root, files)
    seen = set()
    for ref, names, modules in rows:
        actual = set()
        for name in names:
            n = name if name.startswith(EXT) else "CuboidHeight." + name
            check(len(found[n]) == 1, f"{ref} has a missing or ambiguous declaration {n}")
            actual.update(found[n])
            seen.add(n)
        check(actual == set(modules), f"Wrong source at {ref} for {names}")
    check((len(rows), len(seen), len(files)) == (72, 180, 74), "Unexpected index size")
    print(f"{len(rows)} rows, {len(seen)} distinct names, {len(files)} modules")


if __name__ == "__main__":
    check(len(sys.argv) == 1, "Run from the project root after the strict build")
    main(Path.cwd())
