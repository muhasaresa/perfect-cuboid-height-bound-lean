"""Reject changes to either the raw hypotheses or the paper's constants.

Elaborate temporary, self-contained copies, never the project sources in place.
Run with 'lake env python3 scripts/test_mutations.py' after building Mathlib.
"""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import re


def read(name):
    return Path(name).read_text(encoding="utf-8")


def assemble():
    # Keep only the declarations of the specification and the raw equivalence.
    basic = read("CuboidHeight/Basic.lean").split("/-- The body diagonal")[0]
    target = read("CuboidHeight/Target.lean").split("theorem TheoremOne.heightBound")[0]
    target = target[target.index("namespace CuboidHeight"):]
    raw = read("Tests/Raw.lean").split("example :")[0]
    raw = raw[raw.index("namespace CuboidHeight.Test"):]
    return ("import Mathlib.Analysis.SpecialFunctions.Log.Basic\n" + basic +
            "\nend CuboidHeight\n" + target + "\nend CuboidHeight\n" + raw +
            "\nend CuboidHeight.Test\n")


def formulas():
    basic = read("CuboidHeight/Basic.lean").split("/-- The body diagonal")[0]
    formula = read("Tests/Formula.lean")
    return basic + "\nend CuboidHeight\n" + formula[formula.index("namespace CuboidHeight.Test.Paper"):]


def check(path, text, reject, theorem="raw_iff"):
    path.write_text(text, encoding="utf-8")
    proc = run(["lean", "-j1", "-DautoImplicit=false", str(path)], capture_output=True, text=True, timeout=90)
    output = proc.stdout + proc.stderr
    start = text[:text.index("theorem " + theorem)].count("\n") + 1
    stop = next((i for i, line in enumerate(text.splitlines(), 1)
                 if i > start and line.startswith(("theorem ", "#print "))), len(text.splitlines()) + 1)
    errors = re.findall(r"\.lean:(\d+):\d+: error", output)
    if reject:
        if (proc.returncode != 1 or not errors or not start <= min(map(int, errors)) < stop or
                "timeout" in output or "recursion depth" in output):
            raise RuntimeError(f"expected an error in {theorem}, got {output}")
    elif proc.returncode != 0:
        raise RuntimeError(output)
    print(path.stem, f"rejected in {theorem}" if reject else "checked")


mutations = [
    ("Ordering", "gcd a b) d = 1", "gcd a b) d = 1 ∧ a ≤ b"),
    ("WrongFace", "faceP : p ^ 2 = b", "faceP : p ^ 2 = a"),
    ("WeakBound", "Primitive a b d → c < U", "Primitive a b d → c ≤ U"),
]

constant_mutations = [
    ("PlaneFirst", "2 * 10 ^ 9", "2 * 10 ^ 8", "B_eq"),
    ("PlaneSecond", "4 * 10 ^ 16", "4 * 10 ^ 15", "B_eq"),
    ("CoverDegree", "16 * l", "15 * l", "sizes_eq"),
    ("Rows", "(l + 10) 6", "(l + 10) 5", "sizes_eq"),
    ("Determinant", "D l ^ 2 + 20", "D l ^ 2 + 19", "sizes_eq"),
    ("Factor", "(R l + 2) + 4", "(R l + 2) + 3", "sizes_eq"),
    ("Surface", "32 * l ^ 2", "31 * l ^ 2", "budget_eq"),
    ("Vertical", "max (6 * W l)", "max (5 * W l)", "budget_eq"),
    ("Mordell", "6 * planeBound", "5 * planeBound", "budget_eq"),
    ("Resultant", "12 * R l", "11 * R l", "budget_eq"),
]

if __name__ == "__main__":
    with TemporaryDirectory() as d:
        base = assemble()
        check(Path(d) / "Control.lean", base, False)
        for name, old, new in mutations:
            if old not in base:
                raise ValueError(old)
            check(Path(d) / (name + ".lean"), base.replace(old, new, 1), True)
        base = formulas()
        check(Path(d) / "Formula.lean", base, False, "B_eq")
        for name, old, new, theorem in constant_mutations:
            if old not in base.split("namespace CuboidHeight.Test.Paper")[0]:
                raise ValueError(old)
            check(Path(d) / (name + ".lean"), base.replace(old, new, 1), True, theorem)
