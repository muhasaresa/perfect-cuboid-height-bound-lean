"""Check the independent statement, then reject changes to its text.

From the completed project root use lake env python3 verification/specification.py.
No project source or object is modified.
"""
from pathlib import Path
import subprocess


def run(data):
    return subprocess.run(["lean", "-j1", "-DautoImplicit=false", "--stdin"],
                          input=data, text=True, encoding="utf-8",
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


s = Path(__file__).with_name("Specification.lean").read_text(encoding="utf-8")
p = run(s)
print(p.stdout, end="", flush=True)
p.check_returncode()
if sum(line.startswith("Matched ") for line in p.stdout.splitlines()) != 15:
    raise ValueError("expected fifteen successful comparisons")

cases = [
    ("2 ^ h", "3 ^ h", "Test.reference"),
    ("0 < d →", "1 < d →", "Test.raw"),
    ("p ^ 2 = b", "p ^ 2 = a", "Test.raw"),
    ("Nat.gcd a b", "Nat.gcd a d", "Test.raw"),
    ("tower 6 (10 ^ 21 + 1)", "tower 6 (10 ^ 21 + 2)", "Test.raw"),
    ("2000000000", "2000000001", "Paper.B"),
    ("(x + 10) 6", "(x + 10) 5", "Paper.sizes"),
    ("40000000000000000", "4000000000000000", "Paper.B"),
    ("6 * B R W", "5 * B R W", "Paper.budget"),
    ("Real.log (c : ℝ) ≤", "Real.log (c : ℝ) <", "Paper.statement"),
    ("^ 18", "^ 17", "Paper.statement"),
    ("< tower 6", "≤ tower 6", "Test.raw"),
    ("+ 1)) = true ↔", "+ 1)) = true →", "Test.manuscript_checked"),
    ("= true ↔", "= false ↔", "Test.manuscript_checked"),
    ("(tower 6 (10 ^ 21 + 1)) = true", "(tower 5 (10 ^ 21 + 1)) = true", "Test.manuscript_checked"),
    ("∧ 0 < r ∧", "∧ 1 < r ∧", "Test.manuscript_checked")
]
for a, b, n in cases:
    if a not in s:
        raise ValueError(f"missing comparison text: {a}")
    p = run(s.replace(a, b, 1))
    lines = [x for x in p.stdout.splitlines() if "error:" in x]
    if (p.returncode == 0 or len(lines) != 1 or "unexpected" not in lines[0]
            or not lines[0].endswith(n)):
        raise ValueError((a, b, p.stdout))
    print(f"Rejected {a!r} changed to {b!r} at {n}", flush=True)
print("Rejected all", len(cases), "changes to the comparison text")
