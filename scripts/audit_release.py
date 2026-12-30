"""Fail closed on missing targets or any unexpected transitive axiom.

The reference mode pins the exact inherited lists of the unpatched
release. The standard mode accepts only the three ordinary Lean axioms.
"""
import argparse
from pathlib import Path

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
NATIVE = set(Path(__file__).with_name("sato_native.txt").read_text().splitlines())
CLASSIFIER = {n for n in NATIVE if any(f".{module}." in n for module in (
    "Completeness", "CongruenceSubgroups", "CuspMotionCongruence",
    "FiniteGroups", "ProjectiveCongruence"))}
if len(CLASSIFIER) != 6 or len(NATIVE) != 11:
    raise ValueError("unexpected Sato reference list")

REFERENCE = {
    "VojtaConjecture.statement": set(),
    "EffectiveMordell.statement": set(),
    "MordellPlaneCurves.statement": set(),
    "Theorems.vojta_explicit": set(),
    "Theorems.mordell_effective": set(),
    "Theorems.riemannRoch_genus": set(),
    "CuboidHeight.Inputs.verified_plane": set(),
    "CuboidHeight.Inputs.verified_plane_max": set(),
    "CuboidHeight.Inputs.verified_surface": set(),
    "CuboidHeight.theoremOne_of_genus": set(),
    "CuboidHeight.heightBound_of_genus": set(),
    "CuboidHeight.enumeration_of_genus": set(),
    "CuboidHeight.decision_of_genus": set(),
    "CuboidCurves.GaussBonnet.CuboidSections.AdmitsBallPullback.classified": CLASSIFIER,
    "CuboidHeight.Comparison.genus_of_pullback": CLASSIFIER,
    "CuboidHeight.Comparison.genus_of_charts": CLASSIFIER,
    "CuboidCurves.Lauricella.Room.surfaceCharts": NATIVE,
    "CuboidCurves.Paper.geometricOpen_eq_nondegenerate": NATIVE,
    "CuboidHeight.Comparison.rational_open": NATIVE,
    "CuboidHeight.complex_genus": NATIVE,
    "CuboidHeight.lemmaTwo": NATIVE,
    "CuboidHeight.propositionNine": NATIVE,
    "CuboidHeight.theoremOne": NATIVE,
    "CuboidHeight.heightBound": NATIVE,
    "CuboidHeight.body_diagonal_lt": NATIVE,
    "CuboidHeight.enumeration": NATIVE,
    "CuboidHeight.decision": NATIVE,
    "CuboidHeight.ByBody.enumeration": NATIVE,
    "CuboidHeight.ByBody.decision": NATIVE,
    "CuboidHeight.ByBody.enumeration_J": NATIVE,
    "CuboidHeight.ByBody.decision_J": NATIVE,
    "CuboidHeight.Test.manuscript_checked": NATIVE,
    "CuboidHeight.Independent.strict": NATIVE,
    "CuboidHeight.Test.raw_checked": NATIVE,
    "CuboidHeight.Test.Paper.checked": NATIVE,
    "CuboidHeight.Test.decision_checked": NATIVE,
    "CuboidHeight.Test.chain_checked": NATIVE,
    "CuboidHeight.Candidate.Solution.primitive_scale": set(),
    "CuboidHeight.Candidate.Solution.unbounded": set(),
    "CuboidHeight.Candidate.Similar.perm": set(),
    "CuboidHeight.Chart.Equations.primitive": set(),
    "CuboidHeight.Represents.height": set(),
    "CuboidHeight.strict_rational_iff": set(),
    "CuboidHeight.Chart.Strict.cut_iff": set(),
    "CuboidHeight.rational_curve_of_cover": set(),
    "CuboidHeight.propositionNine_rational": NATIVE,
    "CuboidHeight.projective_bound": NATIVE,
    "CuboidHeight.all_lengths_lt": NATIVE,
    "CuboidHeight.finite_primitive": NATIVE,
    "CuboidHeight.finite_similarity": NATIVE,
    "CuboidHeight.ByBody.similarity_enumeration": NATIVE,
    "CuboidHeight.ByBody.decision_rational": NATIVE,
    "CuboidHeight.Test.rational_checked": NATIVE,
    "CuboidHeight.Test.similarity_checked": NATIVE,
    "CuboidHeight.Test.arithmetic_iff": set(),
    "CuboidHeight.Test.arithmetic_count": set(),
}


def audit(text, standard_only=True, report=print):
    checked = {}
    for line in text.splitlines():
        if line.startswith("AUDIT "):
            _, name, ax = line.split()
            if ax in checked.setdefault(name, set()):
                raise ValueError(f"duplicate axiom report: {name} {ax}")
            checked[name].add(ax)
    if set(checked) != set(REFERENCE):
        raise ValueError(f"target mismatch: {set(checked) ^ set(REFERENCE)}")
    for name, axioms in sorted(checked.items()):
        inherited = set() if standard_only else REFERENCE[name]
        # The elementary scaling argument uses no choice.
        standard = (STANDARD - {"Classical.choice"}
                    if name == "CuboidHeight.Candidate.Solution.primitive_scale" else STANDARD)
        expected = standard | inherited
        if axioms != expected:
            raise ValueError(f"axiom mismatch for {name}, extra {sorted(axioms - expected)}, "
                             f"missing {sorted(expected - axioms)}")
        report(f"{name} uses {len(standard)} standard and "
               f"{len(inherited)} inherited Sato native axioms")
    report(f"Passed {len(checked)} exact axiom checks")


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("log", type=Path)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--standard-only", action="store_true", help="strict check (default)")
    mode.add_argument("--reference", action="store_true", help="require the unmodified Sato lists")
    a = p.parse_args()
    audit(a.log.read_text(), standard_only=not a.reference)
