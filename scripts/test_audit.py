"""Negative tests against the real transitive axiom report."""
from pathlib import Path
import sys
from audit_release import audit, NATIVE


def main(path, strict):
    text = path.read_text()
    audit(text, strict, report=lambda _: None)

    def reject(modified):
        try:
            audit(modified, strict, report=lambda _: None)
        except ValueError:
            return
        raise AssertionError("audit accepted a damaged report")

    target = "CuboidHeight.body_diagonal_lt"
    prefix = f"AUDIT {target} "
    others = "\n".join(s for s in text.splitlines() if not s.startswith(prefix)) + "\n"
    reject(others)
    reject(others + prefix + "propext\n")
    reject(text + "\n" + prefix + "unexpected\n")
    reject(text + "\n" + prefix + "Quot.sound\n")
    reject(text + "\nAUDIT Extra.target propext\n")
    if strict:
        reject(text + "\n" + prefix + sorted(NATIVE)[0] + "\n")
    else:
        try:
            audit(text, True, report=lambda _: None)
        except ValueError:
            pass
        else:
            raise AssertionError("reference unexpectedly passed strict verification")
    scaling = "AUDIT CuboidHeight.Candidate.Solution.primitive_scale "
    reject(text + "\n" + scaling + "Classical.choice\n")
    reject(text.replace(scaling + "propext\n", ""))
    print("Passed eight negative tests of the axiom audit")


if __name__ == "__main__":
    main(Path(sys.argv[1]), sys.argv[2] == "--standard-only")
