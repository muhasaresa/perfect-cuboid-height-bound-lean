"""Check the external tools on a real small proof, then require specific failures."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = "CuboidHeight.Test.arithmetic_count"


def require(condition, reason):
    if not condition:
        raise RuntimeError(reason)


def run(cmd, data, success, expected):
    proc = subprocess.run(cmd, input=data, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    out = proc.stdout.decode("utf-8", errors="replace")
    require((proc.returncode == 0) == success and expected in out,
            (cmd, proc.returncode, expected, out[-1500:]))
    print(Path(cmd[0]).name, "accepted" if success else "rejected", expected)


def main():
    cfg = json.loads(Path(__file__).with_name("nanoda.json").read_text(encoding="utf-8"))
    cfg["pp_declars"] = [ROOT]
    require(set(cfg["permitted_axioms"]) == {"propext", "Classical.choice", "Quot.sound"}
            and cfg["unpermitted_axiom_hard_error"] and not cfg["unsafe_permit_all_axioms"],
            "check the Nanoda configuration")
    data = sys.stdin.buffer.read()
    prefix, line, empty = data.rsplit(b"\n", 2)
    end = json.loads(line)
    require(empty == b"" and end["thm"]["type"] != end["thm"]["value"], "unexpected last line")
    # In memory only, replace the proof with its proposition, which has type Prop.
    end["thm"]["value"] = end["thm"]["type"]
    bad = prefix + b"\n" + json.dumps(end, separators=(",", ":")).encode() + b"\n"
    with tempfile.TemporaryDirectory() as d:
        path = Path(d, "config.json")
        path.write_text(json.dumps(cfg), encoding="utf-8")
        nano = ["nanoda_bin", str(path)]
        four = ["lean4lean", "--import", "/dev/stdin"]
        run(nano, data, True, "Checked 3509 declarations with no errors")
        run(four, data, True, "checked 3120 declarations")
        run(nano, bad, False, "assertion failed: self.def_eq(u, v)")
        run(four, bad, False, "declaration type mismatch, '" + ROOT + "'")
        cfg["permitted_axioms"].remove("Classical.choice")
        path.write_text(json.dumps(cfg), encoding="utf-8")
        run(nano, data, False, 'unpermitted axiom "Classical.choice"')


if __name__ == "__main__":
    main()
