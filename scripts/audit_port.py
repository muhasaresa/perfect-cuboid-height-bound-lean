"""Fingerprint the selected Sato and Riemann-Roch sources after patching.

This verifies the shape and origin of the port. The logical checks are the
Lean certificate audit, the endpoint audit and empty-kernel replay.
"""
import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re

DIGEST = "b05d813d1fef8c564c7a09fe241c4e781f79e55dd55772692b471347966e201d"
COUNTS = {"CuboidCurves": 576, "HeightKernel": 21, "RiemannRoch": 29}
IMPORT = re.compile(r"^(?:public )?(?:meta )?import ((?:CuboidCurves|RiemannRoch|HeightKernel)\.\S+)")


def verify(source, require_build=True):
    pending = ["CuboidCurves.PaperExceptional"]
    files = {}
    while pending:
        name = pending.pop()
        path = name.replace(".", "/") + ".lean"
        if path in files:
            continue
        data = (source / path).read_bytes()
        files[path] = sha256(data).hexdigest()
        if require_build:
            obj = (source / ".lake/build/lib/lean" / path).with_suffix(".olean")
            if not obj.is_file():
                raise ValueError(f"missing object for {path}")
        for line in data.decode("utf-8").splitlines():
            if imp := IMPORT.match(line.strip()):
                pending.append(imp[1])
            if re.search(r"\b(native_decide|sorry|unsafe|axiom)\b", line):
                raise ValueError(f"unexpected declaration or tactic in {path}: {line}")
    digest = sha256("".join(f"{v}  {k}\n" for k, v in sorted(files.items())).encode()).hexdigest()
    counts = Counter(path.split("/")[0] for path in files)
    if counts != COUNTS or digest != DIGEST:
        raise ValueError(f"unexpected kernel port contents: {counts}, {digest}")
    print(f"Verified {len(files)} selected source hashes ({digest})")
    if require_build:
        print("All selected objects present")


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("port", type=Path)
    p.add_argument("--sources-only", action="store_true")
    args = p.parse_args()
    verify(args.port, not args.sources_only)
