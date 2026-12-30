"""Check the exact prepared Lean inputs even when replay reuses a directory.

The digests include every source, not only modules loaded by the proof.
They also cover the toolchain, Lake configuration and package manifest.
Build output, Git internals and the shared private package cache are excluded.
"""
import argparse
from hashlib import sha256
from pathlib import Path
from subprocess import check_output

from prepare_inputs import ABC

EXPECTED = {
    "abc": (2527, "cfa21c71086999f59bf2e438efaa3eb6cd10bef29d40c8011e0a7133e48b6983"),
    "reference": (1095, "5e73c6736c2f0c3dde83936e3f166915bcfc88b9c1b664e8de5859dd7a4ac3fa"),
    "kernel": (1116, "f2856ece035e71d25249a48eef5d3f821e221e94f682c112203b45a721abcf3e"),
}


def fingerprint(root):
    files = [root / n for n in ("lake-manifest.json", "lakefile.toml", "lean-toolchain")]
    files.extend(root.glob("*.lean"))
    for d in root.iterdir():
        if d.is_dir() and not d.name.startswith("."):
            files.extend(d.rglob("*.lean"))
    records = {f.relative_to(root).as_posix(): sha256(f.read_bytes()).hexdigest() for f in files}
    data = "".join(f"{v}  {k}\n" for k, v in sorted(records.items()))
    return len(records), sha256(data.encode()).hexdigest()


def verify(root, kind):
    if kind == "abc":
        tip = check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
        if tip != ABC:
            raise ValueError(f"unexpected abc-lean checkout {tip}")
    actual = fingerprint(root)
    if actual != EXPECTED[kind]:
        raise ValueError(f"unexpected prepared {kind} sources: {actual}, expected {EXPECTED[kind]}")
    print(f"Verified {kind}: {actual[0]} source/configuration files ({actual[1]})")


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("kind", choices=EXPECTED)
    p.add_argument("root", type=Path)
    args = p.parse_args()
    verify(args.root, args.kind)
