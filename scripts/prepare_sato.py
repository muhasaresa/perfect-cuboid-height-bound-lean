"""Prepare a private Sato target on the project's Mathlib pin.

Run from lean_height_bound after restoring Mathlib. The optional second
argument is a local directory of already downloaded release sources.
The release manifest and each copied source are checked in both modes.
"""
from hashlib import sha256
import json
from pathlib import Path
from subprocess import run
from sys import argv
from tempfile import TemporaryDirectory

SATO = "c95c2665b483d808360fc2d68e234a322d40f4af"
SHA = "8a0aac62cb57dad054121859050c17bae3674c16021cd0120419a216ec242b45"

LAKE = """name = "CuboidHeightSato"
version = "1.0.0"
defaultTargets = ["CuboidCurves.PaperExceptional"]
allowNonModules = true

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
rev = "v4.36.0"

[[lean_lib]]
name = "RiemannRoch"
leanOptions = {autoImplicit = false}

[[lean_lib]]
name = "CuboidCurves"
"""


def prepare(source, out):
    packages = Path(".lake/packages").resolve(strict=True)
    checksums = (source / "SHA256SUMS").read_bytes()
    if sha256(checksums).hexdigest() != SHA:
        raise ValueError("unrecognized Sato release manifest")
    out.mkdir(parents=True, exist_ok=False)
    count = 0
    for line in checksums.decode().splitlines():
        digest, name = line.split("  ", 1)
        if name == "lean-toolchain" or name.startswith("CuboidCurves/"):
            dest = out / name
        elif name.startswith("vendor/riemann-roch/RiemannRoch/"):
            dest = out / name.removeprefix("vendor/riemann-roch/")
        else:
            continue
        data = (source / name).read_bytes()
        if sha256(data).hexdigest() != digest:
            raise ValueError(f"unexpected Sato source: {name}")
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
        count += 1
    if (out / "lean-toolchain").read_bytes() != Path("lean-toolchain").read_bytes():
        raise ValueError("incompatible Lean toolchain")
    manifest = Path("lake-manifest.json").read_text()
    if json.loads(manifest)["name"] != "CuboidHeight":
        raise ValueError("wrong project manifest")
    (out / "lake-manifest.json").write_text(manifest.replace('"CuboidHeight"', '"CuboidHeightSato"'))
    (out / "lakefile.toml").write_text(LAKE)
    (out / ".lake").mkdir()
    (out / ".lake/packages").symlink_to(packages, target_is_directory=True)
    print(f"Verified {count} source inputs at {SATO}")


def main():
    kernel = argv[1:2] == ["--kernel"]
    if kernel:
        del argv[1]

    def build(source):
        out = Path(argv[1])
        prepare(source, out)
        if kernel:
            from kernel_overlay import install
            install(out)

    if len(argv) == 3:
        build(Path(argv[2]))
        return
    if len(argv) != 2:
        raise SystemExit("usage: prepare_sato.py [--kernel] FRESH_OUTPUT [RELEASE_DIRECTORY]")
    with TemporaryDirectory() as tmp:
        source = Path(tmp)
        run(["git", "init", "-q", tmp], check=True)
        run(["git", "fetch", "--depth=1", "https://github.com/aomussi/perfect-cuboid-lean.git",
             SATO], cwd=source, check=True)
        run(["git", "-c", "core.autocrlf=false", "checkout", "--detach", SATO],
            cwd=source, check=True)
        build(source)


if __name__ == "__main__":
    main()
