"""Prepare a fresh abc-lean checkout for the three Sutherland bridge builds.

Run from lean_height_bound with a new output directory as the only argument.
No placeholder theorem is written to a Lean source file.
"""
from hashlib import sha256
from pathlib import Path
from subprocess import run, check_output
from sys import argv
from urllib.request import urlopen
import json

ABC = "6b1a33c1a32933e35fb9584b09ac00f74f4eea16"
AAC = "91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14"
MIT = "https://math.mit.edu/~drew/abc-lean/bridges/src/"
PUBLISHED = f"https://raw.githubusercontent.com/AndrewVSutherland/alpoge-anon-claude/{AAC}/statements/"
# Original statement, bridge, final solution.
HASHES = {
    "VojtaConjecture": (
        "85338fc1fa5666d25dfffaa21159c13a87d9a3db852a3f4a45e1ea6f7d69fcfd",
        "d1007a9d29302495d7411ee787832ce7d665c3ff3189e0f51748b183f8a1e41c",
        "3bac8bdc0660a81f7630e3b871c384a5dd5a5efe0830da646a47bb89d8cffff5"),
    "EffectiveMordell": (
        "ce2d991133cb7bb241af7d03752acc94153e3a9bbf44dcb7d242ba00b6bf226a",
        "72ec60de690cc645325e025fbab02e98617646bdcb0add109e2df4e2b9886c26",
        "ee042d09701eb42d924b9fab52394aa640a8fff63218820b2a5213bbbba18d57"),
    "MordellPlaneCurves": (
        "c13055d5ae5ec9e3734edc6b80d12c4aab876976b381642a136bb65ffc3b9b47",
        "977373bf77a75212bb626c7e7dc90d9de331447152671b8c8c092e2e0fef0c26",
        "54badb3e4d49ac3fc0be2cdadefe6c79ec5a11b5f4c252cc6316f98ee224c6c4"),
}


def fetch(url, digest):
    with urlopen(url, timeout=60) as r:
        data = r.read()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"source changed: {url}")
    return data


def replace(data, a, b):
    if data.count(a) != 1:
        raise ValueError(f"unexpected number of matches for {a}")
    return data.replace(a, b)


def main(out):
    packages = Path(".lake/packages").resolve(strict=True)
    out.mkdir(parents=True, exist_ok=False)

    def git(*args):
        run(["git", *args], cwd=out, check=True)

    git("init", "-q")
    git("remote", "add", "origin", "https://github.com/lsernau/abc-lean.git")
    git("fetch", "--depth=1", "origin", ABC)
    git("-c", "core.autocrlf=false", "checkout", "--detach", ABC)
    if check_output(["git", "rev-parse", "HEAD"], cwd=out).decode().strip() != ABC:
        raise ValueError("abc-lean commit mismatch")
    manifest = Path("lake-manifest.json")
    if json.loads(manifest.read_bytes())["packages"] != json.loads((out / manifest).read_bytes())["packages"]:
        raise ValueError("incompatible dependency pins")
    if Path("lean-toolchain").read_text() != (out / "lean-toolchain").read_text():
        raise ValueError("incompatible toolchain")
    (out / ".lake").mkdir()
    (out / ".lake/packages").symlink_to(packages, target_is_directory=True)
    additions = fetch(MIT + "lakefile-additions.toml",
                      "f6fa69d5057fa561b760a982c5f5498b73128d9667d18f029b764982d25c2937")
    with (out / "lakefile.toml").open("ab") as f:
        f.write(additions)
    for subdir in ("Statements", "Bridges", "Final"):
        (out / subdir).mkdir()
    for name, (sd, bd, fd) in HASHES.items():
        file = name + ".lean"
        statement = replace(fetch(PUBLISHED + file, sd),
                            b"theorem statement : Statement := sorry\n", b"")
        if b"sorry" in statement or b"admit" in statement:
            raise ValueError(file)
        (out / "Statements" / file).write_bytes(statement)
        (out / "Bridges" / file).write_bytes(fetch(MIT + "Bridges/" + file, bd))
        # Narrow imports only. No changes to any solution proof.
        final = replace(fetch(MIT + "Final/" + file, fd), b"import Theorems.All\n",
                        b"import Theorems.Mordell\nimport Theorems.Vojta\nimport Theorems.Sanity\n")
        (out / "Final" / file).write_bytes(final)


if __name__ == "__main__":
    main(Path(argv[1]))
