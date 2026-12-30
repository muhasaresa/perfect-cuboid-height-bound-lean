"""Verify the toolchain and the Git package cache used for a clean replay."""
import json
from pathlib import Path
from subprocess import check_output, run

LEAN = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"


def main():
    version = check_output(["lean", "--version"], text=True).strip()
    if LEAN not in version or "version 4.36.0" not in version:
        raise ValueError(f"unexpected Lean binary: {version}")
    print(version)
    packages = json.loads(Path("lake-manifest.json").read_bytes())["packages"]
    if [p["rev"] for p in packages if p["name"] == "mathlib"] != [MATHLIB]:
        raise ValueError("unexpected Mathlib pin")
    for pkg in packages:
        source = Path(".lake/packages") / pkg["name"]
        actual = check_output(["git", "rev-parse", "HEAD"], cwd=source, text=True).strip()
        if actual != pkg["rev"]:
            raise ValueError(f"{source}: expected {pkg['rev']} but found {actual}")
        run(["git", "diff", "--quiet", "HEAD", "--"], cwd=source, check=True)
        print(f"{pkg['name']} {actual}")


if __name__ == "__main__":
    main()
