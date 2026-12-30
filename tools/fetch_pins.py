"""Optional shallow checkout of the nine public packages in lake-manifest.json.

Run once from a fresh project root on Linux before lake exe cache get.
This avoids downloading the full Git history of Mathlib. It installs no
toolchain and changes neither the manifest nor previously existing packages.
"""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory


def git(path, *args):
    return subprocess.check_output(["git", "-C", path, *args], text=True).strip()


def main():
    manifest = Path("lake-manifest.json")
    expected = next(line.split()[0] for line in Path("manifests/primary.sha256").read_text().splitlines()
                    if line.endswith("  lake-manifest.json"))
    if sha256(manifest.read_bytes()).hexdigest() != expected:
        raise SystemExit("Check the source distribution and the package manifest.")
    packages = json.loads(manifest.read_bytes())["packages"]
    dest = Path(".lake/packages")
    if dest.is_symlink() or dest.exists() or dest.parent.is_symlink():
        raise SystemExit("Expected a fresh project without a package directory.")
    dest.parent.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=dest.parent) as tmp:
        target = Path(tmp) / "packages"
        target.mkdir()
        for p in packages:
            name, url, pin = (p[k] for k in ("name", "url", "rev"))
            if not (re.fullmatch("[A-Za-z0-9_-]+", name) and re.fullmatch("[a-f0-9]{40}", pin)
                    and re.fullmatch(r"https://github\.com/leanprover(?:-community)?/[\w.-]+", url)):
                raise ValueError(name)
            directory = target / name
            directory.mkdir()
            print(name, pin, flush=True)
            git(directory, "init", "-q")
            git(directory, "remote", "add", "origin", url)
            git(directory, "fetch", "--quiet", "--depth=1", "--no-tags", "origin", pin)
            git(directory, "-c", "core.autocrlf=false", "checkout", "--quiet", "--detach", pin)
            if git(directory, "rev-parse", "HEAD") != pin:
                raise ValueError(name)
        if len(packages) != 9 or dest.exists() or dest.is_symlink():
            raise ValueError("unexpected package count or existing destination")
        target.rename(dest)
    print("Pinned Git sources ready. Next run lake exe cache get.")


if __name__ == "__main__":
    main()
