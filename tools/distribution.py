"""Check the source manifests. Optionally reproduce or compare the release ZIP.

Run from the project root with Python 3.9 or later. Uses only the standard
library. Git is needed only for --git. Use --fresh before a build.
"""
from argparse import ArgumentParser
from hashlib import sha1, sha256
from io import BytesIO
from pathlib import Path, PurePosixPath
import re
from subprocess import check_output
from zipfile import ZIP_STORED, ZipFile, ZipInfo

RELEASE = "manifests/distribution.sha256"
PINNED = {
    "manifests/primary.sha256": (161, "c5e9fe273bc64fcdac019e08a00a56301caa7af0c2cccbbfecb24bf496b362b9"),
    "manifests/supplementary.sha256": (10, "5b440f69e2a08b3c0a9196aa09833f253973466301359e6c5cd4d81230d40130"),
}
PREFIX = "lean_height_bound/"


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def parse(data):
    rows = data.decode("ascii").splitlines(keepends=True)
    result = {}
    for row in rows:
        m = re.fullmatch(r"([0-9a-f]{64})  ([A-Za-z0-9_./-]+)\n", row)
        require(m, "invalid manifest row")
        digest, path = m.groups()
        p = PurePosixPath(path)
        require(not p.is_absolute() and p.parts and path == p.as_posix() and
                not set(p.parts).intersection({"..", ".git", ".lake", ".local"}), path)
        require(path not in result, path)
        result[path] = digest
    require(result and list(result) == sorted(result), "expected sorted entries")
    require(len({p.casefold() for p in result}) == len(result), "name collision")
    return result


def read(path):
    p = Path(path)
    require(all(not d.is_symlink() for d in [p, *p.parents]), path)
    require(p.is_file() and p.resolve().is_relative_to(Path.cwd().resolve()), path)
    return p.read_bytes()


def check():
    files = {RELEASE: read(RELEASE)}
    listed = parse(files[RELEASE])
    require(RELEASE not in listed, "manifest must exclude itself")
    for name, digest in listed.items():
        data = read(name)
        require(sha256(data).hexdigest() == digest, f"changed file {name}")
        files[name] = data
    frozen = set()
    for name, (size, digest) in PINNED.items():
        require(listed[name] == digest, name)
        group = parse(files[name])
        require(len(group) == size and group.items() <= listed.items(), name)
        require(not frozen.intersection(group), name)
        frozen.update(group)
        print(name, len(group), digest)
    lean = [n for n in frozen if n.endswith(".lean")]
    lines = [x for n in lean for x in files[n].decode().splitlines()]
    require((len(lean), len(lines), sum(bool(s.strip()) for s in lines))
            == (135, 9055, 7603), "unexpected Lean source counts")
    extras = {n for n in files if n.endswith(".lean")} - frozen
    require(extras == {"readers/Jacobian.lean", "readers/Names.lean"}, "client set")
    print(len(files), "files including", RELEASE, sha256(files[RELEASE]).hexdigest())
    return files


def fresh(files, git):
    allowed = {parent for n in files for parent in Path(n).parents}
    def visit(directory):
        for p in directory.iterdir():
            require(not p.is_symlink(), p)
            if git and p == Path(".git"):
                continue
            if p.is_dir():
                require(p in allowed, p)
                visit(p)
            else:
                require(p.is_file() and p.as_posix() in files, p)
    visit(Path("."))


def git_tree(files):
    def git(*args):
        return check_output(["git", *args])
    require(git("rev-parse", "--show-prefix") == b"\n", "use the repository root")
    entries = git("ls-tree", "-rz", "HEAD").split(b"\0")[:-1]
    require(len(entries) == len(files), "different Git inventory")
    for entry in entries:
        info, name = entry.split(b"\t", 1)
        mode, kind, oid = info.split()
        require(mode == b"100644" and kind == b"blob", name)
        data = files[name.decode("ascii")]
        raw = b"blob " + str(len(data)).encode("ascii") + b"\0" + data
        require(sha1(raw).hexdigest().encode("ascii") == oid, name)
    print("Git blobs agree with the distribution", git("rev-parse", "HEAD").decode().strip())


def archive(files):
    output = BytesIO()
    with ZipFile(output, "w", allowZip64=False) as z:
        for name, data in sorted(files.items()):
            info = ZipInfo(PREFIX + name, (1980, 1, 1, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            z.writestr(info, data, compress_type=ZIP_STORED)
    with ZipFile(output) as z:
        require(z.testzip() is None, "ZIP integrity")
        require(z.namelist() == [PREFIX + p for p in sorted(files)], "ZIP inventory")
        for name, data in files.items():
            require(z.read(PREFIX + name) == data, name)
    return output.getvalue()


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--git", action="store_true", help="compare all files with Git HEAD")
    p.add_argument("--fresh", action="store_true", help="reject any extra files or directories")
    p.add_argument("--write-zip", type=Path, help="create a new archive without overwriting")
    p.add_argument("--check-zip", type=Path, help="compare with the complete canonical ZIP")
    args = p.parse_args()
    files = check()
    if args.fresh:
        fresh(files, args.git)
    if args.git:
        git_tree(files)
    if args.check_zip or args.write_zip:
        data = archive(files)
        if args.check_zip:
            require(args.check_zip.read_bytes() == data, "archive mismatch")
        if args.write_zip:
            with args.write_zip.open("xb") as f:
                f.write(data)
        print("ZIP", len(data), "bytes", sha256(data).hexdigest())


if __name__ == "__main__":
    main()
