"""Lightweight checks of local references, signatures and selected evidence.

This script checks documentation only. Run the strict Lean build for proofs.
"""
import ast
import csv
from pathlib import Path
import re
from urllib.parse import unquote

from distribution import check, require


def strip_code(text):
    return re.sub(r"^```[^\n]*\n.*?^```[ \t]*$", "", text, flags=re.S | re.M)


def links(files):
    count = 0
    for n, data in files.items():
        if not n.endswith(".md"):
            continue
        content = strip_code(data.decode())
        for url in re.findall(r"\[[^\]\n]*\]\(([^)\n]+)\)", content):
            if url.startswith("https://"):
                continue
            dest, _, section = url.partition("#")
            target = (Path(n).parent / unquote(dest)).as_posix() if dest else n
            require(target in files or any(f.startswith(target + "/") for f in files),
                    (n, target))
            if section:
                headings = re.findall(r"^#+ (.+)$", strip_code(files[target].decode()), re.M)
                anchors = {re.sub(r"[^\w -]", "", h.lower()).replace(" ", "-")
                           for h in headings}
                require(unquote(section) in anchors, (n, url))
            count += 1
    print("Local documentation links", count)


def compact(s):
    return "".join(s.split())


def client_text(files):
    main = files["Inputs/Main.lean"].decode()
    first, bybody = main.split("\nnamespace ByBody\n")
    for n in ("README.md", "FORMAL_VERIFICATION.md"):
        s = files[n].decode()
        blocks = re.findall(r"^```lean\n(.*?)^```", s, re.M | re.S)
        require(len(blocks) == 2, n)
        prefix, body = blocks[0].split("\nnamespace ByBody\n")
        for proof, sample, expected in (
                (first, prefix, ["theoremOne", "body_diagonal_lt"]),
                (bybody, body.split("end ByBody")[0],
                 ["enumeration", "decision", "enumeration_J", "decision_J"])):
            st = re.split(r"^theorem ", sample.strip(), flags=re.M)[1:]
            require([x.split()[0] for x in st] == expected, n)
            for t in st:
                require(compact("theorem " + t + " :=") in compact(proof), (n, t))
        target = files["CuboidHeight/Target.lean"].decode()
        require(compact("def TheoremOne : Prop := " + blocks[1]) in compact(target), n)
    print("Six principal signatures and TheoremOne match both displays")


def evidence(files):
    rows = list(csv.DictReader(files["evidence/dependencies.tsv"].decode().splitlines(),
                               delimiter="\t"))
    roots = {r["theorem"]: r for r in rows}
    require(len(rows) == len(roots) == 56, "missing or duplicate root")
    counts = {n: int(r["strict_declarations"]) for n, r in roots.items()}
    require(counts["CuboidHeight.theoremOne"] == 154111 and
            counts["CuboidHeight.ByBody.decision"] == 154268, "proof counts")
    pairs = files["evidence/axioms.txt"].decode().splitlines()
    require(len(pairs) == len(set(pairs)) == 167, "axiom pairs")
    for n, row in roots.items():
        require(sum(p.startswith(f"AUDIT {n} ") for p in pairs) == int(row["standard_axioms"]), n)
    require(len(files["evidence/certificates.txt"].splitlines()) == 70, "certificates")
    require(files["evidence/kernel.txt"].endswith(b"Kernel replay passed for 56 theorems\n"),
            "kernel record")
    print("Counts in the recorded evidence agree")


if __name__ == "__main__":
    files = check()
    for n, data in files.items():
        if n.endswith(".py"):
            ast.parse(data, filename=n)
    links(files)
    client_text(files)
    evidence(files)
