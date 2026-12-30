"""Read lean4export 3.1 JSON lines to inventory declarations. No proof checking here."""
import collections
import hashlib
import json
import sys


def ensure(test, *context):
    if not test:
        raise ValueError(context)


names = [()]
seen, axioms, counts = {}, set(), collections.Counter()
sha = hashlib.sha256()
size = 0
exprs = 0
blocks = 0


def record(kind, o):
    name = names[o["name"]]
    ensure(name and name not in seen and "type" in o, kind, name)
    ensure(o.get("safety", "safe") == "safe" and not o.get("isUnsafe"), kind, name)
    if kind in {"def", "thm", "opaque"}:
        ensure(isinstance(o["value"], int) and 0 <= o["value"] < exprs, kind, name)
    if kind == "axiom":
        axioms.add(name)
    seen[name] = kind
    counts[kind] += 1


targets = set(tuple(n.split(".")) for n in sys.argv[2:])
ensure(targets and len(targets) == len(sys.argv) - 2)
for i, b in enumerate(sys.stdin.buffer):
    sha.update(b)
    size += len(b)
    obj = json.loads(b)
    if i == 0:
        ensure(obj["meta"]["format"]["version"] == "3.1.0")
        print(obj["meta"], flush=True)
    elif "in" in obj:
        ensure(obj["in"] == len(names))
        if "str" in obj:
            s = obj["str"]
            names.append(names[s["pre"]] + (s["str"],))
        else:
            s = obj["num"]
            names.append(names[s["pre"]] + (s["i"],))
    elif "ie" in obj:
        ensure(obj["ie"] == exprs)
        exprs += 1
    elif "il" in obj:
        continue
    elif "inductive" in obj:
        blocks += 1
        group = obj["inductive"]
        ensure(set(group) == {"types", "ctors", "recs"})
        for kind, ds in group.items():
            for d in ds:
                record(kind, d)
    else:
        (kind,) = obj
        ensure(kind in {"def", "thm", "opaque", "axiom", "quot"}, kind)
        record(kind, obj[kind])

ensure(axioms == {("Quot", "sound"), ("Classical", "choice"), ("propext",)}, axioms)
for target in targets:
    ensure(seen.get(target) == "thm", target)
print(size, "bytes", exprs, "expression records")
print("SHA256", sha.hexdigest())
print("Axioms", *sorted(".".join(n) for n in axioms))
print("Checked presence of", len(targets), "theorem roots with proof values")
print("Declarations", len(seen), *sorted(counts.items()))

with open(sys.argv[1], "rb") as f:
    visit = set()
    for b in f:
        n = tuple(json.loads(b))
        ensure(n in seen and n not in visit, n)
        visit.add(n)
extra = collections.Counter(k for n, k in seen.items() if n not in visit)
ensure(set(extra) <= {"recs"}, extra)
print("Direct names", len(visit), "additional recursors", extra["recs"])
adds = sum(counts[k] for k in ("thm", "def", "opaque", "axiom")) + blocks + 1
ensure(counts["quot"] == 4)
print("Inductive blocks", blocks, "expected declaration additions", adds)
