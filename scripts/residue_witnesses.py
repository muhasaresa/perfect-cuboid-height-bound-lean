"""Supply candidate witnesses for Lean. No result of this script is trusted.

All entries are exact pairs of ordinary integers. Products of Sato's four
generators give convenient small integral lifts. Only 48 + 512 lifts and
eight square products are handed to Lean. It checks unitarity directly.
"""
from collections import deque
from itertools import product

I, P, M, N, Z = (0, 1), (1, 0), (-1, 0), (0, -1), (0, 0)


def mul(a, b):
    x, y = a
    u, v = b
    return x*u - y*v, x*v + y*u


def add(*xs):
    a, b = zip(*xs)
    return sum(a), sum(b)


def mat(a, b):
    return tuple(add(*(mul(a[3*i+k], b[3*k+j]) for k in range(3)))
                 for i in range(3) for j in range(3))


def diag(a, b, c):
    return a, Z, Z, Z, b, Z, Z, Z, c


def key(m, n):
    x = 0
    for a, b in m:
        x = x*16 + 4*(a % n) + b % n
    return x


def norm(m, n):
    return min((key(a, n), a) for u in [P, I, M, N]
               for a in [tuple(mul(u, x) for x in m)])


GENERATORS = [diag(M, N, I), diag(N, M, I), (Z, M, Z, M, Z, Z, Z, Z, P),
              ((-1, -1), Z, M, Z, M, Z, M, Z, (-1, 1))]


def explore(n):
    k, r = norm(diag(P, P, P), n)
    out = {k: r}
    q = deque([r])
    while q:
        a = q.popleft()
        for g in GENERATORS:
            k, b = norm(mat(a, g), n)
            if k not in out:
                out[k] = b
                q.append(b)
    return dict(sorted(out.items()))


def pack(m):
    x = 0
    for z in m:
        for c in z:
            if not -128 <= c < 128:
                raise ValueError("lift component does not fit a signed byte")
            x = 256*x + 128 + c
    return x


def witnesses():
    z = tuple(add(P if i == j else Z, mul((-1, 1), M if j == 2 else P))
              for i in range(3) for j in range(3))
    central = [norm(diag(P, P, P), 2)[0], norm(z, 2)[0]]
    full = explore(4)
    k4 = {k: a for k, a in full.items() if norm(a, 2)[0] in central}
    sq = {norm(mat(a, a), 4)[0]: k for k, a in k4.items()}
    # The square subgroup here is covered by products of two squares.
    tiny = {norm(mat(full[a], full[b]), 4)[0]: (sq[a], sq[b])
            for a, b in product(sq, repeat=2)}
    return explore(2), k4, dict(sorted(tiny.items()))


def emit_batches(out, label, rows, checker):
    names = []
    for i in range(0, len(rows), 8):
        name = f"{label}Batch{i // 8}"
        names.append(name)
        block = ",\n    ".join(f"({k}, {pack(m)})" for k, m in rows[i:i+8])
        out.append(f"def {name} : List (ℕ × ℕ) :=\n  [{block}]")
    out.append(f"def {label} : List (ℕ × ℕ) :=\n  " + " ++\n  ".join(names))
    lemmas = []
    for name in names:
        lemmas.append(f"private theorem {name}_ok : {name}.all {checker} = true := by decide +kernel")
    ok = ",\n    ".join(name + "_ok" for name in names)
    lemmas.append(f"theorem {label}_ok : {label}.all {checker} = true := by\n"
                  f"  simp only [{label}, List.all_append, {ok}, Bool.and_self]")
    return lemmas


def generate(root):
    two, four, tiny = witnesses()
    namespace = "@[expose] public section\n\nnamespace CuboidHeight.Certificate"
    end = "end CuboidHeight.Certificate\n"
    data = ["module", "public import Mathlib.Data.Nat.Basic", namespace]
    proofs = ["module", "public import HeightKernel.Checks", namespace,
              "set_option maxHeartbeats 10000000\nset_option maxRecDepth 8192\n"
              "set_option Elab.async false"]
    proofs += emit_batches(data, "small", list(two.items()), "checkTwo")
    proofs += emit_batches(data, "big", list(four.items()), "checkFour")
    data.append(f"def tiny : List ℕ := {list(tiny)}")
    data.append("def products : List (ℕ × ℕ × ℕ) :=\n  [" +
                ",\n   ".join(f"({k}, {a}, {b})" for k, (a, b) in tiny.items()) + "]")
    (root / "Numbers.lean").write_text("\n\n".join(data + [end]), encoding="utf-8")
    (root / "Verified.lean").write_text("\n\n".join(proofs + [end]), encoding="utf-8")
