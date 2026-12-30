"""Check byte equality, allowing only a diagnostic path and its offsets.

For the Linux x86-64 release of Lean 4.36.0. This explains observed build
differences, independently of the comparison of constants by Compare.lean.
Do not use this as a parser for arbitrary or untrusted binaries.
"""
from pathlib import Path
import collections
from hashlib import sha256
import re
import struct
import sys

a, b = (Path(d, ".lake/build/lib/lean") for d in sys.argv[1:])
counts = collections.Counter()
public = sha256()
words = 0


def need(p, why):
    if not p:
        raise ValueError(why)


def word(buf, pos):
    return struct.unpack_from("<Q", buf, pos)[0]


def differences(x, y):
    need(len(x) == len(y) and len(x) % 8 == 0, "size")
    if x != y:
        for i in range(0, len(x), 8):
            u, v = word(x, i), word(y, i)
            if u != v:
                yield u, v


def path_span(buf, p):
    # See Lean 4.36.0, src/library/module.cpp and src/runtime/compact.cpp.
    need(buf[:6] == b"olean\x02" and buf[7:13] == b"4.36.0", "format")
    expr = rb"/[^/\0]+(?:/[^/\0]+)*/" + re.escape(p.with_suffix(".lean").as_posix().encode()) + rb"\0"
    locations = list(re.finditer(expr, buf))
    need(len(locations) == 1, f"{p}: expected one absolute source path in changed server file")
    m = locations[0]
    start, end = m.span()
    need(start >= 24 and start % 8 == 0, p)
    n = end - start
    chars = len(buf[start:end-1].decode())
    need(struct.unpack_from("<QQQ", buf, start-24) == (n, n, chars), p)
    stop = (end + 7) // 8 * 8
    need(not any(buf[end:stop]), p)
    return start - 24, stop


files = sorted(p.relative_to(a) for p in a.rglob("*.olean"))
need(files == sorted(p.relative_to(b) for p in b.rglob("*.olean")), "modules")
for root in (a, b):
    for part in ("*.olean.private", "*.olean.server"):
        for side in root.rglob(part):
            need(side.with_suffix("").is_file(), side)
for p in files:
    obj = (a/p).read_bytes()
    need(obj == (b/p).read_bytes(), p)
    public.update(f"{sha256(obj).hexdigest()}  {p.as_posix()}\n".encode())
    parts = [(root/p.with_suffix(ext)).is_file()
             for root in (a, b) for ext in (".olean.private", ".olean.server")]
    if not any(parts):
        counts["single"] += 1
        continue
    need(all(parts), p)
    x, y = ((root/p.with_suffix(".olean.private")).read_bytes() for root in (a, b))
    s, t = ((root/p.with_suffix(".olean.server")).read_bytes() for root in (a, b))
    if s == t:
        need(x == y, p)
        counts["identical"] += 1
        continue
    i, j = path_span(s, p)
    k, l = path_span(t, p)
    # The base of the v2 memory region is stored at byte 80.
    base = word(s, 80)
    delta = len(t) - len(s)
    need(i == k and l-j == delta and word(t, 80) == base, p)
    need(s[i:j] != t[k:l], p)
    # Exclude the one string and its length fields. Each remaining difference
    # must be an aligned reference into the later part of the server region.
    for u, v in differences(s[:i]+s[j:], t[:k]+t[l:]):
        need(base+j <= u < base+len(s) and u % 8 == 0 and v-u == delta, p)
        words += 1
    priv = list(differences(x, y))
    need(len(priv) == (1 if delta else 0), p)
    for u, v in priv:
        need(base+j <= u < base+len(s) and u % 8 == 0 and v-u == delta, p)
    counts[delta] += 1
need(files, "no modules")
print("Public file manifest SHA256", public.hexdigest())
print(len(files), "modules", dict(counts), words, "shifted server words")
