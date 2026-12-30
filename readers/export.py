"""Read the selected declarations directly from the pinned LeanExport 3.1 stream.

Pass the decompressed all.zst to stdin. No Lean installation or imports from
the project are used here. Proof validity is outside this check.
All application arguments, including the arithmetic instances, are compared.
Names and display flags of bound variables are ignored. Only the fragment
needed for the specified declarations is decoded. No powers are evaluated.
"""
from bisect import bisect_right
from functools import lru_cache
from hashlib import sha256
import json
import re
import sys
import zlib

PIN = 'fe09f5f6cb03b62caacfca15a8e8a8c55c358008cab19c19e6c6d08e3d4e0d48'


def check(ok, message):
    if not ok:
        raise ValueError(message)


class Extract:
    def __init__(self, stream):
        # Keep a low-memory, page-addressable copy, with records in original order.
        self.names = [()]
        self.decls = {}
        self.pages = []
        self.start = []
        digest = sha256()
        count = 0
        while True:
            chunk = stream.read(1024 * 1024)
            if not chunk:
                break
            if not chunk.endswith(b'\n'):
                chunk += stream.readline()
            digest.update(chunk)
            self.start.append(count)
            self.pages.append(zlib.compress(chunk, 1))
            count += chunk.count(b'"ie":')
            for b in re.findall(rb'^\{"(?:in|thm|def|inductive|meta)":.*', chunk, re.M):
                record = json.loads(b)
                if 'in' in record:
                    check(record['in'] == len(self.names), 'name order')
                    entry = record.get('str') or record['num']
                    tag = entry['str'] if 'str' in entry else entry['i']
                    self.names.append(self.names[entry['pre']] + (tag,))
                elif 'inductive' in record:
                    for t in record['inductive']['types']:
                        self.add('type', t)
                    for ctor in record['inductive']['ctors']:
                        self.add('ctor', ctor)
                elif 'meta' not in record:
                    [(kind, decl)] = record.items()
                    self.add(kind, decl)
        check(digest.hexdigest() == PIN, 'export stream digest')
        check(count == 36611690, 'expression count')
        check(b'{"il":2,"succ":0}' in zlib.decompress(self.pages[0]).splitlines(),
              'level index 2 represents universe one')

    def add(self, kind, decl):
        name = self.names[decl['name']]
        if name[0] == 'CuboidHeight' and all(type(c) == str for c in name):
            self.decls[name[1:]] = (kind, decl)

    @lru_cache(maxsize=32)
    def page(self, n):
        return [line for line in zlib.decompress(self.pages[n]).splitlines() if b'"ie":' in line]

    @lru_cache(maxsize=4096)
    def node(self, i):
        n = bisect_right(self.start, i) - 1
        obj = json.loads(self.page(n)[i-self.start[n]])
        check(obj.pop('ie') == i, 'expression index')
        [(k, v)] = obj.items()
        return k, v

    @lru_cache(maxsize=4096)
    def term(self, i, depth=0):
        kind, v = self.node(i)
        if kind == 'bvar':
            check(v < depth, 'loose variable')
            return '$' + str(depth-1-v)
        if kind == 'natVal':
            return ('literal', v)
        if kind == 'sort':
            check(v in (0, 2), 'sort')
            return ('sort', v)
        if kind == 'const':
            name = self.names[v['name']]
            check(all(isinstance(s, str) and not any(c in s for c in '.@$') for s in name),
                  'name components')
            check(all(u in (0, 2) for u in v['us']), 'universe index')
            levels = '@' + '.'.join(map(str, v['us'])) if v['us'] else ''
            return '.'.join(name) + levels
        if kind in ('lam', 'forallE'):
            return (kind, self.term(v['type'], depth), self.term(v['body'], depth+1))
        if kind == 'proj':
            return (kind, self.names[v['typeName']], v['idx'], self.term(v['struct'], depth))
        if kind == 'letE':
            check(not v['nondep'], 'let flag')
            return (kind, self.term(v['type'], depth), self.term(v['value'], depth),
                    self.term(v['body'], depth+1))
        if kind == 'app':
            args = []
            while kind == 'app':
                args.append(self.term(v['arg'], depth))
                i = v['fn']
                kind, v = self.node(i)
            return (self.term(i, depth), *reversed(args))
        raise ValueError(('unexpected expression', i, kind))

    def compare(self, kind, name, expected):
        # Definitions are checked at their values. The rest are checked at their types.
        actual, d = self.decls[tuple(name.split('.'))]
        check(actual == kind and not d['levelParams'] and not d.get('isUnsafe'), name)
        if kind in ('def', 'thm'):
            check(isinstance(d['value'], int) and d.get('safety', 'safe') == 'safe', name)
        idx = d['value' if kind == 'def' else 'type']
        check(self.term(idx) == expected, f'{name} differs from expected {kind}')


def bind(kind, types, tail):
    for t in reversed(types):
        tail = kind, t, tail
    return tail


def lam(n, tail):
    return bind('lam', ['Nat'] * n, tail)


def forall(types, tail):
    return bind('forallE', types, tail)


def nat(n):
    # The literal and the argument of its instance must agree.
    v = 'literal', str(n)
    return 'OfNat.ofNat@0', 'Nat', v, ('instOfNatNat', v)


def op(name, *args):
    return tuple(name) + tuple(nat(x) if type(x) is int else x for x in args)


def arithmetic(name):
    if name == 'Pow':
        instance = ('instHPow@0.0', 'Nat', 'Nat',
                    ('NPow.toPow@0', 'Nat', ('Monoid.toNPow@0', 'Nat', 'Nat.instMonoid')))
    else:
        instance = 'instH' + name + '@0', 'Nat', 'inst' + name + 'Nat'
    symbol = 'H' + name + '.h' + name + '@0.0.0'
    return lambda a, b: op((symbol, 'Nat', 'Nat', 'Nat', instance), a, b)


add, mul, power, sub = map(arithmetic, ('Add', 'Mul', 'Pow', 'Sub'))


def lt(x, y):
    return op(('LT.lt@0', 'Nat', 'instLTNat'), x, y)


def le(x, y):
    return op(('LE.le@0', 'Nat', 'instLENat'), x, y)


def eq(x, y):
    return op(('Eq@2', 'Nat'), x, y)


def maximum(x, y):
    return op(('Max.max@0', 'Nat', 'Nat.instMax'), x, y)


def box(s, *xs):
    return op(('CuboidHeight.' + s,), *xs)


def specification():
    # $i refers to the i-th binder, counted from the outside, starting at 0.
    v = ['$' + str(i) for i in range(7)]
    a, b, d, p, q, r, c = v
    args = ['Nat'] * 7
    sq = lambda x: power(x, 2)
    fields = [lt(0, x) for x in v] + [
        eq(sq(p), add(sq(b), sq(d))),
        eq(sq(q), add(sq(a), sq(d))),
        eq(sq(r), add(sq(a), sq(b))),
        eq(sq(c), add(add(sq(a), sq(b)), sq(d)))]
    cuboid = box('IsCuboid', *v)
    coprime = eq(('Nat.gcd', ('Nat.gcd', a, b), d), 1)
    yield 'type', 'IsCuboid', forall(args, ('sort', 0))
    yield 'ctor', 'IsCuboid.mk', forall(args + fields, cuboid)
    yield 'def', 'Primitive', lam(3, coprime)

    # The independent tower is the j-fold iterate of x ↦ 2^x at n.
    j, n, x = v[:3]
    yield 'def', 'Independent.tower', lam(2, ('Nat.iterate@2', 'Nat', lam(1, power(2, x)), j, n))
    yield 'thm', 'Independent.tower_eq', forall(['Nat']*2,
        eq(box('Independent.tower', j, n), box('T', j, n)))
    top = power(10, 21)
    for name, tower in [('body_diagonal_lt', 'T'), ('Independent.strict', 'Independent.tower')]:
        yield 'thm', name, forall(args + fields + [coprime], lt(c, box(tower, 6, add(top, 1))))

    # The constants in (2)–(5). Each expected value is an unevaluated tree.
    yield 'def', 'L', box('T', 5, top)
    yield 'def', 'U', box('T', 6, add(top, 1))
    s, h = v[:2]
    plane = add(mul(power(mul(15, s), mul(2, power(10, 9))), add(1, h)),
                power(mul(15, s), mul(4, power(10, 16))))
    yield 'def', 'planeBound', lam(2, plane)
    ell = v[0]
    D, R, L1, W = (box(f, ell) for f in ['D', 'R', 'L₁', 'W'])
    yield 'def', 'D', lam(1, mul(16, ell))
    yield 'def', 'R', lam(1, op(('Nat.choose',), add(ell, 10), 6))
    yield 'def', 'L₁', lam(1, mul(R, add(add(add(R, mul(2, ell)), sq(D)), 20)))
    yield 'def', 'W', lam(1, add(add(L1, mul(mul(add(L1, 3), R), add(R, 2))), 4))
    last = mul(mul(12, R), add(add(W, mul(6, R)), 10))
    budget = maximum(mul(32, sq(ell)), maximum(mul(6, W),
                     maximum(mul(6, box('planeBound', R, W)), last)))
    yield 'def', 'heightBudget', lam(1, budget)
    L, J, U = ('CuboidHeight.'+f for f in ['L', 'J', 'U'])
    yield 'def', 'J', box('heightBudget', L)

    cast = lambda z: ('Nat.cast@0', 'Real', 'Real.instNatCast', z)
    log = 'LE.le@0', 'Real', 'Real.instLE', ('Real.log', cast(c)), cast(J)
    lo, hi = power(3, J), power(3, power(L, power(10, 18)))
    chain = 'And', log, ('And', le(c, lo), ('And', le(lo, hi), lt(hi, U)))
    yield 'def', 'TheoremOne', forall(args + [cuboid, box('Primitive', a, b, d)], chain)
    yield 'thm', 'theoremOne', 'CuboidHeight.TheoremOne'

    # Neither gcd nor ordering occurs in the existential.
    exists = cuboid
    for _ in v:
        exists = 'Exists@2', 'Nat', lam(1, exists)
    for name, bound in [('decision', U), ('decision_J', lo)]:
        yes = 'Eq@2', 'Bool', box('ByBody.decideAt', bound), 'Bool.true'
        yield 'thm', 'ByBody.' + name, ('Iff', yes, exists)
    candidate = 'CuboidHeight.Candidate'
    some = 'Option.isSome@0', candidate, box('ByBody.first?', v[0])
    yield 'def', 'ByBody.decideAt', lam(1, some)
    opt = 'Option@0', candidate
    first = box('ByBody.run', opt, 'CuboidHeight.ByBody.stop', ('Option.none@0', candidate), v[0])
    yield 'def', 'ByBody.first?', lam(1, first)
    yield 'def', 'ByBody.stop', bind('lam', [candidate, forall(['Unit'], opt)],
                                      ('Option.some@0', candidate, v[0]))
    g, a, b = v[:3]
    yield 'def', 'ByBody.z', lam(3, sub(sub(sq(g), sq(a)), sq(b)))
    z = box('ByBody.z', g, a, b)
    yield 'def', 'ByBody.keep', lam(3, ('Decidable.decide', le(sq(b), z), ('Nat.decLe', sq(b), z)))

    # Inclusive body limit, a < g and a ≤ b < g. These arguments check
    # the three loop calls without unfolding Lean's compiled recursion.
    alpha, emit, g, a, nxt = v[:5]
    delay = forall(['Unit'], alpha)
    emit_type = forall([candidate, delay], alpha)
    init = [('sort', 2), emit_type]
    yes = lam(1, 'Bool.true')
    yield 'def', 'ByBody.run', bind('lam', init + [alpha, 'Nat'],
        box('ByBody.loop', alpha, yes, box('ByBody.atBody', alpha, emit),
            ('lam', 'Unit', v[2]), 1, v[3]))
    yield 'def', 'ByBody.atBody', bind('lam', init + ['Nat', delay],
        box('ByBody.loop', alpha, yes, box('ByBody.atEdge', alpha, emit, g),
            v[3], 1, sub(g, 1)))
    yield 'def', 'ByBody.atEdge', bind('lam', init + ['Nat', 'Nat', delay],
        box('ByBody.loop', alpha, box('ByBody.keep', g, a),
            box('ByBody.visit', alpha, emit, g, a), nxt, a, sub(g, a)))
    yield 'def', 'ByBody.probe', probe(opt, candidate)

    # Projections in precisely the order used by the constructor and the paper.
    yield 'type', 'Candidate', ('sort', 2)
    yield 'ctor', 'Candidate.mk', forall(args, candidate)
    coords = []
    for i, field in enumerate('abdpqrc'):
        name = 'Candidate.' + field
        yield 'def', name, ('lam', candidate, ('proj', ('CuboidHeight', 'Candidate'), i, v[0]))
        coords.append(box(name, v[0]))
    a, b, d, p, q, r, c = coords
    sol = box('IsCuboid', *coords)
    yield 'def', 'Candidate.Solution', ('lam', candidate, sol)
    yield 'def', 'Candidate.edges', ('lam', candidate, edges(a, b, d))
    prim = box('Primitive', a, b, d)
    valid = ('And', le(a, b), ('And', le(b, d), ('And', le(c, v[1]), ('And', prim, sol))))
    yield 'def', 'Candidate.Valid', bind('lam', [candidate, 'Nat'], valid)

    seq = 'List@0', candidate
    cons = 'List.cons@0', candidate, v[0], (v[1], 'Unit.unit')
    yield 'def', 'ByBody.collect', bind('lam', [candidate, forall(['Unit'], seq)], cons)
    yield 'def', 'ByBody.enumerate', lam(1, box('ByBody.run', seq, 'CuboidHeight.ByBody.collect',
                                               ('List.nil@0', candidate), v[0]))

    def member(x, u):
        return ('Membership.mem@0.0', candidate, seq, ('List.instMembership@0', candidate),
                box('ByBody.enumerate', u), x)

    yield 'thm', 'ByBody.mem_enumerate', forall([candidate, 'Nat'],
        ('Iff', member(*v[:2]), box('Candidate.Valid', *v[:2])))
    listing = box('ByBody.enumerate', v[0])
    yield 'thm', 'ByBody.enumerate_nodup', forall(['Nat'], ('List.Nodup@0', candidate, listing))
    yield 'thm', 'ByBody.first_eq_head', forall(['Nat'], ('Eq@2', opt,
        box('ByBody.first?', v[0]), ('List.head?@0', candidate, listing)))

    # An arbitrary cutoff describes primitive witnesses, with no edge order.
    xs = ['$' + str(i) for i in range(1, 8)]
    bounded = ('And', box('IsCuboid', *xs), ('And', box('Primitive', *xs[:3]), le(xs[6], v[0])))
    for _ in xs:
        bounded = 'Exists@2', 'Nat', lam(1, bounded)
    yes = 'Eq@2', 'Bool', box('ByBody.decideAt', v[0]), 'Bool.true'
    yield 'thm', 'ByBody.decideAt_iff', forall(['Nat'], ('Iff', yes, bounded))

    # The unique emitted representative has the same body length and
    # a permutation of the original edges. Check the two cutoffs separately.
    x = '$9'
    same = 'List.Perm@0', 'Nat', edges(*v[:3]), box('Candidate.edges', x)
    same_body = eq(box('Candidate.c', x), v[6])
    for name, bound in [('enumeration', U), ('enumeration_J', lo)]:
        hit = 'And', member(x, bound), ('And', same, same_body)
        unique = 'ExistsUnique@2', candidate, ('lam', candidate, hit)
        yield 'thm', 'ByBody.' + name, forall(args + [cuboid, box('Primitive', *v[:3])], unique)

    # A single positive real factor, one permutation and no primitivity
    # condition on the solution supplied to the similarity theorem.
    real_zero = 'OfNat.ofNat@0', 'Real', ('literal', '0'), ('Zero.toOfNat0@0', 'Real', 'Real.instZero')
    positive = 'LT.lt@0', 'Real', 'Real.instLT', real_zero, v[2]
    scale = ('HMul.hMul@0.0.0', 'Real', 'Real', 'Real',
             ('instHMul@0', 'Real', 'Real.instMul'), v[2], cast(v[3]))
    left = 'List.map@0.0', 'Nat', 'Real', lam(1, scale), box('Candidate.edges', v[0])
    right = ('List.map@0.0', 'Nat', 'Real', ('Nat.cast@0', 'Real', 'Real.instNatCast'),
             box('Candidate.edges', v[1]))
    perm = 'List.Perm@0', 'Real', left, right
    similar = 'Exists@2', 'Real', ('lam', 'Real', ('And', positive, perm))
    yield 'def', 'Candidate.Similar', bind('lam', [candidate] * 2, similar)
    hit = 'And', member(v[2], U), box('Candidate.Similar', v[0], v[2])
    yield 'thm', 'ByBody.similarity_enumeration', forall([candidate, box('Candidate.Solution', v[0])],
        ('ExistsUnique@2', candidate, ('lam', candidate, hit)))


def edges(a, b, d):
    result = 'List.nil@0', 'Nat'
    for x in [d, b, a]:
        result = 'List.cons@0', 'Nat', x, result
    return result


def probe(opt, candidate):
    g, a, b, d, P, Q, R, p, q, r = ['$' + str(i) for i in range(10)]
    z = box('ByBody.z', g, a, b)
    sq = lambda x: power(x, 2)
    reject = 'Option.none@0', candidate
    accept = 'Option.some@0', candidate, box('Candidate.mk', a, b, d, p, q, r, g)

    def square(x, val):
        return eq(sq(x), val), ('instDecidableEqNat', sq(x), val)

    def both(first, second):
        (s, ds), (t, dt) = first, second
        return ('And', s, t), ('instDecidableAnd', s, t, ds, dt)

    def test(pair, ok):
        return 'ite@2', opt, *pair, ok, reject

    gcd = 'Nat.gcd', a, b
    reduced = eq(('Nat.gcd', gcd, d), 1), ('Nat.instDecidableCoprime', gcd, d)
    faces = both(square(p, P), both(square(q, Q), square(r, R)))
    stage = test(faces, accept)
    for val in reversed([add(sq(b), sq(d)), add(sq(a), sq(d)), add(sq(a), sq(b)),
                         ('Nat.sqrt', P), ('Nat.sqrt', Q), ('Nat.sqrt', R)]):
        stage = 'letE', 'Nat', val, stage
    return lam(3, ('letE', 'Nat', ('Nat.sqrt', z), test(both(square(d, z), reduced), stage)))


def controls(env, items):
    """Change expected syntax in memory after digest and positive comparisons."""
    def change(tree, old, new):
        if tree == old:
            return new
        if isinstance(tree, tuple):
            return tuple(change(x, old, new) for x in tree)
        return tree

    a, b, d, p, q, r, c = ['$' + str(i) for i in range(7)]
    sq = lambda x: power(x, 2)
    top = box('T', 6, add(power(10, 21), 1))
    variants = [
        ('IsCuboid.mk', lt(0, r), le(0, r)),
        ('IsCuboid.mk', add(sq(b), sq(d)), add(sq(a), sq(d))),
        ('Primitive', ('Nat.gcd', a, b), ('Nat.gcd', a, d)),
        ('Independent.tower', power(2, d), power(3, d)),
        ('Independent.strict', lt(0, a), lt(1, a)),
        ('body_diagonal_lt', lt(c, top), le(c, top)),
        ('body_diagonal_lt', 'instLTNat', 'instLENat'),
        ('L', nat(5), nat(4)),
        ('U', nat(1), nat(0)),
        ('planeBound', nat(16), nat(15)),
        ('R', nat(6), nat(5)),
        ('L₁', nat(20), nat(19)),
        ('W', nat(4), nat(3)),
        ('heightBudget', nat(32), nat(31)),
        ('TheoremOne', 'Real.log', 'Real.exp'),
        ('TheoremOne', nat(18), nat(17)),
        ('TheoremOne', c, p),
        ('ByBody.decision', 'Iff', 'And'),
        ('ByBody.decision', 'Bool.true', 'Bool.false'),
        ('ByBody.decision_J', power(3, 'CuboidHeight.J'), 'CuboidHeight.U'),
        ('ByBody.atEdge', sub(d, p), d),
        ('ByBody.keep', le(sq(d), box('ByBody.z', a, b, d)), lt(sq(d), box('ByBody.z', a, b, d))),
        ('ByBody.probe', 'Nat.sqrt', 'Nat.succ'),
        ('Candidate.b', ('proj', ('CuboidHeight', 'Candidate'), 1, a),
                        ('proj', ('CuboidHeight', 'Candidate'), 0, a)),
        ('ByBody.enumeration', 'ExistsUnique@2', 'Exists@2'),
        ('Candidate.Similar', 'LT.lt@0', 'LE.le@0'),
    ]
    for name, before, after in variants:
        kind, tree = items[name]
        changed = change(tree, before, after)
        check(tree != changed, f'control did not alter {name}')
        try:
            env.compare(kind, name, changed)
        except ValueError as e:
            check(str(e) == f'{name} differs from expected {kind}', str(e))
        else:
            raise ValueError(f'control passed for {name}')
    print(f'Rejected {len(variants)} changes to expected terms')


def verify(env):
    for name, params, fields in [('Candidate', 0, 7), ('IsCuboid', 7, 11)]:
        _, t = env.decls[(name,)]
        _, ctor = env.decls[(name, 'mk')]
        check(t['ctors'] == [ctor['name']] and t['numParams'] == params and t['numIndices'] == 0
              and ctor['numFields'] == fields and ctor['induct'] == t['name'], name + ' constructor')
    items = {}
    for kind, name, expected in specification():
        check(name not in items, 'duplicate comparison')
        env.compare(kind, name, expected)
        items[name] = kind, expected
        print('Matched', kind, name)
    print(f'Matched {len(items)} declarations in {PIN}')
    controls(env, items)


if __name__ == '__main__':
    verify(Extract(sys.stdin.buffer))
