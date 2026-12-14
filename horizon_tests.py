"""Independent tiny-instance checks for the horizon method.

Use two extremal gap predicates. Both obey acceptance, soundness and
restriction to one fibre. They need not return the modular oracle's bit.
The Lean proof covers the actual language and arbitrary circuit parameters.
"""
from itertools import combinations, product
from collections import Counter


def dimensions(n, s):
    length = (3 * s + 2) * (n + s + 2).bit_length()
    a = (n + 2).bit_length()
    r = n if n <= length else 2 * (length // a)
    d = n if n <= length else a * r
    assert d <= 2 * length
    return length, a, r, d


def spread(a, r, z):
    if r == 0:
        return 0
    j, rem = divmod(z, 1 << (a * (r - 1)))
    if not j:
        return 0
    b = 1 << (j - 1)
    return b + min(b - 1, spread(a, r - 1, rem))


def grid(n, length, a, r, d, i):
    end = 1 << d
    if i >= end:
        return (1 << n) + (i > end)
    return i if n <= length else min(1 << n, spread(a, r, i))


def adjacent(lo, hi, query, steps):
    for _ in range(steps):
        m = (lo + hi) // 2
        if query(m):
            lo = m
        else:
            hi = m
    assert hi == lo + 1
    return lo


def test_grid():
    checked = 0
    for n in (0, 1, 8, 9, 13, 17, 32, 64, 127):
        p = dimensions(n, 0)
        end = 1 << p[-1]
        def g(i):
            return grid(n, *p, i)
        assert (g(0), g(end), g(end+1)) == (0, 1 << n, (1 << n) + 1)
        for j in range(min(1001, end)):
            i = j * end // min(1001, end)
            assert g(i) <= g(i + 1)
        sample = sorted(set(range(min(n, 5))) | set(range(max(0, n-4), n)))
        for size in range(min(p[2], len(sample))+1):
            for bits in combinations(sample, size):
                x = sum(1 << b for b in bits)
                i = adjacent(0, end, lambda j: g(j) <= x, p[-1])
                assert g(i) == x < g(i + 1)
                checked += 1
    for seq in product((0, 1), repeat=6):
        values = (1, *seq, 0)
        i = adjacent(0, 7, values.__getitem__, 3)
        assert values[i:i+2] == (1, 0)
    return checked


def bit(code, address):
    return (code >> address) & 1


def tiny(n, n_gates):
    # All functions of zero- and one-gate nets, with duplicate encodings.
    size = 1 << n
    base = [0, (1 << size) - 1]
    base += [sum(bit(x, j) << x for x in range(size)) for j in range(n)]
    if n_gates == 0:
        return base
    assert n_gates == 1
    gates = [g ^ base[1] for g in base]
    gates += [g & h for g in base for h in base]
    gates += [g | h for g in base for h in base]
    return base + [v for w in gates for v in [*base, w]]


def exercise(n, s, candidates, target, permissive, counts):
    L, a, r, d = dimensions(n, s)
    N = 1 << n
    end = 1 << d
    U, V = 1 << L, candidates[:]
    calls = records = 0
    def g(i):
        return grid(n, L, a, r, d, i)

    def small(k):
        threshold = 8*U//15 + 1
        return k < threshold if permissive else 16*k <= 15*threshold

    def install(i, known):
        nonlocal calls
        assert len(V) <= U and (1 << records) * U**2 <= 1 << (2*L)
        calls += 1
        choices = [c for c in V if all(bit(c, x) == known(x) for x in range(i))]
        if not choices:
            return None
        dissent = [sum(bit(v, x) for v in V) for x in range(N)]
        def ready(t):
            def ok(c):
                return all(x.bit_count() > r or
                           small(len(V) - dissent[x] if bit(c, x) else dissent[x])
                           for x in range(t))
            return [c for c in choices if ok(c)] if t <= N else []
        calls += d + 1 + L
        j = adjacent(0, end + 1, lambda z: bool(ready(g(z))), d + 1)
        t = g(j)
        assert ready(t) and not ready(t + 1)
        assert records <= 2*L
        return ready(t)[0], t

    state = install(0, lambda _: 0)
    for i in range(N):
        b = bit(target, i)
        if state is None:
            continue
        c, t = state
        assert (c ^ target) % (1 << i) == 0
        if i < t and bit(c, i) == b:
            continue
        counts['miss' if i < t else 'boundary'] += 1
        if bit(c, i) == b:
            counts['right_at_boundary'] += 1
        def known(x):
            return b if x == i else bit(c, x)
        light = [x for x in range(i+1) if x.bit_count() <= r and
                 small(sum(bit(v, x) == known(x) for v in V))]
        calls += 1
        if not light:
            counts['no_point'] += 1
            state = None
            continue
        j = adjacent(0, end, lambda z: any(x < g(end-z) for x in light), d)
        calls += d
        x = g(end-j-1)
        assert x in light
        if x < i:
            counts['earlier_bit'] += 1
        V = [v for v in V if bit(v, x) == known(x)]
        records += 1
        U = 8*U//15
        state = install(i+1, known)
    q = L + d + 2 + (2*L+1)*(L+2*d+3)
    assert calls <= q <= 10*L**2 + 14*L + 5 <= 14*L**2
    assert (state is not None) == (target in candidates)
    if state:
        assert state[0] == target
    counts['tables'] += 1


if __name__ == '__main__':
    samples = test_grid()
    counts = Counter()
    for n in range(4):
        for s in (0, 1):
            codes = tiny(n, s)
            for permissive in (False, True):
                for target in range(1 << (1 << n)):
                    exercise(n, s, codes, target, permissive, counts)
    # A full six-bit synthetic code space with no code for the majority
    # of the first three coordinates. Force the boundary and both outcomes.
    for permissive in (False, True):
        for target in range(16):
            exercise(2, 0, [3]*22 + [5]*21 + [6]*21, target, permissive, counts)
    for case in ('miss', 'boundary', 'right_at_boundary', 'earlier_bit', 'no_point'):
        assert counts[case] > 0
    print(f'Horizon checks passed for {samples} address searches and '
          f'{counts["tables"]} streams under the two extremal predicates')
    print('Observed branches', sorted(counts.items()))
