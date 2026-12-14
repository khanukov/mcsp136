"""Independent finite checks of LF interaction, rectangular hashing and dimensions."""
from functools import lru_cache
from collections import Counter
from itertools import product
from horizon_tests import dimensions, grid, adjacent, tiny, bit


def first(g, f):
    diff = g ^ f
    return None if not diff else (diff & -diff).bit_length() - 1


def learn(n, s, candidates, target, permissive, stats):
    """Use the two extremal admissible gap answers, including unrealizable targets."""
    L, a, r, d = dimensions(n, s)
    N, E, V, U = 1 << n, 1 << d, list(candidates), 1 << L
    cut = lambda j: grid(n, L, a, r, d, j)
    calls = asks = prefix = used = used_prefix = 0
    while True:
        assert len(V) <= U and (1 << used)*U**2 <= 1 << (2*L)
        M = 8*U//15 + 1
        small = lambda k: k < M if permissive else 16*k <= 15*M
        live = [c for c in V if c % (1 << used_prefix) == prefix]
        calls += 1
        if not live:
            result = None
            break
        ones = [sum(bit(v, i) for v in V) for i in range(N)]
        def ready(t):
            return [c for c in live if all(i.bit_count() > r or
                    small(len(V)-ones[i] if bit(c, i) else ones[i])
                    for i in range(t))] if t <= N else []
        j = adjacent(0, E+1, lambda x: bool(ready(cut(x))), d+1)
        t = cut(j)
        assert ready(t) and not ready(t+1)
        c = ready(t)[0]
        calls += d+1+L
        asks += 1
        assert c in candidates
        x = first(c, target)
        if x is None:
            result = c
            break
        stats['across' if x >= t else 'early'] += 1
        if used:
            assert x >= used_prefix
        used_prefix = x+1
        prefix = c % (1 << x) + ((1-bit(c, x)) << x)
        assert prefix == target % (1 << used_prefix)
        light = [i for i in range(used_prefix) if i.bit_count() <= r and
                 small(ones[i] if bit(prefix, i) else len(V)-ones[i])]
        calls += 1
        if not light:
            result = None
            break
        z = adjacent(0, E, lambda j: any(i < cut(E-j) for i in light), d)
        y = cut(E-z-1)
        assert y in light
        V = [v for v in V if bit(v, y) == bit(prefix, y)]
        U = M-1
        calls += d
        used += 1
    assert asks <= 2*L+1
    assert calls <= L+d+2+(2*L+1)*(L+2*d+3)
    assert result == (target if target in candidates else None)
    stats['targets'] += 1


def minimax(h):
    """Free output on a singleton, including proposals outside the remaining set."""
    @lru_cache(None)
    def opt(active):
        if len(active) == 1:
            return 0
        best = h+1
        for guess in range(1 << h):
            groups = {}
            for f in active:
                groups.setdefault(first(guess, f), []).append(f)
            if len(groups) > 1:
                best = min(best, 1+max(opt(tuple(v)) for v in groups.values()))
        return best
    return opt(tuple(range(1 << h)))


def projection():
    """All classes on three ordered binary labels and all proposal-target pairs."""
    count = 0
    for mask in range(1, 256):
        legal = [h for h in range(8) if bit(mask, h)]
        for g in range(8):
            def prefix(h):
                d = first(g, h)
                return 3 if d is None else d
            for h in legal:
                i = prefix(h)
                if i != max(map(prefix, legal)):
                    continue
                for f in range(8):
                    j = first(h, f)
                    if j == i:
                        assert f not in legal
                    else:
                        assert min(i, 3 if j is None else j) == prefix(f)
                    count += 1
    return count


def toeplitz():
    checks = 0
    for d, k in product(range(1, 6), range(1, 6)):
        for v in range(1, 1 << d):
            def out(seed):
                return sum((sum(bit(v, j)*bit(seed, i+d-1-j) for j in range(d)) % 2) << i
                           for i in range(k))
            hist = Counter(out(seed) for seed in range(1 << (d+k)))
            assert len(hist) == 1 << k and set(hist.values()) == {1 << d}
            checks += 1
    return checks


def bounds():
    for n, L in product([0, 1, 8, 32, 64, 4096], [0, 1, 4, 31, 686]):
        k = max(1, (n+L).bit_length())
        t, D = 11*(2*k+10), L*11*(2*k+10)
        r = n+D+1
        assert 4*r < 2**(2*k+10)
        for m in (2, 3, 16, 65, 2**L+2):
            p = (15*m//16)**t
            b = min(D+2, p.bit_length()+1)
            assert 2*min(p, 2**D) <= 2**b and r*2**b < m**t
        u = (L+1)*k
        assert 2*(n+L)+(2*D+2)*r+D+D*r <= 400*u*(n+133*u)


if __name__ == '__main__':
    stats = Counter()
    for n in range(4):
        for s in (0, 1):
            v = tiny(n, s)
            for f, mode in product(range(1 << (1 << n)), [True, False]):
                learn(n, s, v, f, mode, stats)
    for f, mode in product(range(16), [True, False]):
        learn(2, 0, [3]*22+[5]*21+[6]*21, f, mode, stats)
    assert stats['early'] and stats['across']
    assert all(minimax(h) == h for h in range(1, 6))
    bounds()
    print("LF projection tests", projection())
    print('LF checks', sorted(stats.items()), 'minimax H=1..5, exact Toeplitz histograms', toeplitz())
