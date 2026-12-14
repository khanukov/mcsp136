"""Reference experiments with tiny parameters, independent of the Lean proofs."""
from itertools import product
from math import comb

# A collision has exactly one solution in the coefficient of a differing bit.
pairs = 0
for d in range(1, 4):
    points = list(product((0, 1), repeat=d))
    for m in range(1, 8):
        def key(h, a):
            return sum(x*y for x,y in zip(h, a)) % m
        hashes = list(product(range(m), repeat=d))
        for a, b in product(points, repeat=2):
            if a != b:
                assert m*sum(key(h,a)==key(h,b) for h in hashes)==len(hashes)
                pairs += 1

# Check the order of the two innermost quantifiers, including vacuous cases.
# Each challenge gives each seed its own competitor. A common competitor
# would accidentally accept the pair of projections on the Boolean square.
square = list(product((0,1), repeat=2))
checks = 0
for mask in range(16):
    S = [a for j,a in enumerate(square) if (mask>>j)&1]
    for H in product(square,repeat=2):
        def collide(h,a,b):
            return a!=b and sum((x-y)*z for x,y,z in zip(a,b,h))%2==0
        cert = all(any(all(not collide(h,a,b) for b in S) for h in H) for a in S)
        game = all(any(not collide(h,a,b) for h,b in zip(H,z))
                   for a in S for z in product(S,repeat=2))
        assert cert==game
        if cert:
            assert len(S)<=2*len(H)
        if mask==15 and H==((1,0),(0,1)):
            assert not game and all(any(not collide(h,a,b) for h in H) for a,b in product(S,repeat=2))
        checks += 1

for n in range(9):
    q = 128*(n+1)
    k = 2*q+1
    assert 2**(n+1)*63**k < 8**k*9*63**q
    # Exact binomial tail at probability 7/16.
    tail = sum(comb(k,j)*7**j*9**(k-j) for j in range(q+1,k+1))
    assert 2**(n+1)*tail < 16**k
    for L in range(9):
        t = 16*(2*(n+L)+10)
        r = n+L*t+1
        for M in range(2,2**L+2):
            bins = 2*(15*M//16)**t+1
            assert r*bins < M**t and bins <= 2**((L+1)*t+2)
print(f"Modular pair checks: {pairs}, isolation games: {checks}, exact tails: 9")
