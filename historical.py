from itertools import product, combinations
from fractions import Fraction
from math import ceil

# Exact hash hit probabilities, all subsets of F_2^d and all affine hashes.
hash_checks=0
for d in range(1,4):
    U=1<<d
    for k in range(1,d+1):
        masks=[]
        for rows in product(range(U),repeat=k):
            for b in range(1<<k):
                mask=0
                for x in range(U):
                    val=sum(((x&row).bit_count()%2)<<j for j,row in enumerate(rows))
                    if val==b: mask|=1<<x
                masks.append(mask)
        for S in range(1<<U):
            p=Fraction(sum(bool(S & h) for h in masks),len(masks))
            lam=Fraction(S.bit_count(),1<<k)
            assert lam/(1+lam)<=p<=min(1,lam)
            hash_checks+=1

# Exact threshold scaling, integer arithmetic only.
# p=80 works: 16*(15/16)^80 < 1/8.
power=80
assert 128*15**power < 16**power
scale_checks=0
for M in range(2,1025):
    k=(M**power//8).bit_length()-1
    assert M**power >= 8*(1<<k)
    assert M**power < 16*(1<<k)
    small=15*M//16
    assert 8*small**power < (1<<k)
    scale_checks+=1

# Shift intersection quantifier, exhaustive good sets and shifts (m<=3).
# Large regime: complement size times shift count < universe size.
# Small regime: every set of probability <=1/4 has a tuple with empty intersection.
shift_large=shift_small=0
for m in range(1,4):
    U=1<<m; k=m+1
    for S in range(1<<U):
        size=S.bit_count()
        if not (k*(U-size)<U or 4*size<=U): continue
        translates=[sum(1<<(x^a) for x in range(U) if S>>x&1) for a in range(U)]
        # Normalize one shift to 0; repeated shifts are permitted.
        def empty_exists():
            for aa in product(range(U),repeat=k-1):
                z=S
                for a in aa: z &= translates[a]
                if not z: return True
            return False
        if k*(U-size)<U:
            assert not empty_exists(); shift_large+=1
        if 4*size<=U:
            assert empty_exists(); shift_small+=1

# All admissible upper estimates and thresholds for small version spaces.
margin_checks=0
for m in range(1,1025):
    for U in range(m,(16*m-1)//15+1): # m<=U and 15U<16m
        M=(2*U+2)//3
        assert Fraction(9*m,16) <= Fraction(15*M,16)
        assert Fraction(M-1,1) < Fraction(3*m,4)
        margin_checks+=1
print(dict(hash_checks=hash_checks,scale_checks=scale_checks,shift_large=shift_large,shift_small=shift_small,margin_checks=margin_checks))

