"""Exponential reference checks on small concept classes, no PH implementation."""
from itertools import combinations, product

def endpoints(m,a,b):
    if a+1==b:
        assert m<=a and 15*a<16*m
        return 1
    c=(a+b)//2
    return ((endpoints(m,c,b) if 16*m>15*c else 0) +
            (endpoints(m,a,c) if m<c else 0))

paths=sum(endpoints(m,1,4097) for m in range(1,4097))
for m in range(1,1025):
    for u in range(m,(16*m-1)//15+1):
        t=(3*u+4)//5
        assert 9*m<=15*t and 25*(t-1)<16*m

def bit(c,i):
    return (c>>i)&1

def stream(codes,target):
    live=codes
    log=[]
    def vote():
        return sum((2*sum(bit(c,i) for c in live)>len(live))<<i for i in range(4))
    h=vote()
    for i in range(4):
        b=bit(target,i)
        if bit(h,i)!=b:
            log.append((i,b,h))
            left=[c for c in live if bit(c,i)==b]
            assert 25*len(left)<16*len(live)
            if not left:
                assert target not in codes
                return 'empty'
            live=left
            h=vote()
    assert len(log)<=2*(len(codes)-1).bit_length()
    def read(i):
        for t,b,old in log:
            if i==t: return b
            if i<t: return bit(old,i)
        return bit(h,i)
    decoded=sum(read(i)<<i for i in range(4))
    assert decoded==target
    return 'yes' if decoded in codes else 'final_no'

assert stream([1,2,4],0)=='final_no'
counts=dict(yes=0,empty=0,final_no=0)
for k in range(1,6):
    for v in combinations(range(16),k):
        for f in range(16):
            counts[stream(v,f)]+=1
print(paths,counts)
