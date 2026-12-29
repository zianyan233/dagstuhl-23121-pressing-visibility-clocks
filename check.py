"""Offline integer clock DP. Run directly for the regression suite."""
from itertools import product
from math import comb, factorial
from functools import lru_cache

def encode(bits):
    colors = [0, 1]
    for bit in bits:
        colors.append(3-colors[-1]-colors[-2] if bit else colors[-2])
    return colors

def clocks(n, banned):
    # Sites 0,...,n+1. Positive heights; table index x-1.
    p, g = {}, {}
    for r in range(n+1):
        for b in range(1,n+2):
            for a in reversed(range(b)):
                if b==a+1:
                    p[a,b,r] = 1
                    g[a,b,r] = [int((a,b) not in banned)]*(r+1)
                    continue
                v = [sum(g[a+1,b,r][:r]) if (a,a+1) not in banned else 0]*(r+1)
                for j in range(a+2,b):
                    if (a,j) not in banned:
                        continue
                    w = g[j,b,r]
                    suffix = sum(w[:r])
                    prefix = 0
                    for h in range(r+1):
                        v[h] -= prefix + p[a,j,h]*suffix
                        if h<r:
                            prefix += p[a,j,h]*w[h]
                            suffix -= w[h]
                p[a,b,r] = v[r]
                if (a,b) in banned:
                    for h in range(r+1):
                        v[h] -= p[a,b,h]
                assert min(v)>=0
                g[a,b,r] = v
    return [g[0,n+1,r][r] for r in range(n+1)]

def solve(bits):
    n = len(bits)
    c = encode(bits)
    banned = {(i,j) for i in range(n+1) for j in range(i+1,n+2) if c[i]==c[j]}
    return sum((-1)**(n-r)*comb(n,r)*v for r,v in enumerate(clocks(n,banned)))

@lru_cache(None)
def presses(bits):
    if not bits:
        return 1
    return sum(presses(tuple(b^(abs(i-j)==1) for j,b in enumerate(bits) if j!=i))
               for i,black in enumerate(bits) if black)

def slow(n,r,banned):
    total=0
    for v in product(range(1,r+1), repeat=n):
        t=(r+1,)+v+(r+1,)
        total+=not any(all(t[k]<min(t[i],t[j]) for k in range(i+1,j)) for i,j in banned)
    return total

if __name__=='__main__':
    for n in range(10):
        total=0
        for bits in product((0,1),repeat=n):
            v=solve(bits)
            assert v==presses(bits), (bits,v)
            total+=v
        assert total==factorial(n)
        print('n=%d inputs=%d total=%d'%(n,2**n,total))
    for n in range(4):
        pairs=[(a,b) for a in range(n+1) for b in range(a+1,n+2)]
        for m in range(2**len(pairs)):
            banned={p for i,p in enumerate(pairs) if m>>i&1}
            assert clocks(n,banned)==[slow(n,r,banned) for r in range(n+1)]
        print('n=%d forbidden systems=%d: all clock counts agree'%(n,2**len(pairs)))
    banned={(0,3),(1,4),(2,5)}
    row=clocks(4,banned)
    assert row==[slow(4,r,banned) for r in range(5)]==[0,1,11,44,118]
    print('1111 clock row:',row)
    for bits in ['0','1','11','101','1111','10100101']:
        print(bits,solve(tuple(map(int,bits))))
