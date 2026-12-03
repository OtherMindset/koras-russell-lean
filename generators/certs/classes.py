import itertools
from math import gcd
from fractions import Fraction
def prim(v):
    g=0
    for a in v: g=gcd(g,abs(a))
    if g==0: return tuple(v)
    v=[a//g for a in v]
    for a in v:
        if a!=0:
            if a<0: v=[-b for b in v]
            break
    return tuple(v)
def key1(l0,l1):
    p=next(i for i in range(4) if l1[i]!=0)
    r=[l1[p]*l0[i]-l0[p]*l1[i] for i in range(4)]
    return (prim(l1), prim(r) if any(r) else (0,0,0,0))
def zf(c): return (c[0],c[1],-c[2],c[3])
def classes():
    co=sorted(itertools.product((-1,0,1),repeat=4))
    seen={}
    for l1 in co:
        if not any(l1): continue
        for l0 in co:
            k=min(key1(l0,l1),key1(zf(l0),zf(l1)))
            if k not in seen: seen[k]=(l0,l1)
    return seen
def origin_w0(l0,l1):
    # need l0_i + w l1_i =0 for i=1,2,3 (y,z,t)
    w=None
    for i in (1,2,3):
        if l1[i]!=0:
            cand=Fraction(-l0[i],l1[i])
            if w is None: w=cand
            elif w!=cand: return None
    if w is None:
        # l1 y,z,t all zero: need l0 y,z,t zero
        if all(l0[i]==0 for i in (1,2,3)): return Fraction(0)  # any w0; choose 0
        return None
    for i in (1,2,3):
        if l0[i]+w*l1[i]!=0: return None
    return w
if __name__=="__main__":
    cl=classes(); print(len(cl))
    o=[k for k,(a,b) in cl.items() if origin_w0(a,b) is not None]; print(len(o))
