# Re-checks certs.json from scratch. Run: python3 -I verify.py
import json, itertools, os, sys
from math import gcd
from fractions import Fraction
here=os.path.dirname(os.path.abspath(__file__))
recs=json.load(open(sys.argv[1] if len(sys.argv)>1 else os.path.join(here,'certs.json')))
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
zf=lambda c:(c[0],c[1],-c[2],c[3])
co=sorted(itertools.product((-1,0,1),repeat=4)); seen={}
for l1 in co:
    if not any(l1): continue
    for l0 in co:
        k=min(key1(l0,l1),key1(zf(l0),zf(l1)))
        seen.setdefault(k,(l0,l1))
assert len(seen)==528 and len(recs)==528
for rec,(k,(l0,l1)) in zip(recs,seen.items()):
    assert (tuple(map(tuple,rec['key'])),tuple(rec['l0']),tuple(rec['l1']))==(k,l0,l1)
F=lambda q:Fraction(q) if not isinstance(q,str) else Fraction(*map(int,q.split('/')))
def trim(a):
    a=list(a)
    while a and a[-1]==0:a.pop()
    return a
def add(a,b):
    n=max(len(a),len(b));return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(n)]
def mul(a,b):
    if not a or not b:return []
    r=[Fraction(0)]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):r[i+j]+=u*v
    return r
def sc(a,k):return [k*u for u in a]
def Eall(l0,l1,X,Y,Z,T,W,C):
    cst=lambda v:[Fraction(v)]
    xy=mul(X,Y)
    E0=add(add(X,mul(mul(X,X),Y)),add(mul(Z,Z),mul(mul(T,T),T)))
    E1=add(add(cst(l0[0]),mul(W,cst(l1[0]))),sc(mul(C,add(cst(1),sc(xy,2))),-1))
    E2=add(add(cst(l0[1]),mul(W,cst(l1[1]))),sc(mul(C,mul(X,X)),-1))
    E3=add(add(cst(l0[2]),mul(W,cst(l1[2]))),sc(mul(C,Z),-2))
    E4=add(add(cst(l0[3]),mul(W,cst(l1[3]))),sc(mul(C,mul(T,T)),-3))
    E5=[]
    for a,p in zip(l1,(X,Y,Z,T)):E5=add(E5,sc(p,a))
    return [trim(e) for e in (E0,E1,E2,E3,E4,E5)]
import flint
from sympy import symbols,groebner,QQ
cnt={'origin':0,'cert':0,'noncritical':0}; degs={}
x,y,z,t,w,c=symbols('x y z t w c')
for rec in recs:
    l0,l1=rec['l0'],rec['l1']; kd=rec['kind']; cnt[kd]+=1
    if kd=='origin':
        w0=F(rec['w0'])
        assert all(l0[i]+w0*l1[i]==0 for i in (1,2,3))
        # point x=y=z=t=0, w=w0, c=l0x+w0*l1x: E0..E5 at 0
        cc=l0[0]+w0*l1[0]
        assert cc==l0[0]+w0*l1[0] and l0[0]+w0*l1[0]-cc*1==0
        assert all(l0[i]+w0*l1[i]-0==0 for i in (1,2,3))  # c*x^2, c*2z, c*3t^2 are 0
    elif kd=='noncritical':
        E=[x+x**2*y+z**2+t**3,l0[0]+w*l1[0]-c*(1+2*x*y),l0[1]+w*l1[1]-c*x**2,l0[2]+w*l1[2]-2*c*z,
           l0[3]+w*l1[3]-3*c*t**2,l1[0]*x+l1[1]*y+l1[2]*z+l1[3]*t]
        assert groebner(E,x,y,z,t,w,c,order='grevlex',domain=QQ).exprs==[1],rec['key']
    else:
        P=rec['P']; assert P[-1]>0 and all(isinstance(a,int) for a in P)
        fp=flint.fmpz_poly(P); _,fac=fp.factor()
        assert len(fac)==1 and fac[0][1]==1,('P reducible',rec['key'])
        d=len(P)-1; degs[d]=degs.get(d,0)+1
        pt=[[F(a) for a in rec[n]] for n in 'XYZTWC']
        assert all(len(p)<=d or d==0 for p in pt) and all(len(p)<=max(d,1) for p in pt)
        E=Eall(l0,l1,*pt); Pf=[Fraction(a) for a in P]
        for e,q in zip(E,rec['Q']):
            lhs=trim(mul(Pf,[F(a) for a in q]))
            assert lhs==e,('identity fails',rec['key'])
print('classes',len(recs),cnt)
print('deg P distribution',dict(sorted(degs.items())))
print('ALL CERTIFICATES VERIFIED')
