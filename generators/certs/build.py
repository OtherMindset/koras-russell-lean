import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import json,glob
from fractions import Fraction
from classes import *
from sympy import symbols, Poly, QQ, sympify, Rational
x,y,z,t,w,c,s=symbols('x y z t w c s')
V=['x','y','z','t','w','c']
def padd(a,b):
    n=max(len(a),len(b)); return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(n)]
def pmul(a,b):
    r=[Fraction(0)]*(len(a)+len(b)-1) if a and b else []
    for i,u in enumerate(a):
        for j,v in enumerate(b): r[i+j]+=u*v
    return r
def pscale(a,k): return [k*u for u in a]
def pdivmod(a,b):
    a=list(a); q=[Fraction(0)]*max(len(a)-len(b)+1,1)
    while len(a)>=len(b) and any(a):
        while a and a[-1]==0: a.pop()
        if len(a)<len(b): break
        k=a[-1]/b[-1]; d=len(a)-len(b); q[d]=k
        for i,v in enumerate(b): a[i+d]-=k*v
        a.pop()
    while a and a[-1]==0: a.pop()
    return q,a
def trim(a):
    a=list(a)
    while a and a[-1]==0: a.pop()
    return a
def Es(l0,l1,pt):
    X,Y,Z,T,W,C=pt
    one=[Fraction(1)]
    xy=pmul(X,Y); x2y=pmul(pmul(X,X),Y)
    def lin(l,ps): 
        r=[]; 
        for a,p in zip(l,ps): r=padd(r,pscale(p,Fraction(a)))
        return r
    E0=padd(padd(X,x2y),padd(pmul(Z,Z),pmul(pmul(T,T),T)))
    E1=padd(padd([Fraction(l0[0])],pmul(W,[Fraction(l1[0])])),pscale(pmul(C,padd(one,pscale(xy,Fraction(2)))),Fraction(-1)))
    E2=padd(padd([Fraction(l0[1])],pmul(W,[Fraction(l1[1])])),pscale(pmul(C,pmul(X,X)),Fraction(-1)))
    E3=padd(padd([Fraction(l0[2])],pmul(W,[Fraction(l1[2])])),pscale(pmul(C,Z),Fraction(-2)))
    E4=padd(padd([Fraction(l0[3])],pmul(W,[Fraction(l1[3])])),pscale(pmul(C,pmul(T,T)),Fraction(-3)))
    E5=lin(l1,[X,Y,Z,T])
    return [trim(e) for e in (E0,E1,E2,E3,E4,E5)]

def fs(q):
    q=Fraction(q); return int(q) if q.denominator==1 else f"{q.numerator}/{q.denominator}"
def coeffs(expr):
    p=Poly(sympify(expr,locals={'s':s}),s,domain=QQ)
    cs=[Fraction(int(a.p),int(a.q)) for a in reversed(p.all_coeffs())]
    return cs or [Fraction(0)]
if __name__=="__main__":
    r={}
    for f in ('res0.json','res1.json','respos.json'): r.update(json.load(open(f)))
    cl=classes(); recs=[]; cnt={}
    for k,(l0,l1) in cl.items():
        rec=dict(key=[list(k[0]),list(k[1])],l0=list(l0),l1=list(l1))
        w0=origin_w0(l0,l1)
        if w0 is not None:
            rec['kind']='origin'; rec['w0']=fs(w0)
        else:
            v=r[str(k)]
            if v['kind']=='noncritical': rec['kind']='noncritical'
            else:
                P=coeffs(v['P']); 
                from math import lcm,gcd
                den=1
                for a in P: den=lcm(den,a.denominator)
                Pi=[int(a*den) for a in P]; g=0
                for a in Pi: g=gcd(g,abs(a))
                Pi=[a//g for a in Pi]
                if Pi[-1]<0: Pi=[-a for a in Pi]
                Pf=[Fraction(a) for a in Pi]
                pt=[coeffs(v['sol'][n]) for n in V]
                assert all(len(a)<len(Pf) or len(Pf)==1 for a in pt)
                E=Es(l0,l1,pt); Q=[]
                for e in E:
                    q,rem=pdivmod(e,Pf); assert not rem,(k,)
                    Q.append([fs(a) for a in (trim(q) or [Fraction(0)])])
                rec.update(kind='cert',P=Pi,**{n.upper():[fs(a) for a in p_] for n,p_ in zip(V,pt)},Q=Q)
                if 'extra' in v: rec['slice']=v['extra']
        recs.append(rec); cnt[rec['kind']]=cnt.get(rec['kind'],0)+1
    json.dump(recs,open('certs.json','w'),indent=0)
    print(len(recs),cnt)
