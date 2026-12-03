import sys,os,json,itertools,time
sys.path.insert(0,'/home/claude/s5/coord')
import gen_cert as G
from flint import fmpq_poly, fmpq_mat, fmpq, fmpz_poly
from fractions import Fraction
from math import gcd,lcm
names='XYZTWC'
def F(q):
    q=Fraction(q); return fmpq(q.numerator,q.denominator)
def fs(q):
    q=Fraction(int(q.p),int(q.q)); return int(q) if q.denominator==1 else f"{q.numerator}/{q.denominator}"
def poly(cs): return fmpq_poly([F(c) for c in cs])
def vec(p,d):
    cs=p.coeffs(); return [cs[i] if i<len(cs) else fmpq(0) for i in range(d)]
def Eall(l0,l1,pt):
    X,Y,Z,T,W,C=pt; one=fmpq_poly([1])
    return [X+X*X*Y+Z*Z+T*T*T,
      fmpq_poly([l0[0]])+W*l1[0]-C*(one+2*X*Y),
      fmpq_poly([l0[1]])+W*l1[1]-C*X*X,
      fmpq_poly([l0[2]])+W*l1[2]-C*Z*2,
      fmpq_poly([l0[3]])+W*l1[3]-C*T*T*3,
      X*l1[0]+Y*l1[1]+Z*l1[2]+T*l1[3]]
def mkrec(rec,Pint,pt,Q):
    r=dict(rec)
    r['P']=[int(a) for a in Pint]
    for n,p in zip(names,pt): r[n]=[fs(a) for a in (p.coeffs() or [fmpq(0)])]
    r['Q']=[[fs(a) for a in (q.coeffs() or [fmpq(0)])] for q in Q]
    return r
def build(rec,Pm,pt):
    """Pm monic fmpq_poly min poly, pt coords as polys mod Pm -> record"""
    den=1
    for a in Pm.coeffs(): den=lcm(den,int(a.q))
    Pi=[int(a*den) for a in Pm.coeffs()]
    g=0
    for a in Pi: g=gcd(g,abs(a))
    Pi=[a//g for a in Pi]
    if Pi[-1]<0: Pi=[-a for a in Pi]
    Pq=fmpq_poly(Pi)
    E=Eall(rec['l0'],rec['l1'],pt); Q=[]
    for e in E:
        q,r=divmod(e,Pq); assert r==0
        Q.append(q)
    return mkrec(rec,Pi,pt,Q)
def proxy(Pm,pt):
    return sum(len(str(a)) for p in pt+[Pm] for a in p.coeffs())
def best_for(rec,forms,K=6):
    l0,l1=rec['l0'],rec['l1']
    P0=poly(rec['P']); d=P0.degree()
    pt0=[poly(rec[n]) for n in names]
    if d==1:
        Pm=fmpq_poly([0,1]); pt=[fmpq_poly([p.coeffs()[0] if p.coeffs() else 0]) for p in pt0]
        return build(rec,Pm,pt)
    cands=[]
    B=pt0+[fmpq_poly([0]*k+[1]) for k in range(1,d)]
    for a in forms:
        if len(a)>len(B): a=a[:len(B)]
        g=sum((B[i]*a[i] for i in range(len(a))),fmpq_poly([0]))
        for shift in (0,1):
            gg=g
            if shift:
                pw=g; # trace of g via powers: compute min poly first
            M=fmpq_mat(d,d)
            pw=fmpq_poly([1])
            cols=[]
            for k in range(d):
                v=vec(pw,d); cols.append(v)
                pw=(pw*g)%P0
            M=fmpq_mat(d,d,[cols[k][i] for i in range(d) for k in range(d)])
            if M.det()==0: break
            u=vec(pw,d)
            cvec=M.solve(fmpq_mat(d,1,u))
            Pm=fmpq_poly([-cvec[i,0] for i in range(d)]+[1])
            if shift:
                m=Pm.coeffs()[d-1]/d   # -sum roots/d ... center: s -> s + mean
                mr=fmpq(round(float(m)))
                if mr==0: continue
                # new s2 = g + mr ; Pm2(s2)=Pm(s2 - mr)
                g=g+fmpq_poly([mr]); 
                # recompute with shifted g
                pw=fmpq_poly([1]);cols=[]
                for k in range(d):
                    cols.append(vec(pw,d)); pw=(pw*g)%P0
                M=fmpq_mat(d,d,[cols[k][i] for i in range(d) for k in range(d)])
                if M.det()==0: continue
                cvec=M.solve(fmpq_mat(d,1,vec(pw,d)))
                Pm=fmpq_poly([-cvec[i,0] for i in range(d)]+[1])
            pt=[]
            for p in pt0:
                co=M.solve(fmpq_mat(d,1,vec(p,d)))
                pt.append(fmpq_poly([co[i,0] for i in range(d)]))
            cands.append((proxy(Pm,pt),Pm,pt))
    cands.sort(key=lambda c:c[0])
    best=None
    for _,Pm,pt in cands[:K]:
        r=build(rec,Pm,pt); L=len(G.theorem(r))
        if best is None or L<best[0]: best=(L,r)
    return best[1]
def forms_set():
    fs_=[]
    for a in itertools.product((-1,0,1),repeat=6):
        nz=[x for x in a if x]
        if not nz or nz[0]<0: continue
        fs_.append(a)
    return fs_
import random
def rforms(n,seed):
    rnd=random.Random(seed); out=[]
    while len(out)<n:
        a=[(rnd.choice((-1,1)) if rnd.random()<0.3 else 0) for _ in range(16)]
        if any(a): out.append(tuple(a))
    return out
if __name__=="__main__":
    src=sys.argv[1]; part=int(sys.argv[2]); n=int(sys.argv[3]); out=sys.argv[4]
    recs=json.load(open(src)); res={}
    forms=forms_set() if len(sys.argv)<6 else rforms(int(sys.argv[5]),part)
    for i,rec in enumerate(recs):
        if rec['kind']!='cert' or i%n!=part: continue
        t0=time.time(); old=len(G.theorem(rec))
        new=best_for(rec,forms)
        nl=len(G.theorem(new))
        if nl>=old: new=rec; nl=old
        res[i]=new
        print(i,old,nl,round(time.time()-t0,1),flush=True)
        json.dump(res,open(out,'w'))
