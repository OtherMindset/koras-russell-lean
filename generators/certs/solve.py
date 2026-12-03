import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import time,json,itertools
from sympy import symbols, groebner, Poly, factor_list, ZZ, QQ, Rational, lcm, expand
from classes import *
x,y,z,t,w,c,s=symbols('x y z t w c s')
V=[x,y,z,t,w,c]
def eqs(l0,l1):
    return [x+x**2*y+z**2+t**3,
       l0[0]+w*l1[0]-c*(1+2*x*y), l0[1]+w*l1[1]-c*x**2, l0[2]+w*l1[2]-2*c*z, l0[3]+w*l1[3]-3*c*t**2,
       l1[0]*x+l1[1]*y+l1[2]*z+l1[3]*t]
def height(p):
    return max([abs(a.p)+abs(a.q) for a in Poly(p,s,domain=QQ).all_coeffs()]+[0])
def attempt(E,lin,Pfac=None):
    gens=E+[s-lin]
    if Pfac is not None: gens=gens+[Pfac]
    return groebner(gens,*V,s,order='lex',domain=QQ)
def shape(G,P):
    sol={}
    for g in G.exprs:
        pg=Poly(g,*V,s)
        for v in V:
            if v in sol: continue
            if g.has(v) and all(not g.has(u) for u in V if u!=v and V.index(u)>V.index(v) or False):
                pass
        # leading var
    # simple: find g linear in some var v with all other terms in s only
    for g in G.exprs:
        fv=[v for v in V if g.has(v)]
        if len(fv)==1 and Poly(g,fv[0]).degree()==1:
            a,b=Poly(g,fv[0]).all_coeffs()
            if a.has(s): return None
            sol[fv[0]]=Poly(expand(-b/a),s,domain=QQ).rem(Poly(P,s,domain=QQ))
    for g in G.exprs:
        fv=[v for v in V if g.has(v)]
        if len(fv)==1 and fv[0] not in sol and not g.has(s):
            pg=Poly(g,fv[0])
            if len(pg.terms())==1: sol[fv[0]]=Poly(0,s,domain=QQ)
    return sol if len(sol)==6 else None
import signal
class TO(Exception): pass
def _h(sig,fr): raise TO()
signal.signal(signal.SIGALRM,_h)
def timed(fn,*a,sec=4):
    signal.alarm(sec)
    try: return fn(*a)
    except TO: return None
    finally: signal.alarm(0)
def solve_class(l0,l1,cands,extra=()):
    E=eqs(l0,l1)+list(extra)
    G0=groebner(E,*V,order='grevlex',domain=QQ)
    if G0.exprs==[1]: return 'noncritical',None
    if not G0.is_zero_dimensional: return 'posdim',None
    best=None
    for ci,lin in enumerate(cands):
        if ci==4 and best: break
        G=timed(attempt,E,lin)
        if G is None: continue
        f=[g for g in G.exprs if not any(g.has(v) for v in V)]
        if not f: continue
        fl=sorted(factor_list(f[0],s)[1],key=lambda fm:(Poly(fm[0],s).degree(),height(fm[0])))
        shp=shape(G,f[0]) if all(m==1 for _,m in factor_list(f[0],s)[1]) else None
        for P,m in fl[:2]:
            d=Poly(P,s).degree()
            if best and d>best[0]: break
            if shp is not None:
                Pp=Poly(P,s,domain=QQ)
                sol={v:shp[v].rem(Pp) for v in V}
            else:
                G2=timed(attempt,E,lin,P)
                if G2 is None: continue
                sol=shape(G2,P)
                if sol is None: continue
            h=max(height(sol[v].as_expr()) for v in V)+height(P)
            cand=(d,h,P,lin,sol)
            if best is None or cand[:2]<best[:2]: best=cand
            break
    return 'cert',best
if __name__=="__main__":
    cl=classes()
    ks=[k for k,(a,b) in cl.items() if origin_w0(a,b) is None]
    part=int(sys.argv[1]); nparts=int(sys.argv[2]); out=sys.argv[3]
    cands=[x,y,z,t,w,c,x+y,x+z,x+t,y+z,y+t,z+t,w+x,x-y,x-z,x-t,y-z,y-t,z-t]
    res=json.load(open(out)) if os.path.exists(out) else {}
    for i,k in enumerate(ks):
        if i%nparts!=part: continue
        if str(k) in res: continue
        a,b=cl[k]; t0=time.time()
        kind,best=solve_class(a,b,cands)
        if best:
            d,h,P,lin,sol=best
            res[str(k)]=dict(kind=kind,P=str(P),lin=str(lin),sol={str(v):str(sol[v].as_expr()) for v in V},deg=d)
        else: res[str(k)]=dict(kind=kind)
        print(i,a,b,kind,best[0] if best else None,round(time.time()-t0,2),flush=True)
        json.dump(res,open(out,'w'))
