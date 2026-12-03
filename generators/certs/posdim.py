import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from solve import *
cl=classes()
r={}
for i in (0,1): r.update(json.load(open(f'res{i}.json')))
cands=[x,y,z,t,w,c,x+y,x+z,x+t,y+z,y+t,z+t]
out={}
for ks,v in r.items():
    if v['kind']!='posdim': continue
    k=eval(ks); a,b=cl[k]; print(k,a,b,flush=True)
    found=False
    for kk in (0,1,-1,2,-2):
      for var in (x,y,z,t,w,c):
        kind,best=solve_class(a,b,cands,extra=[var-kk])
        if kind=='cert' and best:
            d,h,P,lin,sol=best
            print('  slice',var,kk,d,h,P,flush=True)
            out[ks]=dict(kind='cert',extra=str(var-kk),P=str(P),lin=str(lin),sol={str(u):str(sol[u].as_expr()) for u in V},deg=d)
            found=True;break
      if found: break
    if not found: print('  none')
json.dump(out,open('respos.json','w'))
