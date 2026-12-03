import sys; sys.path.insert(0,'/home/claude/s5/certs')
from shrink import *
recs=json.load(open('certs.json'))
big=sorted([i for i,r in enumerate(recs) if r['kind']=='cert'],key=lambda i:-len(G.theorem(recs[i])))[:3]
forms=forms_set(); print(len(forms))
for i in big:
    t0=time.time(); n=best_for(recs[i],forms); print(i,len(G.theorem(recs[i])),len(G.theorem(n)),time.time()-t0, n['P'])
