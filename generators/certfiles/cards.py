import json,re,glob,os,sys
sys.path.insert(0,'/home/claude/s5/coord')
import gen_cert as G
OUT='/home/claude/s5/certfiles'
recs=[r for r in json.load(open('/home/claude/s5/certs/certs_small.json')) if r['kind'] in('cert','origin')]
byname={G.name(r):r for r in recs}
def w(fn,items): json.dump(items,open(f'{OUT}/{fn}.card.json','w'),indent=1,ensure_ascii=False)
w('KRTools',[
 dict(theorem="KRTools.hornerC_def",claim="Not a theorem: see exists_root_horner.") ] [:0]+[
 dict(theorem="KRTools.hornerPoly_eval",claim="Evaluating the polynomial hornerPoly a l (b0 + X*(b1 + X*(... + X*a)) with coefficient list l, constant term first, last coefficient a) at s over the complex numbers gives the Horner expression hornerC a l s."),
 dict(theorem="KRTools.hornerPoly_degree",claim="For a nonzero complex a and a coefficient list l, the polynomial hornerPoly a l has degree equal to the length of l."),
 dict(theorem="KRTools.exists_root_horner",claim="Fundamental theorem of algebra in Horner form: for complex a != 0 and b and a list l, there is a complex s with b + s*(l0 + s*(... + s*a)) = 0, i.e. every polynomial of positive degree with leading coefficient a has a complex root (from Complex.exists_root).")])
def crit_claim(r):
    return (f"Over the complex numbers, for l0 = {r['l0']} and l1 = {r['l1']} (census representative, class {r['key']}) there are x, y, z, t, w, c "
     "with x + x^2*y + z^2 + t^3 = 0, l0_x + w*l1_x = c*(1 + 2xy), l0_y + w*l1_y = c*x^2, l0_z + w*l1_z = c*2z, l0_t + w*l1_t = c*3t^2 and "
     "l1_x*x + l1_y*y + l1_z*z + l1_t*t = 0: a critical point of l0 + w*l1 on the cylinder over the Russell cubic (the shape of KorasRussell.LinwCrit l0 l1).")
lay=json.load(open(f'{OUT}/layout.json'))
for i,names in enumerate(lay['batches'],1):
    w(f'KRB{i:02d}',[dict(theorem=f"KRB{i:02d}.{n}",claim=crit_claim(byname[n])) for n in names])
for k,idx in enumerate(lay['aggs'],1):
    names=[n for i in idx for n in lay['batches'][i]]
    w(f'KRAgg{k}',[
     dict(theorem=f"KRAgg{k}.part{k}_length",claim=f"The list part{k} of representative pairs (l0, l1) of integer vectors in {{-1,0,1}}^4 viewed in C^4 has exactly {len(names)} entries."),
     dict(theorem=f"KRAgg{k}.part{k}_not_coord",claim=f"For every pair (l0, l1) in part{k} ({len(names)} census representatives of LINW with a critical point), l0 + w*l1 is not a coordinate of X x A^1 over the complex numbers, where X is the Russell cubic x + x^2 y + z^2 + t^3 = 0 (IsCoord of KorasRussell.linw l0 l1 fails). Each case is KorasRussell.LinwCrit.not_isCoord applied to the certificate in the batch files.")])
w('KRFinal',[
 dict(theorem="KRFinal.linwCritReps_length",claim="The list linwCritReps (the concatenation of the eight parts of representatives (l0, l1) of the census classes of LINW with a critical point) has exactly 483 entries."),
 dict(theorem="KRFinal.linw_critical_reps_not_coord",claim="For each of the 483 representatives (l0, l1) in linwCritReps, the function l0 + w*l1 is not a coordinate of X x A^1 over the complex numbers, X the Russell cubic x + x^2 y + z^2 + t^3 = 0 (not IsCoord (linw l0 l1)). That the list is the set of representatives of the census classes with a critical point is the census computation (classes.py), not a Lean statement.")])
