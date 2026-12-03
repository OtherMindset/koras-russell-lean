import sys,json,unicodedata,re,os
sys.path.insert(0,'/home/claude/s5/coord')
import gen_cert as G
OUT='/home/claude/s5/certfiles'
HDR=G.HEADER
LIM=23000
def norm(s):
    s=unicodedata.normalize('NFC',s)
    s="\n".join(l.rstrip() for l in s.split("\n"))
    s=re.sub(r"\n{3,}","\n\n",s)
    return s.strip()+"\n"
recs=json.load(open('/home/claude/s5/certs/certs_small.json'))
usable=[r for r in recs if r['kind'] in ('cert','origin')]
assert len(usable)==483
def code(r): return G.code(r['l0'])+"_"+G.code(r['l1'])
# ---- KRTools
tools=HDR+"""import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tools for the Koras–Russell LINW certificates: a root of a complex polynomial in Horner form

`exists_root_horner` turns the fundamental theorem of algebra (`Complex.exists_root`) into the
form used by the class certificates: a polynomial `b + s * (… + s * a)` with `a ≠ 0` and at least
one `s` has a complex root `s`.
-/

noncomputable section

namespace KRTools
"""+G.TOOLS.replace("\n/-! ## Tools: a root of a complex polynomial given in Horner form -/\n","")+"\nend KRTools\n"
open(f'{OUT}/KRTools.lean','w').write(norm(tools))
# ---- batches
def bhead(k,n,cnt=None):
    return (HDR+"import LongTable.KRTools\n\n"
      f"/-!\n# Koras–Russell LINW critical-point certificates, batch {n:02d}\n\n"
      "Each theorem `crit_<l0>_<l1>` gives, for a census representative `(l0, l1)`, complex numbers\n"
      "`x y z t w c` with `x + x²y + z² + t³ = 0`, `l0ᵢ + w·l1ᵢ = c·(∂R/∂Xᵢ)` for `i = x, y, z, t` and\n"
      "`l1·(x, y, z, t) = 0`: the shape of `KorasRussell.LinwCrit l0 l1`. The point is `(x, …, c)(s)`\n"
      "for a root `s` of an irreducible `P ∈ ℤ[s]` (a root exists by `KRTools.exists_root_horner`),\n"
      "and each identity is `linear_combination Qᵢ(s) * hs`.\n-/\n\n"
      f"namespace KRB{n:02d}\n\nopen KRTools\n\n")
batches=[]; cur=[]; 
def render(n,rs): return norm(bhead(0,n)+"\n".join(G.theorem(r) for r in rs)+f"\nend KRB{n:02d}\n")
n=1
for r in usable:
    trial=cur+[r]
    if len(render(n,trial))>LIM:
        assert cur; batches.append(cur); cur=[r]; n+=1
    else: cur=trial
batches.append(cur)
for i,b in enumerate(batches,1):
    txt=render(i,b); assert len(txt)<=LIM
    open(f'{OUT}/KRB{i:02d}.lean','w').write(txt)
# ---- aggregators
def lv(v): return "![" + ", ".join(str(a) for a in v) + "]"
def aggtext(k,bidx):
    rs=[r for i in bidx for r in batches[i]]
    L=[HDR+"import LongTable.P_mx717ciw_pzqgxn\n"+"".join(f"import LongTable.KRB{i+1:02d}\n" for i in bidx)]
    L.append(f"""
/-!
# Koras–Russell LINW: critical representatives, part {k}

For each of the {len(rs)} representatives `(l0, l1)` below (census classes of LINW with a critical
point), `l0 + w·l1` is not a coordinate of `X × A¹` over `ℂ`, by `KorasRussell.LinwCrit.not_isCoord`
applied to the certificate `KRBnn.crit_…`. `part{k}` lists the representatives.
-/

noncomputable section

namespace KRAgg{k}
""")
    for r in rs:
        bi=[i for i in bidx if r in batches[i]][0]+1
        L.append(f"theorem notCoord_{code(r)} :\n    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) {lv(r['l0'])} {lv(r['l1'])}) :=\n  KorasRussell.LinwCrit.not_isCoord KRB{bi:02d}.crit_{code(r)}\n")
    CH=25
    chunks=[rs[a:a+CH] for a in range(0,len(rs),CH)]
    def block(nm,cs):
        ents=",\n  ".join(f"({lv(r['l0'])}, {lv(r['l1'])})" for r in cs)
        return (f"/-- Representatives {nm}. -/\ndef {nm} : List ((Fin 4 → ℂ) × (Fin 4 → ℂ)) :=\n  [{ents}]\n\n"
          f"theorem {nm}_length : {nm}.length = {len(cs)} := rfl\n\n"
          f"theorem {nm}_not_coord :\n    ∀ p ∈ {nm}, ¬ KorasRussell.IsCoord (KorasRussell.linw p.1 p.2) := by\n"
          f"  simp only [{nm}, List.forall_mem_cons]\n"
          "  exact ⟨" + ", ".join(f"notCoord_{code(r)}" for r in cs) + ", fun _ h => nomatch h⟩\n")
    if len(chunks)==1:
        L.append(block(f"part{k}",rs))
    else:
        nms=[f"part{k}{chr(97+a)}" for a in range(len(chunks))]
        for nm,cs in zip(nms,chunks): L.append(block(nm,cs))
        L.append(f"/-- The representatives of part {k}. -/\ndef part{k} : List ((Fin 4 → ℂ) × (Fin 4 → ℂ)) :=\n  "+" ++ ".join(nms)+"\n")
        L.append(f"theorem part{k}_length : part{k}.length = {len(rs)} := rfl\n")
        L.append(f"theorem part{k}_not_coord :\n    ∀ p ∈ part{k}, ¬ KorasRussell.IsCoord (KorasRussell.linw p.1 p.2) := by\n"
                 f"  simp only [part{k}, List.forall_mem_append{", and_assoc" if len(chunks)>2 else ""}]\n"
                 "  exact ⟨" + ", ".join(f"{nm}_not_coord" for nm in nms) + "⟩\n")
    L.append(f"end KRAgg{k}\n")
    return norm("\n".join(L)),rs
aggs=[]; i=0; k=1
while i<len(batches):
    j=i+1
    best=None
    while j<=min(i+9,len(batches)):
        t,rs=aggtext(k,list(range(i,j)))
        if len(t)<=LIM: best=(j,t,rs)
        else: break
        j+=1
    assert best
    j,t,rs=best; open(f'{OUT}/KRAgg{k}.lean','w').write(t); aggs.append((list(range(i,j)),rs)); i=j; k+=1
# ---- final
K=len(aggs)
assert K<=10
cat=" ++ ".join(f"KRAgg{k}.part{k}" for k in range(1,K+1))
fin=HDR+"".join(f"import LongTable.KRAgg{k}\n" for k in range(1,K+1))+f"""
/-!
# Koras–Russell LINW: the critical representatives are not coordinates

`linwCritReps` is the list of the 483 representatives `(l0, l1)` of the census classes of LINW
(`a = l0·(x, y, z, t) + w·(l1·(x, y, z, t))`, `l0, l1 ∈ {{-1, 0, 1}}⁴`) that have a critical point on
`X × A¹`, as produced by `classes.py` (528 classes, 45 of them without a critical point).
`linw_critical_reps_not_coord` says that none of them is a coordinate of `X × A¹` over `ℂ`.
The list's link to the census (that it is exactly the set of representatives of those 483 classes, and
that every member of a class has a critical point by `KorasRussell.LinwCrit.orbit_not_isCoord` and
`KorasRussell.LinwCrit.zflip`) is the census computation, not a Lean statement.
-/

noncomputable section

namespace KRFinal

/-- The representatives of the 483 census classes of LINW with a critical point. -/
def linwCritReps : List ((Fin 4 → ℂ) × (Fin 4 → ℂ)) :=
  {cat}

theorem linwCritReps_length : linwCritReps.length = 483 := by
  simp only [linwCritReps, List.length_append, {', '.join(f'KRAgg{k}.part{k}_length' for k in range(1,K+1))}]

theorem linw_critical_reps_not_coord :
    ∀ p ∈ linwCritReps, ¬ KorasRussell.IsCoord (KorasRussell.linw p.1 p.2) := by
  simp only [linwCritReps, List.forall_mem_append, and_assoc]
  exact ⟨{', '.join(f'KRAgg{k}.part{k}_not_coord' for k in range(1,K+1))}⟩

end KRFinal
"""
open(f'{OUT}/KRFinal.lean','w').write(norm(fin))
print(len(batches),K,[len(a[1]) for a in aggs])
json.dump(dict(batches=[[name for name in [G.name(r) for r in b]] for b in batches],
  aggs=[[i for i in a[0]] for a in aggs]),open(f'{OUT}/layout.json','w'))
