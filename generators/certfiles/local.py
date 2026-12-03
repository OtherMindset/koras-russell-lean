import re,sys,os,glob,shutil
OUT='/home/claude/s5/certfiles'; L=OUT+'/local/LongTable/'
HF="(hfta : ∀ f : Polynomial K, 0 < f.degree → ∃ z, f.IsRoot z)"
LINT="set_option linter.unusedSectionVars false\nset_option linter.unusedVariables false\n"
def rd(n): return open(f'{OUT}/{n}.lean').read()
def wr(n,s): open(L+n+'.lean','w').write(s)
# KRTools stand-in: generic field, FTA as hypothesis
t=rd('KRTools')
t=re.sub(r"import Mathlib.Analysis.Complex.Polynomial.Basic\n","import Mathlib.Algebra.Polynomial.Degree.Operations\nimport Mathlib.Algebra.Polynomial.Eval.Defs\n",t)
t=t.replace("namespace KRTools\n","namespace KRTools\nvariable {K : Type*} [Field K] [CharZero K]\n"+LINT,1)
t=t.replace("ℂ","K")
t=t.replace("theorem exists_root_horner (l","theorem exists_root_horner "+HF+" (l")
t=t.replace("Complex.exists_root hdeg","hfta _ hdeg")
wr('KRTools',t)
shutil.copy('/home/claude/s5/coord/post/CoordLemma.lean',L+'P_mx717ciw_pzqgxn.lean')
for f in sorted(glob.glob(OUT+'/KRB*.lean')):
    n=os.path.basename(f)[:-5]; s=rd(n)
    s=s.replace("ℂ","K")
    s=re.sub(r"(namespace KRB\d+\n)",r"\1variable {K : Type*} [Field K] [CharZero K]\n"+LINT.replace("\\","\\\\"),s,1)
    s=re.sub(r"^theorem (crit_\S+) :",r"theorem \1 "+HF.replace("\\","\\\\")+" :",s,flags=re.M)
    s=s.replace("exists_root_horner [","exists_root_horner hfta [")
    wr(n,s)
B="{K : Type*} [Field K] [CharZero K] "+HF
for f in sorted(glob.glob(OUT+'/KRAgg*.lean')):
    n=os.path.basename(f)[:-5]; s=rd(n); k=re.search(r"namespace KRAgg(\d+)",s).group(1)
    s=s.replace("ℂ","K")
    s=re.sub(r"^theorem (notCoord_\S+) :",r"theorem \1 "+B.replace("\\","\\\\")+" :",s,flags=re.M)
    s=re.sub(r"(KRB\d+\.crit_\S+)\n",r"(\1 hfta)\n",s)
    s=re.sub(r"def (part\d+[a-z]*) : List",r"def \1 (K : Type*) [Field K] : List",s)
    s=re.sub(r"(?<=:=\n  )(part\d+[a-z] \+\+ [^\n]*)",lambda m:re.sub(r"(part\d+[a-z])",r"(\1 K)",m.group(1)),s)
    s=re.sub(r"theorem (part\d+[a-z]*)_length : (part\d+[a-z]*)\.length",r"theorem \1_length (K : Type*) [Field K] : (\2 K).length",s)
    s=re.sub(r"theorem (part\d+[a-z]*)_not_coord :\n    ∀ p ∈ (part\d+[a-z]*),",lambda m:f"theorem {m.group(1)}_not_coord {B} :\n    ∀ p ∈ {m.group(2)} K,",s)
    s=re.sub(r"(exact ⟨)([^\n]*)(⟩)",lambda m:m.group(1)+re.sub(r"((?:notCoord|part\d+[a-z]*)_\w+)",r"\1 hfta",m.group(2))+m.group(3),s)
    wr(n,s)
s=rd('KRFinal').replace("ℂ","K")
ks=sorted(int(x) for x in re.findall(r"KRAgg(\d+)\.part\d+ \+\+|\+\+ KRAgg(\d+)\.part",s) for x in x if x)
s=re.sub(r"(KRAgg\d+\.part\d+)(?!_)",r"(\1 K)",s)
s=s.replace("def linwCritReps : List","def linwCritReps (K : Type*) [Field K] : List")
s=s.replace("theorem linwCritReps_length : linwCritReps.length","theorem linwCritReps_length (K : Type*) [Field K] : (linwCritReps K).length")
s=s.replace("theorem linw_critical_reps_not_coord :\n    ∀ p ∈ linwCritReps,","theorem linw_critical_reps_not_coord "+B.replace("\\","\\\\")+" :\n    ∀ p ∈ linwCritReps K,")
s=s.replace("simp only [linwCritReps,","simp only [linwCritReps,")
s=re.sub(r"\(KRAgg(\d+)\.part(\d+)_length K\)",r"KRAgg\1.part\2_length",s)
s=re.sub(r"(KRAgg\d+\.part\d+_not_coord)(?=[,⟩])",r"(\1 hfta)",s)
wr('KRFinal',s)
