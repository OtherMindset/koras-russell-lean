import re,json,glob,os,unicodedata
OUT='/home/claude/s5/certfiles'
res={}
for l in open(f'{OUT}/compile_results.txt'):
    m=re.match(r"(\S+) rc=(\d+) secs=([\d.]+)",l)
    if m: res[m.group(1)]=(int(m.group(2)),float(m.group(3)))
names=['KRTools']+[os.path.basename(f)[:-5] for f in sorted(glob.glob(OUT+'/KRB*.lean'))]+[os.path.basename(f)[:-5] for f in sorted(glob.glob(OUT+'/KRAgg*.lean'))]+['KRFinal']
bad=re.compile(r"\b(sorry|axiom|native_decide|unsafe|implemented_by|extern|run_cmd|#eval)\b")
man=[]
for n in names:
    s=open(f'{OUT}/{n}.lean',encoding='utf-8').read()
    assert unicodedata.normalize('NFC',s)==s and s==s.strip()+"\n" and not re.search(r"[ \t]+\n",s) and "\n\n\n" not in s
    assert not bad.search(s),n
    man.append(dict(file=n+'.lean',module='LongTable.'+n,imports=re.findall(r"^import (\S+)",s,re.M),chars=len(s.strip()),
      theorems=len(re.findall(r"^theorem ",s,re.M)),card=n+'.card.json',
      local_compile_secs=res.get(n,(None,None))[1],local_compile_ok=(res.get(n,(None,None))[0]==0) if n in res else None))
json.dump(man,open(f'{OUT}/MANIFEST.json','w'),indent=1)
big=max(man,key=lambda m:m['chars']); slow=max([m for m in man if m['local_compile_secs']],key=lambda m:m['local_compile_secs'],default=None)
print(len(man),'files; max chars',big['file'],big['chars'],'; slowest',slow and (slow['file'],slow['local_compile_secs']),'; theorems',sum(m['theorems'] for m in man))
print('bad compiles',[m['file'] for m in man if m['local_compile_ok'] is False],'uncompiled',[m['file'] for m in man if m['local_compile_ok'] is None][:5])
