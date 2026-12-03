import sys,json
sys.path.insert(0,'/home/claude/s5/coord')
import gen_cert as G
base=json.load(open(sys.argv[1])); out=sys.argv[2]
for f in sys.argv[3:]:
    for k,v in json.load(open(f)).items(): base[int(k)]=v
json.dump(base,open(out,'w'),indent=0)
print(sum(len(G.theorem(r)) for r in base if r['kind'] in('cert','origin')))
