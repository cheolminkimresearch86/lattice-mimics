"""Match raw 3.1.0 theorem and axiom records to the selected roots.
Arguments are the uncompressed export, inventory directory and output JSON.
"""
import csv,hashlib,json,sys
from pathlib import Path as P
if not __debug__: raise RuntimeError('Keep assertions enabled')
stream,inv,out=map(P,sys.argv[1:])
meta=json.loads((inv/'inventory.json').read_text())
with (inv/'roots.tsv').open() as f:
    table=list(csv.DictReader(f,delimiter='\t'))
assert [r['name'] for r in table]==P('checks/roots.txt').read_text().splitlines()
ids={int(r['name_id']):r for r in table}
assert len(ids)==3150
selected={r['name'] for r in table}
names=[None]
def fullname(i):
    s=[]
    while i:
        i,k=names[i]
        assert type(k)==str and '.' not in k
        s.append(k)
    return '.'.join(reversed(s))
found=set(); axioms={}; items={}; digest=hashlib.sha256()
count=0
with stream.open('rb') as f:
    for number,b in enumerate(f,1):
        digest.update(b)
        if number==1:assert json.loads(b)=={'meta':meta['meta']}
        if b.startswith(b'{"in":'):
            obj=json.loads(b)
            assert obj['in']==len(names)
            item=obj.get('str') or obj['num']
            names.append((item['pre'],item['str'] if 'str' in item else item['i']))
        elif b.startswith(b'{"thm":'):
            t=json.loads(b)['thm']
            count+=1
            i=t['name']
            if i not in ids:continue
            r=ids[i]
            assert i not in found and fullname(i)==r['name']
            assert t['type']==int(r['type_expr']) and t['value']==int(r['proof_expr'])
            found.add(i)
            if r['name'] in selected:items[r['name']]=dict(line=number,record=json.loads(b))
        elif b.startswith(b'{"axiom":'):
            t=json.loads(b)['axiom']
            n=fullname(t['name'])
            assert n not in axioms and t['name']==meta['axioms'][n]
            axioms[n]=dict(line=number,record=json.loads(b))
assert number==meta['lines'] and len(names)==1+meta['names']
assert stream.stat().st_size==meta['bytes'] and digest.hexdigest()==meta['sha256']==(inv.parent/'STREAM.sha256').read_text().split()[0]
assert count==meta['kinds']['thm'] and found==ids.keys()
assert set(axioms)=={'propext','Classical.choice','Quot.sound'} and set(items)==selected
out.write_text(json.dumps(dict(sha256=digest.hexdigest(),axioms=axioms,selected=items),indent=2,sort_keys=True)+'\n')
print('PASS raw export',digest.hexdigest(),number,'lines,',count,'theorem records.')
print('PASS matched',len(found),'selected raw theorem records by full name and type and value IDs. Extracted',len(items),'root records and',len(axioms),'axioms.')
print('Mimics.theorem_C',json.dumps(items['Mimics.theorem_C'],sort_keys=True))

for name in ('Mimics.Stability.corollary_8_3','Mimics.Stability.contact_limits','Mimics.Coupling.proposition_9_1','Mimics.Wide.simple_above_nyquist','Mimics.HalfTest.transfer_K','Mimics.HalfTest.proposition_9_2'):
    print(name,json.dumps(items[name],sort_keys=True))

for name in P('checks/newroots.txt').read_text().splitlines():print(name,json.dumps(items[name],sort_keys=True))
