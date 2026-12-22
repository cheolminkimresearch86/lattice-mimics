"""Verify all root closures, masks, counts, theorem records and axiom sets."""
import csv, hashlib, json, re, sys
from collections import Counter, deque
from pathlib import Path as P
if not __debug__: raise RuntimeError('Use Python without -O.')
v=P(sys.argv[1]) if len(sys.argv)>1 else P('evidence/CP55')
q=v/'inventory'
meta=json.loads((q/'inventory.json').read_bytes())
axioms={'propext','Classical.choice','Quot.sound'}
streams=(v/'STREAM.sha256').read_text().split()[0]
assert meta['sha256']==streams and meta['bytes']>0
for tool in ('leanchecker','nanoda','conron'):
    f=(v/'logs'/(tool+'.log')).read_text().splitlines()
    assert f[0]==streams and f[1]=='CHECK '+tool and f[-1]=='PASS '+tool+' exit=0' 
assert meta['meta']['lean']==dict(version='4.36.0',githash='611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9')
roots=P('checks/roots.txt').read_text().splitlines()
modules=P('checks/modules.txt').read_text().splitlines()
assert len(set(roots))==len(roots)==meta['roots']==3150
assert hashlib.sha256('\n'.join(roots).encode()).hexdigest()==meta['root_list_sha256']
csv.field_size_limit(10**7)
with (q/'roots.tsv').open() as fp: table=list(csv.DictReader(fp,delimiter='\t'))
assert [r['name'] for r in table]==roots
ids={int(r['name_id']):r for r in table}
assert len(ids)==len(roots)
def idlist(s): return tuple(map(int,s.split(','))) if s else ()
deps={}; masks={}; kinds=Counter(); ax={}; found=set(); lines=set()
with (q/'declarations.tsv').open() as fp:
    for r in csv.DictReader(fp,delimiter='\t'):
        i=int(r['name_id'])
        assert 0<i<=meta['names'] and i not in deps
        k=r['kind']
        kinds[k]+=1
        lines.add(int(r['line']))
        assert 0<=int(r['type_expr'])<meta['expressions']
        if k in ('thm','def','opaque'): assert 0<=int(r['value_expr'])<meta['expressions']
        deps[i]=idlist(r['expression_and_rule_name_ids'])+idlist(r['package_name_ids'])
        masks[i]=int(r['root_mask_hex'],16)
        assert 0<masks[i]<(1<<len(roots))
        if i in ids or k=='axiom':
            parts=json.loads(r['name_components_json'])
            assert all(type(x)==str and '.' not in x for x in parts)
            name='.'.join(parts)
            if i in ids:
                root=ids[i]
                assert k=='thm' and (name,r['type_expr'],r['value_expr'])==(root['name'],root['type_expr'],root['proof_expr'])
                found.add(name)
            if k=='axiom':
                assert name in axioms and name not in ax
                ax[name]=i
assert set(ax)==axioms and ax==meta['axioms']
assert set(roots)==found
assert len(deps)==sum(kinds.values())==meta['expanded_declarations']
assert dict(kinds)==meta['kinds'] and len(lines)==meta['serialized_declarations']
missing={j for refs in deps.values() for j in refs if j not in deps}
assert not missing,missing
# Reconstruct the least fixed point without using any recorded masks as seeds.
reached=dict.fromkeys(deps,0)
for bit,r in enumerate(table):
    assert int(r['bit'])==bit
    reached[int(r['name_id'])]=1<<bit
# A reverse stream sweep followed by a queue for any forward edges or cycles.
pending=set()
for i in reversed(deps):
    mask=reached[i]
    pending.discard(i)
    if mask:
        for j in deps[i]:
            if mask & ~reached[j]:
                reached[j]|=mask
                pending.add(j)
while pending:
    i=pending.pop()
    mask=reached[i]
    for j in deps[i]:
        if mask & ~reached[j]:
            reached[j]|=mask
            pending.add(j)
assert reached==masks and not any(m==0 for m in reached.values())
assert meta['unassociated']==0
# Bit-sliced addition computes all 3150 cardinalities at once.
planes=[0]*len(reached).bit_length()
for mask in reached.values():
    t=0
    while mask:
        planes[t],mask=planes[t]^mask,planes[t]&mask
        t+=1
for bit,r in enumerate(table):
    n=sum(((p>>bit)&1)<<t for t,p in enumerate(planes))
    assert n==int(r['closure_including_root'])
    assert ','.join(sorted(name for name,i in ax.items() if (reached[i]>>bit)&1))==r['axioms']
print('PASS',len(deps),'expanded declarations in',len(lines),'serialized records. Missing references 0. Unassociated 0.')
print('PASS',len(found),'theorem names, type IDs, proof IDs, recomputed closure masks, sizes and axiom sets.')
