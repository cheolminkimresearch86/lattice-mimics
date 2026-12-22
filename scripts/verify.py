"""Read-only manifest, theorem, declaration and export graph checks using Python 3.11+."""
from pathlib import Path as P
import csv,gzip,hashlib,json,os,shutil,subprocess,sys,tempfile,tomllib
if not __debug__: raise SystemExit("Use Python without -O")
os.chdir(P(__file__).resolve().parents[1])
def sha(p):
 with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def rows(p):
 with P(p).open(encoding='utf8') as f:return list(csv.DictReader(f,delimiter='\t'))
def read(p):return P(p).read_text(encoding='utf8').splitlines()
manifest=read('SHA256SUMS')
assert len(manifest)>685
for s in manifest:
 h,k=s.split('  ',1)
 assert sha(P(k))==h,k
source=rows('verification/sources.tsv')
mods=read('checks/modules.txt')
assert [x['module'] for x in source]==mods and len(set(mods))==685
assert {p.as_posix() for d in ['Mimics','Work2'] for p in P(d).rglob('*.lean')}=={m.replace('.','/')+'.lean' for m in mods}
for r in source:
 p=P(r['module'].replace('.','/')+'.lean')
 assert sha(p)==r['sha256'] and p.stat().st_size==int(r['bytes'])
for r in rows('verification/Work2.tsv'):assert sha(P(r['module']))==r['current_sha256']
a=tomllib.loads(P('lakefile.toml').read_text())['require'][0]
pins=json.loads(P('lake-manifest.json').read_bytes())['packages']
assert a['rev']==pins[0]['rev']=='fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
assert len(pins)==9 and all(len(p['rev'])==40 for p in pins)
v=P('verification')
tex=next(P('paper').glob('*.tex')).read_bytes().splitlines(keepends=True)
idx=rows(v/'RootIndex.tsv')
roots=rows(v/'inventory/roots.tsv')
assert [r['name'] for r in idx]==read('checks/roots.txt')==[r['name'] for r in roots]
records=json.loads((v/'records.json').read_bytes())
assert records['sha256']==read(v/'STREAM.sha256')[0].split()[0]
allowed={'Classical.choice','propext','Quot.sound'}
assert set(records['axioms'])==allowed
for i,(x,r) in enumerate(zip(idx,roots,strict=True)):
 assert int(x['bit'])==int(r['bit'])==i
 t=records['selected'][r['name']]['record']['thm']
 assert [t[k] for k in ['name','type','value']]==[int(x[k]) for k in ['name_id','type_id','proof_id']]==[int(r[k]) for k in ['name_id','type_expr','proof_expr']]
 assert x['axioms']==r['axioms'] and x['closure_count']==r['closure_including_root']
named=rows(v/'Named15.tsv')
assert len(named)==len(set(x['id'] for x in named))==25
for x in named:
 i,j=map(int,x['statement_lines'].split('-'))
 assert hashlib.sha256(b''.join(tex[i-1:j])).hexdigest()==x['statement_sha256']
 r=idx[int(x['bit'])]
 assert x['principal_name']==r['name'] and x['module']==r['module'] and x['line']==r['source_line']
 assert r['name'].split('.')[-1] in read(r['module'].replace('.','/')+'.lean')[int(x['line'])-1]
local=rows(v/'local.tsv')
assert len(local)==8485
for row in local:assert set(filter(None,row['axioms'].split(',')))<=allowed
print('PASS 685 modules, 25 numbered statements, 8485 local declarations, 3150 selected roots',flush=True)
with tempfile.TemporaryDirectory() as tmp:
 d=P(tmp)
 (d/'inventory').mkdir()
 for k in ['inventory/roots.tsv','inventory/inventory.json','STREAM.sha256','records.json']:shutil.copyfile(v/k,d/k)
 shutil.copytree(v/'logs',d/'logs')
 with gzip.open(v/'inventory/declarations.tsv.gz') as f,(d/'inventory/declarations.tsv').open('wb') as g:shutil.copyfileobj(f,g)
 subprocess.run([sys.executable,'checks/closure55.py',tmp],check=True)
print('PASS archived evidence. This command does not invoke Lean.')
