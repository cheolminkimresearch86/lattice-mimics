#!/usr/bin/env python3
"""Adapted from Cheolmin Kim, W17. Updated Paper I L2 root validation.
Index the new 3.1.0 proof export, including type and value dependencies.

Usage: python3 audit/export_inventory.py FILE.ndjson OUTDIR
Reference: Lean 4.36.0 src/lean/LeanExport/Basic.lean, dumpExprAux and dumpConstant.
This is a structural inventory, never used to replace any of the three checkers.
Numeric IDs refer to this stream only. A set bit i in root_mask associates that
declaration with roots.tsv row i (numbered from zero). Closure includes whole
inductive packages, the four Quot primitives with Eq, and literal support, as
the exporter does. A package edge denotes co-export, not a proof dependence.
"""
from array import array
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import sys

ROOT_HASH = 'd0e4bd0e3213aa80f3713e78e16700a2a46e602a9fe17b940dcda6a7e4c5428e'
LEAN = {'version': '4.36.0', 'githash': '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'}
META = {'lean': LEAN, 'format': {'version': '3.1.0'},
        'exporter': {'name': 'lean4export', 'version': '3.1.0'}}
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def require(ok, problem):
    if not ok:
        raise ValueError(problem)


def targets():
    names = Path(__file__).with_name('roots.txt').read_text().splitlines()
    require(len(set(names)) == len(names) == 3150 and
            hashlib.sha256('\n'.join(names).encode()).hexdigest() == ROOT_HASH,
            'changed overlay terminal list')
    return names


def scan(path, out, roots):
    # A compressed expression maps to zero, a negative name ID, or a positive
    # index into two packed child arrays. Collapse binder-only paths to save RAM.
    expr = array('i')
    left, right = array('i', [0]), array('i', [0])
    mark = array('I', [0])
    parents, parts = array('I', [0]), [None]
    declarations = {}
    selected = {}
    axioms = {}
    primitive = {}
    levels = 1
    kinds = Counter()
    quot = []
    inductives = 0
    digest = hashlib.sha256()
    nbytes = 0

    def join(a, b):
        if a == b or not b:
            return a
        if not a:
            return b
        left.append(a)
        right.append(b)
        mark.append(0)
        return len(left) - 1

    def name_parts(i):
        labels = []
        while i:
            labels.append(parts[i])
            i = parents[i]
        return labels[::-1]

    def lookup(i):
        if type(i) is not int or i < 0:
            raise ValueError('bad expression pointer')
        return expr[i]

    def add(kind, item, group):
        i, typ = item['name'], item['type']
        require(type(i) is int and 0 < i < len(parts) and i not in declarations,
                'missing or repeated declaration name ID')
        require(item.get('isUnsafe', False) is False and
                item.get('safety', 'safe') in ('safe', 'partial'), 'unsafe declaration')
        names = name_parts(i)
        # The pinned roots and allowed axioms are plain string components only.
        plain = '.'.join(names) if all(isinstance(p, str) and '.' not in p for p in names) else None
        if plain in ('Nat', 'Char.ofNat', 'String.ofList', 'Eq',
                     'Quot', 'Quot.mk', 'Quot.lift', 'Quot.ind'):
            require(plain not in primitive, 'duplicate primitive')
            primitive[plain] = i
        if kind == 'axiom':
            require(plain in AXIOMS and plain not in axioms, ('unexpected axiom', names))
            axioms[plain] = i
        if plain in roots:
            require(kind == 'thm' and plain not in selected, ('bad root', names))
            selected[plain] = i
        if kind == 'quot':
            quot.append(i)
        body = item['value'] if kind in ('def', 'thm', 'opaque') else None
        rules = item['rules'] if kind == 'recursor' else []
        work = [lookup(typ)]
        if body is not None:
            work.append(lookup(body))
        else:
            require(kind not in ('def', 'thm', 'opaque'), ('body absent', names))
        work.extend(lookup(r['rhs']) for r in rules)
        refs = {r['ctor'] for r in rules}
        # Visited stamps are declaration name IDs. Shared expression nodes
        # are expanded at most once in each declaration.
        while work:
            k = work.pop()
            if k < 0:
                refs.add(-k)
            elif k and mark[k] != i:
                mark[k] = i
                work.append(left[k])
                work.append(right[k])
        kinds[kind] += 1
        declarations[i] = (kind, line_no, typ, body, tuple(r['rhs'] for r in rules),
                           tuple(sorted(refs)), group, item.get('safety', ''))

    decode = json.JSONDecoder().decode
    with path.open('rb') as f:
        for line_no, raw in enumerate(f, 1):
            digest.update(raw)
            nbytes += len(raw)
            d = decode(raw.decode('utf-8'))
            if line_no == 1:
                require(d == {'meta': META}, 'wrong format or toolchain')
            elif 'ie' in d:
                index = d.pop('ie')
                if type(index) is not int or index != len(expr) or len(d) != 1:
                    raise ValueError('bad expression index')
                tag, x = d.popitem()
                if tag == 'app':
                    val = join(lookup(x['fn']), lookup(x['arg']))
                elif tag == 'const':
                    if type(x['name']) is not int or not 0 < x['name'] < len(parts):
                        raise ValueError('invalid constant name ID')
                    val = -x['name']
                elif tag in ('lam', 'forallE'):
                    val = join(lookup(x['type']), lookup(x['body']))
                elif tag == 'letE':
                    val = join(join(lookup(x['type']), lookup(x['value'])), lookup(x['body']))
                elif tag == 'proj':
                    require(0 < x['typeName'] < len(parts), 'bad projection name ID')
                    val = join(-x['typeName'], lookup(x['struct']))
                elif tag in ('bvar', 'sort'):
                    val = 0
                elif tag == 'natVal':
                    val = -primitive['Nat']
                elif tag == 'strVal':
                    val = join(-primitive['Char.ofNat'], -primitive['String.ofList'])
                elif tag == 'mdata':
                    val = lookup(x['expr'])
                else:
                    raise ValueError(('unrecognized expression', tag))
                expr.append(val)
            elif 'in' in d:
                require(d.pop('in') == len(parts) and len(d) == 1, 'invalid name row')
                tag, x = d.popitem()
                require(tag in ('str', 'num') and 0 <= x['pre'] < len(parts), 'invalid name')
                parents.append(x['pre'])
                part = x['str'] if tag == 'str' else x['i']
                require(type(part) is (str if tag == 'str' else int), 'invalid name component')
                parts.append(part)
            elif 'il' in d:
                require(d.pop('il') == levels and len(d) == 1 and
                        next(iter(d)) in ('succ', 'max', 'imax', 'param'), 'invalid level row')
                levels += 1
            else:
                require(len(d) == 1, 'bad declaration row')
                tag, data = d.popitem()
                if tag == 'inductive':
                    inductives += 1
                    require(set(data) == {'types', 'ctors', 'recs'} and data['types'],
                            'bad inductive block')
                    group = tuple(v['name'] for k in ('types','ctors','recs') for v in data[k])
                    for k, kind in [('types', 'inductive'), ('ctors', 'constructor'), ('recs', 'recursor')]:
                        for item in data[k]:
                            add(kind, item, group)
                elif tag in ('def', 'thm', 'axiom', 'opaque', 'quot'):
                    add(tag, data, ())
                else:
                    raise ValueError(('unknown declaration', tag))

    require(set(selected) == set(roots), ('missing roots', set(roots) - set(selected)))
    require(set(axioms) == AXIOMS, ('unexpected axiom set', axioms))
    if quot:
        require(set(quot) == {primitive[n] for n in ('Quot', 'Quot.mk', 'Quot.lift', 'Quot.ind')},
                'incomplete quotient package')
        for i in quot:
            row = declarations[i]
            declarations[i] = (*row[:6], tuple(quot + [primitive['Eq']]), row[7])

    # Resolve all name references and propagate root bitsets to a fixed point.
    # Work backwards by stream order for speed. Block edges can point forwards.
    masks = dict.fromkeys(declarations, 0)
    for k, name in enumerate(roots):
        masks[selected[name]] = 1 << k
    for i, row in declarations.items():
        for j in row[5] + row[6]:
            if j not in declarations:
                raise ValueError(('unresolved dependency', name_parts(i), name_parts(j)))
    changed = True
    while changed:
        changed = False
        for i in reversed(declarations):
            mask = masks[i]
            if mask:
                row = declarations[i]
                for j in row[5] + row[6]:
                    new = mask | masks[j]
                    if masks[j] != new:
                        masks[j] = new
                        changed = True
    orphan = [i for i in declarations if not masks[i]]
    require(not orphan, ('unassociated declarations', len(orphan), [name_parts(i) for i in orphan[:6]]))

    out.mkdir(parents=True, exist_ok=True)
    def ids(seq):
        return ','.join(map(str, seq))
    with (out/'declarations.tsv').open('w') as f:
        print('name_id','name_components_json','kind','line','type_expr','value_expr',
              'rule_rhs_exprs','expression_and_rule_name_ids','package_name_ids',
              'root_mask_hex','def_safety',sep='\t',file=f)
        for i,(kind, number, typ, body, rules, refs, group, safety) in declarations.items():
            print(i,json.dumps(name_parts(i), ensure_ascii=True, separators=(',',':')),kind,
                  number,typ,'' if body is None else body,ids(rules),ids(refs),
                  ids(x for x in group if x != i),format(masks[i],'x'),safety,sep='\t',file=f)
    with (out/'roots.tsv').open('w') as f:
        print('bit','name','name_id','type_expr','proof_expr','closure_including_root','axioms',
              sep='\t',file=f)
        for k, name in enumerate(roots):
            i = selected[name]
            bit = 1 << k
            used = sorted(n for n, j in axioms.items() if masks[j] & bit)
            print(k,name,i,*declarations[i][2:4],sum(bool(m & bit) for m in masks.values()),
                  ','.join(used),sep='\t',file=f)
    summary = dict(meta=META, sha256=digest.hexdigest(), bytes=nbytes, lines=line_no,
                   roots=len(selected), root_list_sha256=hashlib.sha256('\n'.join(roots).encode()).hexdigest(),
                   serialized_declarations=sum(kinds.values())-kinds['inductive']-kinds['constructor']-kinds['recursor']+inductives,
                   expanded_declarations=len(declarations), kinds=dict(kinds), inductive_blocks=inductives,
                   names=len(parts)-1, levels=levels-1, expressions=len(expr), axioms=axioms,
                   unassociated=len(orphan),
                   interpretation='Type, body, projection, literal support, rule and co-export package closure. Name ID 0 and level ID 0 are implicit. A set bit at zero-based position k identifies a selected root. This inventory is not a trusted checker.')
    (out/'inventory.json').write_text(json.dumps(summary, indent=2, sort_keys=True)+'\n')
    print(json.dumps(summary, sort_keys=True))


if __name__ == '__main__':
    if len(sys.argv) != 3:
        sys.exit('usage: python3 audit/export_inventory.py FILE.ndjson OUTDIR')
    scan(Path(sys.argv[1]), Path(sys.argv[2]), targets())
