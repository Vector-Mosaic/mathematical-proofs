#!/usr/bin/env python3
"""Assemble the private reader from the Lean source and the elaborated graph."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent


def check(ok, description):
    if not ok:
        raise ValueError(description)


def dataset(lean, graph, itinerary):
    g = json.loads(graph.read_text(encoding='utf-8'))
    check(g['version'] == 1, 'Unknown declaration graph format')
    modules, nodes, roots, groups = (g[k] for k in ('modules', 'nodes', 'roots', 'components'))
    check(len(modules) == len(set(modules)) and set(modules) == {p.stem for p in lean.glob('*.lean')},
          'Graph and Lean source sets differ')
    check(all(re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*', s) for s in modules), 'Unexpected module name')
    check((lean / 'lean-toolchain').read_text().strip() == 'leanprover/lean4:v' + g['lean'], 'Wrong Lean version')
    files = {m: (lean / (m + '.lean')).read_text(encoding='utf-8') for m in modules}
    sizes = {m: len(src.split('\n')) for m, src in files.items()}
    names = {n['name']: i for i, n in enumerate(nodes)}
    check(len(names) == len(nodes), 'Ambiguous declaration name')
    requested = [x.strip() for x in (lean / 'roots.txt').read_text(encoding='utf-8').splitlines() if x.strip()]
    check(roots == [names[r] for r in requested] and len(set(roots)) == len(roots), 'Root list mismatch')
    for i, n in enumerate(nodes):
        check(i in groups[n['component']]['members'] and n['module'] in files, 'Missing owner')
        check(sorted(set(n['typeRefs'] + n['bodyRefs'] + n['structureRefs'])) == n['deps'] and
              all(0 <= j < len(nodes) for j in n['deps']), 'Bad edge')
        for loc in (n['range'], n['selection']):
            if loc is not None:
                a, b, c, d = loc
                check(0 < a <= c <= sizes[n['module']] and min(b, d) >= 0, 'Bad range for ' + n['name'])
    # Paths in the UI follow the original graph, even inside an inductive group.
    for root in roots:
        seen, stack = set(), [root]
        while stack:
            i = stack.pop()
            if i not in seen:
                seen.add(i)
                stack.extend(nodes[i]['deps'])
        check(seen == {j for group in groups if root in group['roots'] for j in group['members']},
              'Component graph disagrees with direct traversal')
    steps = json.loads(itinerary.read_text(encoding='utf-8'))
    for step in steps:
        for s in step['declarations']:
            n = nodes[names[s]]
            check(groups[n['component']]['roots'] and n['range'] and not n['inherited'],
                  'Reading path requires a reachable declaration with source location. Check ' + s)
    # Include all sources verbatim. No calls to local or remote web services.
    print(f"{len(modules):,} files, {len(nodes):,} local declarations, {sum(len(n['deps']) for n in nodes):,} local references")
    print(f"{len(roots)} roots, {sum(bool(groups[n['component']]['roots']) for n in nodes):,} reachable, {len(steps)} reading stages")
    return dict(graph=g, sources=files, route=steps)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('graph', type=Path, help='JSON written by Dependencies.lean')
    p.add_argument('--lean', type=Path, default=HERE.parent / 'lean')
    p.add_argument('--out', type=Path, default=HERE.parent / 'reader.html')
    args = p.parse_args()
    data = dataset(args.lean, args.graph, HERE / 'landmarks.json')
    template = (HERE / 'reader.html.in').read_text(encoding='utf-8')
    key = '@@PROOF_DATA@@'
    check(template.count(key) == 1, 'Expected one data block')
    payload = json.dumps(data, ensure_ascii=False, separators=(',', ':')).replace('<', r'\u003c')
    result = template.replace(key, payload).encode('utf-8')
    check(args.out.suffix == '.html', 'Expected an .html output')
    args.out.write_bytes(result)
    print('Reader SHA-256', sha256(result).hexdigest())


if __name__ == '__main__':
    main()
