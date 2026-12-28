"""Build a local reading and computation bundle for one or more sections."""
import argparse
import csv
import json
import posixpath
import re
import hashlib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('folder', type=Path, help='new output directory')
    cli.add_argument('sections', nargs='+', help='section numbers or source stems')
    args = cli.parse_args()
    catalog = json.loads((ROOT/'docs/sections.json').read_text())
    lookup = {v['section']: n for n, v in catalog.items()}
    chosen = set(lookup.get(s, s) for s in args.sections)
    if not chosen.issubset(catalog):
        cli.error('unknown section, see docs/index.md')
    chosen = sorted(chosen, key=int)
    modules = {m for n in chosen for m in catalog[n]['checks']}
    with (ROOT/'docs/theorem-index.csv').open(newline='') as f:
        entries = {r['number']: r for r in csv.DictReader(f)}
    targets = [r for n in chosen for r in catalog[n]['results']]
    needed = set()
    todo = targets.copy()
    while todo:
        result = todo.pop()
        if result in needed:
            continue
        needed.add(result)
        todo.extend(entries[result]['dependencies'].split())
        modules.update(entries[result]['required_modules'].split())
    if 'Transfer' in modules:
        modules.add('Latin')
    if 'Eq' in modules:
        modules.add('High')
    manifest = (ROOT/'SHA256SUMS').read_text().splitlines()
    selected = {}
    for line in manifest:
        digest, name = line.split('  ', 1)
        path = (ROOT/name).resolve()
        if ROOT not in path.parents or not re.fullmatch('[0-9a-f]{64}', digest):
            raise ValueError('invalid input manifest')
        if (name in ('.gitignore', 'VERSION', 'CITATION.cff', 'Makefile', 'REPRODUCIBILITY.md',
                     'scripts/run.py', 'scripts/integrity.py', 'docs/theorem-index.csv')
                or name == 'LICENSE.md' or name.startswith('LICENSES/')
                or name.startswith('paper/')
                or any(name.startswith(('code/'+m+'/', 'certificates/'+m+'/'))
                       or name == 'docs/'+m+'.md' for m in modules)):
            data = path.read_bytes()
            if hashlib.sha256(data).hexdigest() != digest:
                raise ValueError('source has changed since packaging')
            selected[name] = data
    if not all('code/'+m+'/run.py' in selected for m in modules):
        cli.error('use the full code distribution')
    selected['scripts/modules.txt'] = (' '.join(sorted(modules))+'\n').encode()
    guide = ['# Selected sections', '',
             'The complete typesetting source is retained to preserve cross-references.',
             'See [rights and reuse](LICENSE.md) for this selection. The separate Lean companion is in the full distribution.', '',
             'Study the following files first.', '']
    for n in chosen:
        name = catalog[n]['section']
        guide.append(f'- Section {n} in [the source](paper/sections/{name}.tex)')
    guide += ['', 'Use make integrity, make paper, make test, make verify and make reproduce.',
              'The calculation targets run the selected modules and their code dependencies.',
              'See the full distribution for checks outside this selection.', '']
    if 'Cyclic' in modules:
        guide.append('Run make full to include all 63 orbits.')
    guide += ['', '## Relevant checks', '']
    guide += [f'- [{m}](docs/{m}.md)' for m in sorted(modules)]
    guide += ['', '## Dependency list', '',
              'Selected statements and their prerequisites, in report order', '',
              ', '.join(r for r in entries if r in needed), '']
    selected['README.md'] = '\n'.join(guide).encode()
    context = ('> This is a selection. The guide describes the complete distribution. '
               'Only the [modules listed here](scripts/modules.txt) are included. '
               'Use the local checksum list for this selection.\n\n')
    selected['REPRODUCIBILITY.md'] = context.encode() + selected['REPRODUCIBILITY.md']
    # Keep references to omitted material readable without broken file links.
    def local_link(match):
        target = match[2].split('#')[0]
        if not target or '://' in target:
            return match[0]
        name = posixpath.normpath(posixpath.join(posixpath.dirname(note), target))
        return match[0] if name in selected else match[1] + ' (full distribution)'

    for note in selected:
        if note.endswith('.md'):
            text = re.sub(r'\[([^\]]+)\]\(([^)]+)\)', local_link, selected[note].decode())
            selected[note] = text.encode()
    make = selected['Makefile'].decode()
    if 'Cyclic' not in modules:
        make = make.replace('\t$(PYTHON) code/Cyclic/run.py full --jobs 2\n','')
    selected['Makefile'] = make.encode()
    selected['SHA256SUMS'] = ''.join(hashlib.sha256(v).hexdigest()+'  '+k+'\n'
                                     for k, v in sorted(selected.items())).encode()
    args.folder.mkdir(parents=True, exist_ok=False)
    for k,v in selected.items():
        filename = args.folder/k
        filename.parent.mkdir(parents=True, exist_ok=True)
        filename.write_bytes(v)
    print(len(needed), 'statements including prerequisites, modules', ' '.join(sorted(modules)))


if __name__ == '__main__':
    main()
