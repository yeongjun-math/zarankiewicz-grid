"""Check distributed files, allowing local build/ output and Git metadata."""
from hashlib import sha256
from pathlib import Path, PurePosixPath
import re

root = Path(__file__).resolve().parents[1]
manifest = root / 'SHA256SUMS'
if manifest.is_symlink():
    raise ValueError('linked manifest')
expected = {}
for row in manifest.read_text(encoding='utf-8').splitlines():
    match = re.fullmatch(r'([0-9a-f]{64})  (.+)', row)
    if not match:
        raise ValueError('malformed checksum')
    digest, name = match.groups()
    path = PurePosixPath(name)
    if (name in expected or path.is_absolute() or '\\' in name or ':' in name
            or set(name.split('/')) & {'', '.', '..'} or name == 'SHA256SUMS'
            or path.parts[0] in {'.git', 'build'}):
        raise ValueError('invalid name or duplicate: ' + name)
    expected[name] = digest
if not expected:
    raise ValueError('empty manifest')


def entries(folder):
    for child in folder.iterdir():
        if child.is_symlink():
            raise ValueError('symbolic link: ' + str(child))
        if child == manifest:
            continue
        if child.is_dir():
            if folder == root and child.name in {'build', '.git'}:
                continue
            yield from entries(child)
        elif child.is_file():
            yield child.relative_to(root).as_posix()
        else:
            raise ValueError('special file: ' + str(child))


actual = set(entries(root))
if actual != expected.keys():
    raise ValueError(f'missing: {sorted(expected.keys()-actual)}, '
                     f'unlisted: {sorted(actual-expected.keys())}')
for name, digest in expected.items():
    if sha256((root/name).read_bytes()).hexdigest() != digest:
        raise ValueError('mismatch in ' + name)
print(len(expected), 'files matched SHA-256 and file inventory')
