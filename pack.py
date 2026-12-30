"""Rebuild the distribution byte for byte from the frozen manifest."""
import hashlib
from pathlib import Path
import sys
import zipfile

root = Path(__file__).resolve().parent
manifest = root / 'SHA256SUMS'
prefix = 'erdos-1186-1.0.0/'
entries = {}
for line in manifest.read_text(encoding='utf-8').splitlines():
    digest, name = line.split('  ', 1)
    if name in entries or name == manifest.name:
        raise ValueError(name)
    entries[name] = digest
entries[manifest.name] = hashlib.sha256(manifest.read_bytes()).hexdigest()
files = set()
for p in root.rglob('*'):
    if p.is_symlink():
        raise ValueError(p)
    if p.is_file():
        files.add(p.relative_to(root).as_posix())
if files != set(entries):
    raise ValueError(files.symmetric_difference(entries))
payload = {}
for name in sorted(files):
    data = (root/name).read_bytes()
    if hashlib.sha256(data).hexdigest() != entries[name]:
        raise ValueError(name)
    payload[name] = data
out = Path(sys.argv[1]).resolve()
if root in out.parents:
    raise ValueError('Choose an output outside the distribution')
with zipfile.ZipFile(out, 'x', compression=zipfile.ZIP_STORED) as z:
    for name, data in payload.items():
        info = zipfile.ZipInfo(prefix+name, (2026,12,30,0,0,0))
        info.create_system = 3
        info.external_attr = 0o100644 << 16
        z.writestr(info, data)
print(hashlib.sha256(out.read_bytes()).hexdigest(), out.name)
