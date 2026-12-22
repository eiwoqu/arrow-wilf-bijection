"""Import byte-checked upstream modules from a separate local checkout. Offline."""
import hashlib, json, sys
from pathlib import Path
folder=Path(__file__).resolve().parent
pins=json.loads((folder/'prior-inputs.json').read_text())
if len(sys.argv)!=2:
    sys.exit('Supply a local checkout of '+pins['repository']+' at '+pins['revision'])
src=Path(sys.argv[1]).resolve()
dest=folder/'formal/vendor/prior'
pending=[]
for name,digest in pins['files'].items():
    data=(src/name).read_bytes()
    if hashlib.sha256(data).hexdigest()!=digest:
        sys.exit('Wrong contents for '+name)
    out=dest/name
    if out.exists() and out.read_bytes()!=data:
        sys.exit('Refusing to overwrite differing local file '+name)
    pending.append((out,data))
for path,data in pending:
    path.parent.mkdir(parents=True,exist_ok=True)
    if not path.exists():
        path.write_bytes(data)
print('Verified all three upstream modules against pinned byte digests.')
