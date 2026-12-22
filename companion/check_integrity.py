from pathlib import Path
import hashlib,json
root=Path(__file__).resolve().parents[1]
manifest=json.loads((root/'SHA256SUMS.json').read_text())
for name,digest in manifest.items():
    assert hashlib.sha256((root/name).read_bytes()).hexdigest()==digest,name
print(json.dumps({'status':'PASS','files':len(manifest),'scope':'Source integrity only. No Lean build or priority verification.'}))
