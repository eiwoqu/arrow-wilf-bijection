"""Acquire exact source revisions into this draft only when explicitly run.

Requires Git. Does not install Lean, fetch binary caches or compile anything.
Existing directories are checked and refused if dirty or at another revision.
"""
from pathlib import Path
import subprocess,json
formal=Path(__file__).resolve().parent/'formal'
project=formal/'project'
manifest=json.loads((project/'lake-manifest.json').read_text())
def git(*args):
    return subprocess.check_output(['git',*map(str,args)],text=True).strip()
def acquire(url,revision,destination):
    if destination.exists():
        assert git('-C',destination,'rev-parse','HEAD')==revision,destination
        assert not git('-C',destination,'status','--porcelain'),destination
    else:
        destination.parent.mkdir(parents=True,exist_ok=True)
        git('init',destination)
        git('-C',destination,'remote','add','origin',url)
        git('-C',destination,'fetch','--depth','1','origin',revision)
        git('-C',destination,'checkout','--detach','FETCH_HEAD')
        assert git('-C',destination,'rev-parse','HEAD')==revision
pins=formal/'pinned-dependencies.json'
if pins.exists():
    rr=next(p for p in json.loads(pins.read_text())['packages'] if p['name']=='RealRooted')
    acquire('https://github.com/PerAlexandersson/RealRooted.git',rr['revision'],formal/'vendor/RealRooted')
for package in manifest['packages']:
    if package['type']=='git':
        acquire(package['url'],package['rev'],project/'.lake/packages'/package['name'])
print('All manifest Git source revisions acquired and checked. No build performed.')
