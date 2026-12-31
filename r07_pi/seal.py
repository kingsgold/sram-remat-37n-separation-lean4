"""Frozen, transitive input locks. This round is the only write domain."""
from pathlib import Path
import json
import sys
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
PREV=ROOT/'r06_pi'
sys.path.append(str(ROOT/'r04_pi'))
from guard import DRAT, digest, inherited, limits, load, need, stamp

LOCK=HERE/'prior.json'


def put(path,data):
    need(path==path.resolve() and HERE in path.parents,'write domain')
    path.parent.mkdir(exist_ok=True,parents=True)
    with path.open('xb') as f:
        f.write(data if isinstance(data,bytes) else (json.dumps(data,indent=2,ensure_ascii=False)+'\n').encode())


def history():
    layers=[ROOT/f'r{i:02}_pi' for i in (4,5,6)]
    groups={d:{} for d in layers}
    early={'external:drat_check':[DRAT.stat().st_mode,digest(DRAT)]}
    for d in sorted(ROOT.iterdir()):
        if d==HERE or d.name=='.git' or d.name.startswith('.env'):
            continue
        group=groups.get(d,early)
        for p in [d,*sorted(d.rglob('*'))]:
            if p.name.startswith('.env'):
                continue
            need(not p.is_symlink(),'link in history')
            if not p.is_dir():
                need(p.is_file(),'input type')
                group[str(p.relative_to(ROOT))]=[p.stat().st_mode,digest(p)]
    inherited(early)
    need(load(layers[0]/'prior.json')['files']==early,'pre-r04 drift')
    total=len(early)
    for i,d in enumerate(layers):
        need(load(d/'lead_audit'/f'audit_{d.name}.json')['all_passed'] is True,'prior gate')
        snapshot=dict(previous=total,files=groups[d])
        if d==PREV:
            return snapshot
        need(snapshot==load(layers[i+1]/'prior.json'),'drift: '+d.name)
        total+=len(groups[d])


def check():
    need(LOCK.resolve()==LOCK and not LOCK.stat().st_mode & 0o222,'seal missing')
    data=history()
    need(load(LOCK)==data,'r06 drift')
    return data['previous']+len(data['files'])


if __name__=='__main__':
    limits()
    if sys.argv[1:]==['freeze']:
        put(LOCK,history())
        LOCK.chmod(0o444)
    else:
        need(sys.argv[1:]==['check'],'choose freeze or check')
    print('protected',check())
