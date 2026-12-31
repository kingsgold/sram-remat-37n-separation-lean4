"""Per-module proof development; only cold.py certifies the round."""
from pathlib import Path
import os
import re
import subprocess
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from seal import HERE,PREV,limits,load,need,put,stamp

limits()
mods=['Scatter','Residue','Obstruction','Affine','Rotate','Checks','Templates','Wire','Supply','Threshold','Capacity','Readback','Separation','Emit']
name=sys.argv[1]
audit=HERE/'lead_audit'
paths=[(PREV/load(PREV/'lead_audit/audit_r06_pi.json')['lean']['log']).parent/'.lake/build/lib/lean']
for dep in mods[:mods.index(name)]:
    obj=max(audit.glob('dev_*/'+dep+'.olean'))
    need((obj.parent/'success').is_file(),'invalid dependency')
    paths.append(obj.parent)
work=audit/('dev_'+re.sub('[^0-9]','',stamp().split('+')[0]))
work.mkdir(parents=True)
src=HERE/'lean'/(name+'.lean')
put(work/src.name,src.read_bytes())
p=subprocess.run(['timeout','-k','5','130','prlimit','--cpu=22','--','lean','+leanprover/lean4:v4.36.0',
                  '-j1','-s16384','-M640','-o',name+'.olean',src.name],cwd=work,
                 env=dict(os.environ,LEAN_STACK_SIZE_KB='16384',LEAN_PATH=':'.join(map(str,paths))),
                 stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
put(work/'replay.log',p.stdout)
print(work.name,p.stdout.decode()[:3600])
if not p.returncode:
    put(work/'success',b'checked\n')
    if name=='Emit':
        with (work/'instances.jsonl').open('xb') as out:
            subprocess.run(['timeout','-k','5','90','prlimit','--cpu=22','--','lean','+leanprover/lean4:v4.36.0',
                            '-j1','-s16384','-M640','--run',src.name],cwd=work,check=True,stdout=out,
                           env=dict(os.environ,LEAN_STACK_SIZE_KB='16384',LEAN_PATH=':'.join(map(str,paths))))
sys.exit(p.returncode)
