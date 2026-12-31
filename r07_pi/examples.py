"""Render the checked Lean row and command stream as explicit four-stage traces."""
from pathlib import Path
import json
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from seal import HERE, PREV, check, limits, load, need, put

LABELS=[f'{k}{i}' for i in range(4) for k in 'hapbdefgz']+['out']
SELECT={0:(6784,6847,6848,6911),1:(7488,7619,7743),2:(7488,7743),3:(7744,)}
MODES=['mixed','prefix','whole','static']


def expand(g,case):
    mode,cap,rows,copies=case
    steps=[]
    for j in range(4):
        shift=80*j
        prefix=f's{j}_'
        for key,birth,last,cut,w,x,y in rows:
            node=prefix+LABELS[key]
            steps.append(dict(t=shift+birth,run=node,at=x+64))
            if j!=3 or key!=36:
                steps.append(dict(t=shift+last,free=node))
        for key,t,x,w,y in copies:
            steps.append(dict(t=shift+t,move=prefix+LABELS[key],src=64+x,size=w,dst=64+y))
    steps.sort(key=lambda e:e['t'])
    # Reads are explicit: a consumer must concatenate its input slices in
    # logical order, which in general is NOT increasing address order.
    live={'x':[[0,64]]}
    pay=num=0
    for e in steps:
        if 'run' in e:
            n=e['run']
            op=g['nodes'][n]
            e['read']={p:live[p] for p in op['deps']}
            live[n]=[[e['at'],op['bytes']]]
        elif 'move' in e:
            n=e['move']
            start,width=live[n][0]
            size=e['size']
            live[n]=[[e['dst'],size]]+([[start+size,width-size]] if size<width else [])
            pay+=size
            num+=1
        else:
            del live[e['free']]
    return dict(mode=MODES[mode],capacity=cap,copies=num,payload=pay,steps=steps)


if __name__=='__main__':
    limits()
    check()
    work=HERE/'lead_audit'/sys.argv[1]
    need(work.parent==HERE/'lead_audit' and work.name.startswith('dev_'),'development export only')
    graph=load(PREV/'examples/b6784/k0/graph.json')
    graph={k:graph[k] for k in ('inputs','nodes','outputs')}
    put(HERE/'examples/graph.json',graph)
    found=0
    for line in (work/'instances.jsonl').read_text().splitlines():
        case=json.loads(line)
        mode,cap=case[:2]
        if cap in SELECT[mode]:
            put(HERE/f'examples/{MODES[mode]}_{cap}.json',expand(graph,case))
            found+=1
    need(found==10,'selection')
    print('exported',found,'N=4 traces; protected',check())
