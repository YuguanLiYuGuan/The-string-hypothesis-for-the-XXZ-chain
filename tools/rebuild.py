"""Independent, resumable build for Windows x64. See Verification/Independent.md."""
import argparse, collections, csv, ctypes as C, graphlib, hashlib, heapq, json
import msvcrt, os, re, subprocess as sp, sys, time
from ctypes import wintypes as W
from pathlib import Path
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
OUT = Path(".lake/full")
LIB = OUT/"lib"
STAGE = Path(".lake/implementation")
MIB = 1 << 20
FLAGS = ["-DautoImplicit=false","-DrelaxedAutoImplicit=false"]
REV = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"

def require(b, msg):
    if not b:
        raise RuntimeError(msg)

def sha(b):
    return hashlib.sha256(b).hexdigest()

def digest(f):
    with f.open('rb') as g:
        return hashlib.file_digest(g,'sha256').hexdigest()

def enc(x):
    return json.dumps(x,sort_keys=True,ensure_ascii=True).encode()

def stamp():
    return time.strftime('%FT%T%z')

def write(f, b):
    t=f.with_suffix(f.suffix+'.tmp')
    t.write_bytes(b)
    os.replace(t,f)

def table(f):
    with open(f,encoding="utf8",newline="") as g:
        return list(csv.DictReader(g,delimiter="\t"))

def rows(f):
    return Path(f).read_text(encoding="utf8").splitlines()

def git(p,*args):
    return sp.check_output(['git','--no-optional-locks','-C',p,*args]).decode().strip()

def environment(lean,packages):
    exe=lean.resolve(strict=True)
    require(sp.check_output([exe,'--githash']).decode().strip()==REV,'Lean revision')
    pins=json.loads(Path('lake-manifest.json').read_bytes())
    dirs=[]
    for x in pins['packages']:
        pkg=(packages/x['name']).resolve(strict=True)
        require(git(pkg,'rev-parse','HEAD')==x['rev'] and
                not git(pkg,'status','--porcelain','--untracked-files=no'),pkg)
        d=pkg/'.lake/build/lib/lean'
        if d.is_dir():
            dirs.append(d)
        else:
            require(x['name']=='Cli', d)
    en={k:v for k,v in os.environ.items() if not k.upper().startswith(('LEAN_','LAKE_'))}
    en.update(LEAN_PATH=os.pathsep.join(map(str,[LIB.resolve(),*dirs])),
              PATH=str(exe.parent)+os.pathsep+en['PATH'],LEAN_NUM_THREADS='1',
              MIMALLOC_ARENA_EAGER_COMMIT='0')
    return exe,en,dirs

def source(m):
    root=Path('.') if m=='XXZString' or m.startswith('XXZString.') else STAGE
    return root,root/(m.replace('.','/')+'.lean')

def graph():
    idx={r['implementation_module']:r for r in table('Index/ProofSources.tsv')}
    extra=rows('.lake/guide/modules.txt')
    names=set(idx)|set(extra)
    require(len(names)==4833 and len(extra)==79,'project size')
    files,opts,inputs,ds={},{},{},{}
    outside={'Init'}
    for m in sorted(names):
        parent,p=source(m)
        b=p.read_bytes()
        files[m]=(parent,p)
        inputs[m]=sha(b)
        imports=set(re.findall(r'(?m)^(?:public\s+)?import\s+(?:all\s+)?([\w.]+)',b.decode('utf-8-sig')))
        ds[m]=sorted(imports & names)
        if m in idx:
            row=idx[m]
            require(sha(b)==row['sha256']==digest(Path(row['file'])),m+' source')
            require(ds[m]==sorted(row['dependencies'].split()),m+' deps')
            opts[m]=row['options'].split()
        else:
            opts[m]=FLAGS
        require(all(n.split('.')[0] in ('Mathlib','Lean','Init','Std','TauCeti','Aesop','Batteries','Qq') for n in imports-names), (m,imports-names))
        outside.update(imports-names)
    order=list(graphlib.TopologicalSorter(ds).static_order())
    reach={'XXZString'}
    for m in reversed(order):
        if m in reach:
            reach.update(ds[m])
    require(reach==names,('unreachable',names-reach))
    return SimpleNamespace(order=order,files=files,flags=opts,src=inputs,deps=ds,external=sorted(outside))

# Limits include all visible lean.exe processes. Only our own children can be
# interrupted. The private job also protects against orphaned Lean processes.
K=C.WinDLL('kernel32',use_last_error=True)
S=C.c_size_t
def api(n,typ,*args):
    fn=getattr(K,n)
    fn.restype,fn.argtypes=typ,args
    return fn

def ok(n):
    if not n:
        raise C.WinError(C.get_last_error())
    return n

class Perf(C.Structure):
    _fields_=[('cb',W.DWORD),('commit',S),('limit',S),('peak',S),('total',S),
              ('avail',S),('cache',S),('kt',S),('kp',S),('kn',S),('page',S),
              ('handles',W.DWORD),('procs',W.DWORD),('threads',W.DWORD)]

class Proc(C.Structure):
    _fields_=[('size',W.DWORD),('cnt',W.DWORD),('pid',W.DWORD),('heap',S),('mod',W.DWORD),
              ('threads',W.DWORD),('ppid',W.DWORD),('pri',W.LONG),('flags',W.DWORD),('exe',W.WCHAR*260)]

class Mem(C.Structure):
    _fields_=[('size',W.DWORD),('faults',W.DWORD),('peakws',S),('ws',S),('other',S*6),('private',S)]

class Limits(C.Structure):
    _fields_=[('times',C.c_uint64*2),('flags',W.DWORD),('min',S),('max',S),('active',W.DWORD),
              ('affinity',S),('prio',W.DWORD),('sched',W.DWORD),('io',C.c_uint64*6),
              ('process',S),('job',S),('peakprocess',S),('peakjob',S)]

perf=api('K32GetPerformanceInfo',W.BOOL,C.POINTER(Perf),W.DWORD)
mem=api('K32GetProcessMemoryInfo',W.BOOL,W.HANDLE,W.LPVOID,W.DWORD)
snap=api('CreateToolhelp32Snapshot',W.HANDLE,W.DWORD,W.DWORD)
first=api('Process32FirstW',W.BOOL,W.HANDLE,C.POINTER(Proc))
nxt=api('Process32NextW',W.BOOL,W.HANDLE,C.POINTER(Proc))
proc=api('OpenProcess',W.HANDLE,W.DWORD,W.BOOL,W.DWORD)
close=api('CloseHandle',W.BOOL,W.HANDLE)
create=api('CreateJobObjectW',W.HANDLE,W.LPVOID,W.LPCWSTR)
setlimit=api('SetInformationJobObject',W.BOOL,W.HANDLE,C.c_int,W.LPVOID,W.DWORD)
assign=api('AssignProcessToJobObject',W.BOOL,W.HANDLE,W.HANDLE)

def make_job():
    job=ok(create(None,None))
    z=Limits()
    z.flags=0x2000|0x200
    z.job=45*1024*MIB
    require(C.sizeof(z)==144 and C.sizeof(Mem)==80,'Windows x64 only')
    ok(setlimit(job,9,C.byref(z),C.sizeof(z)))
    return job

def measure():
    y=Perf()
    ok(perf(C.byref(y),C.sizeof(y)))
    free=(y.limit-y.commit)*y.page//MIB
    ram=y.avail*y.page//MIB
    h=snap(2,0)
    require(h!=C.c_void_p(-1).value,'snapshot')
    ps={}
    try:
        e=Proc()
        e.size=C.sizeof(e)
        more=first(h,C.byref(e))
        while more:
            if e.exe.lower()=='lean.exe':
                q=proc(0x410,0,e.pid)
                if q:
                    try:
                        r=Mem()
                        r.size=C.sizeof(r)
                        if mem(q,C.byref(r),r.size):
                            ps[e.pid]=(r.private//MIB,r.ws//MIB)
                    finally:
                        close(q)
            more=nxt(h,C.byref(e))
    finally:
        close(h)
    return free,ram,ps


def obj(m):
    return LIB/(m.replace('.','/')+'.olean')

def parts(m):
    f=obj(m)
    require(f.is_file(),str(f))
    return {x.name:digest(x) for x in [f,f.with_suffix('.olean.server'),f.with_suffix('.olean.private'),f.with_suffix('.ir')] if x.is_file()}

def record(m):
    return OUT/'ok'/(m+'.json')

def commit_inputs(graph,exe,external):
    sig=sha(enc([REV,digest(exe),digest(Path('lake-manifest.json')),digest(Path('lean-toolchain')),external,'-j1']))
    keys={}
    for m in graph.order:
        keys[m]=sha(enc([sig,m,graph.src[m],graph.flags[m],[(n,keys[n]) for n in graph.deps[m]]]))
    return keys

def journal(msg):
    line=stamp()+' '+msg
    print(line,flush=True)
    with (OUT/'history.log').open('a',encoding='utf8') as f:
        print(line,file=f)

def check_records(g,keys,strict=False):
    done=set()
    for m in g.order:
        rr=record(m)
        if not rr.exists():
            require(not strict, 'missing '+m)
            continue
        r=json.loads(rr.read_bytes())
        require(set(g.deps[m])<=done and r['key']==keys[m] and r['module']==m and
                parts(m)==r['output'] and digest(OUT/r['log'])==r['log_sha256'], 'receipt '+m)
        done.add(m)
    return done

def command(job,cmd,en,log):
    with log.open('xb') as stream:
        p=sp.Popen(cmd,env=en,stdin=sp.DEVNULL,stdout=stream,stderr=sp.STDOUT,creationflags=sp.CREATE_NO_WINDOW)
    try:
        ok(assign(job,int(p._handle)))
    except BaseException:
        p.kill()
        p.wait()
        raise
    return p

def run(g,keys,exe,en,done,job):
    kids=collections.defaultdict(list)
    for m in g.order:
        for n in g.deps[m]:
            kids[n].append(m)
    priority={}
    for m in reversed(g.order):
        priority[m]=1+max((priority[n] for n in kids[m]),default=0)
    ready=[]
    def offer(m):
        heapq.heappush(ready,(-priority[m],m))
    missing={m:len(set(g.deps[m])-done) for m in g.order}
    for m in g.order:
        if not missing[m] and m not in done:
            offer(m)
    active={}
    failed=set()
    retries=collections.Counter()
    prev=last=grace=0
    delays=0
    while active or ready:
        now=time.monotonic()
        free,ram,ps=measure()
        live=sum(a for a,b in ps.values())
        resident=sum(b for a,b in ps.values())
        if live<=40960:
            grace=0
        elif not grace:
            grace=now
        pressure=free<12300 or ram<8200 or live>=45760 or (grace and now-grace>43)
        for m,r in list(active.items()):
            private,ws=ps.get(r.p.pid,(0,0))
            r.peak=max(r.peak,private)
            r.ws=max(r.ws,ws)
            rc=r.p.poll()
            if rc is None:
                if ws>6410 or (pressure and m==next(reversed(active))):
                    r.p.kill()
                    r.p.wait()
                    r.stop=True
                    delays=now+10
                    break
                continue
            del active[m]
            elapsed=round(now-r.start,2)
            info=dict(module=m,sec=elapsed,peak=r.peak,ws=r.ws,rc=rc,resource=r.stop,log=r.log.relative_to(OUT).as_posix())
            with (OUT/'jobs.jsonl').open('ab') as j:
                j.write(enc(info)+b'\n')
            if r.stop and retries[m]<5:
                retries[m]+=1
                offer(m)
                journal('memory retry '+m)
                continue
            log=r.log.read_bytes()
            if rc or b"uses 'sorry'" in log or b'sorryAx' in log or b'error:' in log:
                failed.add(m)
                journal('FAIL '+m+' '+str(r.log)+' '+str(rc))
                continue
            require(digest(g.files[m][1])==g.src[m],m)
            write(record(m),enc(dict(info,key=keys[m],source=g.src[m],output=parts(m),
                                     log_sha256=sha(log),warnings=log.count(b'warning:'))))
            done.add(m)
            for n in kids[m]:
                missing[n]-=1
                if not missing[n]:
                    offer(n)
            journal(str(len(done))+'/'+str(len(g.order))+' '+m+' '+str(elapsed)+'s')
        cap=int((OUT/'workers').read_text().strip()) if (OUT/'workers').is_file() else 6
        stopping=(OUT/'pause').exists() or len(failed)>=12
        held=0
        for r in active.values():
            used=ps.get(r.p.pid,(0,0))[0]
            held+=max(0,(r.reserve if now-r.start<4 or used<1024 else min(r.reserve,used+480))-used)
        if now-last>=6:
            state=dict(at=stamp(),done=len(done),total=len(g.order),active=list(active),ready=len(ready),
                       failed=sorted(failed),freeMiB=free,availableMiB=ram,leanMiB=live,wsMiB=resident)
            write(OUT/'progress.json',enc(state))
            with (OUT/'resources.jsonl').open('ab') as stream:
                stream.write(enc(state)+b'\n')
            last=now
        if stopping and not active:
            break
        if ready and not stopping and not pressure and now>=delays and now-prev>=0.42 and len(active)<min(6,cap):
            m=ready[0][1]
            reserve=9984 if len(active)<4 else 10900
            if retries[m]:
                reserve+=2048
            if (live+held+reserve<=40960 and free>=12544+held+reserve and ram>=13500 and resident<25500):
                heapq.heappop(ready)
                parent,p=g.files[m]
                dest=obj(m)
                dest.parent.mkdir(parents=True,exist_ok=True)
                log=OUT/'logs'/(m+'.'+str(time.time_ns())+'.log')
                require(digest(p)==g.src[m],m)
                process=command(job,[exe,'-j1',*g.flags[m],'-R',parent,'-o',dest,p],en,log)
                active[m]=SimpleNamespace(p=process,log=log,start=now,peak=0,ws=0,stop=False,reserve=reserve)
                prev=now
        time.sleep(.18 if active else .65)
    if len(done)!=len(g.order):
        journal('CHECKPOINT '+str(len(done))+' failures '+str(sorted(failed)))
        return False
    journal('COMPILED '+str(len(done)))
    return True

def main():
    require(sys.flags.isolated and sys.flags.dont_write_bytecode and __debug__,'use python -I -B')
    ap=argparse.ArgumentParser()
    ap.add_argument('--lean',type=Path,required=True)
    ap.add_argument('--packages',type=Path,required=True)
    ap.add_argument('--mode',choices=['new','resume','verify'],required=True)
    args=ap.parse_args()
    exe,en,dirs=environment(args.lean,args.packages)
    g=graph()
    if args.mode=='new':
        OUT.mkdir(exist_ok=False)
        for k in ('lib','ok','logs'):
            (OUT/k).mkdir()
        require(not list(LIB.iterdir()),'nonempty output')
        write(OUT/'start.txt',(stamp()+' empty output\n').encode())
    require((OUT/'start.txt').is_file(),'missing initial receipt')
    with (OUT/'lock').open('a+b') as gate:
        gate.seek(0)
        msvcrt.locking(gate.fileno(),msvcrt.LK_NBLCK,1)
        for f,vals in [('modules.txt',g.order),('external.txt',g.external)]:
            b=('\n'.join(vals)+'\n').encode()
            if (OUT/f).exists():
                require((OUT/f).read_bytes()==b,f)
            else:
                write(OUT/f,b)
        keys=commit_inputs(g,exe,g.external)
        done=check_records(g,keys,args.mode=='verify')
        journal('validated '+str(len(done))+' of '+str(len(keys))+' module receipts')
        if args.mode!='verify' and len(done)<len(keys):
            job=make_job()
            try:
                if not run(g,keys,exe,en,done,job):
                    return 2
            finally:
                close(job)
        check_records(g,keys,True)
        journal('VERIFIED '+str(len(keys)))
    return 0

if __name__=='__main__':
    sys.exit(main())
