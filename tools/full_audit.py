"""Run the independent kernel, axiom and reader checks on the fresh build."""
from pathlib import Path
import argparse, collections, json, msvcrt, os, subprocess as sp, sys, time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import rebuild as b
from rebuild import OUT, require, rows, digest, enc, sha, stamp

CHECKS = {
    "Replay": ["--run", "tools/FullReplay.lean", OUT/"external.txt", OUT/"modules.txt"],
    "Axioms": ["--run", "tools/AllAxioms.lean", OUT/"modules.txt", OUT/"external.txt"],
    "Names": [*b.FLAGS, "tools/CheckNames.lean"],
}
AUD = OUT/"audit"
AX = {"propext", "Quot.sound", "Classical.choice"}

def inventory(g):
    files = {}
    for m in g.order:
        f = b.obj(m)
        for ext in (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig"):
            p = f.with_suffix(ext)
            if p.exists():
                files[p.relative_to(b.LIB).as_posix()] = digest(p)
    require(set(files) == {p.relative_to(b.LIB).as_posix() for p in b.LIB.rglob("*") if p.is_file()},
            "unexpected artifact")
    return ''.join(v+"  "+k+"\n" for k,v in sorted(files.items())).encode()

def check(g, keys):
    require(rows(OUT/"modules.txt")==g.order and rows(OUT/"external.txt")==g.external, "inventory")
    b.check_records(g,keys,True)
    raw = inventory(g)
    p = AUD/"Artifacts.sha256"
    if not p.exists():
        with p.open("xb") as stream:
            stream.write(raw)
    require(p.read_bytes()==raw, "artifact list changed")
    return sha(raw)

def prerequisites():
    p = OUT/"history.log"
    last = rows(p)[-1]
    if last.endswith(" VERIFIED 4833"):
        return True
    require("CHECKPOINT" not in last, "build stopped, inspect history and resume first")
    return False

def execute(name, exe, en, key):
    log = AUD/(name+"."+str(time.time_ns())+".txt")
    job = b.make_job()
    peak, ws, ramMin, commitMin = 0, 0, sys.maxsize, sys.maxsize
    try:
        while True:
            free,ram,ps = b.measure()
            if free>26000 and ram>15800 and sum(x for x,y in ps.values())<18000:
                break
            time.sleep(5)
        start = time.monotonic()
        print(stamp(),name,"start",log,flush=True)
        p = b.command(job,[exe,"-j1",*CHECKS[name]],en,log)
        while p.poll() is None:
            free,ram,ps = b.measure()
            a,s = ps.get(p.pid,(0,0))
            peak,ws = max(peak,a),max(ws,s)
            ramMin,commitMin = min(ramMin,ram),min(commitMin,free)
            if free<12300 or ram<8200 or sum(x for x,y in ps.values())>=40960:
                p.kill()
                p.wait()
                raise RuntimeError("system reserve reached during "+name)
            time.sleep(.4)
    finally:
        b.close(job)
    info = dict(name=name,key=key,rc=p.returncode,log=log.name,digest=digest(log),seconds=round(time.monotonic()-start,2),
                peakPrivateMiB=peak,peakWorkingMiB=ws,minFreeCommitMiB=commitMin,minAvailableMiB=ramMin)
    print(stamp(),json.dumps(info),flush=True)
    with (AUD/"history.jsonl").open("ab") as stream:
        stream.write(enc(info)+b"\n")
    tail = rows(log)[-1:]
    expected = "INDEXED 2596" if name=="Names" else "COMPLETE 4833"
    if p.returncode or tail != [expected]:
        print("FAILED",name,tail,flush=True)
        return False
    b.write(AUD/(name+".json"),enc(info))
    return True

def check_log(name):
    r = json.loads((AUD/(name+".json")).read_bytes())
    p = AUD/r["log"]
    require(digest(p)==r["digest"] and not r["rc"], name)
    return p

def parse_ax(s):
    require(s.startswith(("[","#[",)) and s.endswith("]"),s)
    names = s.lstrip("#[")[:-1]
    result = set(names.split(", ")) if names else set()
    require(result<=AX,s)
    return result

def compare(g):
    replay, audit, names = [rows(check_log(k)) for k in CHECKS]
    for transcript in (replay, audit):
        require([s.split("\t")[1] for s in transcript if s.startswith("PASS\t")]==g.order,
                "module passes or order")
    for tag in ("PASS","SHARED","GENERATED"):
        a,c = [[s for s in ls if s.startswith(tag+"\t")] for ls in (replay, audit)]
        require(a==c, tag+" mismatch")
    dec = [s[5:] for s in replay if s.startswith("DECL\t")]
    examined = [s[7:].rsplit("\t",1) for s in audit if s.startswith("AXIOMS\t")]
    require(dec==[s for s,_ in examined] and len(dec)==len(set(dec)),"axiom and replay inventory")
    old = [s[5:] for s in rows("Verification/Replay.txt") if s.startswith("DECL\t")]
    subset = set(rows(".lake/guide/modules.txt"))
    require(sorted(old)==sorted(s for s in dec if s.split("\t",1)[0] in subset),"incremental replay comparison")
    require(collections.Counter(names)==collections.Counter(rows("Verification/CheckNames.txt")),"reader comparison")
    seen,union = {},set()
    for row,s in examined:
        _,th,n = row.split("\t")
        dep = parse_ax(s)
        union.update(dep)
        require(seen.setdefault(n,(th,dep))==(th,dep), "inconsistent shared declaration "+n)
    count = 0
    for s in names:
        if "\t" in s:
            parts = s.split("\t")
            for n in (parts[2:4] if parts[0]=="PASS" else [parts[1] if parts[0]=="REFERENCE" else parts[2]]):
                require(n in seen and seen[n][1]==parse_ax(parts[-1]), "collectAxioms comparison "+n)
                count += 1
    require(union==AX,"unexpected union")
    helpers = sum(s.startswith("GENERATED\t") for s in audit)
    report = dict(modules=len(g.order),unique=len(seen),theorems=sum(t=="1" for t,_ in seen.values()),
                  records=len(dec),helpers=helpers,shared=len(dec)-len(seen),axioms=sorted(union),
                  referenceChecks=count,incrementalRecords=len(old),incrementalModules=len(subset))
    require(audit[-2].split("\t")[1:4]==[str(report[k]) for k in ("modules","unique","theorems")], "totals")
    return report

def run(args):
    exe,en,dirs = b.environment(args.lean,args.packages)
    g = b.graph()
    keys = b.commit_inputs(g,exe,g.external)
    inventory_hash = check(g,keys)
    ext = OUT/"ExternalStart.tsv"
    old_digest = digest(ext)
    print(stamp(),"verified build",inventory_hash,"external",old_digest,flush=True)
    results = []
    for name, flags in CHECKS.items():
        inputs = [digest(x) for x in [Path("tools/full_audit.py"),Path("tools/rebuild.py"),Path("Index/EntryPoints.tsv"),
                  Path(".lake/guide/declarations.tsv"),*map(Path, (str(x) for x in flags if str(x).endswith(".lean")))]]
        key = sha(enc([inventory_hash,old_digest,keys["XXZString"],inputs,list(map(str,flags))]))
        f = AUD/(name+".json")
        if f.exists() and json.loads(f.read_bytes())["key"]==key:
            print("checked previously",name,check_log(name),flush=True)
            results.append(True)
        else:
            results.append(execute(name,exe,en,key))
    require(all(results),"one or more audit stages failed")
    report = compare(g)
    print(stamp(),"cross-check",report,flush=True)
    end = AUD/("ExternalEnd."+str(time.time_ns())+".tsv")
    sp.run([sys.executable,"-I","-B","-X","utf8","tools/external.py",end,exe.parent,args.packages],check=True)
    require(old_digest==digest(ext)==digest(end),"changed external dependencies")
    final = b.graph()
    require(final.src==g.src and final.deps==g.deps and final.flags==g.flags and
            b.commit_inputs(final,exe,final.external)==keys and check(final,keys)==inventory_hash,"changed inputs")
    report.update(finished=stamp(),artifacts=inventory_hash,external=old_digest,end=end.name,
                  logs={name:digest(check_log(name)) for name in CHECKS})
    b.write(AUD/"Complete.json",enc(report))
    print("COMPLETE",report,flush=True)

def main():
    require(sys.flags.isolated and sys.flags.dont_write_bytecode and sys.flags.utf8_mode and __debug__,"use -I -B -X utf8")
    ap = argparse.ArgumentParser()
    ap.add_argument("--lean",type=Path,required=True)
    ap.add_argument("--packages",type=Path,required=True)
    ap.add_argument("--wait",action="store_true")
    args = ap.parse_args()
    AUD.mkdir(exist_ok=True)
    with (AUD/"lock").open("a+b") as gate:
        gate.seek(0)
        msvcrt.locking(gate.fileno(),msvcrt.LK_NBLCK,1)
        print(stamp(),"awaiting verified compiler receipts",flush=True)
        while not prerequisites():
            require(args.wait,"build incomplete")
            time.sleep(15)
        with (OUT/"lock").open("a+b") as build:
            build.seek(0)
            msvcrt.locking(build.fileno(),msvcrt.LK_NBLCK,1)
            run(args)

if __name__=="__main__":
    main()
