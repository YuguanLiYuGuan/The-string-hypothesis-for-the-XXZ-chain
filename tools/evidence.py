"""Export evidence for a completed independent build without copying any binaries."""
from pathlib import Path
import argparse, io, json, sys, zipfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import full_audit as a
from rebuild import OUT, table, rows, require, digest, sha, graph, record, obj

def export(target):
    require(not target.exists(), "choose an unused destination")
    g = graph()
    report = json.loads((a.AUD/"Complete.json").read_bytes())
    for k,v in a.compare(g).items():
        require(v == report[k], k)
    require(report["external"] == digest(OUT/"ExternalStart.tsv") == digest(a.AUD/report["end"]), "external files")
    require(report["artifacts"] == digest(a.AUD/"Artifacts.sha256") == sha(a.inventory(g)), "artifacts")
    entries = {}
    for name in a.CHECKS:
        p = a.check_log(name)
        require(report["logs"][name] == digest(p), name)
        entries[name+".txt"] = p.read_bytes()
        entries[name+".json"] = (a.AUD/(name+".json")).read_bytes()
    for f in ["modules.txt","external.txt","start.txt","ExternalStart.tsv","history.log",
              "jobs.jsonl","resources.jsonl","audit/Artifacts.sha256","audit/Complete.json","audit/history.jsonl"]:
        entries[f] = (OUT/f).read_bytes()
    old = {r["module"]:r["olean_sha256"] for t in ("Inherited","Increment") for r in table("Verification/"+t+".tsv")}
    require(set(old)==set(g.order), "unexpected earlier build")
    lines = ["module\tsource_sha256\tkey\tolean_sha256\tlog_sha256\twarnings\tseconds\toptions\timports\tidentical_earlier_olean\n"]
    w = same = warning_files = 0
    for m in g.order:
        r = json.loads(record(m).read_bytes())
        p = obj(m)
        current = r["output"][p.name]
        require(r["rc"]==0 and not r["resource"] and r["module"]==m and r["source"]==g.src[m]
                and current==digest(p) and r["log_sha256"]==digest(OUT/r["log"]),m)
        equal = current == old[m]
        same += equal
        w += r["warnings"]
        warning_files += r["warnings"]>0
        lines.append("\t".join([m,r["source"],r["key"],current,r["log_sha256"],str(r["warnings"]),
                                str(r["sec"])," ".join(g.flags[m])," ".join(g.deps[m]),str(int(equal))])+"\n")
    entries["Build.tsv"] = "".join(lines).encode()
    resources = [json.loads(s) for s in rows(OUT/"resources.jsonl")]
    jobs = [json.loads(s) for s in rows(OUT/"jobs.jsonl")]
    require(len({j["module"] for j in jobs if j["rc"]==0 and not j["resource"]})==len(g.order),"job records")
    history = rows(OUT/"history.log")
    require(history[0].endswith(" validated 0 of 4833 module receipts"),"independent start")
    compiled = next(s.split()[0] for s in history if " COMPILED 4833" in s)
    start = rows(OUT/"start.txt")[0].split()[0]
    report.update(started=start,compiled=compiled,attempts=len(jobs),resource_retries=sum(j["resource"] for j in jobs),
                  failed_attempts=sum(j["rc"]!=0 and not j["resource"] for j in jobs),
                  warnings=w,warning_files=warning_files,identical_earlier_olean=same,
                  peak_workers_sampled=max(len(x["active"]) for x in resources),
                  peak_lean_private_mib_sampled=max(x["leanMiB"] for x in resources),
                  peak_process_ws_mib_sampled=max(j["ws"] for j in jobs),
                  min_commit_free_mib_sampled=min(x["freeMiB"] for x in resources),
                  min_ram_available_mib_sampled=min(x["availableMiB"] for x in resources))
    entries["Summary.json"] = (json.dumps(report,sort_keys=True,indent=2)+"\n").encode()
    for k,v in entries.items():
        require(b":\\" not in v and b":/" not in v.replace(b"https:/",b"").replace(b"http:/",b""), "inspect absolute path: "+k)
    entries["SHA256SUMS"] = "".join(sha(v)+"  "+k+"\n" for k,v in sorted(entries.items())).encode()
    buf = io.BytesIO()
    with zipfile.ZipFile(buf,"w") as z:
        for k,v in sorted(entries.items()):
            z.writestr(zipfile.ZipInfo(k),v,compress_type=zipfile.ZIP_DEFLATED,compresslevel=8)
    with zipfile.ZipFile(buf) as z:
        require(set(z.namelist())==set(entries) and all(z.read(k)==v for k,v in entries.items()),"archive validation")
    with target.open("xb") as out:
        out.write(buf.getvalue())
    print(entries["Summary.json"].decode())
    print("sha256",digest(target),target)

if __name__=="__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("target",type=Path)
    export(ap.parse_args().target)
