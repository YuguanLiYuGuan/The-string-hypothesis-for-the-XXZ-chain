"""Verify the release manifest without fetching packages or invoking a compiler."""
from pathlib import Path
import csv
import hashlib
import json
import re
import tomllib

root = Path(__file__).resolve().parents[1]

def verify(ok, detail):
    if not ok:
        raise ValueError(detail)

def record(p):
    with (root / p).open(encoding="utf8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))

def digest(p):
    return hashlib.sha256((root / p).read_bytes()).hexdigest()

release = root / "Verification" / "SHA256SUMS"
listed = set()
for line in release.read_text(encoding="utf8").splitlines():
    h, fn = line.split("  ", 1)
    verify(fn not in listed and (root / fn).resolve().is_relative_to(root), fn)
    verify(h == digest(fn), fn)
    listed.add(fn)
for folder in ["XXZString", "Proofs", "tools"]:
    for src in (root/folder).rglob("*.lean"):
        verify(src.relative_to(root).as_posix() in listed, src)
sources = {r["implementation_module"]:r for r in record("Index/ProofSources.tsv")}
imports = {r["module"] for r in record("Verification/Inherited.tsv")}
modules = {r["module"]:r for r in record("Verification/Increment.tsv")}
verify(not imports.intersection(modules), "overlapping artifact records")
verify(set(sources) == imports.union(m for m in modules if m in sources), "missing proof")
for m,r in sources.items():
    verify(r["file"] in listed and digest(r["file"])==r["sha256"], m)
    verify(set(r["dependencies"].split()) <= set(sources), m)
# Compare both saved Lean transcripts with the tables, including every name and
# every axiom set. This checks consistency of the records, without running Lean.
entry_rows = record("Index/EntryPoints.tsv")
declarations = record("Index/Declarations.tsv")
by_file = {v["file"]:m for m,v in sources.items()}
expected = {(r["item"],r["public_name"],r["implementation_name"]) for r in entry_rows}
refs = {(r["name"],by_file[r["file"]]) for r in declarations}
verify(len(expected)==len(entry_rows) and len(refs)==len(declarations),"duplicate entries")
allowed = {"propext", "Classical.choice", "Quot.sound"}
impl, public = set(), set()
types = (root/"Verification/CheckNames.txt").read_text(encoding="utf8").splitlines()
n_theorems = sum(r["kind"]=="theorem" for r in entry_rows)
headers = {f"COMPLETE {len(entry_rows)} entries, {n_theorems} theorems", f"INDEXED {len(refs)}"}
for line in types:
    if line in headers:
        headers.remove(line)
        continue
    kind,*key,axs = line.split("\t")
    verify(axs.startswith("#[") and axs.endswith("]"),line)
    verify(not axs[2:-1] or set(axs[2:-1].split(", ")) <= allowed,line)
    if kind=="PASS":
        verify(tuple(key) in expected,line)
        expected.remove(tuple(key))
        public.add(key[1])
    elif kind=="REFERENCE":
        verify(tuple(key) in refs,line)
        refs.remove(tuple(key))
    else:
        verify(kind in {"PROOF","RENAMED"} and key[0] in sources and key[0] in modules,line)
        verify(tuple(key) not in impl,line)
        impl.add(tuple(key))
verify(not (headers or refs or expected),"incomplete declaration audit")
transcript = (root/"Verification/Replay.txt").read_text(encoding="utf8").splitlines()
verify(transcript[-1]==f"COMPLETE {len(modules)}","incomplete kernel replay")
verify([l.split("\t")[1] for l in transcript if l.startswith("PASS\t")]==list(modules),"replay order")
replayed = set()
for line in transcript:
    if line.startswith("DECL\t"):
        _,m,is_theorem,name = line.split("\t")
        verify(m in modules and is_theorem in {"0","1"} and (m,name) not in replayed,line)
        replayed.add((m,name))
expected_replay = impl | {(r["lean_module"],r["public_name"]) for r in entry_rows}
verify(len(public)==len(entry_rows) and replayed==expected_replay,"declarations in kernel replay")
print(f"Cross-checked {len(entry_rows)} public entries and {len(declarations)} indexed declarations.")
manifest = json.loads((root / "lake-manifest.json").read_bytes())
cfg = tomllib.loads((root / "lakefile.toml").read_text(encoding="utf8"))
verify(manifest["name"]==cfg["name"], "wrong package name")
verify((root/"lean-toolchain").read_text(encoding="utf8").strip()=="leanprover/lean4:v4.36.0","toolchain")
for req in cfg["require"]:
    verify(any(p["name"]==req["name"] and p["url"]==req["git"] and p["inputRev"]==req["rev"] for p in manifest["packages"]),req["name"])
guide = root / ".lake" / "guide"
if guide.exists():
    order = (guide / "modules.txt").read_text(encoding="utf8").splitlines()
    verify(order == list(modules), "order of incremental checks")
    done=set()
    seen=set()
    queue=["XXZString"]
    while queue:
        m=queue.pop()
        if m in seen:
            continue
        seen.add(m)
        if m in sources:
            queue.extend(sources[m]["dependencies"].split())
        elif m in modules:
            src = root if m.startswith("XXZString") else root / ".lake" / "implementation"
            src = src / (m.replace(".", "/")+".lean")
            queue.extend(re.findall(r"^import +([\w.]+)",src.read_text(encoding="utf8"),re.M))
    verify(set(sources).union(modules) <= seen,"module unreachable from XXZString")
    for m in order:
        src = root if m.startswith("XXZString") else root / ".lake" / "implementation"
        src = src / (m.replace(".", "/")+".lean")
        verify(digest(src)==modules[m]["source_sha256"], m)
        verify(set(modules[m]["direct_reader_imports"].split())<=done,m)
        done.add(m)
print(f"Verified {len(listed)} release checksums. {len(sources)} proof sources and {len(modules)} incremental records.")
