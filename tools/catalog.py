"""Validate the cross-reference tables and render a relocatable offline reader."""
from pathlib import Path
import csv
import hashlib
import json
import re

root = Path(__file__).resolve().parents[1]
index = root / "Index"
csv.field_size_limit(32_000_000)

def rows(key):
    with (index / (key + ".tsv")).open(encoding="utf8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))

def require(value, msg):
    if not value:
        raise ValueError(msg)

def read(p):
    return (root / p).read_text(encoding="utf-8-sig")

sources = {r["file"]: r for r in rows("ProofSources")}
proof = {}
for r in rows("Declarations"):
    fn, n, line = r["file"], r["name"], int(r["line"])
    require(n not in proof, n)
    require(sources[fn]["sha256"] == r["source_sha256"], fn)
    require(n.split(".")[-1] in read(fn).splitlines()[line-1], n)
    proof[n] = dict(p=fn,l=line,t=r["type"].replace("\\n","\n"))
entry = {}
for r in rows("EntryPoints"):
    n, a = r["implementation_name"], r["public_name"]
    require(n in proof and a not in entry, n)
    require(sources[proof[n]["p"]]["implementation_module"] == r["implementation_module"], n)
    p = r["lean_module"].replace(".","/") + ".lean"
    text = read(p)
    leaf = a.rsplit(".",1)[1]
    require("namespace "+a.rsplit(".",1)[0]+"\n" in text, a)
    cmd = re.search(r"(?m)^(alias|theorem) "+re.escape(leaf)+r"(?= |$)", text)
    require(cmd, a)
    before = text[:cmd.start()].rstrip()
    doc = before.rsplit("/--",1)[-1]
    require(doc.endswith("-/") and "/--" in before and "-/" not in doc[:-2], a)
    require("annals" not in (a+" "+text+" "+p).lower(), a)
    line = 1+before.count("\n")+1
    require(leaf in text.splitlines()[line-1], a)
    entry[a] = dict(n=n,p=p,l=line,d=" ".join(doc[:-2].split()))
    proof[n].setdefault("a",[]).append(a)
# Keep the audited Lean files byte-identical, including their historical Paper lines.
previous = {r["id"]:r for r in rows("History/StatementLocations")}
steps = {}
for s in rows("ProofSteps"):
    file, line, name = s["file"], int(s["line"]), s["source_name"]
    require(file in sources or file in {v["p"] for v in entry.values()},file)
    lines = read(file).splitlines()
    require(1 <= line <= len(lines) and name in lines[line-1], (file,line,name))
    for ref in s["items"].split():
        steps.setdefault(ref,[]).append(dict(p=file,l=line,n=name,d=s["role"]))
references = {n:set() for n in proof}
records = []
keys = set()
for group,typ in [("Statements","result"),("Formulas","display"),("Tables","table"),("Prose","passage")]:
    for r in rows(group):
        key=r["id"]
        require(key not in keys, key)
        keys.add(key)
        names=r["implementation_names"].split()
        require(all(n in proof for n in names) and bool(names)==(key!="D001"), key)
        row=dict(i=key,c=r["chapter"],k=typ,nums=r["numbers"],label=r["labels"],
                 loc=r["paper_location"],page=r["pdf_page"],names=names)
        for n in names:
            references[n].add(key)
        if key in steps:
            row["steps"]=steps[key]
        if typ=="result":
            text=read(r["entry"])
            desc=text.split("/-!",1)[1].split("Paper:",1)[0].strip().splitlines()
            require(key+"." in desc[0] and desc[0].endswith(". "+r["title"]), key)
            require(previous[key]["labels"]==r["labels"], key)
            require("Paper: "+previous[key]["paper_location"]+" ("+r["labels"].split()[0]+")." in text, key)
            require(bool(row["page"]), key)
            row.update(title=desc[0].lstrip("# "),note=" ".join(" ".join(desc[1:]).split()),
                       public=r["declarations"].split())
            require(all(entry[a]["n"] in names for a in row["public"]), key)
        elif key=="D001":
            row["note"]="The introduction quotes the historical conjecture. This display is not asserted as a Lean theorem."
        elif key in ("D121","D122","D123"):
            row["note"]="The identity is a field of ColFusion. The links below distinguish the statement from the proofs for temperature pairs and for an additional test pair."
        elif r["role"]!="supporting declarations":
            row["note"]=r["role"]
        records.append(row)
require(steps.keys() <= keys, "unknown source reference")
require(set(previous)=={r["i"] for r in records if r["k"]=="result"}, "statement history")
for r in rows("Declarations"):
    require(references[r["name"]]==set(r["references"].split()), r["name"])
require(set(proof)=={n for r in records for n in r["names"]},"unused source")
require(set(entry)=={a for r in records for a in r.get("public",[])},"unused entry")
require(len(records)==444 and len(entry)==227 and len(proof)==2596,"index counts changed")
for kind, number in [("result",53),("display",371),("table",2),("passage",18)]:
    require(sum(r["k"]==kind for r in records)==number,kind)
equations=[(label,num) for r in records if r["k"]=="display"
           for label,num in zip(r["label"].split(),r["nums"].split(),strict=True)]
require(len(set(k for k,_ in equations))==149, "equation labels")
require([n for _,n in equations]==[f"{c}.{i}" for c,total in enumerate(
    [6,13,30,42,31,13,12,2],1) for i in range(1,total+1)], "equation sequence")
changes=rows("Revision")
require(len(changes)==len(keys)-len(previous), "revision count")
require({r["current_id"]:r["current_location"] for r in changes}==
        {r["i"]:r["loc"] for r in records if r["k"]!="result"}, "revision map")
for r in records:
    name = "AppendixA" if r["c"]=="A" else "Chapter"+r["c"].zfill(2)
    chapter = read(index / (name+".md"))
    if r["k"]=="result":
        require("Page "+r["page"]+" · "+chr(96)+r["loc"]+chr(96) in chapter, r["i"])
    else:
        hit = [s for s in chapter.splitlines() if s.startswith("| ["+r["i"]+"]")]
        require(len(hit)==1 and hit[0].split(" | ")[4]==r["loc"]
                and hit[0].split(" | ")[2]==(r["page"] or "—"), r["i"])
for p in list(index.glob("*.md"))+list((root/"Guide").glob("*.md")):
    for url in re.findall(r"\]\(([^)]+)\)",p.read_text(encoding="utf8")):
        loc,_,frag=url.partition("#")
        f=(p.parent/loc).resolve()
        require(f.is_relative_to(root) and (f.is_file() or loc=="Find.html"),url)
        if loc.endswith("Find.html") and frag:
            require(frag in keys, url)
        if frag.startswith("L"):
            require(0 < int(frag[1:]) <= len(f.read_text(encoding="utf-8-sig").splitlines()),url)
data=json.dumps(dict(records=records,entry=entry,proof=proof),ensure_ascii=False,separators=(",\n",":")).replace("<","\\u003c")
page=read("tools/reader.html").replace("/*INDEX_DATA*/",data)
out=index/"Find.html"
if not out.exists() or out.read_bytes()!=page.encode():
    out.write_bytes(page.encode())
print(len(records),"items,",len(entry),"entry points,",len(proof),"source locations.")
print(hashlib.sha256(out.read_bytes()).hexdigest(),"Index/Find.html")
