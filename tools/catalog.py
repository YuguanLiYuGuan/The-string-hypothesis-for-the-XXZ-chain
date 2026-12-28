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
        if typ=="result":
            text=read(r["entry"])
            desc=text.split("/-!",1)[1].split("Paper:",1)[0].strip().splitlines()
            require(key+"." in desc[0] and desc[0].endswith(". "+r["title"]), key)
            require("Paper: "+r["paper_location"]+" ("+r["labels"].split()[0]+")." in text, key)
            require(bool(row["page"]), key)
            row.update(title=desc[0].lstrip("# "),note=" ".join(" ".join(desc[1:]).split()),
                       public=r["declarations"].split())
            require(all(entry[a]["n"] in names for a in row["public"]), key)
        elif key=="D001":
            row["note"]="The introduction quotes the historical conjecture. This display is not asserted as a Lean theorem."
        elif key in ("D121","D122"):
            row["note"]="This identity is a field of ColFusion. See Proposition 3.10 for the realisation of that structure."
        elif r["role"]!="supporting declarations":
            row["note"]=r["role"]
        records.append(row)
require(set(proof)=={n for r in records for n in r["names"]},"unused source")
require(set(entry)=={a for r in records for a in r.get("public",[])},"unused entry")
require(len(records)==441 and len(entry)==227 and len(proof)==2596,"index counts changed")
for kind, number in [("result",53),("display",369),("table",2),("passage",17)]:
    require(sum(r["k"]==kind for r in records)==number,kind)
equations=[(label,num) for r in records if r["k"]=="display"
           for label,num in zip(r["label"].split(),r["nums"].split(),strict=True)]
require(len(set(k for k,_ in equations))==149, "equation labels")
require([n for _,n in equations]==[f"{c}.{i}" for c,total in enumerate(
    [6,13,30,42,31,13,12,2],1) for i in range(1,total+1)], "equation sequence")
require({r["current_id"] for r in rows("Revision") if r["current_id"]}==
        {r["i"] for r in records if r["k"] in ("display","table")}|{"I15"}, "revision map")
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
