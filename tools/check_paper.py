"""Compare the index with a local Git object, without updating the checkout.

Usage: python tools/check_paper.py PATH_TO_LOCAL_REPOSITORY
The manuscript is not distributed with this formalization. This check verifies
source positions, labels and numbering. It cannot establish mathematical
equivalence between the English prose and Lean.
"""
import csv
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
index = root / "Index"
pin = json.loads((index/"Manuscript.json").read_bytes())
if len(sys.argv) != 2:
    raise SystemExit(__doc__)

def require(test, message):
    if not test:
        raise ValueError(message)

def blob(path, expected):
    data = subprocess.check_output(["git", "--no-optional-locks", "-C", sys.argv[1],
                                    "show", pin["rev"] + ":" + str(path)])
    require(hashlib.sha256(data).hexdigest() == expected, path)
    return data

def rows(name):
    with (index/(name+".tsv")).open(encoding="utf8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))

source = {name:blob(pin["prefix"]+name,h).decode("utf8")
          for name,h in pin["files"].items()}
blob(PurePosixPath(pin["prefix"]).parent/"XXZ_I_String_Hypothesis.pdf", pin["pdf_sha256"])
items = rows("Statements")
equations = rows("Formulas")
tables = rows("Tables")
prose = rows("Prose")

def compare(pattern, entries):
    locations = {r["paper_location"]:r for r in entries}
    require(len(entries) == len(locations), "duplicate source location")
    for name, text in source.items():
        for m in re.finditer(pattern,text,re.S):
            start, end = (text.count("\n",0,i)+1 for i in m.span())
            location = f"{name}:{start}-{end}"
            require(location in locations, location)
            row = locations.pop(location)
            if row["kind"] in ["lemma","corollary","theorem","proposition","definition"]:
                require(m[1] == row["kind"], location)
            labels = re.findall(r"\\label\{([^}]+)\}",m[0])
            require(row["labels"].split() == labels, location)
    require(not locations, list(locations))

compare(r"\\begin\{(definition|lemma|theorem|proposition|corollary)\}.*?\\end\{\1\}",items)
compare(r"\\\[.*?\\\]|\\begin\{(equation\*?|align\*?|multline\*?)\}.*?\\end\{\1\}",equations)
compare(r"\\begin\{table\}.*?\\end\{table\}",tables)
for group in (items, equations, tables):
    counts = {}
    for r in group:
        if group is equations:
            c = "8" if r["chapter"] == "A" else r["chapter"]
            howmany = len(r["labels"].split())
        elif group is tables:
            c, howmany = "", 1
        else:
            c, howmany = r["chapter"], 1
        n = counts.get(c,0)
        seq = [(c+"." if c else "")+str(n+i+1) for i in range(howmany)]
        require(seq==r["numbers"].split(),r["id"])
        counts[c]=n+howmany
for r in prose:
    filename,span = r["paper_location"].rsplit(":",1)
    i,j = map(int,span.split("-"))
    require(1<=i<=j<=len(source[filename].splitlines()),r["id"])
print("Verified manuscript",pin["rev"],"and the PDF hash.")
print(f"{len(source)} TeX files, {len(items)} items, {len(equations)} displays, "
      f"{len(tables)} tables and {len(prose)} passage ranges.")
