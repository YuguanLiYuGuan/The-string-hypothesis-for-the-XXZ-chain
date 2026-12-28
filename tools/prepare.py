"""Materialize exact import paths in a private cache. No compilation or network access."""
import collections
import csv
import hashlib
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
STAGE = ROOT / ".lake" / "implementation"

def table(name):
    csv.field_size_limit(32_000_000)
    with (ROOT/"Index"/(name+".tsv")).open(encoding="utf8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))

def write(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    if not path.exists() or path.read_bytes() != data:
        path.write_bytes(data)

def source_references():
    exports = collections.defaultdict(lambda: collections.defaultdict(set))
    imports = collections.defaultdict(set)
    seen = set()
    for r in table("EntryPoints"):
        chapter = r["lean_module"].split(".")[1]
        ns, symbol = r["implementation_name"].rsplit(".", 1)
        newns, s = r["source_reference"].rsplit(".", 1)
        if s != symbol or r["public_name"] in seen:
            raise ValueError(r)
        seen.add(r["public_name"])
        exports[chapter][newns,ns].add(symbol)
        imports[chapter].add(r["implementation_module"])
    for chapter in exports:
        lines = ["import "+m for m in sorted(imports[chapter])]
        lines += ["", "-- Preserve the names of imported constants without copying their proofs."]
        for (here,old), names in sorted(exports[chapter].items()):
            lines.extend(["", "namespace "+here, "export "+old+" ("+" ".join(sorted(names))+")", "end "+here])
        write(STAGE/"XXZProofs"/(chapter+".lean"), ("\n".join(lines)+"\n").encode())
    # The public column identities spell out the spectral parameter and the shift index.
    write(STAGE/"XXZProofs"/"ColumnNotation.lean", (
        "import XXZProofs.Chapter03\n\n"
        "namespace XXZ.Source.Column\n"
        "export XXZ.AnnalsGibbs.Q (Weights)\n"
        "export XXZ.AnnalsGibbs.Distinct (ThreeTerm)\n"
        "export XXZ.AnnalsGibbs.Distinct.ColumnTrace (Frame)\n"
        "export XXZ.AnnalsGibbs.TBA.Bridge.Steps (ColFusion)\n"
        "end XXZ.Source.Column\n").encode())
    return len(seen)

def prepare(stage_proofs=True):
    sources = table("ProofSources")
    names = {x["implementation_module"] for x in sources}
    if len(sources) != len(names):
        raise ValueError("duplicate module")
    for change in json.loads((ROOT/"Verification"/"Renames.json").read_bytes()):
        data = (ROOT/change["source"]).read_bytes()
        token = change["replacement"].encode()
        original = data.replace(token, change["replaced"].encode())
        if data.count(token) != change["occurrences"] or hashlib.sha256(original).hexdigest() != change["before"]:
            raise ValueError("changes beyond the recorded renaming")
    for row in sources:
        m = row["implementation_module"]
        path = (ROOT / row["file"]).resolve()
        if not path.is_relative_to(ROOT/"Proofs") or not re.fullmatch(r"[\w]+(?:\.\w+)*", m):
            raise ValueError(m)
        data = path.read_bytes()
        if hashlib.sha256(data).hexdigest() != row["sha256"]:
            raise ValueError("source mismatch: "+m)
        found = set(re.findall(r"(?m)^(?:public\s+)?import\s+(?:all\s+)?([\w.]+)",
                               data.decode("utf-8-sig")))
        if found & names != set(row["dependencies"].split()):
            raise ValueError("imports differ: "+m)
        if stage_proofs or m.startswith("XXZProofs."):
            write(STAGE/(m.replace(".","/")+".lean"), data)
    count = source_references()
    # A display can use lemmas that are outside the proof of the final theorem.
    # Bring those modules into the aggregate import without changing chapter imports.
    roots = names - {m for row in sources for m in row["dependencies"].split()}
    extra = sorted(roots - {r["implementation_module"] for r in table("EntryPoints")})
    write(STAGE/"XXZProofs"/"Supplement.lean", "".join("import "+m+"\n" for m in extra).encode())
    original = {row["file"]:row["implementation_module"] for row in sources}
    write(ROOT/".lake"/"guide"/"declarations.tsv",
          "".join(row["name"]+"\t"+original[row["file"]]+"\n" for row in table("Declarations")).encode())
    # Replay only the new chapter modules, over their implementation imports.
    proof_refs = sorted((STAGE/"XXZProofs").glob("*.lean"))
    # Proof modules must be loaded before their chapter exports, including Appendix A.
    proof_refs.sort(key=lambda p: "XXZProofs." + p.stem not in names)
    public = sorted((ROOT/"XXZString").glob("*/*.lean")) + sorted((ROOT/"XXZString").glob("*.lean"))
    layers = [(p, STAGE) for p in proof_refs] + [(p, ROOT) for p in public + [ROOT/"XXZString.lean"]]
    base, done, new = set(), set(), []
    for p, parent in layers:
        m = ".".join(p.relative_to(parent).with_suffix("").parts)
        for dep in re.findall(r"^import +([\w.]+)", p.read_text(encoding="utf8"), re.M):
            if dep.startswith(("XXZProofs.", "XXZString.")):
                if dep not in done:
                    raise ValueError("wrong replay order: "+m+" needs "+dep)
            else:
                base.add(dep)
        new.append(m)
        done.add(m)
    for f, seq in [("imports", sorted(base)), ("modules", new), ("prior", [])]:
        write(ROOT/".lake"/"guide"/(f+".txt"), "".join(n+"\n" for n in seq).encode())
    print("Checked",len(names),"source hashes and imports. Prepared",count,"published names.")

if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--references-only"]):
        raise SystemExit("usage: python tools/prepare.py [--references-only]")
    prepare(not sys.argv[1:])
