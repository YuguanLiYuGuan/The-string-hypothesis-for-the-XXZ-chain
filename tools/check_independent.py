"""Check the recorded independent run against this checkout, offline.

Run tools/prepare.py first. This checks evidence and source files without
executing Lean. See Verification/Independent.md for fresh kernel replay.
"""
import csv
import hashlib
import io
import json
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parents[1]
RECORD = ROOT / "Verification"


def require(test, detail):
    if not test:
        raise ValueError(detail)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def table(data):
    return csv.DictReader(io.StringIO(data.decode("utf-8")), delimiter="\t")


def check(z):
    files = z.namelist()
    manifest = {}
    for line in z.read("SHA256SUMS").decode().splitlines():
        checksum, name = line.split("  ", 1)
        require(name not in manifest, name)
        require(digest(z.read(name)) == checksum, name)
        manifest[name] = checksum
    require(len(set(files)) == len(files) and
            set(files) == set(manifest) | {"SHA256SUMS"}, "archive inventory")
    summary = json.loads(z.read("Summary.json"))
    require(summary == json.loads((RECORD / "Independent.json").read_bytes()), "summary")
    for k, v in json.loads(z.read("audit/Complete.json")).items():
        require(summary[k] == v, k)
    for log, expected in summary["logs"].items():
        require(manifest[log + ".txt"] == expected, log)
    require(manifest["audit/Artifacts.sha256"] == summary["artifacts"], "artifacts")
    require(manifest["ExternalStart.tsv"] == summary["external"], "external inventory")
    pins = {r["path"]: r["sha256"] for r in table(z.read("ExternalStart.tsv"))
            if r["kind"] == "pin" and r["package"] == "XXZString"}
    for pin in ("lean-toolchain", "lake-manifest.json"):
        require(digest((ROOT / pin).read_bytes()) == pins[pin], pin)

    order = z.read("modules.txt").decode().splitlines()
    require(len(order) == len(set(order)) == summary["modules"], "module count")
    require(order[-1] == "XXZString", "aggregate import")
    sources = {r["implementation_module"]: r for r in
               table((ROOT / "Index/ProofSources.tsv").read_bytes())}
    checked = set()
    for m, row in zip(order, table(z.read("Build.tsv")), strict=True):
        require(row["module"] == m and set(row["imports"].split()) <= checked, m)
        relative = Path(*m.split(".")).with_suffix(".lean")
        path = ROOT / relative if m.startswith("XXZString") else (
            ROOT / ".lake" / "implementation" / relative)
        if not path.is_file():
            raise FileNotFoundError(f"Run tools/prepare.py first. Missing {path}")
        require(digest(path.read_bytes()) == row["source_sha256"], m)
        if m in sources:
            source = ROOT / sources[m]["file"]
            require(digest(source.read_bytes()) == row["source_sha256"], source)
        checked.add(m)
    require(sources.keys() <= checked, "unverified implementation module")
    print(f"Compared all {len(checked):,} source modules with the independent build.")

    replay = z.read("Replay.txt").decode().splitlines()
    audit = z.read("Axioms.txt").decode().splitlines()
    for lines in (replay, audit):
        require(lines[-1] == f"COMPLETE {len(order)}", "completion marker")
        require([s.split("\t")[1] for s in lines if s.startswith("PASS\t")] == order,
                "module order")
    declarations = [s.split("\t")[1:] for s in replay if s.startswith("DECL\t")]
    audited = (s.split("\t")[1:] for s in audit if s.startswith("AXIOMS\t"))
    names, theorems, axioms = set(), set(), set()
    for declaration, ax in zip(declarations, audited, strict=True):
        module, kind, name = declaration
        require(module in checked and declaration == ax[:-1], name)
        require(kind in {"0", "1"} and ax[-1][0] == "[" and ax[-1][-1] == "]", name)
        names.add(name)
        if kind == "1":
            theorems.add(name)
        if ax[-1] != "[]":
            axioms.update(ax[-1][1:-1].split(", "))
    require(len(declarations) == summary["records"] and len(names) == summary["unique"]
            and len(theorems) == summary["theorems"], "declaration counts")
    require(axioms == set(summary["axioms"]) ==
            {"propext", "Classical.choice", "Quot.sound"}, "axioms")
    reader = z.read("Names.txt").decode().splitlines()
    require(reader == (RECORD / "CheckNames.txt").read_text(encoding="utf8").splitlines(),
            "public declaration transcript")
    public = {r["public_name"] for r in table((ROOT / "Index/EntryPoints.tsv").read_bytes())}
    require(public == {s.split("\t")[2] for s in reader if s.startswith("PASS\t")}
            and public <= names, "public entries")
    print(f"Recorded replay and axiom audit agree on {len(names):,} distinct names, "
          f"including {len(theorems):,} theorems and {len(public)} public entries.")
    print("Axioms in the saved records:", ", ".join(sorted(axioms)))


if __name__ == "__main__":
    with zipfile.ZipFile(RECORD / "Independent.zip") as archive:
        check(archive)
