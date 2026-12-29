"""Inventory the exact external toolchain and dependency checkouts for this build.
Derived from the project's earlier checks/Annals55/Final/External.py.
The current Lake manifest supplies all pins. No downloads or compiler builds.
"""
import csv
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
REV = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
VERSION = f'Lean (version 4.36.0, x86_64-w64-windows-gnu, commit {REV}, Release)'
TOOLCHAIN = 'leanprover/lean4:v4.36.0'
LIB = '.lake/build/lib/lean'
PARTS = ('.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig')
# The Windows release stores a padded version followed by the 40-byte revision.
HEADER = b'olean\x02\x014.36.0'.ljust(40, b'\0') + REV.encode('ascii')


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def git(folder, *args):
    # Avoid updating the checkout's index or invoking an fsmonitor hook.
    env = os.environ.copy()
    env.update(GIT_NO_LAZY_FETCH='1', GIT_TERMINAL_PROMPT='0')
    return subprocess.check_output([
        'git', '--no-optional-locks', '--no-replace-objects', '-c', 'core.fsmonitor=false',
        '-c', 'core.untrackedCache=false', '-C', folder, *args], env=env).decode('utf-8')


def clean(folder, pin):
    require(Path(git(folder, 'rev-parse', '--show-toplevel').strip()).samefile(folder), folder)
    rev = git(folder, 'rev-parse', 'HEAD').strip()
    require(rev == pin['rev'], (folder, 'HEAD', rev, pin['rev']))
    remote = git(folder, 'remote', 'get-url', 'origin').strip()
    require(remote.removesuffix('.git') == pin['url'].removesuffix('.git'),
            (folder, 'origin differs from manifest'))
    status = git(folder, 'status', '--porcelain=v1', '-z', '--untracked-files=all',
                 '--ignore-submodules=none')
    require(not status, (folder, 'dirty checkout', status[:1000]))
    return git(folder, 'rev-parse', 'HEAD^{tree}').strip()


def tracked(folder):
    # Reject hidden index changes, submodules and unresolved merge stages.
    files = {}
    for line in git(folder, 'ls-files', '-v', '--stage', '-z').split('\0'):
        if not line:
            continue
        entry, path = line.split('\t', 1)
        require(re.fullmatch(r'H (100644|100755|120000) [0-9a-f]{40} 0', entry),
                (folder, path, entry))
        require(path not in files and not Path(path).drive and not Path(path).root
                and '..' not in Path(path).parts, (folder, path))
        files[path] = entry[2:8]
    require('lean-toolchain' in files and
            (folder / 'lean-toolchain').read_text(encoding='utf-8-sig').strip() == TOOLCHAIN,
            (folder, 'lean-toolchain'))
    return files


def inventory(folder, *, objects=False):
    """Scan exactly the library roots used by Lean. Lake .hash and .trace
    files are cache bookkeeping, never substitutes for actual object bytes."""
    files = {}
    def scan(directory, prefix):
        with os.scandir(directory) as entries:
            for e in entries:
                rel = prefix + e.name
                stat = e.stat(follow_symlinks=False)
                require(not stat.st_file_attributes & 0x400, ('reparse point', e.path))
                if e.is_dir():
                    scan(e.path, rel + '/')
                elif not (objects and rel.endswith(('.trace', '.hash'))):
                    require(e.is_file(), e.path)
                    files[rel] = (stat.st_size, stat.st_mtime_ns)
    scan(folder, '')
    return files


class Report:
    def __init__(self):
        self.buffer = io.StringIO(newline='')
        self.out = csv.writer(self.buffer, delimiter='\t', lineterminator='\n')
        self.out.writerow(('kind', 'package', 'path', 'bytes', 'sha256', 'value'))
        self.modules = {}
        self.keys = set()
        self.size = 0
        self.files = 0

    def row(self, kind, package, path, value='', size='', digest=''):
        key = (package.casefold(), path.casefold())
        require(key not in self.keys, ('duplicate path', package, path))
        self.keys.add(key)
        self.out.writerow((kind, package, path, size, digest, value))

    def binary(self, kind, package, path, data):
        self.row(kind, package, path, '', len(data), hashlib.sha256(data).hexdigest())

    def file(self, kind, package, root, path, mode=''):
        item = root / path
        if item.is_symlink():
            require(mode == '120000', ('unexpected symlink', item))
            self.binary(kind, package, path, os.fsencode(os.readlink(item)))
            return
        h = hashlib.sha256()
        with item.open('rb') as inp:
            before = os.fstat(inp.fileno())
            if kind in ('stdlib', 'object') and path.endswith(PARTS):
                prefix = inp.read(len(HEADER))
                require(prefix == HEADER, ('unexpected Lean object version', item, prefix))
                h.update(prefix)
            while chunk := inp.read(1 << 20):
                h.update(chunk)
            after = os.fstat(inp.fileno())
        require((before.st_size, before.st_mtime_ns) == (after.st_size, after.st_mtime_ns),
                ('changed while hashing', item))
        self.row(kind, package, path, mode, after.st_size, h.hexdigest())
        self.files += 1
        self.size += after.st_size

    def modules_in(self, name, files, sources=None):
        bases = {p[:-6] for p in files if p.endswith('.olean')}
        for base in sorted(bases):
            key = base.casefold()
            require(key not in self.modules, ('module shadowing', base, name, self.modules.get(key)))
            self.modules[key] = name
            if sources is not None:
                require(base + '.lean' in sources, ('no tracked source', name, base))
            # Three tool entry points in the release ship only olean and ilean.
            if sources is None and base in ('LeanChecker', 'LeanExport', 'Leanc'):
                continue
            for suffix in PARTS:
                require(base + suffix in files, ('missing object', name, base + suffix))
        for path in files:
            for suffix in PARTS + ('.ilean',):
                if path.endswith(suffix):
                    require(path[:-len(suffix)] in bases, ('orphan sidecar', name, path))
                    break
        return len(bases)

    def toolchain(self, bin_dir):
        root = bin_dir.parent
        exe = bin_dir / 'lean.exe'
        def query(flag):
            return subprocess.check_output([exe, flag], cwd=bin_dir).decode('utf-8').strip()
        version = query('--version')
        require(version == VERSION and query('--githash') == REV, ('Lean version', version))
        require(Path(query('--print-libdir')).samefile(root / 'lib/lean'), 'Lean library mismatch')
        self.row('version', 'lean4', '@version', version)
        self.row('revision', 'lean4', '@commit', REV)
        for part in ('bin', 'lib', 'src', 'include', 'share'):
            folder = bin_dir if part == 'bin' else root / part
            if part not in ('bin', 'lib') and not folder.exists():
                continue
            files = inventory(folder)
            if part == 'lib':
                libs = {p[5:] for p in files if p.startswith('lean/')}
                require({'Init.olean', 'Lean.olean', 'Std.olean', 'Lake.olean'} <= libs, folder)
                self.row('modules', 'lean4', '@modules', self.modules_in('lean4', libs))
            for path in sorted(files):
                kind = 'stdlib' if part == 'lib' and path.startswith('lean/') else 'toolchain'
                self.file(kind, 'lean4', root, part + '/' + path)
            require(files == inventory(folder), ('changed during inventory', folder))

    def package(self, folder, pin, order):
        name = pin['name']
        tree = clean(folder, pin)
        sources = tracked(folder)
        self.row('revision', name, '@commit', pin['rev'])
        self.row('remote', name, '@origin', pin['url'])
        self.row('ref', name, '@inputRev', pin['inputRev'])
        self.row('git-tree', name, '@tree', tree)
        self.row('status', name, '@status', 'clean')
        self.row('version', name, '@lean-toolchain', TOOLCHAIN)
        self.row('search-order', name, '@LEAN_PATH', order)
        for path, mode in sorted(sources.items()):
            self.file('source', name, folder, path, mode)
        objects = folder / LIB
        if not objects.exists():
            # Cli is pinned transitively but has no build directory in the reference cache.
            require(name == 'Cli', ('missing library directory', objects))
            self.row('modules', name, '@modules', 'absent')
        else:
            files = inventory(objects, objects=True)
            count = self.modules_in(name, files, sources)
            require(count or name == 'Cli', ('no Lean objects', objects))
            self.row('modules', name, '@modules', count)
            for path in sorted(files):
                self.file('object', name, folder, LIB + '/' + path)
            require(files == inventory(objects, objects=True), ('changed during inventory', objects))
        require(clean(folder, pin) == tree, ('checkout changed', folder))


def main(out):
    binary = Path(sys.argv[2]).resolve(strict=True)
    packages = Path(sys.argv[3]).resolve(strict=True)
    require(binary.name.lower() == 'bin', ('expected Lean bin directory', binary))
    require(not os.path.lexists(out), ('refusing to overwrite', out))
    dest = out.resolve()
    for ext in (packages, binary.parent):
        require(not dest.is_relative_to(ext), ('output inside external tree', dest))
    report = Report()
    manifest = (ROOT / 'lake-manifest.json').read_bytes()
    toolchain = (ROOT / 'lean-toolchain').read_bytes()
    require(toolchain.decode('utf-8-sig').strip() == TOOLCHAIN, toolchain)
    report.binary('pin', 'XXZString', 'lake-manifest.json', manifest)
    report.binary('pin', 'XXZString', 'lean-toolchain', toolchain)
    report.toolchain(binary)
    print('Lean', REV, 'standard modules', len(report.modules), flush=True)
    for index, pin in enumerate(json.loads(manifest)['packages'], 1):
        name = pin['name']
        require(pin['type'] == 'git' and pin['subDir'] is None and re.fullmatch(r'\w+', name),
                ('unexpected manifest entry', pin))
        report.package(packages / name, pin, index)
        print(name, pin['rev'], 'clean', flush=True)
    raw = report.buffer.getvalue().encode('utf-8')
    out.parent.mkdir(parents=True, exist_ok=True)
    with out.open('xb') as dst:
        dst.write(raw)
    print('files', report.files, 'bytes', report.size, 'modules', len(report.modules))
    print('sha256', hashlib.sha256(raw).hexdigest(), out)


if __name__ == '__main__':
    require(sys.flags.isolated and sys.flags.dont_write_bytecode and sys.flags.utf8_mode
            and not sys.flags.optimize and len(sys.argv) == 4,
            'python -I -B -X utf8 tools/external.py OUT.tsv BIN PACKAGES')
    main(Path(sys.argv[1]))
