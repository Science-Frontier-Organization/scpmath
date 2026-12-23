"""Offline verification of the SCPmath Phase 6 candidate.
离线检查。默认重放有限实验，加 --lean lean 后从源码重建全部形式化文件。
CPython 3.12, standard library. No writes into the source tree.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile

D = Path(__file__).resolve().parent
FLAGS = ["-I", "-B", "-X", "utf8"]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def load(name):
    return json.loads((D / name).read_bytes())


def verify():
    rows = (D / "SHA256SUMS").read_text(encoding="utf8").splitlines()
    records = {}
    for line in rows:
        expected, name = line.split("  ", 1)
        p = D / name
        if (name in records or p.is_symlink() or not p.resolve().is_relative_to(D)
                or not p.is_file() or p.relative_to(D).as_posix() != name):
            raise ValueError(name)
        if digest(p.read_bytes()) != expected:
            raise ValueError("digest mismatch: " + name)
        records[name] = expected
    if not records:
        raise ValueError("empty inventory")
    extra = sorted(p.relative_to(D).as_posix() for p in D.rglob("*")
                   if p.is_file() and p.relative_to(D).as_posix() not in records
                   and p != D / "SHA256SUMS")
    print("SHA256", len(records), "listed files verified.", flush=True)
    if extra:
        print("Unlisted files:", len(extra), "Use a fresh copy for strict verification.", flush=True)
    return records, extra


def check(options):
    if not __debug__ or sys.version_info[:2] != (3, 12):
        raise RuntimeError("Use CPython 3.12 with assertions enabled.")
    manifest, extra = verify()
    if options.strict and extra:
        raise ValueError("unlisted files")
    book = load("checks.json")
    if options.unit and options.unit not in book["units"]:
        raise ValueError("Choose a unit from " + " ".join(book["units"]))
    if options.quick:
        return
    if not options.strict and extra:
        print("Executing listed files only, in a fresh temporary directory.", flush=True)
    lean = None
    if options.lean:
        lean = shutil.which(options.lean)
        if not lean:
            raise FileNotFoundError(options.lean)
        lean = str(Path(lean).resolve())
    env = {k: v for k, v in os.environ.items() if not k.upper().startswith(
        ("PYTHON", "VIRTUAL_ENV", "LEAN_PATH", "LEAN_SRC_PATH", "LAKE_"))}
    with tempfile.TemporaryDirectory(prefix="math_") as td:
        root = Path(td)
        for name, expected in manifest.items():
            if not (name.endswith((".py", ".json", ".lean")) and name != "check.py"):
                continue
            p = root / name
            p.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(D / name, p)
            if digest(p.read_bytes()) != expected:
                raise ValueError(name)

        def run(name, *args):
            file = root / name
            r = subprocess.run([sys.executable, *FLAGS, str(file), *args],
                               cwd=file.parent, capture_output=True, env=env,
                               encoding="utf8", timeout=7200)
            if (r.returncode or "error:" in r.stderr.lower() or "warning:" in r.stderr.lower()
                    or (r.stderr.strip() and name != "tools/lean_graph.py")):
                raise RuntimeError(name + "\n" + (r.stdout + r.stderr)[-2000:])
            return r.stdout

        plans = book["units"]
        selected = sorted(set(plans[options.unit]) if options.unit else
                          set(x for units in plans.values() for x in units))
        if not options.unit and len(selected) != 43:
            raise ValueError("expected 41 main scripts, one restored experiment and one TW check")
        for name in selected:
            entry = book["cases"][name]
            got = json.loads(run(entry["script"]))
            if got != load(entry["reference"]):
                raise ValueError("different output: " + name)
            print("PASS", name, flush=True)
        if not selected:
            print("No finite test specified for this unit.")
        if not options.unit:
            for args, expected in book["examples"].items():
                prog, *rest = args.split()
                if "/" in prog or "\\" in prog or not prog.endswith(".py"):
                    raise ValueError(prog)
                result = run("source/scripts/" + prog, *rest)
                if digest(result.encode()) != expected["text_sha256"] or len(result) != expected["characters"]:
                    raise ValueError(prog)
            print("PASS", len(book["examples"]), "additional examples", flush=True)
        if json.loads(run("tools/check_graph.py")) != load("evidence/graph_crosscheck.json"):
            raise ValueError("recorded graph differs")
        print("PASS dependency graph read-back", flush=True)
        if lean:
            report = json.loads(run("tools/lean_graph.py", lean))
            if report != load("evidence/lean_graph.json"):
                raise ValueError("Lean report differs. Check the exact host and compiler build.")
            print("PASS full Lean rebuild", len(report["modules"]), "modules,",
                  report["explicit_count"], "written theorems.", flush=True)
    if verify() != (manifest, extra):
        raise ValueError("inputs changed")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--quick", action="store_true", help="check listed files only")
    p.add_argument("--strict", action="store_true", help="also reject unlisted files")
    p.add_argument("--unit", help="run one unit's selected finite checks")
    p.add_argument("--lean", help="also rebuild the entire graph using this Lean 4.19.0 executable")
    a = p.parse_args()
    if a.quick and (a.unit or a.lean):
        p.error("--quick does not run tests or Lean")
    check(a)
