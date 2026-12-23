"""Rebuild the finite Boolean DAG theorem and inspect the compiled proof terms.
Extra import Lean is used only by a separate map visitor, never by a proof file.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import json
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
L = ROOT / "lean"
PROG = sys.argv[1]
NS = "Phase6B."
ALLOWED = {"Classical.choice", "Quot.sound", "propext"}
SOURCE_ORDER = ["Semantic", "Stack", "Guard", "Thrifty", "Binary",
                "Disperser", "Family", "Honest", "EndToEnd"]
PROBE = """
import Lean
import EndToEnd

open Lean in
run_cmd do
  let env ← getEnv
  for (n, decl) in env.constants.toList do
    if (Name.isPrefixOf `Phase6B n) then
      let ty := decl.type.getUsedConstants
      let pf := match decl.value? true with
                | some e => e.getUsedConstants
                | none => #[]
      let vs := (ty ++ pf).filter (fun x => Name.isPrefixOf `Phase6B x)
      IO.println ("GRAPH|" ++ n.toString ++ "|" ++ String.intercalate "," (vs.toList.map Name.toString))
"""


def report():
    assert __debug__
    with TemporaryDirectory(prefix="inspect_", dir=ROOT/"audit") as td:
        env = os.environ.copy()
        env["LEAN_PATH"] = td

        def run(cmd, s=None):
            p = subprocess.run([PROG, *cmd], cwd=L, env=env, text=True, encoding="utf-8",
                               input=s, capture_output=True, timeout=1200)
            if p.returncode or p.stderr or re.search(r"warning:|error:|sorryAx", p.stdout):
                raise RuntimeError((p.stderr+p.stdout)[:4000])
            return p.stdout

        ver = run(["--version"]).strip()
        assert "4.19.0" in ver
        seen, files, named = {"Std"}, {}, []
        for module in SOURCE_ORDER:
            f = L/(module + ".lean")
            src = f.read_bytes()
            s = src.decode("utf-8-sig")
            assert not re.search(r"\b(sorryAx|sorry|axiom|admit|native_decide)\b", s)
            imports = re.findall(r"^import (.+)$", s, re.M)
            assert imports and set(imports) <= seen
            assert set(re.findall(r"^namespace Phase6B\.(\w+)", s, re.M)) == {module}
            names = re.findall(r"^theorem\s+(\w+)", s, re.M)
            assert names and len(names) == len(set(names))
            named.extend(module + "." + t for t in names)
            run(["-o", str(Path(td)/(module+".olean")), f.name])
            seen.add(module)
            files[f.name] = dict(imports=imports, sha256=hashlib.sha256(src).hexdigest(),
                                 lines=len(s.splitlines()), named=len(names))
        req = "import EndToEnd\n" + "".join("#print axioms " + NS+n + "\n" for n in named)
        out = run(["--stdin"], req).splitlines()
        axioms = {}
        for n in named:
            rows = [line for line in out if line.startswith("'"+NS+n+"' ")]
            assert len(rows) == 1, (n, rows)
            line = rows[0]
            if "does not depend on any axioms" in line:
                a = []
            else:
                assert "depends on axioms: [" in line, line
                a = sorted(line.split("[")[1].split("]")[0].split(", "))
            assert set(a) <= ALLOWED, (n, a)
            axioms[n] = a
        graph = {}
        for line in run(["--stdin"], PROBE).splitlines():
            if line.startswith("GRAPH|"):
                _, name, deps = line.split("|")
                graph[name.removeprefix(NS)] = sorted({n.removeprefix(NS) for n in deps.split(",") if n})
        assert set(named) <= graph.keys()

    def reach(n):
        visited, todo = set(), [n]
        for v in todo:
            if v not in visited:
                visited.add(v)
                assert v in graph, v
                todo.extend(graph[v])
        return sorted(visited)

    seeds = ["EndToEnd.separation", "Family.finite_binary", "Disperser.disperser",
             "Thrifty.exponential", "Honest.nonempty", "Stack.stack_boundary"]
    transitive = {n: reach(n) for n in seeds}
    coverage = {k: sorted(set(named).intersection(v)) for k,v in transitive.items()}
    core = set(coverage[seeds[0]])
    assert {"Family.finite_binary","Thrifty.exponential","Disperser.disperser",
            "Honest.nonempty","Guard.earlier","Guard.depends","Guard.evaluates",
            "Binary.paths","Binary.lift_thrifty","Stack.thin_segment","Stack.dense_boundary",
            "Thrifty.touches","Thrifty.splice","Thrifty.finite_cover","Semantic.cover_len",
            "EndToEnd.one_bit"} <= core, core
    assert "Semantic.states_exponential" not in core and "Semantic.gkm_bound" not in core
    return dict(lean=ver, files=files, named_count=len(named), axioms=axioms,
                map_only_import_Lean=True, local_direct=graph, local_transitive=transitive,
                named_theorem_coverage=coverage, counts={k: len(v) for k,v in coverage.items()})


if __name__ == "__main__":
    print(json.dumps(report(), ensure_ascii=False, sort_keys=True, indent=2))
