#!/usr/bin/env python3
"""Fresh Lean 4.19 build, axiom closure and kernel replay for papers I–VI."""
import argparse
import concurrent.futures as jobs
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from graphlib import TopologicalSorter

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
OLD = (REPO / "phase6/source/lean", REPO / "research/phase7b/lean")
PAPERS = {
    "I": "2612.38952v1.pdf",
    "II": "rational-powers-in-partial-regular-relations.pdf",
    "III": "binary-mediation-chains-and-hypercube-domination.pdf",
    "IV": "ulam-kac.pdf",
    "V": "minimax-mean-estimation.pdf",
    "VI": "2612.42041v1.pdf",
}
# Supplemental source for IV. The original repository PDF remains a required input.
REVISED_IV = "1039e3b51f0aff56a6a25bac6695eccc6735383edcfd7ab28767dbfd01c86619"
IMPORT = re.compile(r"^import +([\w.]+)[ \t]*$", re.M)
BLOCKED = re.compile(
    r"\b(sorry|sorryAx|admit|axiom|native_decide|ofReduceBool|ofReduceNat|"
    r"unsafe|extern|implemented_by|proof_wanted)\b|^\s*partial\s+def\b", re.M
)
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def check_pdfs(papers, revised_iv=None):
    paper_dir = REPO / "papers"
    source = (paper_dir / "AUDIT.md").read_text(encoding="utf-8")
    versions = dict((f, h) for h, f in re.findall(r"^([a-f0-9]{64})  (\S+\.pdf)$", source, re.M))
    for p in papers:
        name = PAPERS[p]
        if sha((paper_dir / "pdf" / name).read_bytes()) != versions[name]:
            raise ValueError(f"unexpected PDF for {p}: {name}")
    if revised_iv is not None and sha(revised_iv.read_bytes()) != REVISED_IV:
        raise ValueError(f"unexpected December 29 revision of IV: {revised_iv}")


def reproduce_iv(data):
    """Optional independent comparison with the archived CPython experiments."""
    import runpy
    from fractions import Fraction

    if not __debug__:
        raise ValueError("the Appendix B scripts require Python assertions")
    scripts = REPO / "phase6/source/scripts"

    def load(name, digest):
        script = scripts / name
        if sha(script.read_bytes()) != digest:
            raise ValueError(f"unexpected audit script: {script}")
        return runpy.run_path(str(script))

    # Capture the large integers at the exact point where the script takes
    # logs. Keep all four sample sizes to reproduce its original call sequence.
    chains = load("audit_chains.py", "851825b517d4adac3bdcabe8768f34d50ee7258f7f065bc3f36386d12d41b32b")
    sim = chains["simulation"]
    original = sim.__globals__["log"]
    rows = data["FirstBatch.IV.SampleData"].decode("utf-8")
    seen = []

    def capture(x):
        seen.append(x)
        return original(x)

    sim.__globals__["log"] = capture
    for b in (1, 2):
        seen.clear()
        sim(chains["SEED"] + b, b, (128, 1024, 4096, 16384), 256)
        block = rows.split(f"def sample{b} : List Row := [", 1)[1].split("]", 1)[0]
        expected = [int(n) for n in re.findall(r"⟨(\d+),", block)]
        if len(expected) != 256 or seen[3::4] != expected:
            raise ValueError(f"B.1 sample mismatch for b={b}")
    print("B.1 matches all 512 recorded integer observations.", flush=True)

    # The last two calls of each trial are the retained cells and points.
    coupling = load("audit_coupling.py", "019ce3056cbf34a0bd25504d5fef486d0e2a57781c62eef1d2b213b7905766bd")
    trial, counts = coupling["trial"], coupling["totals"]
    calls = []

    def trace(events, n):
        calls.append(events)
        return coupling["prefixes"](events, n)

    trial.__globals__["prefixes"] = trace
    fields = ("samples", "prefixes", "thinned", "added_long", "added_short",
              "bernoulli_only", "poisson_excess", "diagonal", "discrete_long",
              "tied_pairs_deleted", "preserved")
    src = data["FirstBatch.IV.PPPBenchData"].decode("utf-8")
    den = int(re.search(r"def denominator : ℕ := (\d+)", src).group(1))
    body = src.split("def blocks : List Block := ", 1)[1].split("\n]", 1)[0] + "]"
    expected = json.loads(body.replace("⟨", "[").replace("⟩", "]"))

    def scaled(x):
        q = den * Fraction.from_float(x)
        if q.denominator != 1:
            raise ValueError(f"endpoint {x} cannot be encoded with denominator {den}")
        return q.numerator

    blocks = []
    for b in (1, 2, 4):
        for cutoff in (3, 25, 200):
            for n in (4, 21, 75):
                before, runs = counts.copy(), []
                for _ in range(12):
                    calls.clear()
                    trial(n, b, cutoff / 10)
                    _, _, cells, points = calls
                    retained = []
                    for (j, i, k), (x, y, t) in zip(cells, points, strict=True):
                        if i != k or i != t:
                            raise ValueError("mismatched cell labels in coupling experiment")
                        retained.append([scaled(x), scaled(y), j, i])
                    runs.append(retained)
                blocks.append([b, cutoff, n, *(counts[f] - before[f] for f in fields), runs])
    if blocks != expected:
        raise ValueError("B.2 subcounts or retained endpoints differ from the Lean input")
    print("B.2 matches 27 blocks, 324 trials and all 249 retained intervals.", flush=True)


def reproduce_v():
    """Optional independent replay of the archived finite checks for V, Appendix B."""
    import runpy
    from fractions import Fraction

    if not __debug__:
        raise ValueError("the Appendix B script requires Python assertions")
    source = REPO / "src/retry.py"
    data = REPO / "data/retry.json"
    if sha(source.read_bytes()) != "de43d6028b8da811f3f5777a4fda720e55081f3d49e74afa70026d3117001f4d":
        raise ValueError(f"unexpected audit script: {source}")
    if sha(data.read_bytes()) != "346804cd0f07e18f7092ebdc25a9d770b41f0d3a6369f7f2187eeedef27de7cf":
        raise ValueError(f"unexpected audit data: {data}")
    checks = runpy.run_path(str(source))
    result = checks["audit"]()
    if result != json.loads(data.read_bytes()):
        raise ValueError("retry.py does not match data/retry.json")
    # The twelve additional cases in the paper were reported separately.
    # Recheck each with the exact rational renewal calculation. Its assertions
    # test unbiasedness, the variance identity, and both bounds for M > 3h.
    half = Fraction(1, 2)
    for h in range(2, 6):
        for j in range(1, 4):
            var, _ = checks["exact_run"]([(1, 0, half), (h, 1, half)], 3*h+j)
            if (h, j) == (2, 1) and var != Fraction(107, 1920):
                raise ValueError("unexpected variance for h=2, M=7")
    print("V Appendix B matches retry.json and all 12 correlated examples.", flush=True)


def libraries(mathlib):
    """Use only the revisions in the committed lock, never a local project build."""
    packages = json.loads((HERE / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]
    dirs = []
    for dep in packages:
        name = dep["name"]
        if name == "mathlib":
            p = mathlib
        else:
            p = mathlib / ".lake/packages" / name
            if not p.is_dir():
                p = mathlib.parent / name
        if not (p / ".git").exists():
            raise ValueError(f"missing checkout {p}. Run lake exe cache get first.")
        rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=p, encoding="utf-8").strip()
        if rev != dep["rev"]:
            raise ValueError(f"{name} at {rev}, expected {dep['rev']}")
        lib = p / ".lake/build/lib/lean"
        if lib.is_dir():
            dirs.append(str(lib))
    if not (mathlib / ".lake/build/lib/lean/Mathlib").is_dir():
        raise ValueError("missing mathlib objects. Run lake exe cache get first.")
    return dirs


def sources(papers, full):
    paths = {"FirstBatch": HERE / "FirstBatch.lean"}
    for file in (HERE / "FirstBatch").rglob("*.lean"):
        paths[".".join(file.relative_to(HERE).with_suffix("").parts)] = file
    original = {}
    for src in OLD:
        manifest = src.parents[1] if src == OLD[0] else src.parent
        sums = (manifest / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
        sums = {f: h for h, f in (line.split("  ", 1) for line in sums if line)}
        for file in src.glob("*.lean"):
            if file.stem in paths:
                raise ValueError(f"ambiguous module {file.stem}")
            paths[file.stem] = file
            original[file] = sums[file.relative_to(manifest).as_posix()]
    roots = ["FirstBatch"] if full else ["FirstBatch." + p for p in papers]
    todo, graph, data = roots.copy(), {}, {}
    while todo:
        name = todo.pop()
        if name in graph:
            continue
        f = paths[name]
        data[name] = f.read_bytes()
        if f in original and sha(data[name]) != original[f]:
            raise ValueError(f"original source changed: {f}")
        s = data[name].decode("utf-8-sig")
        hit = BLOCKED.search(s)
        if hit:
            raise ValueError(f"{f}: forbidden {hit[0]}")
        graph[name] = set()
        for imp in IMPORT.findall(s):
            if imp in paths:
                graph[name].add(imp)
                todo.append(imp)
            elif imp.split(".")[0] not in {"Mathlib", "Std", "Init", "Lean"}:
                raise ValueError(f"{f}: unknown import {imp}")
    missing = [m for m in paths if m not in graph and any(
        m == "FirstBatch." + p or m.startswith("FirstBatch." + p + ".") for p in papers)]
    if full:
        missing = [m for m in paths if m not in graph and m.startswith("FirstBatch.")]
    if missing:
        raise ValueError(f"not reachable from selected entries: {sorted(missing)}")
    return roots, graph, data, paths


# Starting page and numbered heading from each PDF, using the revised IV.
# Check exact entries so a substitution cannot be hidden by an unchanged count.
NUMBERED = {
    "I": {
        "4 定理 3", "4 命题 4", "4 引理 5", "4 引理 6", "5 引理 7", "5 引理 8",
        "6 推论 9", "6 引理 10", "7 引理 11", "7 引理 12", "7 引理 13", "8 引理 14",
        "9 引理 15", "11 推论 17",
    },
    "II": {
        "2 定理 1", "3 引理 2", "4 引理 3", "6 推论 4", "6 命题 5",
    },
    "III": {
        "3 定理 1", "4 命题 2", "5 引理 3", "7 推论 4", "8 命题 5", "8 命题 6",
        "9 定理 7",
    },
    "IV": {
        "2 定理 1.1", "3 定理 1.2", "5 命题 2.1", "5 引理 2.2", "6 引理 2.3", "6 引理 2.4",
        "8 引理 3.1", "9 引理 3.2", "11 引理 3.3", "13 命题 4.1", "17 命题 5.1", "17 引理 5.2",
        "19 引理 5.3", "20 引理 5.4", "21 引理 5.5", "22 引理 5.6", "27 引理 7.1",
    },
    "V": {
        "3 定理 2.1", "3 定理 2.2", "4 引理 3.1", "4 引理 3.2", "5 命题 3.1", "5 推论 3.1",
        "6 命题 3.2", "7 引理 4.1", "9 引理 5.1", "12 引理 6.1", "12 引理 6.2", "16 定理 8.1",
    },
    "VI": {
        "7 命题 3.5", "8 引理 4.1", "8 定理 4.2", "9 推论 4.4", "9 定理 4.5", "10 引理 4.6",
        "10 引理 4.7", "11 定理 5.2", "12 推论 5.3", "13 命题 5.4", "14 定理 6.1", "14 定理 6.2",
        "15 定理 6.5", "16 推论 6.7", "17 推论 6.8", "18 定理 7.2", "19 定理 7.3", "19 推论 7.4",
        "20 推论 7.5", "22 定理 A.1", "23 命题 A.2", "25 引理 C.1",
    },
}
INDEX = "FirstBatch/Index.md"


def statements(papers, graph, paths):
    """Resolve Markdown links and pass the expected owners to the kernel audit."""
    owners = {paths[m].resolve(): m for m in graph}
    registered = {p: set() for p in papers}
    index = HERE / INDEX
    entries = set()
    numbered = True
    for line in index.read_text(encoding="utf-8").splitlines():
        if line == "## 其他核对点":
            numbered = False
        if not line.startswith("| "):
            continue
        paper, page, label, links = (v.strip() for v in line.split("|")[1:-1])
        if paper not in papers:
            continue
        if not page.isdigit() or int(page) < 1:
            raise ValueError(f"invalid page in {line}")
        if numbered:
            heading = f"{page} {label}"
            if heading in registered[paper]:
                raise ValueError(f"duplicate numbered statement: {paper} {label}")
            registered[paper].add(heading)
        for link in links.split("<br>"):
            hit = re.fullmatch(r"\[`([\w.]+)`\]\(([^\s()]+\.lean)\)", link)
            if not hit:
                raise ValueError(f"invalid declaration link: {link}")
            name, target = hit.groups()
            owner = owners.get((index.parent / target).resolve())
            if owner is None:
                raise ValueError(f"unreachable declaration: {link}")
            entries.add((owner, name))
    for p, rows in registered.items():
        if rows != NUMBERED[p]:
            raise ValueError(f"{p}: missing headings {sorted(NUMBERED[p] - rows)}, "
                             f"unexpected headings {sorted(rows - NUMBERED[p])}")
    return sorted(entries), sum(map(len, registered.values()))


def fingerprint(data):
    """A stable identifier for the exact source closure, toolchain and replay code."""
    inputs = dict(data)
    for filename in ("lean-toolchain", "lake-manifest.json", "lakefile.lean", "verify.py", "audit.lean.in", INDEX):
        inputs[filename] = (HERE / filename).read_bytes()
    return sha("".join(f"{sha(inputs[key])}  {key}\n" for key in sorted(inputs)).encode())


def run_lean(lean, wd, env, *cmd):
    r = subprocess.run([lean, *cmd], cwd=wd, env=env, capture_output=True, encoding="utf-8")
    out = r.stdout + r.stderr
    if r.returncode or re.search(r"PANIC|sorryAx|declaration uses|error:", out):
        raise RuntimeError(f"{cmd} (exit {r.returncode})\n{out[:12000]}")
    for deps in re.findall(r"depends on axioms: \[([^\]]+)\]", out):
        other = set(deps.split(", ")) - ALLOWED
        if other:
            raise RuntimeError(f"{cmd}: unexpected axioms {other}")
    return out


def compile_all(lean, wd, env, graph, data, workers):
    def build(name):
        p = Path(*name.split(".")).with_suffix(".lean")
        out = p.with_suffix(".olean")
        (wd / p.parent).mkdir(exist_ok=True, parents=True)
        (wd / p).write_bytes(data[name])
        log = run_lean(lean, wd, env, "-o", str(out), str(p))
        if not (wd / out).is_file():
            raise RuntimeError(f"no object for {name}")
        return log

    # Compute remaining critical path lengths to start long dependency chains early.
    order = list(TopologicalSorter(graph).static_order())
    priority = {m: 0 for m in graph}
    for m in reversed(order):
        for d in graph[m]:
            priority[d] = max(priority[d], priority[m] + 1)
    queue = TopologicalSorter(graph)
    queue.prepare()
    running, ready, count, warnings = {}, [], 0, 0
    with jobs.ThreadPoolExecutor(max_workers=workers) as pool:
        while queue.is_active():
            ready.extend(queue.get_ready())
            ready.sort(key=lambda m: (priority[m], m))
            while ready and len(running) < workers:
                m = ready.pop()
                running[pool.submit(build, m)] = m
            done, _ = jobs.wait(running, return_when=jobs.FIRST_COMPLETED)
            for job in done:
                name = running.pop(job)
                log = job.result()
                if "warning:" in log:
                    warnings += log.count("warning:")
                    print(log, flush=True)
                count += 1
                print(f"[{count}/{len(graph)}] {name}", flush=True)
                queue.done(name)
    return warnings


def replay(lean, wd, env, roots, graph, entries):
    template = (HERE / "audit.lean.in").read_text(encoding="utf-8")
    src = template.replace("-- INSERT IMPORTS", "\n".join("import " + m for m in roots))
    src = src.replace("MODULES", "#" + json.dumps(sorted(graph)))
    expected = [f"({json.dumps(m)}, {json.dumps(n, ensure_ascii=False)})" for m, n in entries]
    src = src.replace("INDEXED_PAIRS", "#[" + ",\n    ".join(expected) + "]")
    (wd / "Audit.lean").write_bytes(src.encode("utf-8"))
    print("Checking axiom closure and replaying all local declarations ...", flush=True)
    report = json.loads(run_lean(lean, wd, env, "Audit.lean"))
    if not (report["modules"] == len(graph) and report["kernel_replayed"] >= report["theorems"] > 0
            and report["indexed_theorems"] == len(entries) and set(report["axioms"]) <= ALLOWED):
        raise ValueError(report)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--paper", nargs="+", choices=list(PAPERS), help="default: the complete entry")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--mathlib", type=Path, default=HERE / ".lake/packages/mathlib")
    parser.add_argument("--jobs", type=int, default=2, help="simultaneous Lean processes")
    parser.add_argument("--revised-iv", type=Path, metavar="PDF",
                        help="also check the author's 2026-12-29 revision of IV (local file)")
    parser.add_argument("--reproduce-iv", action="store_true",
                        help="also compare B.1 and B.2 data with the archived Python scripts")
    parser.add_argument("--reproduce-v", action="store_true",
                        help="also replay the archived Appendix B checks for paper V")
    args = parser.parse_args()
    if args.reproduce_v and args.paper and "V" not in args.paper:
        parser.error("--reproduce-v requires a selection that includes V")
    if args.reproduce_iv and args.paper and "IV" not in args.paper:
        parser.error("--reproduce-iv requires a selection that includes IV")
    if args.revised_iv is not None:
        args.revised_iv = args.revised_iv.resolve()
        if args.paper and "IV" not in args.paper:
            parser.error("--revised-iv requires a selection that includes IV")
    if args.jobs < 1:
        parser.error("positive --jobs required")
    os.chdir(HERE)
    papers = args.paper or list(PAPERS)
    check_pdfs(papers, args.revised_iv)
    roots, graph, data, paths = sources(papers, args.paper is None)
    entries, numbered = statements(papers, graph, paths)
    if args.reproduce_iv:
        reproduce_iv(data)
    if args.reproduce_v:
        reproduce_v()
    digest = fingerprint(data)
    print(f"Checking {len(graph)} modules. Input SHA-256 {digest}", flush=True)
    lean = shutil.which(args.lean)
    if not lean:
        raise ValueError(f"Lean executable not found: {args.lean}")
    lean = os.path.abspath(lean)
    libs = libraries(args.mathlib.resolve())
    env = {k: v for k, v in os.environ.items()
           if not k.upper().startswith(("LEAN_", "LAKE_"))}
    env["LEAN_NUM_THREADS"] = "2"
    version = run_lean(lean, HERE, env, "--version").strip()
    if "version 4.19.0," not in version:
        raise RuntimeError(version)
    print(version, flush=True)
    (HERE / ".lake").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=HERE / ".lake", prefix="check-") as td:
        wd = Path(td)
        env["LEAN_PATH"] = os.pathsep.join([td, *libs])
        warnings = compile_all(lean, wd, env, graph, data, args.jobs)
        report = replay(lean, wd, env, roots, graph, entries)
        report.update(roots=roots, warnings=warnings, input_sha256=digest, numbered_statements=numbered,
                      inherited_modules=sum(not m.startswith("FirstBatch") for m in graph))
        # Repeat the inventory as well as the content check to catch added or removed modules.
        check_pdfs(papers, args.revised_iv)
        _, final_graph, final_data, _ = sources(papers, args.paper is None)
        if graph != final_graph or digest != fingerprint(final_data):
            print("Results for initial snapshot only:", report, flush=True)
            raise ValueError("source files changed during verification")
        if args.reproduce_iv:
            report["iv_samples_reproduced"] = True
        if args.reproduce_v:
            report["v_examples_reproduced"] = True
        if args.revised_iv is not None:
            report["revised_iv_sha256"] = REVISED_IV
        print(json.dumps(report, indent=2, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
