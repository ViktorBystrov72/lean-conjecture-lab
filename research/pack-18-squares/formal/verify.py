"""Build and audit the exact packing theorem with bounded parallelism."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse
import os
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
THEOREM = "ConjectureLab.SquarePacking18"
VERIFIED = "ConjectureLab.Pack18.Verified."
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def dependencies():
    """The local imports of the public theorem, in topological order."""
    graph = {}
    pattern = re.compile(r"^(?:public )?(?:meta )?import (ConjectureLab[.\w]+)", re.M)

    def visit(module):
        if module not in graph:
            source = ROOT.joinpath(*module.split(".")).with_suffix(".lean")
            imports = list(dict.fromkeys(pattern.findall(source.read_text())))
            for name in imports:
                visit(name)
            graph[module] = imports

    visit(THEOREM)
    return graph


def run(args, **opts):
    return subprocess.run(args, check=True, cwd=ROOT, text=True, **opts)


def build(module):
    print(f"Building {module}", flush=True)
    run(["lake", "build", module])


def check_inputs(graph):
    """Report missing data before starting the expensive grid computations."""
    paths = []
    for module in graph:
        if module.startswith(VERIFIED) and not module.startswith(VERIFIED + "Class"):
            source = ROOT.joinpath(*module.split(".")).with_suffix(".lean")
            names = re.findall(r'"([^"]+\.p18)"', source.read_text())
            if len(names) != 1:
                raise SystemExit(f"Expected one trace in {source.name}")
            paths.append(ROOT / names[0])
    missing = [p for p in paths if not p.is_file() or not p.stat().st_size]
    if missing:
        raise SystemExit(f"{len(missing)} missing or empty traces, including {missing[0].name}. "
                         "First run prepare.py or omit --prepared.")
    print(f"Found {len(paths)} traces for {len(graph)} local modules.", flush=True)


def build_all(jobs, graph):
    # The shared grids and the reusable row bounds must be ready before any
    # of the per-region processes start. Each large certificate is its own target.
    trace_modules = [m for m in graph if m.startswith(VERIFIED) and
                     not m.startswith(VERIFIED + "Class")]
    common = {m for n in trace_modules for m in graph[n] if not m.startswith(VERIFIED)}
    common.update(["ConjectureLab.Pack18.Coordinates", "ConjectureLab.Pack18.Complete"])
    run(["lake", "build", *sorted(common)])
    for seed in trace_modules:
        if seed.startswith(VERIFIED + "Seed"):
            build(seed)
    remaining = [m for m in trace_modules if not m.startswith(VERIFIED + "Seed")]
    with ThreadPoolExecutor(jobs) as pool:
        list(pool.map(build, remaining))
    build(THEOREM)


def axioms():
    report = run(["lake", "env", "lean", str(HERE / "Audit.lean")], stdout=subprocess.PIPE).stdout
    print(report, end="")
    expected = (HERE / "Audit.lean").read_text().count("#print axioms ")
    checked = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", report)
    if len(checked) != expected:
        raise SystemExit("Incomplete axiom report")
    for declaration, text in checked:
        extra = set(a.strip() for a in text.split(",")) - ALLOWED
        if extra:
            raise SystemExit(f"Unexpected axioms of {declaration}: {sorted(extra)}")


def replay(modules, jobs):
    path = run(["lake", "env", "printenv", "LEAN_PATH"], stdout=subprocess.PIPE).stdout.strip()
    env = dict(os.environ, LEAN_PATH=path, LEAN_NUM_THREADS="1")

    def check(module):
        result = subprocess.run(["leanchecker", "-v", module], env=env, cwd=ROOT,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        if f"replaying {module}" not in result.stdout.splitlines():
            raise SystemExit(f"Missing replay of {module}")

    with ThreadPoolExecutor(jobs) as pool:
        list(pool.map(check, modules))
    print(f"Kernel replay completed for {len(modules)} " +
          ("module." if len(modules) == 1 else "modules."))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1, help="parallel certificate checks")
    parser.add_argument("--prepared", action="store_true", help="use existing local .p18 files")
    parser.add_argument("--replay-all", action="store_true",
                        help="replay every local dependency individually with leanchecker")
    opts = parser.parse_args()
    if opts.jobs < 1:
        parser.error("expected a positive job count")
    os.environ["LEAN_NUM_THREADS"] = "1"
    if not opts.prepared:
        run([sys.executable, "-B", str(HERE / "prepare.py"), "--jobs", str(opts.jobs)])
    graph = dependencies()
    check_inputs(graph)
    build_all(opts.jobs, graph)
    axioms()
    replay(list(graph) if opts.replay_all else [THEOREM], opts.jobs)


if __name__ == "__main__":
    main()
