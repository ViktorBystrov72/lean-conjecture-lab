"""Recreate the local hints for the Lean proof from the small search plans.

No generated hint is accepted on the authority of this program. Every successful
build must construct proof terms for the corresponding claims in Lean.
"""

import argparse
from concurrent.futures import ProcessPoolExecutor
from filecmp import cmp
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from assemble import assemble
import leaf
import obstruction
import seeds

HERE = Path(__file__).resolve().parent


def jobs(plan):
    result = {}
    for mask, settings in json.loads((HERE / "masks.json").read_text()).items():
        result["Mask" + mask] = ("mask", mask, settings)
    for seed in seeds.recipes():
        result[seed] = ("seed", seed)
    for indices, recipe, parent, sparse in plan:
        key = leaf.name(*recipe[:2])
        if key in result:
            raise ValueError(f"duplicate job {key}")
        result[key] = ("leaf", indices, recipe, parent, sparse)
    return result


def generate(task):
    search, work, entry = task
    kind, *args = entry
    if kind == "mask":
        mask, (start, size, early, final, tol) = args
        trace = work / (mask + ".trace")
        env = dict(os.environ, SMALL=tol, OUT=str(trace))
        command = [search, mask, *map(str, (start, size, early, final))]
        proc = subprocess.run(command, env=env, text=True, stdout=subprocess.PIPE, check=True)
        if proc.stdout.split()[3] == "-1":
            raise ValueError(f"mask {mask} still has live cells")
        obstruction.emit(int(mask, 16), trace, size=size, sparse=size == 256 and mask != "1ffbeb",
                         directory=work, certs=work)
        trace.unlink()
    elif kind == "seed":
        seeds.make(args[0], search, output=work, certs=work)
    else:
        indices, recipe, parent, sparse = args
        leaf.run(recipe, search, output=work, seed=parent, sparse=sparse,
                 extra=indices[1:], certs=work)


def install(work, check, rewrite):
    files = [(p, leaf.OUTPUT / p.name) for p in work.glob("*.lean")]
    if (work.parent / "AllClasses.lean").exists():
        files.append((work.parent / "AllClasses.lean", leaf.OUTPUT.parent / "AllClasses.lean"))
    files.extend((p, leaf.CERTS / p.name) for p in work.glob("*.p18"))
    changed = [(p, dst) for p, dst in files if not dst.is_file() or not cmp(p, dst, shallow=False)]
    refused = [dst for _, dst in changed if check or (dst.suffix == ".lean" and not rewrite)]
    if refused:
        for dst in refused:
            print("Difference", dst.relative_to(leaf.ROOT))
        raise SystemExit("Generated data differ. Inspect before using --rewrite-lean.")
    for p, dst in changed:
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(p, dst)
    print(f"Compared {len(files)} files, updated {len(changed)}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="*", help="optional subset such as Maskfff00 or Leaf53_0")
    parser.add_argument("--jobs", type=int, default=1, help="number of concurrent searches")
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--check", action="store_true", help="compare every byte without writing")
    action.add_argument("--rewrite-lean", action="store_true",
                        help="also replace generated Lean source files")
    opts = parser.parse_args()
    if opts.jobs < 1:
        parser.error("expected a positive job count")
    if not __debug__:
        parser.error("run without Python optimization to keep all assertions")
    plan = json.loads((HERE / "plan.json").read_text())
    all_jobs = jobs(plan)
    if opts.modules:
        missing = set(opts.modules).difference(all_jobs)
        if missing:
            parser.error(f"unknown modules {sorted(missing)}")
    for key in ("SEED_IN", "VERBOSE", "BOXES", "OUT", "SMALL"):
        os.environ.pop(key, None)
    with TemporaryDirectory() as tmp:
        work = Path(tmp) / "Verified"
        work.mkdir()
        search = Path(tmp) / "search"
        subprocess.run([os.environ.get("CXX", "c++"), "-O3", "-std=c++20",
                        HERE / "search.cpp", "-o", search], check=True)
        entries = [all_jobs[k] for k in dict.fromkeys(opts.modules or all_jobs)]
        tasks = [(search, work, entry) for entry in entries]
        if opts.jobs == 1:
            for task in tasks:
                generate(task)
        else:
            with ProcessPoolExecutor(opts.jobs) as pool:
                list(pool.map(generate, tasks))
        if not opts.modules:
            assemble(plan, work)
        install(work, opts.check, opts.rewrite_lean)


if __name__ == "__main__":
    main()
