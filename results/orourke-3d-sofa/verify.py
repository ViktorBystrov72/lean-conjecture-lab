"""Build and replay the distant-turn proofs using the pinned Lean toolchain."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MODULE = "ConjectureLab.Orourke.Distant"
THEOREM = "OrourkeSofa.Remote.Distant.distant_turns"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CHECKERS = {
    "leanchecker": ["--from-export"],
    "leanchecker-paranoid": ["--from-export"],
    "lean4lean": ["--import"],
    "nanoda_bin": [],
    "con-leche": [],
    "con-ron": [],
}


def audit():
    """Match each requested axiom report by name, even when it spans lines."""
    source = HERE / "Audit.lean"
    names = re.findall(r"^#print axioms (\S+)$", source.read_text(), re.MULTILINE)
    if THEOREM not in names or len(set(names)) != len(names):
        raise ValueError("Missing main theorem or duplicate audit entry")
    output = subprocess.check_output(
        ["lake", "env", "lean", "-DwarningAsError=true", source],
        cwd=ROOT, text=True,
    )
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output)
    checked = re.findall(r"'([^']+)' does not depend on any axioms", output)
    for name, axioms in reports:
        extra = {item.strip() for item in axioms.split(",")} - AXIOMS
        if extra:
            raise ValueError(f"Unexpected axioms for {name}: {sorted(extra)}")
        checked.append(name)
    if sorted(checked) != sorted(names):
        raise ValueError("The requested declarations and Lean reports differ")
    print(f"Checked {len(names)} axiom reports.", flush=True)
    return names


def replay(folder, names, checkers):
    """Send exactly the same proof export to every selected checker."""
    lean = Path(subprocess.check_output(
        ["lean", "--print-prefix"], cwd=ROOT, text=True,
    ).strip()) / "bin"
    export = folder / "orourke.ndjson"
    with export.open("xb") as out:
        subprocess.run(
            ["lake", "env", "leanexport", MODULE, "--", *names],
            cwd=ROOT, stdout=out, check=True,
        )
    digest = hashlib.sha256()
    with export.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    print(f"Export SHA-256 {digest.hexdigest()}", flush=True)
    for checker in checkers:
        arg = export
        if checker == "nanoda_bin":
            arg = folder / "nanoda.json"
            arg.write_text(json.dumps({
                "use_stdin": False, "export_file_path": str(export),
                "permitted_axioms": sorted(AXIOMS), "unpermitted_axiom_hard_error": True,
                "num_threads": 2, "nat_extension": True, "string_extension": True,
            }))
        subprocess.run([lean / checker, *CHECKERS[checker], arg], cwd=folder, check=True)
        print(f"Accepted by {checker}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-checkers", action="store_true",
                        help="also use the five other replay programs in Lean 4.36.0")
    parser.add_argument("--output", type=Path,
                        help="new directory for keeping the proof export")
    args = parser.parse_args()
    subprocess.run(["lake", "build", MODULE], cwd=ROOT, check=True)
    names = audit()
    checkers = CHECKERS if args.all_checkers else ["leanchecker"]
    if args.output:
        directory = args.output.resolve()
        directory.mkdir()
        replay(directory, names, checkers)
    else:
        with tempfile.TemporaryDirectory(prefix="orourke-") as temp:
            replay(Path(temp), names, checkers)


if __name__ == "__main__":
    main()
