"""Audit the upper bounds, passage criteria and limits in one Lean export."""

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
MODULES = ("SectionSpan", "RemoteLayers", "RemoteSlices", "RemoteBands",
           "RemoteExposure", "RemoteProfile", "RemoteSeparation",
           "RemoteTransfer", "RemoteCompression", "RemoteContactSquare",
           "RemotePoseLift", "RemoteAxisTurns", "RemoteInterior",
           "RemoteHalfTurns", "RemoteClosedTransfer", "RemoteSwitchPath",
           "RemoteRigidTube", "RemoteMargins", "RemoteRightLimit",
           "RemoteFaceTransfer", "RemoteUnitContacts", "RemoteCompactFamily",
           "RemoteClamp", "RemoteRelaxScale", "RemoteLeftLimit", "RemoteGrow",
           "RemoteTiedEndpoint", "RemoteLocalTorque", "RemoteFrontier",
           "RemoteReserve", "RemoteUniversalBox", "RemotePadded", "RemoteAnyGrid",
           "RemoteWallTests", "RemoteSignedCells", "RemoteRationalCells",
           "RemoteGapCount", "RemoteInverse", "RemoteOneSided",
           "RemoteGapRefinement", "RemoteRateTable", "RemoteLookup",
           "RemoteModulus", "RemoteSchedule", "RemoteSnapshot", "RemoteTimeMesh",
           "RemotePoseSamples", "RemoteTimedCode", "RemoteTimedPassage",
           "RemoteTimedCarve", "RemoteSafeCore", "RemoteShave",
           "RemoteVolumeSets", "RemoteSaturation", "RemoteProtectedSubset",
           "RemotePoseClass", "RemoteContainers", "RemoteClassMax",
           "RemoteTimedRefine", "RemoteTimedLimit", "RemoteTimedBox",
           "RemoteExterior", "RemoteShell", "RemoteReconstruct",
           "RemoteShellVolume", "RemoteOctants", "RemoteVisibility",
           "RemoteOneBend", "RemoteLineSections", "RemoteRayCut",
           "RemoteRaySum", "RemoteShellMetric", "RemoteShellError",
           "RemoteFaceDiagonals", "RemoteWedges", "RemoteMaxWedge",
           "RemoteDivisor", "RemoteGapDivisor", "RemoteMixed",
           "RemoteFiveLines", "RemoteFourLines", "RemoteViews", "RemoteViewRecovery",
           "RemoteAxes", "RemoteTwoLines",
           "RemoteFaceMetric", "RemoteFaceError",
           "RemoteBoxSum", "RemoteBoxCut", "RemoteBoxGrid", "RemoteBrunn",
           "RemoteBallFill", "RemoteBallSlope",
           "RemoteParallel",
           "RemotePlaneSum",
           "RemoteWing", "RemoteRail", "RemoteRailWalls", "RemoteRailBall",
           "RemoteRailFrame", "RemoteRailPath", "RemoteRailMirror",
           "RemoteRailBody", "RemoteRailMaterial", "RemoteRailTravel",
           "RemoteMarkVolume", "RemoteSharpDiameter",
           "RemoteLayerPair",
           "RemotePinch",
           "RemoteSolid",
           "RemoteSolidPass",
           "RemoteTubeChord", "RemoteLevelCost", "RemoteLevelPath")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def run(folder):
    # Private modules take precedence over any previous manual compilations.
    os.environ["LEAN_PATH"] = os.pathsep.join((str(folder), os.environ["LEAN_PATH"]))
    names = []
    for module in MODULES:
        src = HERE / f"{module}.lean"
        text = src.read_text(encoding="utf8")
        namespace, = re.findall(r"^namespace (\S+)$", text, re.M)
        requests = re.findall(r"^#print axioms (\S+)$", text, re.M)
        # Each file uses one namespace and unqualified, top-level names.
        # Private helper proofs are checked through the declarations using them.
        public = re.findall(
            r"^(?:@\[[^\n]+\]\s+)?(?:protected )?(?:theorem|lemma) (\S+)", text, re.M
        )
        if sorted(public) != sorted(requests):
            raise ValueError(f"Public declarations differ from axiom requests in {module}")
        expected = {f"{namespace}.{name}" for name in requests}
        if not expected or len(expected) != len(requests):
            raise ValueError(f"Missing or duplicate audit entry in {module}")
        result = subprocess.run(
            ["lean", "-DwarningAsError=true", "-R", HERE, "-o",
             folder / f"{module}.olean", src],
            stdout=subprocess.PIPE, text=True, cwd=ROOT,
        )
        if result.returncode:
            print(result.stdout, file=sys.stderr)
            result.check_returncode()
        reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", result.stdout)
        found = re.findall(r"'([^']+)' does not depend on any axioms", result.stdout)
        for decl, axioms in reports:
            extra = {a.strip() for a in axioms.split(",")} - AXIOMS
            if extra:
                raise ValueError(f"Unexpected axioms for {decl}: {sorted(extra)}")
            found.append(decl)
        if sorted(found) != sorted(expected):
            raise ValueError(f"Axiom reports differ from requests in {module}")
        print(f"{module} checked {len(found)} declarations.", flush=True)
        names.extend(sorted(found))

    combined = folder / "UpperLemmas.lean"
    combined.write_text("".join(f"import {mod}\n" for mod in MODULES), encoding="utf8")
    subprocess.run(["lean", "-DwarningAsError=true", "-R", folder, "-o",
                    combined.with_suffix(".olean"), combined], cwd=ROOT, check=True)
    export = folder / "sections.ndjson"
    with export.open("xb") as out:
        subprocess.run(["leanexport", combined.stem, "--", *names],
                       cwd=ROOT, stdout=out, check=True)
    for tool, option in [("leanchecker", "--from-export"), ("lean4lean", "--import")]:
        subprocess.run([tool, option, export], cwd=folder, check=True)
        print(f"{tool} accepted the export of {len(names)} declarations.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--skip-build", action="store_true",
                        help="use the already built Mathlib and ConjectureLab imports")
    parser.add_argument("--in-lake", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    if not args.in_lake:
        if not args.skip_build:
            imports = set()
            for mod in MODULES:
                text = (HERE / f"{mod}.lean").read_text(encoding="utf8")
                imports.update(re.findall(r"^import ((?:Mathlib|ConjectureLab)\.\S+)$", text, re.M))
            subprocess.run(["lake", "build", *sorted(imports)], cwd=ROOT, check=True)
        subprocess.run(["lake", "env", sys.executable, Path(__file__).resolve(), "--in-lake"],
                       cwd=ROOT, check=True)
        return
    with tempfile.TemporaryDirectory(prefix="sofa-sections-") as tmp:
        run(Path(tmp).resolve())


if __name__ == "__main__":
    main()
