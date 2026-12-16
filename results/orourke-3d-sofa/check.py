"""Reproduce the connected-sofa certificate offline (Python 3 and C++17)."""

import argparse
from dataclasses import dataclass
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from typing import Optional

HERE = Path(__file__).resolve().parent


@dataclass(frozen=True)
class Certificate:
    motion: str
    motion_sha: str
    subdivisions: int
    clause_sha: str
    grid: int
    cells: int
    controls: bool
    longitudinal: Optional[int] = None
    components: int = 1
    largest: Optional[int] = None
    generator: str = "constraints.py"
    hull_total: Optional[int] = None


CASES = {
    "seed": Certificate("motion.txt", "3d0dc1d294354dbf950fcdf711bfbdedbff7805834f22b3c051bd75f7a48688c",
             128, "9eec5982d17bd607207907c610ef3b309c6b2f672b33f108728aeb3d5fcec17f",
             4096, 129297652365, False),
    "record": Certificate("variational/rotation-second-motion.txt",
               "7dc3b2b36d32bbe8a0133ad75a4a89029b709c2efecb84968b15d9dd6a7261cc",
               128, "79ceab96aad5e63f7febdbbaf710dd91c43f7ae4b9d3fc4e83b885a021fba58e",
               8192, 16602628829652, True, longitudinal=131072,
               components=3, largest=16602628829650),
    "rotation-refined": Certificate("variational/rotation-refined-motion.txt",
               "762dedf56f1f2652a0b49f1fb67c0c9919c46265ea180479e5468208e03a727f",
               128, "9132a8a82f8270b161cbdfcdbec5111176243e94e85424a88f4c444d646cbc8a",
               8192, 1037498191891, True),
    "planar-axis": Certificate("variational/planar-axis-motion.txt",
               "27583d03e30c655e7a2c797ab5bf93292033653d178b3d80371e3a5e3a2b4c15",
               64, "750ee964f9e7d9d71fa64c5be3a2a23451097b99a92c80f10d38883987b70bb1",
               4096, 2074531935055, False, longitudinal=65536,
               components=2, largest=2074531935054, generator="variational/planar_axis.py"),
    "planar-axis-refined": Certificate("variational/planar-axis-refined-motion.txt",
               "2fed31d2593c2d84ac778ecc6b7d5c28a8c367b5c25748ae4ff05461a5d4eff3",
               64, "4c0bebc6d25c52239f10d443d9a79141cb26cc91bd38d2fd67ec1bb3a877f957",
               4096, 2074743629296, False, longitudinal=65536,
               generator="variational/planar_axis.py"),
    "planar-axis-fine": Certificate("variational/planar-axis-refined-motion.txt",
               "2fed31d2593c2d84ac778ecc6b7d5c28a8c367b5c25748ae4ff05461a5d4eff3",
               128, "5174d7892688fbe88353db01097c617d5bb36875ec45c11daa6c98dae4733c98",
               8192, 16604014613769, False, longitudinal=131072,
               generator="variational/planar_axis.py"),
    "planar-axis-hull": Certificate("variational/planar-axis-refined-motion.txt",
               "2fed31d2593c2d84ac778ecc6b7d5c28a8c367b5c25748ae4ff05461a5d4eff3",
               64, "6f5581bdb2cb796c5b878c601740d90aca8091e3d6a9ddc2bc82e9615c1aaeae",
               4096, 1037356287327, False, longitudinal=32768, largest=2075856142432,
               generator="variational/planar_axis.py", hull_total=2075856142432),
    "planar-axis-hull-fine": Certificate("variational/planar-axis-refined-motion.txt",
               "2fed31d2593c2d84ac778ecc6b7d5c28a8c367b5c25748ae4ff05461a5d4eff3",
               128, "32bc59b45b252e77a8e34b49c9f9bd622c1cd787591509bdb9aa1812a374ed1b",
               4096, 1037382544632, False, longitudinal=32768, largest=2075908025784,
               generator="variational/planar_axis.py", hull_total=2075908025784),
    "safe-support": Certificate("variational/safe-support-motion.txt",
               "5d961a4762db637da3c4eeb6b67c0c9919c46265ea180479e5468208e03a727f",
               128, "1e76fef46b910f16530426f293a50eae93add7f7d08c0f93afdc6e6114d1c6d4",
               8192, 1037470204495, True),
    "previous-record": Certificate("variational/support-motion.txt",
               "dc9d2d8cdb7fa80eca53f899cedb04ebf07e21b3214dd37aff788e8b0c1e68d2",
               128, "0a44e39d2950d463848111825343909d12fdbf7f5337cc4b0a7264a6c8d8b91e",
               8192, 1037455734298, True),
    "time-refined": Certificate("variational/support-motion.txt",
                     "dc9d2d8cdb7fa80eca53f899cedb04ebf07e21b3214dd37aff788e8b0c1e68d2",
                     512, "38c40013391bafd4079714e3bfabaf545b33ec4ad7652570d832adc1cc197cd4",
                     8192, 1037314178446, False),
    "support": Certificate("variational/support-motion.txt",
                "dc9d2d8cdb7fa80eca53f899cedb04ebf07e21b3214dd37aff788e8b0c1e68d2",
                128, "9fa14ddf9f4ef5b31b5b3e934260e79136a6587d6a98f2f1376d79836f73f710",
                4096, 129551454171, False),
}


def check_hash(path, expected):
    if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
        raise ValueError(f"unexpected SHA-256 for {path.name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--both", action="store_true",
                        help="repeat the full count with the independent 3D octree")
    parser.add_argument("--case", choices=CASES, default="seed",
                        help="choose the motion and certificate to reproduce")
    options = parser.parse_args()
    case = CASES[options.case]
    check_hash(HERE / case.motion, case.motion_sha)
    longitudinal = case.longitudinal if case.longitudinal is not None else case.grid
    largest = case.largest if case.largest is not None else case.cells
    denominator = case.grid**2 * longitudinal
    if case.hull_total is not None:
        denominator *= 2
    expected = {"cells": str(case.cells), "components": str(case.components),
                "largest": str(largest), "volume": f"{largest}/{denominator}"}
    if case.hull_total is not None:
        expected["total"] = str(case.hull_total)
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        clauses = directory / "clauses.txt"
        generator = [sys.executable, HERE / case.generator, "--motion", HERE / case.motion,
                     "--subdivisions", str(case.subdivisions)]
        if case.controls:
            generator.append("--controls")
        if case.hull_total is not None:
            generator.append("--single-arm")
        with clauses.open("wb") as output:
            subprocess.run(generator, stdout=output, check=True)
        check_hash(clauses, case.clause_sha)
        sources = ["recount.cpp", "verify.cpp"] if options.both else ["recount.cpp"]
        for source in sources:
            exe = directory / "count"
            subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3",
                            HERE / source, "-o", exe], check=True)
            arguments = [exe, str(case.grid)]
            if longitudinal != case.grid:
                arguments.extend(("--longitudinal-grid", str(longitudinal)))
            if case.hull_total is not None:
                arguments.append("--section-hulls")
            with clauses.open("rb") as data:
                out = subprocess.check_output(arguments, stdin=data, text=True)
            if dict(line.split() for line in out.splitlines()) != expected:
                raise ArithmeticError(f"unexpected output from {source}: {out}")
            print(source, flush=True)
            print(out, end="", flush=True)


if __name__ == "__main__":
    main()
