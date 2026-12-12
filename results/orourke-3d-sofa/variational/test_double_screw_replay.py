"""Synthetic affine controls to test the whole-cell replay, including rejection."""

from pathlib import Path
import os
import struct
import subprocess
import tempfile
import unittest


UNIT = 2**36
SEAM = 3600
COUNT = 7304


def row(x, y, z):
    """A constant affine map, with offsets given in quarters."""
    return [0, 0, 0, x*UNIT//4, 0, 0, 0, y*UNIT//4, 0, 0, 0, z*UNIT//4]


def segment(*controls):
    if len(controls) == 1:
        controls *= 4
    return ("0 " + " ".join(str(x) for c in controls for x in c) + "\n").encode()


def trace(changes):
    lines = [segment(row(2, 2, 2))]*SEAM + [segment(row(2, 22, 2))]*(COUNT-SEAM)
    for step, value in changes.items():
        lines[step] = value
    return str(COUNT).encode() + b"\n" + b"".join(lines)


def key(x, y, z, depth):
    return (depth << 40) | (x << 26) | (y << 13) | z


class TestReplay(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        directory = tempfile.TemporaryDirectory()
        cls.addClassCleanup(directory.cleanup)
        cls.exe = Path(directory.name)/"replay"
        source = Path(__file__).with_name("double_screw_replay.cpp")
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O2", "-pthread",
                        "-Wall", "-Wextra", "-Werror", str(source), "-o", str(cls.exe)],
                       check=True)

    def verify(self, changes, keys=(0,), threads=1, error=None):
        with tempfile.NamedTemporaryFile() as file:
            file.write(struct.pack(f"={len(keys)}Q", *keys))
            file.flush()
            p = subprocess.run([self.exe, file.name, str(threads)], input=trace(changes),
                               capture_output=True)
        if error is not None:
            self.assertNotEqual(p.returncode, 0)
            self.assertIn(error, p.stderr.decode())
        else:
            self.assertEqual(p.returncode, 0, p.stderr.decode())
            self.assertIn(f"verified {len(keys)} entries over {COUNT} segments", p.stdout.decode())
        return p.stdout.decode()

    def test_opposite_deficiencies_with_and_without_a_separator(self):
        for i, a, b, c, d in (
            (0, row(-1, 2, 2), row(2, 5, 2), row(-2, 3, 2), row(1, 6, 2)),
            (COUNT-1, row(2, 22, 5), row(2, 19, 2), row(2, 21, 6), row(2, 18, 3)),
        ):
            with self.subTest(index=i):
                result = self.verify({i: segment(a, b, b, a)})
                self.assertIn("direct gate hulls 1", result)
                self.verify({i: segment(c, d, d, c)}, error=f"gate at segment {i}")

    def test_phase_masks_at_seam(self):
        self.verify({SEAM-1: segment(row(-1, 2, 2)), SEAM: segment(row(2, 22, 5))})
        self.verify({SEAM-1: segment(row(2, 22, 5))}, error="wall 4 at segment 3599")
        self.verify({SEAM: segment(row(-1, 2, 2))}, error="wall 4 at segment 3600")

    def test_cell_corner_and_parent_cache(self):
        # Height equals y + 1/4 + 1/8192. The last cube's center fits
        # but the upper face does not. Its sibling is feasible.
        q = row(2, 2, 1)
        q[9] = UNIT
        q[11] += UNIT//8192
        good = key(20, 1534, 3, 7)
        bad = key(20, 1535, 3, 7)
        other = key(10, 1, 2, 5)
        changes = {1234: segment(q)}
        result = self.verify(changes, [good, other], 2)
        self.assertIn("sum of cell volumes 65/8589934592", result)
        self.verify(changes, [good, other, good, bad], error="wall 4 at segment 1234")

    def test_negative_material_x_and_outward_rounding(self):
        q = row(2, 2, 2)
        q[0] = UNIT
        # x + 1/2 and 1-y both vanish or change sign near the boundary.
        q[7] = UNIT
        self.verify({100: segment(q)}, [key(63, 0, 0, 0)])
        self.verify({100: segment(q)}, [key(0, 0, 0, 0)], error="gate at segment 100")
        self.verify({100: segment(row(4, 2, 2))}, error="wall 0 at segment 100")

    def test_bad_key(self):
        self.verify({}, [key(0, 0, 0, 8)], error="bad depth")
        self.verify({}, [key(0, 16, 0, 0)], error="outside material domain")


if __name__ == "__main__":
    unittest.main()
