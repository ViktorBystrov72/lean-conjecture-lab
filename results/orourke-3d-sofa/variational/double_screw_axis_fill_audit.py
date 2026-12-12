"""Certify full axial cells filled between their two z-neighbor faces.

The path's two reentrant wall functions are affine in the material
coordinates on each Bernstein control. Along a fixed material z-line, either
all control slopes have one common sign, or one wall has a constant sign on
the full transverse section for the cell's axial interval. In either case,
accepted endpoints imply that the whole segment is accepted.
"""

from fractions import Fraction as F
import hashlib
from pathlib import Path


HERE = Path(__file__).resolve().parent
KNOTS = HERE / "double-screw-rational-knots.txt"
KNOT_SHA256 = "bfb925a18056a587ef8509cd7dca0c030b4c6853265a8f211d5e5626ecf81dcf"
GRID = 2048
DEPTH = 7

from double_screw_audit import (  # noqa: E402
    JOIN,
    controls,
    diagonal_wall_controls,
    one_wall_has_constant_sign,
)


def axial_cell_interval(index: int) -> tuple[F, F]:
    return F(-4) + F(index, GRID), F(-4) + F(index + 1, GRID)


def verify_direction(knots, name: str, dy: F, dz: F,
                expected_segments: list[int], expected_unsafe: set[int]) -> None:
    monotone_segments = 0
    whole_section_segments = 0
    cell_local_segments = []
    unsafe_axial_cells: set[int] = set()
    for i, (first, last) in enumerate(zip(knots, knots[1:])):
        walls = diagonal_wall_controls(controls(first, last), i < JOIN)
        slopes = [row[1] * dy + row[2] * dz for pair in walls for row in pair]
        if min(slopes) >= 0 or max(slopes) <= 0:
            monotone_segments += 1
            continue
        if one_wall_has_constant_sign(walls, (F(-4), F(0))):
            whole_section_segments += 1
            continue

        cell_local_segments.append(i)
        for index in range(4 * GRID):
            if not one_wall_has_constant_sign(walls, axial_cell_interval(index)):
                unsafe_axial_cells.add(index)

    if cell_local_segments != expected_segments or unsafe_axial_cells != expected_unsafe:
        raise ArithmeticError(
            f"unexpected {name}-line control cover: "
            f"cell-local segments={cell_local_segments}, "
            f"unsafe axial cells={sorted(unsafe_axial_cells)}"
        )
    if monotone_segments + whole_section_segments + len(cell_local_segments) != 7304:
        raise ArithmeticError(f"the {name}-line cover omitted a motion segment")

    print(f"{name}-line cover: {monotone_segments} common-sign segments, "
          f"{whole_section_segments} whole-section choices, "
          f"cell-local segments {cell_local_segments}.")
    indices = sorted(unsafe_axial_cells)
    ranges = []
    for index in indices:
        if not ranges or index > ranges[-1][-1] + 1:
            ranges.append([index])
        else:
            ranges[-1].append(index)
    print(f"Unsafe {name}-fill axial cell ranges:")
    for indices in ranges:
        lo = axial_cell_interval(indices[0])[0]
        hi = axial_cell_interval(indices[-1])[1]
        print(f"  indices [{indices[0]}, {indices[-1]}], material s in [{lo}, {hi}]")


def verify() -> None:
    raw = KNOTS.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    if digest != KNOT_SHA256:
        raise ArithmeticError(f"unexpected rational-knot SHA-256 {digest}")
    knots = [tuple(map(int, line.split())) for line in raw.decode().splitlines()]
    if len(knots) != 7305:
        raise ArithmeticError(f"unexpected knot count {len(knots)}")

    verify_direction(knots, "y", F(1), F(0),
                     [3770, 6531], {3686, 3687, 6142, 6143, 6144})
    verify_direction(knots, "z", F(0), F(1),
                     [3770], {6142, 6143, 6144})
    verify_direction(knots, "y+z", F(1), F(1),
                     [640, 1997, 5126, 5127],
                     set(range(3679, 6127)) | {6142, 6143, 6144})
    verify_direction(knots, "y+z slope 1/3", F(1), F(1, 3),
                     [640, 2825, 2826, 2827, 2828, 5953, 5954, 5955, 5956],
                     set(range(3605, 4469)) | {6142, 6143, 6144})
    verify_direction(knots, "y+z slope 1/2", F(1), F(1, 2),
                     [640, 2590, 2591, 5718, 5719],
                     set(range(3530, 4822)) | {6142, 6143, 6144})
    verify_direction(knots, "y+z slope 2/3", F(1), F(2, 3),
                     [640, 2370, 5497],
                     set(range(3440, 5217)) | {6142, 6143, 6144})
    verify_direction(knots, "y+z slope 3/2", F(1), F(3, 2),
                     [640, 1621, 4751],
                     set(range(4612, 6388)))


if __name__ == "__main__":
    verify()
