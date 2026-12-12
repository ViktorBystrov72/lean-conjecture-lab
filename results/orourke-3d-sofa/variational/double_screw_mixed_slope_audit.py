"""Check the cross-fill slopes and the areas used in the volume calculation.

Test slope one on all depth-seven axial cells and the 25 candidate slopes
on cells 3679 through 6126. Compare both the best single slopes and the
areas of the unions of safe triangles with the published tables.
"""

from fractions import Fraction as F
import hashlib
from pathlib import Path
from typing import Optional

from double_screw_audit import (
    JOIN,
    controls,
    diagonal_wall_controls,
    one_wall_has_constant_sign,
)
from double_screw_slope_union_volume import BANDS


HERE = Path(__file__).resolve().parent
KNOTS = HERE / "double-screw-rational-knots.txt"
KNOT_SHA256 = "bfb925a18056a587ef8509cd7dca0c030b4c6853265a8f211d5e5626ecf81dcf"
GRID = 2048
RESIDUAL = range(3679, 6127)
SLOPES = tuple(F(i, 20) for i in range(6, 31))
EXPECTED_RUNS = (
    (3679, 3819, F(21, 20)),
    (3820, 3946, F(11, 10)),
    (3947, 4056, F(23, 20)),
    (4057, 4158, F(6, 5)),
    (4159, 4253, F(5, 4)),
    (4254, 4338, F(13, 10)),
    (4339, 4414, F(27, 20)),
    (4415, 4487, F(7, 5)),
    (4488, 4551, F(29, 20)),
    (4552, 4611, F(3, 2)),
    (4612, 4713, F(2, 5)),
    (4714, 4821, F(9, 20)),
    (4822, 4933, F(1, 2)),
    (4934, 5049, F(11, 20)),
    (5050, 5173, F(3, 5)),
    (5174, 5302, F(13, 20)),
    (5303, 5429, F(7, 10)),
    (5430, 5558, F(3, 4)),
    (5559, 5694, F(4, 5)),
    (5695, 5837, F(17, 20)),
    (5838, 5980, F(9, 10)),
    (5981, 6126, F(19, 20)),
)


def cell_interval(index: int) -> tuple[F, F]:
    return F(-4) + F(index, GRID), F(-4) + F(index + 1, GRID)


def triangle_area_ratio(k: F) -> F:
    return min(k, 1 / k) / 2


def union_area_ratio(safe: list[F]) -> tuple[Optional[F], Optional[F], F]:
    """Area of the union of all safe C-triangles in a unit cross-section."""
    if F(1) in safe:
        return F(1), None, F(1, 2)
    below = [k for k in safe if k < 1]
    above = [k for k in safe if k > 1]
    shallow = max(below) if below else None
    steep = min(above) if above else None
    if shallow is None:
        assert steep is not None
        return None, steep, 1 / (2 * steep)
    if steep is None:
        return shallow, None, shallow / 2
    crossing = (1 - shallow) / (steep - shallow)
    area = crossing - steep * crossing**2 / 2 + shallow * (1 - crossing) ** 2 / 2
    return shallow, steep, area


def check_union_bands(unit_safe, union_runs) -> None:
    """Connect the exact wall tests to every band read by both volume counters."""
    excluded = {i for i, safe in enumerate(unit_safe) if not safe}
    if excluded != set(RESIDUAL) | {6142, 6143, 6144}:
        raise ArithmeticError("unexpected axial cells excluded at slope one")
    half = F(1, 2)
    bands = (
        (0, RESIDUAL.start - 1, half),
        *((lo, hi, area) for lo, hi, _, area in union_runs),
        (RESIDUAL.stop, 6141, half),
        (6145, 4 * GRID - 1, half),
    )
    if bands != BANDS:
        raise ArithmeticError("certified union areas differ from the volume table")


def main() -> None:
    raw = KNOTS.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    if digest != KNOT_SHA256:
        raise ArithmeticError(f"unexpected rational-knot SHA-256 {digest}")
    knots = [tuple(map(int, line.split())) for line in raw.decode().splitlines()]
    if len(knots) != 7305:
        raise ArithmeticError(f"unexpected knot count {len(knots)}")

    segments = []
    for i, (first, last) in enumerate(zip(knots, knots[1:])):
        walls = diagonal_wall_controls(controls(first, last), i < JOIN)
        whole_choice = one_wall_has_constant_sign(walls, (F(-4), F(0)))
        segments.append((i, walls, whole_choice))

    safe_by_slope = {}
    for slope in SLOPES:
        indices = range(4 * GRID) if slope == 1 else RESIDUAL
        safe = [True] * (4 * GRID)
        for _, walls, whole_choice in segments:
            derivatives = [row[1] + slope * row[2] for pair in walls for row in pair]
            if min(derivatives) >= 0 or max(derivatives) <= 0 or whole_choice:
                continue
            for index in indices:
                if safe[index] and not one_wall_has_constant_sign(walls, cell_interval(index)):
                    safe[index] = False
        safe_by_slope[slope] = safe

    runs = []
    union_runs = []
    cross_section_area_sum = F(0)
    for index in RESIDUAL:
        available = [k for k in SLOPES if safe_by_slope[k][index]]
        if not available:
            raise ArithmeticError(f"no certified slope for axial cell {index}")
        best = max(available, key=triangle_area_ratio)
        if not runs or runs[-1][2] != best:
            runs.append([index, index, best])
        else:
            runs[-1][1] = index
        shallow, steep, area = union_area_ratio(available)
        cross_section_area_sum += area
        pair = (shallow, steep)
        if not union_runs or union_runs[-1][2] != pair:
            union_runs.append([index, index, pair, area])
        else:
            union_runs[-1][1] = index
            if union_runs[-1][3] != area:
                raise ArithmeticError("union area changed inside a slope-pair band")
    check_union_bands(safe_by_slope[F(1)], union_runs)
    actual = tuple((lo, hi, k) for lo, hi, k in runs)
    if actual != EXPECTED_RUNS:
        raise ArithmeticError(f"unexpected optimal slope runs: {actual}")

    if sum(hi - lo + 1 for lo, hi, _ in actual) != len(RESIDUAL):
        raise ArithmeticError("the slope runs do not partition the residual band")
    print(f"Verified all {len(knots)-1} exact motion segments for {len(SLOPES)} slopes.")
    print(f"Covered residual axial cells {RESIDUAL.start}..{RESIDUAL.stop-1}.")
    for lo, hi, k in actual:
        print(f"{lo}..{hi}: slope={k}, triangle volume ratio={triangle_area_ratio(k)}")
    print("Union of all safe slopes by extreme pair:")
    for lo, hi, (shallow, steep), area in union_runs:
        print(f"{lo}..{hi}: shallow={shallow}, steep={steep}, area={area}")
    print(f"Sum of one-side cross-section area ratios: {cross_section_area_sum}")
    print(f"Verified all {len(BANDS)} union bands against the volume table.")


if __name__ == "__main__":
    main()
