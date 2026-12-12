"""Compare exact union-of-safe-slopes counts and replay their volume."""

import argparse
from fractions import Fraction as F
from pathlib import Path

BANDS = (
    (0, 3678, F(1, 2)),
    (3679, 3819, F(10, 21)), (3820, 3946, F(5, 11)),
    (3947, 4056, F(10, 23)), (4057, 4158, F(5, 12)),
    (4159, 4253, F(2, 5)), (4254, 4338, F(5, 13)),
    (4339, 4399, F(10, 27)), (4400, 4414, F(23, 60)),
    (4415, 4487, F(41, 110)), (4488, 4503, F(167, 460)),
    (4504, 4551, F(323, 880)), (4552, 4608, F(33, 92)),
    (4609, 4611, F(4, 11)), (4612, 4713, F(1, 5)),
    (4714, 4821, F(9, 40)), (4822, 4933, F(1, 4)),
    (4934, 5049, F(11, 40)), (5050, 5173, F(3, 10)),
    (5174, 5302, F(13, 40)), (5303, 5429, F(7, 20)),
    (5430, 5558, F(3, 8)), (5559, 5694, F(2, 5)),
    (5695, 5837, F(17, 40)), (5838, 5980, F(9, 20)),
    (5981, 6126, F(19, 40)), (6127, 6141, F(1, 2)),
    (6145, 8191, F(1, 2)),
)
BASE_LOWER = F(33074844023, 17179869184)
PREVIOUS_FINAL = F(1325137420756925119, 688225903108423680)
EXPECTED_FINAL = F(82249929726018575, 42717469848109056)


def read_rows(path: Path):
    rows = []
    for line in path.read_text().splitlines():
        fields = line.split()
        if not fields or not fields[0].isdigit():
            continue
        if len(fields) != 7:
            raise ArithmeticError(f"malformed band record in {path}: {line}")
        idx, lo, hi = map(int, fields[:3])
        area_num, area_den = map(int, fields[3].split("/"))
        c_count, d_count, overlap = map(int, fields[4:])
        rows.append((idx, lo, hi, F(area_num, area_den), c_count, d_count, overlap))
    return tuple(rows)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("octree_count", type=Path)
    parser.add_argument("independent_count", type=Path)
    args = parser.parse_args()
    primary = read_rows(args.octree_count)
    independent = read_rows(args.independent_count)
    if primary != independent:
        raise ArithmeticError("adaptive-octree and sorted-leaf band counts differ")
    if len(primary) != len(BANDS):
        raise ArithmeticError(f"expected {len(BANDS)} bands, got {len(primary)}")

    extra = F(0)
    total_c = total_d = 0
    for i, row in enumerate(primary):
        idx, lo, hi, area, c_count, d_count, overlap = row
        if (idx, lo, hi, area) != (i, *BANDS[i]):
            raise ArithmeticError(f"union-area table mismatch in band {i}: {row}")
        if overlap:
            raise ArithmeticError(f"union fill overlaps original diagonal fill in band {i}")
        extra += (c_count + d_count) * area / 2**33
        total_c += c_count
        total_d += d_count

    final = BASE_LOWER + extra
    if final != EXPECTED_FINAL or final <= PREVIOUS_FINAL:
        raise ArithmeticError(f"unexpected union-fill lower bound {final}")
    print(f"independent band tables match: {len(BANDS)} bands")
    print(f"C triangles {total_c}; D triangles {total_d}; total {total_c+total_d}")
    print(f"union cross-fill increment={extra}")
    print(f"resulting lower bound={final}")


if __name__ == "__main__":
    main()
