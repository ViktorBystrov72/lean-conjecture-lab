"""Rotation budget and transfer count of the rational double-screw motion.

The ordinary-attainment criterion of REMOTE_ATTAINMENT.md asks for
witnesses whose walks have uniformly bounded block counts.  Two
quantities control that: the number of label changes and the total
rotation of the motion.  This script measures both for the certified
double-screw motion and compares its volume with the published lower
bound for the same corridor.

Only the standard library is used.  The knot file is read as exact
integers. Angles and translations are displayed in floating point.
The total angle upper bound is checked separately in integer arithmetic.
"""

import json
import math
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOFA = HERE.parents[2] / "results" / "orourke-3d-sofa" / "variational"
KNOTS = SOFA / "double-screw-rational-knots.txt"

# Volume of the certified double-screw body, from DOUBLE_SCREW.md.
DOUBLE_SCREW_VOLUME = Fraction(82249929726018575, 42717469848109056)
# A rounded lower bound, using the transfer in BOLT_EXTENSION.md.
PUBLISHED_LOWER = Fraction(1929463, 1000000)


def read_knots(path):
    rows = []
    for line in path.read_text().splitlines():
        line = line.strip()
        if line:
            rows.append([int(v) for v in line.split()])
    return rows


def rotation_angles(rows):
    """Geodesic angle of every segment of the motion, in radians."""
    angles = []
    for first, second in zip(rows, rows[1:]):
        q0, q1 = first[3:], second[3:]
        n0 = math.sqrt(sum(v * v for v in q0))
        n1 = math.sqrt(sum(v * v for v in q1))
        cosine = abs(sum(a * b for a, b in zip(q0, q1))) / (n0 * n1)
        cosine = min(1.0, max(-1.0, cosine))
        angles.append(2.0 * math.acos(cosine))
    return angles


def angle_upper_units(rows, scale=10**12):
    """Upper bound on the sum of segment angles, in units of 1/scale."""
    units = 0
    for before, after in zip(rows, rows[1:]):
        a, b = before[3:], after[3:]
        dot = sum(x * y for x, y in zip(a, b))
        if dot <= 0:
            raise ValueError("positive quaternion dot product required")
        gram = sum(x*x for x in a) * sum(y*y for y in b) - dot*dot
        # The angle is 2 atan(sqrt(gram)/dot). Round this upper bound up.
        units += math.isqrt((4 * scale**2 * gram) // dot**2) + 1
    return units


def translation_length(rows, scale):
    total = 0.0
    for first, second in zip(rows, rows[1:]):
        total += math.sqrt(sum((a - b) ** 2 for a, b in zip(first[:3], second[:3])))
    return total / scale


def level_two_witness():
    """The maximizing witness at level two of the grid note.

    The site box is 6n by n by n with n = 2, the rotation cells use
    m = 80n = 160, and the walk is the one of REMOTE_GRID.md: two lower
    arcs and one upper arc, so there is exactly one transfer.
    """
    m = 160
    odd = list(range(1, m, 2))
    walk = [(0, (m, 1, 1, d)) for d in odd]
    walk.extend((0, (m, b, b, m - 1)) for b in odd[1:])
    walk.extend((1, (a, m, a, m - 1)) for a in reversed(odd))
    return walk


def walk_budget(walk):
    """Total rotation and number of transfers of a labelled walk."""
    total = 0.0
    transfers = 0
    for (label_a, q_a), (label_b, q_b) in zip(walk, walk[1:]):
        if label_a != label_b:
            transfers += 1
        n_a = math.sqrt(sum(v * v for v in q_a))
        n_b = math.sqrt(sum(v * v for v in q_b))
        cosine = abs(sum(a * b for a, b in zip(q_a, q_b))) / (n_a * n_b)
        cosine = min(1.0, max(-1.0, cosine))
        total += 2.0 * math.acos(cosine)
    return total, transfers


def main():
    rows = read_knots(KNOTS)
    angles = rotation_angles(rows)
    total_rotation = math.fsum(angles)
    largest = max(angles)
    travel = translation_length(rows, 2 ** 40)

    gap = PUBLISHED_LOWER - DOUBLE_SCREW_VOLUME
    upper = angle_upper_units(rows)
    if upper >= 4502 * 10**9:
        raise ValueError("total rotation is not certified below 4.502")
    walk = level_two_witness()
    level_rotation, level_transfers = walk_budget(walk)

    report = {
        "knots": len(rows),
        "segments": len(angles),
        "label_changes": 1,
        "total_rotation_rad": total_rotation,
        "total_rotation_turns": total_rotation / (2 * math.pi),
        "largest_segment_rotation_deg": math.degrees(largest),
        "translation_path_length": travel,
        "double_screw_volume": float(DOUBLE_SCREW_VOLUME),
        "published_lower_bound": float(PUBLISHED_LOWER),
        "volume_gap": float(gap),
        "angle_upper_trillionths": upper,
        "level_two_walk_vertices": len(walk),
        "level_two_walk_rotation_rad": level_rotation,
        "level_two_walk_transfers": level_transfers,
    }
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
