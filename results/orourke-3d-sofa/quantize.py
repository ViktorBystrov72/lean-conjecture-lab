"""Optional provenance step: convert Tang's Run III Euler poses to integer knots."""

import argparse
import json
import math


def quantize(pose):
    x, y, z, yaw, pitch, roll = pose
    a, b, c = (math.radians(angle) / 2 for angle in (roll, pitch, yaw))
    ca, cb, cc = map(math.cos, (a, b, c))
    sa, sb, sc = map(math.sin, (a, b, c))
    q = (ca*cb*cc - sa*sb*sc, sa*cb*cc + ca*sb*sc,
         ca*sb*cc - sa*cb*sc, ca*cb*sc + sa*sb*cc)
    return tuple(round(value * 1000000) for value in (x, y, z, *q))


def smooth(knots):
    """One simultaneous (1,2,1)/4 pass, with integer rounding and fixed ends."""
    result = [knots[0]]
    for left, center, right in zip(knots, knots[1:], knots[2:]):
        result.append(tuple((a + 2*b + c + 2)//4
                            for a, b, c in zip(left, center, right)))
    return result + [knots[-1]]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", help="Tang's w6_night3_path.json")
    parser.add_argument("--passes", type=int, default=2)
    options = parser.parse_args()
    if options.passes < 0:
        parser.error("passes must be nonnegative")
    with open(options.source) as source:
        knots = [quantize(pose) for pose in json.load(source)["poses"]]
    for _ in range(options.passes):
        knots = smooth(knots)
    for knot in knots:
        print(*knot)
