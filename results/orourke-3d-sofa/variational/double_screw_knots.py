"""Generate and enclose a rational quaternion path seeded by Fan's double screw."""

import argparse
from fractions import Fraction
import hashlib
import json
from math import ceil
from pathlib import Path


KNOT_SCALE = 2**40
CONTROL_SCALE = 2**36
SOURCE_SHA256 = "afc9645fdbe284b95f03cfe43fd86c0693dd83cea9ffcc33c94941380604075e"


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def rotation(q):
    """Numerator of the quaternion rotation, acting on column vectors."""
    w, i, j, k = q
    return ((w*w+i*i-j*j-k*k, 2*(i*j-w*k), 2*(i*k+w*j)),
            (2*(i*j+w*k), w*w-i*i+j*j-k*k, 2*(j*k-w*i)),
            (2*(i*k-w*j), 2*(j*k+w*i), w*w-i*i-j*j+k*k))


def plus(a, b):
    return tuple(x+y for x, y in zip(a, b))


def seed_knots(source):
    import numpy as np
    from scipy.spatial.transform import Rotation

    data = source.read_bytes()
    if hashlib.sha256(data).hexdigest() != SOURCE_SHA256:
        raise ValueError("unexpected digest for Fan's double_screw.json")
    poses = np.asarray(json.loads(data)["poses"], dtype=float)
    translation = poses[:, :3]
    orientations = Rotation.from_euler("zyx", poses[:, 3:], degrees=True)
    relative = (orientations[1:]*orientations[:-1].inv()).as_rotvec()
    rotations = np.linalg.norm(relative, axis=1)
    distances = np.linalg.norm(np.diff(translation, axis=0), axis=1)
    counts = np.maximum(1, np.ceil(np.maximum(rotations/np.deg2rad(0.05), distances/0.01))).astype(int)
    segment = np.repeat(np.arange(len(counts)), counts)
    fraction = np.concatenate([np.arange(count)/count for count in counts])[:, None]
    sampled = Rotation.from_rotvec(fraction*relative[segment])*orientations[segment]
    quaternions = sampled.as_quat()[:, [3, 0, 1, 2]]
    shifts = translation[segment]+fraction*(translation[segment+1]-translation[segment])
    rows = np.rint(KNOT_SCALE*np.column_stack((shifts, quaternions))).astype(np.int64).tolist()
    rows[0] = [-3*KNOT_SCALE,0,0,KNOT_SCALE,0,0,0]
    rows.append([0,5*KNOT_SCALE,round(Fraction(46*KNOT_SCALE,5)),
                 KNOT_SCALE//2,-KNOT_SCALE//2,-KNOT_SCALE//2,-KNOT_SCALE//2])
    for index in range(1,len(rows)):
        if dot(rows[index-1][3:],rows[index][3:]) < 0:
            rows[index][3:] = [-value for value in rows[index][3:]]
    return rows


def bernstein_controls(first, last):
    a, b = first[3:], last[3:]
    d0, d1, d2 = dot(a,a), dot(a,b), dot(b,b)
    if min(d0,d1,d2) <= 0:
        raise ValueError("nonpositive quaternion denominator control")
    denominator = (d0,d0+2*d1,2*d1+d2,d2)
    ra, rb, rab = rotation(a), rotation(b), rotation(plus(a,b))
    controls = [[] for _ in denominator]
    for i in range(3):
        for left,right,mixed in zip(ra[i],rb[i],rab[i]):
            numerator = (left,mixed-right,mixed-left,right)
            for row,n,d in zip(controls,numerator,denominator):
                row.append(Fraction(n,d))
        x,y = first[i],last[i]
        numerator = (d0*x,d0*y+2*d1*x,2*d1*y+d2*x,d2*y)
        for row,n,d in zip(controls,numerator,denominator):
            row.append(Fraction(n,d*KNOT_SCALE))
    return controls


def displacement(controls):
    # The control maps and the starting knot use the same material coordinates.
    # Each signed affine difference attains its extrema at block vertices.
    start = controls[0]
    bound = Fraction(0)
    for later in controls[1:]:
        for i in range(0,12,4):
            x,y,z,t = [later[j]-start[j] for j in range(i,i+4)]
            low = t+min(0,-4*x)+min(0,y)+min(0,z)
            high = t+max(0,-4*x)+max(0,y)+max(0,z)
            bound = max(bound,-low,high)
    return bound


def emit_enclosures(knots):
    if not knots or any(len(row) != 7 for row in knots):
        raise ValueError("expected rational translation and quaternion at every knot")
    start,end = knots[0],knots[-1]
    if start != (-3*KNOT_SCALE,0,0,KNOT_SCALE,0,0,0):
        raise ValueError("unexpected entry pose")
    if (end[:2] != (0,5*KNOT_SCALE) or end[2] < 5*KNOT_SCALE
            or abs(end[3]) != KNOT_SCALE//2 or any(x != -end[3] for x in end[4:])):
        raise ValueError("unexpected exit pose")
    print(len(knots)-1)
    for first,last in zip(knots,knots[1:]):
        controls = bernstein_controls(first,last)
        delta = ceil(displacement(controls)*CONTROL_SCALE)
        rounded = [round(value*CONTROL_SCALE) for row in controls for value in row]
        print(delta,*rounded)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path)
    parser.add_argument("--from-fan", action="store_true", help="emit candidate integer knots")
    arguments = parser.parse_args()
    if arguments.from_fan:
        for row in seed_knots(arguments.path):
            print(*row)
    else:
        emit_enclosures([tuple(map(int,row.split())) for row in arguments.path.read_text().splitlines()])
