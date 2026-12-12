"""Reconstruct the affine controls by Hamilton evaluation at four times."""

import argparse
from fractions import Fraction
from itertools import product
from pathlib import Path

from double_screw_knots import CONTROL_SCALE, KNOT_SCALE


JOIN = 3600
TRANSVERSE_RANGE = (Fraction(1,2048),Fraction(2047,2048))


def hamilton(a, b):
    w, x, y, z = a
    s, i, j, k = b
    return (w*s - x*i - y*j - z*k, w*i + x*s + y*k - z*j,
            w*j - x*k + y*s + z*i, w*k + x*j - y*i + z*s)


def evaluate(first, last, index):
    p = [(3-index)*a+index*b for a,b in zip(first,last)]
    q = p[3:]
    conjugate = (q[0],-q[1],-q[2],-q[3])
    norm = sum(v*v for v in q)
    unit = 3*KNOT_SCALE
    basis = ((0,1,0,0),(0,0,1,0),(0,0,0,1))
    columns = [hamilton(hamilton(q,v),conjugate)[1:] for v in basis]
    row = [unit*norm]
    for i in range(3):
        row.extend(unit*v[i] for v in columns)
        row.append(p[i]*norm)
    return row


def controls(first, last):
    evaluations = [evaluate(first,last,i) for i in range(4)]
    rows = [[] for _ in range(4)]
    for a,b,c,d in zip(*evaluations):
        left, right = 27*b-8*a-d, 27*c-a-8*d
        for row,value in zip(rows,(a,Fraction(2*left-right,6),Fraction(2*right-left,6),d)):
            row.append(value)
    if any(row[0]<=0 for row in rows):
        raise ArithmeticError("nonpositive reconstructed denominator")
    return [[Fraction(value,row[0]) for value in row[1:]] for row in rows]


def diagonal_wall_controls(recovered, lower_phase):
    if lower_phase:
        return [(r[:4],(-r[4],-r[5],-r[6],1-r[7])) for r in recovered]
    return [((-r[8],-r[9],-r[10],1-r[11]),(r[4],r[5],r[6],r[7]-5)) for r in recovered]


def one_wall_has_constant_sign(walls, axial_range):
    box = (axial_range,TRANSVERSE_RANGE,TRANSVERSE_RANGE)
    for controls in zip(*walls):
        lower = min(row[3]+sum(min(r*a,r*b) for r,(a,b) in zip(row,box)) for row in controls)
        upper = max(row[3]+sum(max(r*a,r*b) for r,(a,b) in zip(row,box)) for row in controls)
        if lower>=0 or upper<0:
            return True
    return False


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("knots",type=Path)
    parser.add_argument("enclosures",type=Path)
    arguments = parser.parse_args()
    knots = [tuple(map(int,line.split())) for line in arguments.knots.read_text().splitlines()]
    restricted = []
    with arguments.enclosures.open() as data:
        count = int(next(data))
        if count != len(knots)-1 or count <= JOIN:
            raise ArithmeticError("wrong segment count")
        for i,(first,last) in enumerate(zip(knots,knots[1:])):
            bound, *rounded = map(int,next(data).split())
            recovered = controls(first,last)
            expected = [round(value*CONTROL_SCALE) for row in recovered for value in row]
            if expected != rounded:
                raise ArithmeticError(f"rounding mismatch at segment {i}")
            if i < JOIN:
                if any(abs(row[8])>Fraction(1,1200) for row in recovered):
                    raise ArithmeticError(f"pitch exceeds its bound at segment {i}")
                if not (all(row[0]>=0 for row in recovered) or all(row[4]>0 for row in recovered)):
                    raise ArithmeticError(f"yaw can enter the lower-left quadrant at segment {i}")
            if i+1 == JOIN:
                seam = recovered[-1]
                if not (seam[0]<0<seam[4] and seam[9]>0 and 50000*abs(seam[10])<seam[9]):
                    raise ArithmeticError("join does not certify the required yaw and roll")
            walls = diagonal_wall_controls(recovered,i<JOIN)
            slopes = [row[1]-row[2] for pair in walls for row in pair]
            if min(slopes)<0<max(slopes) and not one_wall_has_constant_sign(walls,(-4,0)):
                restricted.append(i)
                if not all(one_wall_has_constant_sign(walls,rng)
                           for rng in ((-4,-Fraction(101,100)),(-Fraction(99,100),0))):
                    raise ArithmeticError(f"diagonal filling can fail at segment {i}")
            for point in product((-4,0),(0,1),(0,1),(1,)):
                for row in recovered[1:]:
                    for column in (0,4,8):
                        displacement = sum(v*(row[column+j]-recovered[0][column+j])
                                           for j,v in enumerate(point))
                        if abs(displacement)*CONTROL_SCALE>bound:
                            raise ArithmeticError(f"displacement mismatch at segment {i}")
        if data.read().strip():
            raise ArithmeticError("extra controls")
    print(f"Verified all {count} rational control and displacement enclosures.")
    print("Verified the positive yaw quadrant, pitch 1/1200 and roll deficit 1/50000.")
    print(f"Verified the diagonal filling signs. The axial restriction is used at {restricted}.")


if __name__ == "__main__":
    main()
