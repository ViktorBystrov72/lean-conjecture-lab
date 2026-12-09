"""Exact scalar bound on the long-fiber tail at a near-parallel polar pose."""

from argparse import ArgumentParser
from fractions import Fraction as F

from bridge_end_envelopes import square_ceil, square_floor
from layer_window_overlap import up


RADIUS = F(7,1000)
K = F(999975,10**6)
KAPPA = F(987,1000)
SPAN = F(567,100)
ROOT_LO = F(1414213,10**6)
ROOT_HI = F(1414214,10**6)
ROOT_HALF = F(707107,10**6)
BASE = 1/K
T_START = KAPPA*BASE/2
END = F(2161,1000)


def enclosure(t):
    length = 2*t/KAPPA-BASE
    sweep = (SPAN-length)/K-length
    average_radius = ROOT_HALF/K+RADIUS*sweep/2
    assert 0 < average_radius < 1
    area = 1-2*(1-average_radius)**2
    max_side = 1+ROOT_HI*(1/K-1)+RADIUS*sweep
    diamond_radius = ROOT_HALF*max_side
    assert F(1,2) < diamond_radius < 1
    disk_sq = F(1,4)+(diamond_radius-F(1,2))**2
    return area, disk_sq


def tail(t):
    area, disk_sq = enclosure(t)
    if t == 1:
        return area
    # Upper stripe width uses lower square roots in the denominator.
    width = (ROOT_HI-3*t/2+t/(2*square_floor(t*t-1,10**9)))/KAPPA
    radius = square_ceil(disk_sq,10**9)
    width = max(F(0),min(width,2*radius))
    return min(area, 2*radius*width-width**3/(12*radius))


def prove(alternate):
    assert K*K < 1-RADIUS*RADIUS
    assert ROOT_LO*ROOT_LO < 2 < ROOT_HI*ROOT_HI and 2*ROOT_HALF**2 > 1
    assert (F(15976,100000)/KAPPA) < F(1,6) and KAPPA**2 < 1-F(15976,100000)**2
    endpoint = END*KAPPA/2
    gap = F(3999,1000)*KAPPA-endpoint
    assert endpoint > 1 and gap > 0 and gap*gap*(endpoint**2-1) > endpoint**2

    # Below t=1 the area is a quadratic, integrated by the three-point formula.
    middle = (1+T_START)/2
    low = (1-T_START)*(enclosure(T_START)[0]+4*enclosure(middle)[0]+enclosure(F(1))[0])/6
    bins = 14009 if alternate else 10000
    step = (ROOT_HI-1)/bins
    area_sum = sum(up(tail(1+i*step),10**9) for i in range(bins))
    high = step*F(area_sum,10**9)
    exceptional = SPAN**2*RADIUS**2/(2*K)*(END-BASE)
    cap = BASE+exceptional+2*(low+high)/KAPPA
    print(f"{bins} strip intervals, passing-volume cap <= {up(cap,10**7)}/10000000.")
    return cap < F(23,10)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--alternate", action="store_true")
    raise SystemExit(0 if prove(parser.parse_args().alternate) else 1)
