"""Check a bridge placement box with polygons and continuous clear layers."""

from argparse import ArgumentParser
from fractions import Fraction as F

from bridge_inclination_check import Interval, ONE, root_bounds
from layer_window_overlap import up
from layer_window_polygons import clear_cap, exact_region_volume
from wing_matching import plus, minus


SCALE = 10**6
EXAMPLE = (10500,11500,16000,17000,-690000,-670000,-105000,-95000,
           3300000,3360000,560000,572000,3200000,3222000,504000,516000)
OUTSIDE = ((0,0,1),(2,5,6))
ALL_REGIONS = OUTSIDE + ((1,1,5),)


def constant(a):
    return Interval(F(a), F(a))


ZERO, HALF, THREE = (constant(a) for a in (0,F(1,2),3))
ROOT_HALF = Interval(F(707106781186,10**12), F(707106781187,10**12))


def square(a):
    values = (a.lo*a.lo, a.hi*a.hi)
    return Interval(min(values) if a.lo*a.hi > 0 else F(0), max(values))


def sqrt(a):
    return Interval(root_bounds(a.lo).lo, root_bounds(a.hi).hi)


def below(row, value):
    a, b, c, bias = row
    return -a, -b, -c, value-bias


def outward(row, inward):
    # Input rows use the centered height y-3. Output rows use y.
    slope, u, v, bias = row
    terms = (slope,u,v)
    centers = tuple((a.lo+a.hi)/2 for a in terms)
    slack = sum((a.hi-a.lo)*weight/2 for a,weight in zip(terms,(3,F(1,2),F(1,2))))
    outer = bias.lo-slack if inward else bias.hi+slack
    return (*centers, outer-3*centers[0])


def model(box, axis, inward=False):
    dx, dz, roll, pitch, span, bx, by, bz = box
    k = sqrt(ONE-square(dx)-square(dz))
    lateral = k*(ONE+k)
    xx = ONE+square(dx)/lateral
    zz = ONE+square(dz)/lateral
    cross = dx*dz/lateral
    shift = (THREE-by)/k
    x = (dx/k, (xx-cross)*ROOT_HALF, (xx+cross)*ROOT_HALF, bx+dx*shift)
    z = (dz/k, (cross-zz)*ROOT_HALF, (cross+zz)*ROOT_HALF, bz+dz*shift)
    s = (ONE/k, (dx-dz)*ROOT_HALF/k, (dx+dz)*ROOT_HALF/k, shift)

    hu = -ONE/sqrt(ONE+square(roll))
    hv = roll*hu
    if axis:
        hu, hv = hv, hu
    stretch = sqrt(ONE+square(pitch))
    centered = minus(s,(ZERO,-pitch*hv,pitch*hu,ZERO))
    radius = (ZERO,stretch*hu,stretch*hv,span*HALF)
    left, right = plus(radius,centered), minus(radius,centered)
    width = stretch*constant(2)*ROOT_HALF
    common = (below(x,ONE),z,left,right)
    regions = (common+(below(z,ONE),), common+(below(z,ONE),x), common+(x,))
    windows = (below(left,width),below(right,width))
    return k, tuple(tuple(outward(row,inward) for row in part) for part in regions), \
        tuple(outward(row,inward) for row in windows)


def check(box, axis, alternate):
    k, walls, windows = model(box,axis)
    end = exact_region_volume(OUTSIDE,0,walls,windows)
    clear = clear_cap(89 if alternate else 73,walls[1],windows,0)
    cap = (end+clear)/k.lo
    centered = tuple(constant((a.lo+a.hi)/2) for a in box)
    kn, walls_n, windows_n = model(centered,axis,inward=True)
    raw = exact_region_volume(ALL_REGIONS,0,walls_n,windows_n)/kn.hi
    print(f"Nominal static volume > {(-up(-raw))}/1000000, passing-volume cap <= {up(cap)}/1000000.")
    return up(cap) < 2300000


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--axis", type=int, choices=(0,1), default=0)
    parser.add_argument("--alternate", action="store_true")
    parser.add_argument("--box", type=int, nargs=16, default=EXAMPLE,
                        help="closed endpoint pairs at scale 1e6 for dx, dz, roll, pitch, span, bx, by, bz")
    args = parser.parse_args()
    if any(lo>hi for lo,hi in zip(args.box[::2],args.box[1::2])):
        parser.error("expected increasing endpoint pairs")
    box = tuple(Interval(F(lo,SCALE), F(hi,SCALE)) for lo,hi in zip(args.box[::2],args.box[1::2]))
    raise SystemExit(0 if check(box,args.axis,args.alternate) else 2)
