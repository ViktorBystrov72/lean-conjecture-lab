"""Recheck the original absolute bridge box by exact polygon integration."""

from fractions import Fraction as F

from wing_matching import radical, volume


S = 10**6
WALL_ERROR = F(1, 10000)
MASS = F(28500, S)
TARGET = F(1888, 1000)


def root(x):
    lo, hi = radical(x)
    if not lo*lo <= x < hi*hi:
        raise ArithmeticError("invalid radical enclosure")
    return (lo+hi)/2


def reference_rows():
    dx, dz, t, q = [F(x,10**7) for x in (1282525,962045,4617870,1279960)]
    s2 = root(F(2))
    k = root(1-dx*dx-dz*dz)
    xx, zz, xz = 1-dx*dx/(1+k), 1-dz*dz/(1+k), -dx*dz/(1+k)
    factor = root(1+q*q)
    roll_factor = root(1+t*t)
    hu, hv = -t/roll_factor, -1/roll_factor
    gu, gv = factor*hu, factor*hv
    mu, mv = -q*hv, q*hu
    x = (dx,(xx-xz)/s2,(xx+xz)/s2)
    y = (k,(dz-dx)/s2,-(dx+dz)/s2)
    z = (dz,(xz-zz)/s2,(xz+zz)/s2)
    return (x,y,z), (gu,gv), (mu,mv), s2*factor


def masks(reference, box):
    (x,y,z), (gu,gv), (mu,mv), c = reference
    (dlo,dhi), bx, by, bz = box

    def above(vector, bias, level):
        return (*vector,bias[1]-level+WALL_ERROR)

    def below(vector, bias, level):
        return (*(-a for a in vector),level-bias[0]+WALL_ERROR)

    xl, xt, xu = above(x,bx,0), below(x,bx,0), below(x,bx,1)
    yl, yt, yu = above(y,by,0), below(y,by,1), below(y,by,6)
    zl, zu, zt = above(z,bz,0), below(z,bz,1), above(z,bz,1)
    wings = ((xt,yl,yt,zl,zu), (xl,xu,above(y,by,F(4999,1000)),yu,zt))
    core = (xl,xu,yl,yu,zl,zu)
    outer = ((1,gu-mu,gv-mv,dhi/2+WALL_ERROR),(-1,gu+mu,gv+mv,dhi/2+WALL_ERROR))
    left = (-1,mu-gu,mv-gv,c-dlo/2+WALL_ERROR)
    right = (1,-mu-gu,-mv-gv,c-dlo/2+WALL_ERROR)
    return outer, (left,right), wings, core


def capacity(outer, windows, region):
    common = (*outer,*region)
    left, right = windows
    return volume((*common,left))+volume((*common,right))-volume((*common,left,right))


def audit():
    reference = reference_rows()
    pending = [((F(3508839,S),F(3782370,S)),(F(-6,5),F(6,5)),(F(2),F(4)),(F(0),F(2)))]
    checked = wing_leaves = volume_leaves = 0
    peak = F(0)
    weights = (2,6,3,6)
    while pending:
        box = pending.pop()
        checked += 1
        outer, windows, wings, core = masks(reference,box)
        first = capacity(outer,windows,wings[0])
        if first < MASS:
            wing_leaves += 1
            continue
        last = capacity(outer,windows,wings[1])
        if last < MASS:
            wing_leaves += 1
            continue
        total = first+last+capacity(outer,windows,core)
        if total < TARGET:
            peak = max(peak,total)
            volume_leaves += 1
            continue
        axis = max(range(4),key=lambda j:(box[j][1]-box[j][0])*weights[j])
        lo, hi = box[axis]
        if hi-lo <= F(1,5000):
            raise ArithmeticError(f"unresolved placement box {box}")
        midpoint = (lo+hi)/2
        pending.append(box[:axis]+((lo,midpoint),)+box[axis+1:])
        pending.append(box[:axis]+((midpoint,hi),)+box[axis+1:])
    print(f"{checked} boxes, {wing_leaves} by wing mass, {volume_leaves} by volume,"
          f" peak {(peak*S).__ceil__()}/{S}.")


if __name__ == "__main__":
    audit()
