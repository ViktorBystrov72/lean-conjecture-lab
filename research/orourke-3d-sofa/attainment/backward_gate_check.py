"""Rational section integrals for BACKWARD_GATE.md. Standard library only."""

from fractions import Fraction as Q
from itertools import combinations

from planar_gate_check import V, check

ZERO = (Q(0), Q(0))
ONE = (Q(0), Q(1))


def circle(t):
    return 2*t/(1+t*t), (1-t*t)/(1+t*t)


def crossings(lines, lo, hi):
    for (a, b), (c, d) in combinations(lines, 2):
        if a != c:
            x = (b-d)/(c-a)
            if lo < x < hi:
                yield x


def integral(lo, hi, xlines, ulines):
    """Integrate products of clipped affine widths, splitting at every crossing."""
    cuts = sorted({lo, hi, *crossings(xlines, lo, hi), *crossings(ulines, lo, hi)})

    def section(t):
        one, top, pos, zero, bottom, roof = (a*t+b for a, b in xlines)
        l = max(zero, bottom, roof)
        p = max(0, min(one, top)-l)
        r = max(0, min(one, pos)-l)
        _, _, floor, ceiling, gate = (a*t+b for a, b in ulines)
        high = min(1, ceiling)
        w = max(0, high-max(0, floor))
        g = max(0, high-max(0, floor, gate))
        return p*g + r*(w-g)

    total = Q(0)
    v = section(lo)
    for left, right in zip(cuts, cuts[1:]):
        end = section(right)
        total += (right-left)*(v+4*section((left+right)/2)+end)
        v = end
    return total/6


def estimate(box, chord):
    """Enclose all sections for one closed parameter box.

    Lower-case letters bound from below, upper-case letters from above.
    z is the lower wall of the h slab. The two circle parameters increase
    with a and d respectively.
    """
    (ta, tb), (td, te), (z, Z) = box
    a, B = circle(ta)
    A, b = circle(tb)
    d, S = circle(td)
    D, s = circle(te)
    w = max(0, z/S)
    if a*d*V > 1 or D*(1-w)+A*S < 1 or D < (1-A*A)/(1+A*A):
        return 0
    if 1-a/2 + 1/d <= V:
        return 0
    height = Q("4.745")
    if chord:
        if Z+1 < d*a*(1/B-1)+s:
            return 0
        height = min(height, 1+(Z+1-s)/(d*a))
    # Each pair denotes the slope and intercept of a line in T.
    # Use different bounds on d*T for negative and positive T.
    xneg = [ONE, (1/b, A/b), ZERO, ZERO, ZERO, ZERO]
    uneg = [ZERO, ONE, (-d/S, z/S), (-D/s, (1+Z)/s), ZERO]
    xpos = [ONE, (1/b, A/b), (B, 0), ZERO, (b, -A), (1/B, -A*height/B)]
    upos = [ZERO, ONE, (-D/S, z/S), (-d/s, (1+Z)/s), (s/D, w)]
    return (integral(-A, Q(0), xneg, uneg)
            + integral(Q(0), (1+A)/b, xpos, upos))/a


def cover(right, chord):
    left = Q(".2087")
    dlo = Q(".06")
    dhi = Q(".655")
    check(circle(left)[0] <= Q(".4"))
    check(circle(dhi)[1] <= Q(".4"))
    largest = circle(right)[0]
    check(circle(dlo)[0] <= (1-largest*largest)/(1+largest*largest))
    count = 0
    worst = Q(0)
    pending = [((left, right), (dlo, dhi), (Q(-1), Q(1)))]
    while pending:
        box = pending.pop()
        value = estimate(box, chord)
        if value <= V:
            count += 1
            worst = max(worst, value)
            continue
        axis = max(range(3), key=lambda i: (box[i][1]-box[i][0])*(8, 4, 1)[i])
        l, r = box[axis]
        check(r-l > Q(1, 10**7))
        m = (l+r)/2
        for segment in [(l, m), (m, r)]:
            pending.append(box[:axis]+(segment,)+box[axis+1:])
    print(f"Chord {chord}: {count} boxes, largest integral bound {float(worst):.8f}.")


def small():
    a, b = Q(".4"), Q(".916")
    check(Q("5.745")**2 > 33)
    check(a*a+b*b < 1)
    check(2*a < b*b)
    check(Q(".95")*2*a < b**3)
    check(Q(".95")*(b/2-a/6) > Q(".36"))
    check(2-Q(".145")/2 < V)
    check(2+a/2-Q(".36") < V)
    check(1-a/2+1/b < V)


if __name__ == "__main__":
    small()
    check(circle(Q(".5"))[0] == Q(".8"))
    check(circle(Q(".557"))[0] >= Q(".85"))
    cover(Q(".5"), False)
    cover(Q(".557"), True)
