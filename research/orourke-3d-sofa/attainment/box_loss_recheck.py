"""Independent interval proof of the three projection bounds in BOX_LOSS.md."""

from fractions import Fraction as R


A = R(707107, 1000000)


def excess(t, x):
    """Mean of (Z-x)_+ by rectangle or triangle integration."""
    c = (1-t*t)/(1+t*t)
    s = 2*t/(1+t*t)
    if s > c:
        c, s = s, c
    if x < 0:
        raise ArithmeticError("expected a nonnegative threshold")
    if 2*x >= c+s:
        return R(0)
    if 2*x <= c-s:
        return ((c/2-x)**2+s*s/12)/(2*c)
    return ((c+s)/2-x)**3/(6*c*s)


def pitch(t):
    return 2*t/(1+t*t), (1-t*t)/(1+t*t)


def check(row):
    m, loss, p, start, cut, charge = map(R, row)

    def box(a, b, x, y, mode, depth):
        t = (a+b)/2
        delta = (b-a)*A
        p0, l0 = pitch(x)
        p1, l1 = pitch(y)
        if p0 > p or a*a+2*a > 1:
            return 0
        d = cut if mode == "joint" else R(21, 50)
        value = R(0)
        if mode != "slab":
            if l1*(m-d) <= 2*A or 2*d >= m:
                raise ArithmeticError("invalid gate cutoff")
            r = A+delta-l1*m/4
            value = (excess(t, r)-excess(t, r+l1*d/2))*4/l1
        if mode != "gate":
            # The first threshold decreases in pitch and the second increases.
            if m/2-d <= p1/2:
                raise ArithmeticError("nonmonotone first slab endpoint")
            u = (1-p0*(m-2*d))/(2*l0)+delta
            v = (1+p1*m)/(2*l1)+delta
            value += 2*(m-d)*(excess(t, u)-excess(t, v))/(v-u)
        target = {"joint": loss, "gate": charge, "slab": loss-charge}[mode]
        if value >= target:
            return 1
        if depth >= 40:
            raise ArithmeticError((row, mode, a, b, x, y, value))
        if b-a >= y-x or mode == "gate":
            return (box(a, t, x, y, mode, depth+1)
                    + box(t, b, x, y, mode, depth+1))
        u = (x+y)/2
        return (box(a, b, x, u, mode, depth+1)
                + box(a, b, u, y, mode, depth+1))

    k = 0
    while pitch(R(k, 10000))[0] < p:
        k += 1
    if k >= 10000:
        raise ArithmeticError("invalid pitch range")
    ranges = {"joint": start, "gate": R(0), "slab": R(38, 100)}
    return [box(t, R(83, 200), R(0), R(k, 10000), mode, 0)
            for mode, t in ranges.items()]


if __name__ == "__main__":
    for line in """2 .210 .24 .150 .43 .120
2.04 .220 .24 .160 .43 .125
2.10 .242 .27 .162 .45 .136
2.15 .255 .29 .165 .46 .143
2.20 .272 .29 .18 .46 .153""".splitlines():
        data = line.split()
        print(data[0], *check(data), flush=True)
