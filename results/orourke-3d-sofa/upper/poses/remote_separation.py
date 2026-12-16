"""Integer verification of the large-diameter bound in REMOTE_SEPARATION.md."""

import argparse
from fractions import Fraction
from math import isqrt

S = 3_000_000
D = 16_000_000  # 16/3
C = 4_242_641   # upper bound for sqrt(2)
E_MAX = 1_980_000
P_MAX = 960_000
TRIAL = 5_772_000  # 481/250
FLOOR = 2_154_000
SLOPE = 165_000
BASE = 6_570_600
DROP = 428_400
GAIN = 1_344_000


def up(n, d):
    return -(-n // d)


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def tangent(t, h):
    """Propose positive multipliers at a trial squared slab displacement h."""
    a, b = int(D * t), int(D * (1 - t))
    l, k = a, b
    for _ in range(12):
        n = 2*l*k + (l+k)*S
        z, w = l*(k+S)*S//n, k*(l+S)*S//n
        r2 = max(0, ((D*D-h)*l*k*(l*k-S*S) - (l+k)*(l*k-S*S)*S*n
                     - (n*a-D*l*(k+S))**2) // (n*n))
        l = isqrt(max(1, a*a+r2-S*S-z*z*h//(S*S)))
        k = isqrt(max(1, b*b+r2-S*S-w*w*h//(S*S)))
        l = max(l, S*S//k+1)
    return Fraction(l, S), Fraction(k, S)


def disk(i, n):
    """Radii at squared slab displacements 0 and 1, at all stations in a bin."""
    lo, hi = Fraction(i, n), Fraction(i+1, n)
    l, k = tangent(lo, S*S//2)
    den = 2*l*k + l+k
    eta = l*(k+1)/den
    if not (0 < l <= k and l*k > 1 and lo <= eta <= Fraction(1, 2)):
        return None
    radii = []
    for h in (0, S*S):
        r2 = (l*k-1)*((D*D-h)*l*k/den - S*S*(l+k))/den
        r2 -= D*D * max((lo-eta)**2, (hi-eta)**2)
        if r2 <= 0:
            return None
        radii.append(isqrt((r2.numerator-1)//r2.denominator))
    # The same tangent in r^2 works at both ends and thus in between.
    x = min(3*S//4, max(1, isqrt(sum(r*r for r in radii)//2)))
    for h, r in enumerate(radii):
        cost = Fraction(r*r+x*x, 2*x) + Fraction(2, 5)*max(0, lo-Fraction(34, 100))*S
        if D*lo < FLOOR + SLOPE*h + cost:
            return None
    width = (1-eta)*E_MAX
    return radii, up(width.numerator, width.denominator)


def quarter(r, x, y, pieces):
    """Lower area in [0,x] by [0,y] from chords of the concave height."""
    if x == 0 or y == 0:
        return 0
    if x*x+y*y <= r*r:
        return x*y
    # Nonuniform abscissas approach the vertical tangent quadratically.
    last = min(x, r)
    a, h = 0, min(y, r)
    twice = 0
    for j in range(pieces-1, -1, -1):
        b = last - last*j*j//(pieces*pieces)
        k = min(y, isqrt(r*r-b*b))
        twice += (b-a)*(h+k)
        a, h = b, k
    return twice//2


def areas(r, side, pieces):
    """Separate concavity on a square, used only on the corner triangle."""
    def area(x, y):
        return sum(quarter(r, a, b, pieces) for a in (x, S-x) for b in (y, S-y))
    a = area(0, 0)
    b = area(side, 0)-a
    c = area(side, side)-a
    return a, max(0, min(b, (2*b+c)//4))//side


def cavity(n, pieces):
    """Check the two affine bounds for every squared displacement in [0,1]."""
    total, gain = [0, 0], [0, 0]
    count = 0
    for i in range(up(19*n, 100), n//2):
        result = disk(i, n)
        if result:
            radii, side = result
            for j, r in enumerate(radii):
                a, b = areas(r, side, pieces)
                total[j] += 2*a
                gain[j] += b
            count += 1
    base = [D*t//(n*S*S) for t in total]
    slope = [D*g//(n*S) for g in gain]
    print("disks", n, pieces, count, base, slope, flush=True)
    require(base[0] >= BASE and base[1] >= BASE-DROP and min(slope) >= GAIN,
            "insufficient disk area")


def geometric_margins():
    """Exact scalar inequalities used in the continuous reduction."""
    require((C-1)**2 < 2*S*S < C*C and 207*(S+C) < 500*S, "sqrt(2)")
    require(4*D*D > 41*S*S, "diameter lemma")
    # A central point's visit to the corner puts the whole body in the z slab.
    short = isqrt(D*D-2*S*S)
    require(short > 5*S and isqrt(33*S*S)+1-19*short//100 < short, "central slab")
    r = Fraction(isqrt(D*D-S*S), 2*S) - Fraction(C, S)
    require(r*r > 1+(1-Fraction(E_MAX, 2*S))**2, "midpoint")
    s = isqrt(D*D-E_MAX**2)
    k = isqrt(S*S-P_MAX**2)
    require(P_MAX*s > (S+E_MAX)*S, "pitch bound")
    require(D-S > isqrt(33*S*S//2)+1 and S*S > 3*P_MAX**2, "forced yaw")
    require(TRIAL*k > C*S and 2*k > C, "strip width")
    require(S*S+P_MAX**2 < (106*S//100)**2, "normal norm")
    require(k*s > (106*S//100)*E_MAX and D*S-k*s <= 2*S*S//5, "station")
    # Only boxes with E <= 1/4 use the deeper end layers.
    small = S//4
    s_small = isqrt(D*D-small**2)
    require(k*s_small > (2*C+isqrt(4*S*S+small**2)+1)*S+P_MAX*small,
            "choice of corner")
    require(k*s > 2*(S+P_MAX)*C, "positive outer spans")
    require(2*(FLOOR+SLOPE)*S < k*(TRIAL+(BASE-DROP)*s//D)-C*S,
            "disjoint base layers")
    require(2*((FLOOR+SLOPE)*S+up(2*(72*S//100)**2, 3))
            < k*(TRIAL+(BASE-DROP)*s_small//D)-C*S, "disjoint deep layers")


def cap(box, m, steps):
    """Outward upper volume in units 1/S. Zero denotes an excluded box."""
    (e, E), (p, P), (q, Q), (j, J) = box
    s = isqrt(D*D-E*E)
    if p > Q or q*s > (S+E)*S:
        return 0
    P = min(P, Q)
    q = max(p, q)
    k = isqrt(S*S-P*P)
    K = isqrt(S*S-p*p)+1
    g = isqrt(S*S+p*p)
    G = isqrt(S*S+P*P)+1
    h = min(S, e+D*q//S)**2
    H = min(S, E+up(D*Q, S))**2
    hole = (BASE-up(DROP*H, S*S)+GAIN*e//S)*s//D
    span = 2*C+isqrt(2*S*S-j*j)+1
    d = k*(TRIAL+hole)//(2*S)
    if 2*d > span:
        return 0
    # Project the two cuts of the most inclined slab.
    lam = isqrt(S*S-Q*Q)
    slope = q*S//K
    slope_hi = up(Q*S, k)
    x = lam-up(slope_hi*P, S)
    norm_hi = S+up(slope_hi*G, S)
    # Marker slab tails and common depths.
    length = isqrt(2*S*S-J*J)-up(P*J, S)
    half = up(K, 2)
    depth = (FLOOR+SLOPE*h//(S*S)-up(3*P*P, 8*S)
             -up(34*(D*S-k*s), 100*S)-up(53*E, 100))
    require(0 < depth < d and length > 0, "depth or length")

    def tail(x):
        return S*max(0, length-2*max(0, x))**2//(2*length**2)

    centered = 2*tail(half)
    extra = 0
    if E <= S//4:
        shift = E + up(J, 2) + up(P*(2*(span-2*C)+3*S), 4*S)
        left = 0
        for i in range(1, steps+1):
            u = (72*S//100)*i//steps
            right = 2*max(0, u-shift)**2//(3*S)
            extra += (right-left)*2*min(centered, tail(u))
            left = right

    def loss(halfspan):
        value = extra
        left = 0
        for i in range(1, m+1):
            right = depth*i//m
            t = halfspan-right
            b = p*t//S
            paired = min(S//2+centered, 2*(tail(half-b)+tail(half+b)))
            mark = min(S, 828*S*max(0, g-K+2*b)//(1000*G))
            tilt = min(S, 828*S*max(0, x-S+2*slope*t//S)//(1000*norm_hi))
            value += (right-left)*max(paired, mark, tilt)
            left = right
        return value

    # The lost area also raises the lower bound on d. Reuse it once.
    first = loss(d)
    v = up(span*S-first, k)-hole
    if v < TRIAL:
        return v
    return up(span*S-loss(d+first//(2*S)), k)-hole


def cover(alternate):
    """Bisect closed parameter boxes until each cap is strictly below TRIAL."""
    weights = (2, 6, 8, 1) if alternate else (2, 5, 7, 1)
    m, steps = (19, 71) if alternate else (16, 50)
    pending = [((0, E_MAX), (0, P_MAX), (0, P_MAX), (0, S))]
    nodes = leaves = largest = 0
    while pending:
        box = pending.pop()
        nodes += 1
        v = cap(box, m, steps)
        if v < TRIAL:
            leaves += 1
            largest = max(largest, v)
            continue
        side = max(range(4), key=lambda j: weights[j]*(box[j][1]-box[j][0]))
        a, b = box[side]
        if b-a < 2:
            raise ArithmeticError(f"Unresolved {box} with cap {v}")
        mid = (a+b+int(alternate))//2
        for pair in ((a, mid), (mid, b)):
            pending.append(box[:side]+(pair,)+box[side+1:])
    print("walls", m, steps, nodes, leaves, largest, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--alternate", action="store_true")
    args = parser.parse_args()
    geometric_margins()
    cavity(*((11500, 64) if args.alternate else (8000, 48)))
    cover(args.alternate)


if __name__ == "__main__":
    main()
