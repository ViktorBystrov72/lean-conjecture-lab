"""Exact orientation boxes for the square-tube overlap and a fiber tail bound."""
from fractions import Fraction as F
from math import isqrt

S = 100000
TARGET = F(107, 40)
ANGLE_DEN = 256
ROLL_DEN = 512
PITCH_DEN = 1024



def up(a, b):
    """Ceiling integer division by b > 0."""
    return -(-a // b)


def unit(t, n):
    den = n*n+t*t
    return 2*t*n*S//den, (n*n-t*t)*S//den


def peak(a, b, c, d):
    """Upper scaled peak of uniforms with widths a/S, b/S, c/S, d/S.

    Inclusion-exclusion integrates the convolution exactly. Zero widths
    represent point masses and disappear before applying the formula.
    """
    v = sorted(i for i in (a, b, c, d) if i)
    if not v:
        raise ArithmeticError("degenerate orientation box")
    D = sum(v)
    if 2*v[-1] >= D:
        return up(S*S, v[-1])
    if len(v) == 3:
        # For three widths with the triangle inequality all singletons contribute.
        x, y, z = v
        return up(S*S*(D*D-(D-2*x)**2-(D-2*y)**2-(D-2*z)**2), 8*x*y*z)
    x, y, z, w = v
    # Nonzero terms have at most two selected widths. Opposite pairs
    # contribute the two opposite positive parts. Singletons all contribute,
    # and triple positive parts vanish by 2*max < D.
    numerator = D**3-sum((D-2*i)**3 for i in v)
    numerator += sum(abs(D-2*(x+i))**3 for i in (y, z, w))
    return up(S*S*numerator, 48*x*y*z*w)


def angular_data(T, theta_den=ANGLE_DEN, roll_den=ROLL_DEN, pitch_den=PITCH_DEN,
                 include_diagonal=False, extra_turn=(), max_pitch=None,
                 roll_limits=None):
    # Material roll is defined modulo pi/2 by the square. Its half-angle
    # parameter lies in [-sqrt(2)+1,sqrt(2)-1], contained in [-5/12,5/12].
    rolls = []
    last = up(5*roll_den, 12)
    for j in range(-last, last):
        sp, cp = unit(2*j+1, 2*roll_den)
        # Each sine/cosine has derivative in tan(phi/2) bounded by two.
        err = up(S, roll_den)+2
        rolls.append((sp, cp, err))
    pitches = []
    pitch_count = up(pitch_den*S, T)
    if max_pitch is not None:
        pitch_count = min(pitch_count, up(pitch_den*max_pitch, S))
    pitch_end = up(S*S, T) if max_pitch is None else min(up(S*S, T), max_pitch)
    for j in range(pitch_count):
        p_lo = j*S//pitch_den
        p_hi = min(up((j+1)*S, pitch_den), pitch_end)
        k_lo = isqrt(S*S-p_hi*p_hi)
        p = (p_lo+p_hi)//2
        rad = max(p-p_lo, p_hi-p)
        pitches.append((p, rad, k_lo, None if roll_limits is None else roll_limits[j]))
    angles = [unit(i, theta_den)
              for i in range(up(theta_den*3, 20), theta_den*41//100+2)]
    angles = [(s, c) for s, c in angles if s+1 < c]
    angles.extend(unit(i, theta_den) for i in extra_turn)
    if include_diagonal:
        component = isqrt(S*S//2)
        angles.append((component, component))
    events = []
    for sin, cos in angles:
        choices = []
        for sp, cp, err in rolls:
            # Projected components of each moving-side normal are sums
            # of one term with pitch p and one independent of p.
            max_scale = 0
            # The scale enclosure increases with the upper pitch endpoint.
            # The first surviving box in reverse order gives the same maximum.
            sin_lo = max(0, abs(sp)-err)
            cos_hi = cp+err
            for p, rad, k_lo, ratio in reversed(pitches):
                if ratio is not None and sin_lo*ratio.denominator >= cos_hi*ratio.numerator:
                    continue
                # Using floor-rounded p*cos, sin, cp, sp, and then subtracting
                # all error before taking a lower scaled magnitude.
                pc = p*cos//S
                ps = p*sin//S
                errtotal = rad+2*err+10
                mx1 = max(0, abs(pc*cp + sin*sp)//S-errtotal)
                mx2 = max(0, abs(pc*sp - sin*cp)//S-errtotal)
                my1 = max(0, abs(ps*cp - cos*sp)//S-errtotal)
                my2 = max(0, abs(ps*sp + cos*cp)//S-errtotal)
                ux = peak(max(0, p-rad), k_lo*sin//S, mx1, mx2)
                uy = peak(max(0, p-rad), k_lo*cos//S, my1, my2)
                if ux+uy >= T:
                    max_scale = up(S*S, k_lo)
                    break
            if max_scale:
                choices.append((up(max_scale*S, sin), up(max_scale*S, cos),
                                max(cp-err, 1), sin_lo, cos_hi, abs(sp)+err))
        if roll_limits is None:
            assert choices
        events.append((sin+1, cos+1, choices))
    return events


def exact_cap(size, sc, a, b, au, bu):
    h = up(size*sc, S*S)
    if h <= 0:
        return 0
    if h >= S:
        return S
    # The two extreme triangular caps of side q have total mass q^2/(ab).
    # q is truncated at the smaller side so both remain in the triangles.
    q = max(0, min(b, (a+b-h)//2))
    return min(S, up(h*S, a), S-(q*q*S//(au*bu)))


def tail_steps(events):
    """Yield (left endpoint, width, probability upper bound) in scaled integers."""
    # This bound is insensitive to which interval is the incoming one.
    maxima = [(max(max(a, b) for a, b, *_ in choices),
               max(min(a, b) for a, b, *_ in choices)) for _, _, choices in events]
    top = min(a+b for a, b in maxima)
    step = S//1000
    # For each box, retain the nonincreasing lower envelope of the comparison
    # sums once their cutoffs have been passed.
    shifts = []
    for sin, cos, boxes in events:
        rows = []
        for a, b, c, d, cu, du in boxes:
            a, b = max(a, b), min(a, b)
            ranked = sorted((max(a, min(a, A)+min(b, B)), A+B) for A, B in maxima)
            cuts = []
            for cutoff, length in ranked:
                if not cuts or length < cuts[-1][1]:
                    cuts.append((cutoff, length))
            rows.append((a+b, c, d, cu, du, cuts))
        shifts.append((sin*cos, rows))
    # Above each active pose's total, that roll box by itself gives a zero tail.
    # Using the trivial probability bound one for the first three quarters
    # of the integration domain saves work and gives an upper bound.
    for u in range(0, top, step):
        upper = S
        if u > top*3//4:
            for sc, boxes in shifts:
                worst = 0
                for total, c, d, cu, du, cuts in boxes:
                    if total <= u:
                        continue
                    length = None
                    for cutoff, v in cuts:
                        if cutoff > u:
                            break
                        length = v
                    cap = S if length is None else exact_cap(total+length-2*u, sc, c, d, cu, du)
                    worst = max(worst, cap)
                    if worst >= upper:
                        break
                upper = min(upper, worst)
        yield u, min(top-u, step), upper


def tail_check(events):
    return F(sum(width * upper for _, width, upper in tail_steps(events)), S*S)

if __name__ == "__main__":
    assert (TARGET*S).denominator == 1
    events = angular_data(int(TARGET*S))
    bound = tail_check(events)
    boxes = sum(len(event[-1]) for event in events)
    print(f"{len(events)} mandatory angles and {boxes} surviving angle/roll boxes.")
    print(f"Conditional volume at most {bound}; threshold {TARGET}.")
    assert bound < TARGET
