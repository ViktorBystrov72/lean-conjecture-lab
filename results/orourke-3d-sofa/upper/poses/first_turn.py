"""Upper bounds from the full first bend and the widths of admissible slabs."""

import argparse
from fractions import Fraction as F
from math import isqrt

from calipers import widest
from mixed_times import mixed_steps
from overlap import S, angular_data, tail_steps, up


def crossing_yaw_sine(length, threshold, through=True):
    """Outward lower endpoint for the sine of the compulsory late yaw."""
    if not through or length < F(3999, 1000) or threshold < F(236, 125):
        return F(0)
    if through is not True and threshold >= F(23,10):
        return min(F(866025,1000000), through)
    if threshold >= F(59,25):
        sine = F(866025,1000000)
    elif threshold >= F(23,10):
        sine = F(69,80)
    else:
        sine = F(83,100)
    return sine if through is True else min(sine, through)


def later_angles(length, threshold, sector, denominator, first_crossing=False):
    """Compulsory yaws past 45 degrees, justified at the first top crossing."""
    square_width = (1 + sector)**2 / (1 + sector**2)
    forced_sine = crossing_yaw_sine(length, threshold, first_crossing)
    angles = []
    for i in range(1, denominator):
        den = denominator**2 + i*i
        sine = F(2*i*denominator, den)
        cosine = F(denominator**2 - i*i, den)
        reach = length*cosine - sine
        if sine > cosine and (
            sine <= forced_sine or (cosine*threshold > 1 and reach > 0 and reach**2 > square_width)
        ):
            angles.append(i)
    return angles


def concentration(width, norm_lo):
    """Upper scaled square mass in a band of given width, in any direction."""
    if width <= 0:
        return 0
    if width >= norm_lo:
        return S
    h = up(width*S, norm_lo)
    if h >= S:
        return S
    if 2*h*h <= S*S:
        return up(282844*h - h*h, 2*S)
    return up(S*S + h*h, 2*S)


def small_component_estimates(sector):
    """Lower bounds for the small component and sum at unit norm."""
    n, d = sector.numerator, sector.denominator
    den = n*n + d*d
    return isqrt(S*S*n*n//den), isqrt(S*S*(n+d)**2//den)


def probability(width, k_lo, k_hi, error, forbidden):
    """Upper band mass with a norm interval and an optional direction condition."""
    upper = concentration(width, k_lo-error)
    if forbidden is None:
        return upper
    small, both = forbidden
    small = small*k_lo//S - error
    both = (both*k_lo-141422*error)//S
    corner = max(0, min(small, (both-width)//2))
    return min(upper, S - 2*corner**2*S//(k_hi+error)**2)


def slab_caps(events, pitch_end, denominator, sector=None, steps=None):
    """Give the maximum body volumes for closed boxes of slab normals."""
    c = max(a for a, *_ in events[-1][2])     # Exact projected diagonal.
    gamma = isqrt(c*c//2-S*S)+1
    if steps is None:
        steps = list(tail_steps(events))
    forbidden = small_component_estimates(sector) if sector is not None else None
    for i in range(up(denominator*pitch_end, S)):
        lo = i*S//denominator
        hi = min(up((i+1)*S, denominator), pitch_end)
        k_lo = isqrt(S*S-hi*hi)
        k_hi = isqrt(S*S-lo*lo)+1
        error = up(hi*gamma, S)
        total = 0
        for u, width, base in steps:
            if u >= 2*c or u*lo >= S*S:
                continue
            first = probability(widest(lo,hi,6*S-2*u), k_lo,k_hi,0,forbidden)
            bound = min(base, first)
            if u >= c:
                second = probability(widest(lo,hi,2*c-2*u), k_lo,k_hi,error,forbidden)
                bound = min(bound,second)
            total += width * bound
        yield hi, total


def upper_bound(threshold, length, sector, angle_den, roll_den, pitch_den, sweeps):
    scaled = threshold*S
    if scaled.denominator != 1:
        raise ValueError("threshold must have a terminating expansion at the verifier scale")
    scaled = int(scaled)
    pitch_limit = up(S*S, scaled)

    def events(limit, sector):
        return angular_data(scaled, theta_den=angle_den, roll_den=roll_den,
                            pitch_den=pitch_den, include_diagonal=True,
                            extra_turn=later_angles(length,threshold,sector,angle_den),
                            max_pitch=limit)

    for _ in range(sweeps):
        wide = events(pitch_limit, F(1))
        caps = list(slab_caps(wide, pitch_limit, pitch_den))
        new_limit = max((end for end,mass in caps if mass >= scaled*S), default=0)
        if not new_limit:
            # Every candidate already lies in the material entrance slab.
            # A cap below target for every unit-slab normal is a contradiction.
            return pitch_limit, None, F(max(mass for _,mass in caps),S*S)
        if new_limit == pitch_limit:
            break
        pitch_limit = new_limit
    wide = events(pitch_limit, F(1))
    sector_cap = F(max(mass for _,mass in slab_caps(wide,pitch_limit,pitch_den,sector)),S*S)
    if sector_cap >= threshold:
        return pitch_limit, sector_cap, None
    late = events(pitch_limit, sector)
    upper = F(sum(width*probability for _, width, probability in
                  mixed_steps(late, tail_steps(late), late_turn=True, sector=sector)),S*S)
    return pitch_limit, sector_cap, upper


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--threshold",type=F,default=F(5,2))
    parser.add_argument("--length", type=F, default=F(4),
                        help="clear length used in the first-crossing test")
    parser.add_argument("--sector",type=F,default=F(4,5))
    parser.add_argument("--angle-den",type=int,default=267)
    parser.add_argument("--roll-den",type=int,default=223)
    parser.add_argument("--pitch-den",type=int,default=541)
    parser.add_argument("--sweeps",type=int,default=16)
    args = parser.parse_args()
    if not (0 < args.sector <= 1 and args.threshold > F(9,5) and args.sweeps >= 1):
        parser.error("supply a valid sector, volume threshold and sweep count")
    if args.length <= 2 or (args.length-2)**2 <= 2:
        parser.error("the diameter bound requires a clear length greater than 2 + sqrt(2)")
    if min(args.angle_den, args.roll_den, args.pitch_den) < 64:
        parser.error("angular denominators must be at least 64")
    assert 141422**2 > 2*S*S
    limit, sector_cap, upper = upper_bound(args.threshold,args.length,args.sector,
                                           args.angle_den,args.roll_den,args.pitch_den,args.sweeps)
    print(f"Assuming V>{args.threshold}, the pitch is at most {F(limit,S)}.")
    if sector_cap is not None:
        print(f"The excluded-sector slab cap is {sector_cap} ({float(sector_cap):.10f}).")
    if upper is not None:
        print(f"The upper integral in the remaining orientations is {upper} ({float(upper):.10f}).")
    if not (upper is not None and upper < args.threshold):
        parser.exit(1, "No contradiction at these settings.\n")
