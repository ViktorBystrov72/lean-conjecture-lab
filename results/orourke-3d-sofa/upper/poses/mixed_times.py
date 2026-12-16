"""A shared material-axis bound for windows at two different times of one turn."""
import argparse
from fractions import Fraction as F
from math import isqrt

from overlap import S, angular_data, tail_steps, up
from wing_offsets import offset_steps

WING_SLAB = F(635712367, 250000000)


def lower_component(slope, cosine, sine, scale):
    """Lower bound for slope*cos(roll)*sqrt(1+q^2) - |sin(roll)|*q."""
    longitudinal = slope*cosine//S
    qmax = isqrt(max(0,scale*scale-S*S))+1
    # An unrestricted lower bound, exact at the unconstrained stationary point.
    unrestricted = isqrt(max(0, longitudinal*longitudinal-sine*sine))
    if longitudinal < sine:
        unrestricted = -up(sine*qmax, S)
    restricted = min(longitudinal*isqrt(S*S+(qmax*i//24)**2)//S
                     - up(sine*up(qmax*(i+1),24),S) for i in range(24))
    return max(unrestricted, restricted)


def profile(event, which, sector=F(1, 2)):
    sn, cs, boxes = event   # sn and cs are upper enclosures with error <= 1.
    slope = (sn-1)*S//cs if which == "x" else (cs-1)*S//sn
    n, d = sector.numerator, sector.denominator
    cos_sector = isqrt(S*S*d*d//(n*n+d*d))
    sin_sector = isqrt(S*S*n*n//(n*n+d*d))+1
    result = []
    for a,b,c,sine_lo,cu,du in boxes:
        if d*sine_lo > n*cu:
            continue
        # phi is measured to the same oriented material axis on the entire
        # lower turn. Its sign need not be fixed.
        cosine = max(c, cos_sector)
        sine = min(du, sin_sector)
        scale = up(a*sn,S)
        component = lower_component(slope,cosine,sine,scale)
        result.append((a,b,component))
    # A row with larger lengths and a smaller lower gradient bound is weaker.
    # Retain every undominated possibility.
    front = []
    for a,b,g in sorted(set(result),key=lambda t: (-t[0],-t[1],t[2])):
        if not any(A>=a and B>=b and G<=g for A,B,G in front):
            front.append((a,b,g))
    return front


def mixed_steps(events, base, late_turn=False, sector=F(1, 2)):
    # In the shorter proof the right interval always comes from the diagonal.
    later = [event for event in events if event[0] >= event[1]] if late_turn else events[-1:]
    right_events = [profile(event, "x", sector) for event in later]
    comparisons = [profile(event, "y", sector) for event in events]
    comparisons = [(max(row[1] for row in rows), rows) for rows in comparisons]
    minimum_threshold = 21*S//10 if late_turn else 12*S//5
    for u, width, original in base:
        if u < minimum_threshold:
            yield u,width,original
            continue
        overall = original
        for event in right_events:
            worst = 0
            for a, b, g in event:
                if a + b <= u:
                    continue
                best = S
                for most_b, rows in comparisons:
                    if a + most_b > u:
                        continue
                    cap = max(min(S, up(max(0, a+b+A+B-2*u)*S, g+G))
                              if g+G > 0 else S for A, B, G in rows)
                    best = min(best, cap)
                worst = max(worst, best)
                if worst >= overall:
                    break
            overall = min(overall, worst)
        yield u, width, overall


def evaluate(events, threshold, wings, late_turn=False):
    generic = list(tail_steps(events))
    if wings:
        extra = {u: p for u,_,p in offset_steps(events,threshold,WING_SLAB)}
        base = [(u,w,min(p, extra.get(u,0))) for u,w,p in generic]
    else:
        base = generic
    return F(sum(w*p for _,w,p in mixed_steps(events,base,late_turn)), S*S)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--threshold",default="53/20")
    parser.add_argument("--wings",action="store_true")
    parser.add_argument("--angle-den",type=int,default=256)
    parser.add_argument("--roll-den",type=int,default=512)
    parser.add_argument("--pitch-den",type=int,default=1024)
    parser.add_argument("--clear-length",type=int,choices=(4,6),
                        help="include later obligatory angles at this clear length or greater")
    args=parser.parse_args()
    threshold=F(args.threshold)
    if threshold < F(21,8) or (args.wings and threshold < F(53,20)):
        parser.error("threshold is below the sector or mass hypothesis")
    assert 5*89442**2 < 4*S*S and 5*44722**2 > S*S
    assert (S*threshold).denominator == 1
    extra = []
    if args.clear_length:
        if args.wings:
            parser.error("run the one-pose wing comparison on the earlier angles separately")
        length_sq = args.clear_length**2
        for i in range(1,args.angle_den):
            sin = F(2*i*args.angle_den, args.angle_den**2+i*i)
            cos = F(args.angle_den**2-i*i, args.angle_den**2+i*i)
            if cos < sin < F(length_sq-2,length_sq+2):
                extra.append(i)
        if not extra:
            parser.error("angle denominator supplies no angles beyond the diagonal")
    events=angular_data(int(S*threshold),theta_den=args.angle_den,roll_den=args.roll_den,
                        pitch_den=args.pitch_den,include_diagonal=True,extra_turn=extra)
    value=evaluate(events,threshold,args.wings,bool(extra))
    print(f"Under V>{threshold} the tail integral is at most {value} ({float(value):.9f}).")
    if threshold == F(21,8) and args.clear_length:
        assert value < threshold
    if threshold == F(53,20) and not args.clear_length:
        assert value < threshold
