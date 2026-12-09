"""Conditional polar-bridge mass and tilt checks at trial volume 119/50."""

import argparse
from fractions import Fraction as F
from math import isqrt
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from diagonal_offsets import diagonal_upper_ranges
from first_turn import later_angles
from joint_turns import crossed_diagonal_slabs, native_case, native_steps, slab_windows
from mixed_times import mixed_steps
from overlap import S, angular_data, tail_steps, up
from section_spans import span_steps
from window_bands import selected_poses


def relaxation_layers(steps):
    """Lower enclosures of the relaxed span ceiling at right endpoints."""
    scale = 10**8
    kappa_upper = F(99498744, scale)
    sqrt_two_lower = F(141421356, scale)
    assert kappa_upper**2 > F(99, 100) and sqrt_two_lower**2 < 2
    highest_span, tail = 6*S, S
    for u, weight, cap in steps:
        right = F(u+weight,S)
        if right > 2*sqrt_two_lower/kappa_upper:
            span = -10*S
        elif right <= 2/kappa_upper:
            span = 6*S
        else:
            m = kappa_upper*right/2
            square = m**2-1
            radical_upper = F(isqrt(square.numerator*scale**2//square.denominator)+1,scale)
            value = S*(m/radical_upper-m+2*sqrt_two_lower)/kappa_upper
            span = value.numerator//value.denominator
        highest_span, tail = min(highest_span,span), min(tail,cap)
        yield u+weight,weight,tail,highest_span


def check_relaxation_witness(directory, steps, grid):
    source = Path(__file__).with_name("polar_relaxation_witness.cpp")
    binary = Path(directory) / "witness"
    subprocess.run([os.environ.get("CXX","c++"),"-std=c++17","-O3",source,"-o",binary],
                   check=True)
    payload = "".join(" ".join(map(str,row))+"\n" for row in relaxation_layers(steps))
    result = subprocess.run([binary,str(grid)],input=payload,text=True,
                            stdout=subprocess.PIPE,check=True)
    volume, first, second = map(F,result.stdout.splitlines())
    print(f"Relaxed integral at least {volume}")
    print(f"Available wing volumes at least {first} and {second}")
    if volume <= F(241,100) or min(first,second) <= F(1,20):
        raise SystemExit("this grid does not certify the fixed-parameter obstruction")


def crossed_diagonal_cap(events, pitch, steps, sector):
    """Integrate the product area of the two diagonal outer-span strips."""
    diagonal = max(max(a,b) for a,b,*_ in events[-1][2])
    determinant = 4*(1-sector**2)/(1+sector**2)
    volume = 0
    for u, weight, prior, upper in diagonal_upper_ranges(events,pitch,steps,F(1)):
        if u >= diagonal:
            cap = F(max(0,upper-u)**2,determinant*S).__ceil__()
            prior = min(prior,cap)
        volume += weight*prior
    return volume


def short_fiber_cap(steps, minimum_height_component, wings):
    """Cap the tail when the indicated wings occupy short fibers."""
    k = minimum_height_component
    area = 1-wings*k/20
    integral = sum(weight*min(F(cap,S),area) if F(u,S) >= 1/k else weight*F(cap,S)
                   for u,weight,cap in steps)
    return integral/S


def verify_marked_slabs(angles, rolls, pitches, absolute=False):
    if absolute:
        threshold, sector, pitch = F(23,10), F(4001,10000), 10010
        direction_step, stride = (1800,6) if angles==299 else (1770,5)
    else:
        threshold, sector, pitch = F(237,100), F(6001,10000), 12010
        direction_step, stride = (1500,4) if angles==299 else (1370,3)
    target = int(threshold*S*S)
    late = later_angles(F(3999,1000), threshold, sector, angles)
    events = angular_data(int(threshold*S), theta_den=angles, roll_den=rolls,
                          pitch_den=pitches, include_diagonal=True, extra_turn=late,
                          max_pitch=pitch, roll_limits=[sector]*up(pitches*pitch,S))
    base = list(span_steps(events,pitch,
                           mixed_steps(events,tail_steps(events),late_turn=True,sector=sector),
                           late_left=F(1)))
    forward, reverse = selected_poses(events,pitch,1024)
    same = S*(1-sector**2)//(1+sector**2)
    cross = (2*S*sector/(1+sector**2)).__ceil__()
    with TemporaryDirectory() as storage:
        windows, polygons = (Path(storage)/name for name in ("windows","polygons"))
        for binary, source in ((windows,"window_bands.cpp"),(polygons,"bisector_polygon.cpp")):
            subprocess.run([os.environ.get("CXX","c++"),"-std=c++17","-O3",
                            Path(__file__).with_name(source),"-o",binary],check=True)
        steps = native_case(windows,target,forward,reverse,base,28,same,(-cross,cross),
                            loss_bands=True)
        bound = crossed_diagonal_slabs(polygons,events,pitch,steps,sector,
                                       direction_step=direction_step,stride=stride,
                                       target=target if absolute else None)
    print(f"Joint volume bound in crossed diagonal sectors: {F(bound,S*S)}")
    if bound >= target:
        raise ArithmeticError("the marked slabs do not exclude the crossed case")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--angle-den", type=int, default=317)
    parser.add_argument("--roll-den", type=int, default=241)
    parser.add_argument("--pitch-den", type=int, default=607)
    parser.add_argument("--witness-grid", type=int,
                        help="also verify a fixed-parameter obstruction for the relaxed integral")
    method = parser.add_mutually_exclusive_group()
    method.add_argument("--crossed", action="store_true",
                        help="also test the case of different material sectors at the two bends")
    method.add_argument("--marked-slabs", action="store_true",
                        help="test crossed sectors with both diagonals and their own slabs")
    method.add_argument("--paired-intercepts", action="store_true",
                        help="retain both diagonal intercepts and their affine difference")
    args = parser.parse_args()
    if args.marked_slabs or args.paired_intercepts:
        verify_marked_slabs(args.angle_den,args.roll_den,args.pitch_den,
                            absolute=args.paired_intercepts)
        return
    threshold, sector = F(119,50), F(2,5)
    pitch = S//10
    target = int(threshold*S*S)
    events = angular_data(int(threshold*S),theta_den=args.angle_den,roll_den=args.roll_den,
                          pitch_den=args.pitch_den,include_diagonal=True,
                          extra_turn=sorted(later_angles(4,threshold,sector,args.angle_den)),
                          max_pitch=pitch,roll_limits=[sector]*up(args.pitch_den*pitch,S))
    if any(not event[2] for event in events):
        raise ArithmeticError("empty compulsory pose list")
    steps = mixed_steps(events,tail_steps(events),late_turn=True,sector=sector)
    initial = list(span_steps(events,pitch,steps,late_left=F(1)))
    with TemporaryDirectory() as directory:
        binary = Path(directory) / "windows"
        source = Path(__file__).with_name("window_bands.cpp")
        subprocess.run([os.environ.get("CXX","c++"),"-std=c++17","-O3",source,"-o",binary],
                       check=True)
        steps = list(native_steps(binary,target,events,pitch,initial,1024,28,
                                  sector=sector,loss_bands=True))
        if args.crossed:
            # This native option restricts the cross-angle bins. The events
            # above still use the general heights, including bridge passages.
            crossed = native_steps(binary,target,events,pitch,initial,1024,28,
                                   sector=sector,loss_bands=True,slab_cover=True)
            cap = crossed_diagonal_cap(events,pitch,crossed,sector)
            print(f"Volume in the different-sector branch at most {F(cap,S*S)}")
            if cap >= target:
                raise SystemExit("these grids do not exclude the different-sector case")
        if args.witness_grid is not None:
            check_relaxation_witness(directory,steps,args.witness_grid)
    subset = max(2*S*S, max(cap for _,cap in slab_windows(
        events,S//2,480,14,steps,sector=F(77,100),use_endpoints=True,use_corner=True)))
    low_tilt = sum(weight*min(cap,23*S//25)
                   if u*9999 >= 10000*S else weight*cap
                   for u,weight,cap in steps)
    print(f"Volume in a bisector-near slab at most {F(subset,S*S)}")
    print(f"Volume at a polar bridge with transverse tilt at most 1/100: {F(low_tilt,S*S)}")
    both_short = short_fiber_cap(steps,F(7,9),2)
    one_short = short_fiber_cap(steps,F(5,6),1)
    print(f"Volume with two nonpositive transverse components at most {both_short}")
    print(f"Volume with one nonpositive component and height component at least 5/6: {one_short}")
    if subset >= 233*S*S//100 or low_tilt >= target:
        raise SystemExit("these grids do not certify the two conditional claims")
    if max(both_short,one_short) >= threshold:
        raise SystemExit("these grids do not certify the transverse sign restrictions")


if __name__ == "__main__":
    main()
