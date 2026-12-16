"""Conditional two-wing exclusion from the shared diagonal intercept."""

import argparse
from fractions import Fraction as F
from math import isqrt
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from typing import NamedTuple, Optional

from bridge_subset import crossed_diagonal_cap
from diagonal_offsets import diagonal_upper_ranges, intercept_limits, offset_cap
from first_turn import later_angles
from joint_turns import crossed_diagonal_slabs, native_case, slab_windows
from mixed_times import mixed_steps
from overlap import S, angular_data, tail_steps, up
from section_spans import inverse_span, span_steps
from window_bands import selected_poses


NATIVE_SCALE = 1000000
WING_PITCH_RANGES = (0, 3000, 8000, 12000, 18000, 34200)


class InterceptCase(NamedTuple):
    pitch: int
    sector: F
    correction: int
    high_mass: int
    low_mass: int
    end_bands: bool = False
    absolute_mask: bool = False
    record_inclination: bool = False
    wing_ratios: Optional[tuple[F,F]] = None
    alternate_low_mass: Optional[int] = None
    k4_density: bool = False
    first_crossing_sine: Optional[F] = None


INTERCEPT_CASES = {
    F(58,25): InterceptCase(9672,F(4001,10000),97200,12200,11000,True,True,True,
                           (F(429,500),F(939,1000)),k4_density=True,
                           first_crossing_sine=F(866025,1000000)),
    F(2329,1000): InterceptCase(10010,F(4001,10000),101000,19000,17500,True,True,True,
                               (F(429,500),F(939,1000)),k4_density=True),
    F(233,100): InterceptCase(10010,F(4001,10000),101000,20500,19400,True,True,True,
                             (F(427,500),F(939,1000)),19390),
    F(117,50): InterceptCase(10010,F(4001,10000),101000,30000,28500,True,True,True),
    F(47,20): InterceptCase(10010,F(4001,10000),101000,37980,34500),
    F(473,200): InterceptCase(10010,F(4001,10000),101000,52980,49500),
    F(59,25): InterceptCase(12596,F(5001,10000),128000,28500,27500,True,True),
    F(2369,1000): InterceptCase(12596,F(5001,10000),128000,38000,34500,True),
    F(237,100): InterceptCase(12010,F(5001,10000),121000,38000,34500),
    F(2373,1000): InterceptCase(12010,F(5001,10000),121000,40000,37000),
    F(297,125): InterceptCase(11850,F(5001,10000),119500,44000,40000),
    F(1189,500): InterceptCase(12010,F(4001,10000),121000,58340,54900),
}


def volume(steps):
    return sum(weight * area for _, weight, area in steps)


def small_tilt_cap(events, pitch, steps):
    """Upper volume at a diagonal polar bridge with transverse tilt at most 7/100."""
    kappa = F(isqrt(S*S-pitch*pitch), S)
    minimum_length = F(3999, 1000)
    eta = F(7, 100)
    k = F(9975, 10000)
    assert k*k + eta*eta < 1
    assert F(inverse_span(215000, kappa, F(1), 6*S), S) < minimum_length
    global_span = F(507, 100)
    cap = F(0)
    for u, width, prior, diagonal in diagonal_upper_ranges(events, pitch, steps, F(1)):
        length = F(u, S)
        area = F(prior, S)
        span = min(global_span, F(diagonal, S))
        if area and length >= F(27, 25) and length > 1/k and span <= minimum_length + length:
            distance = span/2
            if u >= 215000:
                distance = min(distance, max(0, span/2 - length + 1/k))
            distance += F(101, 1000) * F(707107, 1000000)
            margin = max(0, (1+k)*F(707106, 1000000) - 1 - eta*distance*F(1414214, 1000000))
            area = min(area, 1-margin**2)
        cap += F(width, S)*area
    return cap


def core_groups(events, steps):
    """Send outward bounds on the integral of the prior over each height group."""
    window = max(max(a, b) for a, b, *_ in events[-1][2])
    rows = []
    for i in range(0, len(steps), 4):
        group = steps[i:i+4]
        prior = up(NATIVE_SCALE*volume(group), S**2)
        if prior:
            rows.append((group[0][0]*NATIVE_SCALE//S,
                         up(NATIVE_SCALE*sum(weight for _, weight, _ in group), S), prior))
    return "".join(" ".join(map(str, row))+"\n"
                   for row in [(up(NATIVE_SCALE*window, S), len(rows)), *rows])


def check(angles, rolls, pitches, anchored=False, joint=False, core=False, wide=False,
          intercept_case=None, save_payload=None, bridge_band=None, bridge_seed=None,
          wing_profile=False, wing_pitches=False):
    case = INTERCEPT_CASES[intercept_case] if intercept_case is not None else None
    selected_cover = bridge_band is not None or bridge_seed is not None or wing_profile or wing_pitches
    if selected_cover and not (case and case.k4_density):
        raise ValueError("these bridge options require the exact K4 density case")
    if case and angles!=299 and case.alternate_low_mass is not None:
        case = case._replace(low_mass=case.alternate_low_mass)
    if case:
        threshold = intercept_case
    elif wide:
        threshold = F(297, 125)
    elif core:
        threshold = F(2373, 1000)
    elif joint:
        threshold = F(19, 8)
    else:
        threshold = F(1189, 500) if anchored else F(119, 50)
    sector = case.sector if case else F(4001,10000)
    pitch = case.pitch if case else (1101 if wide else 1001) * S // 10000
    if case and case.correction**2*(S*S-pitch*pitch) <= (pitch*NATIVE_SCALE)**2:
        raise ArithmeticError("the pitch correction enclosure is too small")
    if case and case.absolute_mask and pitch>13*S//100:
        raise ArithmeticError("the absolute mask requires the paired yaw span envelope")
    target = int(threshold * S**2)
    first_crossing = (case.first_crossing_sine if case and case.first_crossing_sine is not None
                      else bool(case and case.end_bands))
    late = later_angles(F(3999,1000),threshold,sector,angles,first_crossing=first_crossing)
    if not case and late != later_angles(4, threshold, sector, angles):
        raise ArithmeticError("the compulsory yaw list changes at the shorter length")
    events = angular_data(int(threshold * S), theta_den=angles, roll_den=rolls,
                          pitch_den=pitches, include_diagonal=True,
                          extra_turn=sorted(late),
                          max_pitch=pitch, roll_limits=[sector] * up(pitches * pitch, S))
    if any(not event[2] for event in events):
        raise ArithmeticError("empty compulsory pose list")
    base = list(span_steps(events, pitch,
                           mixed_steps(events, tail_steps(events), late_turn=True, sector=sector),
                           late_left=F(1),chord_spans=bool(case and case.record_inclination)))
    forward, reverse = selected_poses(events, pitch, 1024)
    same = S * (1 - sector**2) // (1 + sector**2)
    cross = (2 * S * sector / (1 + sector**2)).__ceil__()
    with TemporaryDirectory() as storage:
        binary = Path(storage) / "window-bands"
        source = Path(__file__).with_name("window_bands.cpp")
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3", source,
                        "-o", binary], check=True)
        negative = native_case(binary, target, forward, reverse, base, 28, same,
                               (-S, -same), loss_bands=True)
        perpendicular = native_case(binary, target, forward, reverse, base, 28, same,
                                    (-cross, cross), loss_bands=True)
        positive = native_case(binary, target, forward, reverse, base, 28, same,
                               (same, S), loss_bands=True)

    opposite_cap = volume(negative)
    crossed_cap = crossed_diagonal_cap(events, pitch, perpendicular, sector)
    if case and crossed_cap >= target:
        with TemporaryDirectory() as storage:
            polygon = Path(storage) / "bisector"
            source = Path(__file__).with_name("bisector_polygon.cpp")
            subprocess.run([os.environ.get("CXX","c++"),"-std=c++17","-O3",source,
                            "-o",polygon],check=True)
            if case.record_inclination:
                crossed_cap = crossed_diagonal_slabs(polygon,events,pitch,perpendicular,sector,
                                                       target=target,near_axes=True,chord_spans=True)
            else:
                crossed_cap = crossed_diagonal_slabs(polygon,events,pitch,perpendicular,sector)
    print("Opposite signed sectors:", F(opposite_cap, S**2))
    print("Different material axes:", F(crossed_cap, S**2))
    if max(opposite_cap, crossed_cap) >= target:
        raise ArithmeticError("an additional relative sector survives")

    profile = ""
    if wide or case:
        limits = intercept_limits(events, pitch, positive, int(threshold*S), F(1),
                                  target, NATIVE_SCALE)
        if not limits:
            print("The diagonal intercept test excludes all rolls.")
            return
        print(f"Diagonal intercept at most {F(max(row[2] for row in limits), NATIVE_SCALE)} "
              f"over {len(limits)} roll bands.")
        profile = f"{len(limits)}\n"+"".join(" ".join(map(str, row))+"\n" for row in limits)
        if case:
            header = (int(threshold*NATIVE_SCALE),case.correction,
                      int(sector*NATIVE_SCALE),case.high_mass,case.low_mass)
            profile = " ".join(map(str,header))+"\n"+profile
    else:
        intercept = F(1863, 500) if core else (F(1859, 500) if anchored or joint else F(371, 100))
        cap = offset_cap(events, pitch, positive, int(threshold * S), F(1), target,
                         intercept_step=250 if joint or core else 500,
                         stride=3 if joint or core else 5,
                         minimum_intercept=int(intercept*S))
        if cap is None:
            raise ArithmeticError(f"the intercept range from {intercept} survives")
        print(f"Diagonal intercept at least {intercept}: {F(cap, S**2)}")

    if anchored:
        low_tilt = small_tilt_cap(events, pitch, positive)
        print("Volume at a polar bridge with transverse tilt at most 7/100:",
              F((low_tilt*S**2).__ceil__(),S**2))
        if low_tilt >= threshold:
            raise ArithmeticError("this grid does not exclude the small-tilt branch")

    if case:
        low_ratio = F(41,50) if case.record_inclination else (F(171,200) if case.end_bands else F(77,100))
        low_ratio, high_ratio = case.wing_ratios or (low_ratio,F(93,100))
        mass_checks = ((low_ratio,F(case.low_mass,NATIVE_SCALE)),
                       (high_ratio,F(case.high_mass,NATIVE_SCALE)))
    elif wide:
        mass_checks = ((F(77, 100), F(569, 10000)), (F(93, 100), F(603, 10000)))
    elif core:
        mass_checks = ((F(77, 100), F(23, 400)), (F(93, 100), F(3049, 50000)))
    elif joint:
        mass_checks = ((F(77, 100), F(119, 2000)), (F(93, 100), F(3149, 50000)))
    elif anchored:
        mass_checks = ((F(77, 100), F(311, 5000)), (F(93, 100), F(657, 10000)))
    else:
        mass_checks = ((F(77, 100), F(8, 125)), (F(9, 10), F(67, 1000)))
    pitch_bins = 256
    pitch_caps = []
    for ratio, mass in mass_checks:
        caps = list(slab_windows(events,S//2,pitch_bins,14,positive,sector=ratio,
                                 use_endpoints=True,use_corner=True))
        upper = F(max(2 * S**2, max(value for _, value in caps)), S**2)
        print(f"Slab volume at ratio {ratio}: {upper}")
        if threshold - upper <= mass:
            raise ArithmeticError("insufficient guaranteed wing mass")
        if wing_profile or wing_pitches:
            row = []
            for lo, hi in zip(WING_PITCH_RANGES,WING_PITCH_RANGES[1:]):
                cap = max(value for i,(right,value) in enumerate(caps)
                          if i*S//pitch_bins<=hi and lo<=right)
                cap_scaled = up(cap*NATIVE_SCALE,S**2)
                row.append(cap_scaled)
                if wing_profile:
                    print(f"Pitch band [{lo},{hi}]/{S}, subset cap {cap_scaled}/{NATIVE_SCALE}.")
            pitch_caps.append(row)

    if wing_profile:
        return

    if joint or core or wide or case:
        with TemporaryDirectory() as storage:
            binary = Path(storage) / "bridge-joint-wings"
            source = Path(__file__).with_name("bridge_joint_wings.cpp")
            subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3",
                            source, "-o", binary], check=True)
            command = [binary] if angles == 299 else [binary, "--alternate"]
            if case:
                command.append("--intercept-range")
                if case.end_bands:
                    command.append("--end-band-inclination")
                if case.absolute_mask:
                    command.append("--absolute-mask")
                if case.record_inclination:
                    command.append("--record-inclination")
                if case.k4_density:
                    command.extend(("--k4-wall-switch", "--displacements"))
                    if wing_pitches:
                        command.append("--wing-pitches")
                    if bridge_band is not None:
                        command.append(f"--{bridge_band}-only")
                    if bridge_seed is not None:
                        command.extend(("--seed",str(bridge_seed)))
            elif wide:
                command.append("--wide")
            elif core:
                command.append("--core")
            payload = profile+core_groups(events, positive) if core or wide or case else None
            if wing_pitches:
                payload += "".join(" ".join(map(str,row))+"\n" for row in pitch_caps)
            if save_payload is not None and payload is not None:
                save_payload.write_text(payload)
            subprocess.run(command, input=payload, text=True, check=True)

    if bridge_band is not None or bridge_seed is not None:
        print("The selected part of the exact K4 bridge cover is certified under the slab assumptions.")
    else:
        scope = " in exact K4" if case and case.k4_density else ""
        print(f"The two-wing intercept contradiction{scope} is certified under the slab assumptions.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--alternate", action="store_true")
    parser.add_argument("--save-payload", type=Path,
                        help="save the exact native verifier input for a separate replay")
    parser.add_argument("--bridge-band", choices=("low","high"),
                        help="replay one inclination band in the exact K4 density case")
    parser.add_argument("--bridge-seed", type=int, choices=range(32), metavar="INDEX",
                        help="replay one initial orientation box in the exact K4 density case")
    parser.add_argument("--wing-profile", action="store_true",
                        help="compute exact wing mass inputs by slab pitch and stop before the pose cover")
    parser.add_argument("--wing-pitches", action="store_true",
                        help="use separate pitch-dependent wing volumes in the exact K4 pose cover")
    method = parser.add_mutually_exclusive_group()
    method.add_argument("--anchored", action="store_true",
                        help="use the fixed diagonal midpoint to exclude small bridge tilts")
    method.add_argument("--joint", action="store_true",
                        help="enclose the combined capacity of both wings")
    method.add_argument("--core", action="store_true",
                        help="compare the two wings and the core in the same bridge")
    method.add_argument("--wide", action="store_true",
                        help="allow greater slab pitch using roll-dependent intercepts")
    method.add_argument("--intercept-range", type=F, choices=tuple(INTERCEPT_CASES),
                        help="combine upper and lower diagonal intercept bounds at this volume")
    args = parser.parse_args()
    if args.wing_profile and args.wing_pitches:
        parser.error("choose the wing profile alone or use it in the pose cover")
    if args.bridge_seed is not None and not args.alternate and args.bridge_seed>=8:
        parser.error("the primary orientation cover has seeds 0 through 7")
    check(*(317, 241, 607) if args.alternate else (299, 233, 587),
          anchored=args.anchored, joint=args.joint, core=args.core, wide=args.wide,
          intercept_case=args.intercept_range, save_payload=args.save_payload,
          bridge_band=args.bridge_band, bridge_seed=args.bridge_seed, wing_profile=args.wing_profile,
          wing_pitches=args.wing_pitches)
