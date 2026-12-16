"""Check swept and companion strips with exact angular covers."""

import argparse
from fractions import Fraction
from math import isqrt
from os import environ
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import joint_turns as j
from verify_staged import compile_checks


TRIAL = Fraction(23, 10)
PITCH_LIMIT = 15976
CLEAR_LENGTH = Fraction(3999, 1000)


BOX_CHECK = r"""
#define main polygon_main
#include "bisector_polygon.cpp"
#undef main

int main() {
    Int pitch_limit, floor, count;
    if (!(std::cin>>pitch_limit>>floor>>count) || count<1 || count>4000) return 1;
    const Box marked{{143265,{70602,70629},{-70819,-70792}},
                     {{71293,71317},{70100,70124}}, {3262,3300},{33,66}};
    const Box first{{143127,{99996,99997},{-882,-855}},
                    {{73889,73913},{67357,67383}}, {2362,2400},{-140,-116}};
    std::vector<Layer> layers(count);
    for (auto& row : layers)
        if (!(std::cin>>row.height>>row.weight>>row.prior>>row.diagonal>>row.span)) return 1;
    for (bool first_crossing : {false,true}) {
        const auto box = first_crossing ? first : marked;
        for (bool cyclic : {false,true}) {
            for (Int sweep : {Int(0),pitch_limit})
                std::cout << volume_cap(box.roll,box.normal,box.p,box.omega,layers,9*scale*scale,
                                        false,true,floor,cyclic,true,0,sweep,
                                        first_crossing ? ExtraSlab::first_crossing
                                                       : ExtraSlab::marked_sweep) << '\n';
        }
    }
    const Box wall{{143265,{99999,100000},{-26,0}},
                   {{71668,71692},{69716,69741}},{5562,5600},{-908,-879}};
    for (bool cyclic : {false,true}) {
        const auto cap = [&](const BoundaryTilt* boundary) {
            return volume_cap(wall.roll,wall.normal,wall.p,wall.omega,layers,9*scale*scale,
                              false,true,floor,cyclic,true,0,pitch_limit,ExtraSlab::marked_sweep,
                              boundary);
        };
        std::cout << cap(nullptr) << '\n';
        Int largest = 0;
        for (int sign : {-1,1}) {
            for (Int p=-51100;p<51100;p+=100) {
                const BoundaryTilt boundary{{p,p+100},sign};
                largest = std::max(largest,cap(&boundary));
            }
        }
        std::cout << largest << '\n';
    }
}
"""


def trial_data(windows, partition):
    angles, rolls, pitches, relative = partition
    target = int(TRIAL * j.S**2)
    late = j.later_angles(CLEAR_LENGTH, TRIAL, Fraction(1), angles,
                          Fraction(866025, 1000000))
    events = j.angular_data(
        int(TRIAL * j.S), theta_den=angles, roll_den=rolls, pitch_den=pitches,
        include_diagonal=True, max_pitch=PITCH_LIMIT,
        roll_limits=[None] * j.up(pitches * PITCH_LIMIT, j.S), extra_turn=late,
    )
    base = j.span_steps(events, PITCH_LIMIT, j.tail_steps(events),
                        late_left=Fraction(1), chord_spans=True)
    steps = list(j.native_steps(windows, target, events, PITCH_LIMIT, base,
                                1024, 2*relative, loss_bands=True))
    return target, events, steps


def check_fixtures():
    source = Path(__file__).resolve().parent
    compiler = environ.get("CXX", "c++")

    with TemporaryDirectory() as temporary:
        directory = Path(temporary)
        windows = directory / "windows"
        subprocess.run([compiler, "-std=c++17", "-O3", source / "window_bands.cpp",
                        "-o", windows], check=True)
        target, events, steps = trial_data(windows, (299, 233, 587, 13))
        layers = list(j.diagonal_steps(events, steps))
        spans = list(j.diagonal_upper_ranges(events, PITCH_LIMIT, steps, Fraction(1), True))
        rows = j.grouped_polygon_layers(layers, 2, spans)
        floor = isqrt(j.S**2 - PITCH_LIMIT**2)
        payload = "".join(" ".join(map(str, row)) + "\n"
                          for row in [(PITCH_LIMIT, floor, len(rows)), *rows])

        probe = directory / "probe.cpp"
        probe.write_text(BOX_CHECK)
        binary = directory / "probe"
        subprocess.run([compiler, "-std=c++17", "-O3", "-I", source, probe, "-o", binary],
                       check=True)
        output = subprocess.run([binary], input=payload, check=True,
                                text=True, capture_output=True).stdout
        caps = tuple(map(int, output.split()))
    expected = (23001196000, 22949376800) * 2 + (23025263000, 22991801800) * 2
    boundary_target = 58*j.S**2//25
    if (len(caps) != 12 or caps[:8] != expected or caps[8:10] != caps[10:]
            or not caps[1] < target < caps[0] or not caps[5] < target < caps[4]
            or not caps[9] < boundary_target < caps[8]):
        raise ArithmeticError(f"unexpected caps {caps}")
    print("Pair intersections and cyclic clipping agree.")
    print(f"Sweep to the marked diagonal: {caps[0]}/{j.S**2} -> {caps[1]}/{j.S**2}")
    print(f"Sweep to a first sector crossing: {caps[4]}/{j.S**2} -> {caps[5]}/{j.S**2}")
    print(f"One-wing boundary: {caps[8]}/{j.S**2} -> {caps[9]}/{j.S**2}")


def orthogonal_tail_caps(steps, ratio):
    scale = j.S
    p = PITCH_LIMIT
    k = isqrt(scale**2 - p**2)
    k2 = isqrt(scale**2 - 2*p**2)
    window = isqrt(j.up(2*scale**4, k**2))+1
    a, b = ratio.numerator, ratio.denominator
    normal_sum = Fraction((a+b)*scale, isqrt(scale**2*(a*a+b*b))+1)
    for u, weight, cap in steps:
        if u >= window:
            width = max(Fraction(1), Fraction(scale**2+p*(2*window+p-2*u), k*scale))
            perpendicular = Fraction(1) if u >= window+41*scale//200 else width*scale/k2
            area = 1-(max(0,normal_sum-width)**2+max(0,normal_sum-perpendicular)**2)/2
            cap = min(cap, (area*scale).__ceil__())
        yield u, weight, cap


def check_orthogonal_pair(ratio, alternate):
    partition = (317, 241, 607, 14) if alternate else (299, 233, 587, 13)
    with TemporaryDirectory() as directory:
        windows, polygon = compile_checks(directory)
        target, events, steps = trial_data(windows, partition)
        steps = list(orthogonal_tail_caps(steps, ratio))
        normals = j.normal_boxes(349 if alternate else 320, ratio, Fraction(1))
        floor = isqrt(j.S**2 - PITCH_LIMIT**2)
        pitch_step = 270 if alternate else 300
        pitches = [(p,min(p+pitch_step,PITCH_LIMIT)) for p in range(0,PITCH_LIMIT,pitch_step)]
        cap = j.polygon_volume(polygon, target, events, steps, pitches, normals,
                               ((3,45),) if alternate else ((2,45),),
                               tight=True, adaptive=True, longitudinal_floor=floor, cyclic=True,
                               marked_slab=True, progressive=True, span_pitch=PITCH_LIMIT,
                               span_left=Fraction(1), chord_spans=True, sweep_pitch=PITCH_LIMIT,
                               orthogonal_pair=True)
    if cap is None:
        raise ArithmeticError("the orthogonal slab cover has an unresolved angular box")
    print(f"Orthogonal slabs, one ratio at least {ratio}, cap {cap}/{j.S**2}.")


def check_small_pitch_bisector(alternate, transverse_ratio=None, pitch_limit=2000,
                               upper_trial=Fraction(23184, 10000), layer_group=None):
    partition = (317, 241, 607, 14) if alternate else (299, 233, 587, 13)
    with TemporaryDirectory() as directory:
        windows, polygon = compile_checks(directory)
        _, events, steps = trial_data(windows, partition)
        target = int(upper_trial*j.S**2)
        floor = isqrt(j.S**2-PITCH_LIMIT**2)
        stride = 270 if alternate else 250
        pitches = [(p,min(p+stride,pitch_limit)) for p in range(0,pitch_limit,stride)]
        normals = ()
        if transverse_ratio is not None:
            pitches = [(0,0)]
            normals = j.normal_boxes(349 if alternate else 320, transverse_ratio, Fraction(1))
        group = layer_group if layer_group is not None else (3 if alternate else 2)
        cap = j.polygon_volume(polygon, target, events, steps, pitches, normals,
                               ((group,45),),
                               tight=True, adaptive=True, longitudinal_floor=floor, cyclic=True,
                               marked_slab=True, progressive=True, span_pitch=PITCH_LIMIT,
                               span_left=Fraction(1), chord_spans=True, sweep_pitch=PITCH_LIMIT)
    scope = (f"bisector with absolute pitch at most {Fraction(pitch_limit, j.S)}" if transverse_ratio is None
             else f"transverse slab with ratio at least {transverse_ratio}")
    if cap is None:
        raise ArithmeticError(f"unresolved {scope}")
    print(f"Slab cap for {scope}, {cap}/{j.S**2}.")


def check_pitch_sector(lo, hi, alternate, one_wing_boundary, early_boundary_check):
    partition = (317, 241, 607, 14) if alternate else (299, 233, 587, 13)
    with TemporaryDirectory() as directory:
        windows, polygon = compile_checks(directory)
        _, events, steps = trial_data(windows, partition)
        target = 58*j.S**2//25
        floor = isqrt(j.S**2-PITCH_LIMIT**2)
        pitch_step = 270 if alternate else 300
        for left in range(lo, hi, pitch_step):
            right = min(left+pitch_step, hi)
            ratio = 1-Fraction(14*right, 25*j.S)
            normals = j.normal_boxes(349 if alternate else 320, ratio, Fraction(1))
            cap = j.polygon_volume(polygon, target, events, steps, [(left,right)], normals,
                                   ((3,45),) if alternate else ((2,45),),
                                   tight=True, adaptive=True, longitudinal_floor=floor, cyclic=True,
                                   marked_slab=True, progressive=True, span_pitch=PITCH_LIMIT,
                                   span_left=Fraction(1), chord_spans=True, sweep_pitch=PITCH_LIMIT,
                                   one_wing_boundary=one_wing_boundary,
                                   early_boundary_check=early_boundary_check)
            if cap is None:
                raise ArithmeticError(f"unresolved pitch band [{left},{right}]/{j.S}")
            print(f"Pitch [{left},{right}]/{j.S}, ratio at least {ratio}, cap {cap}/{j.S**2}.")


def check_sector_transition(alternate, one_sided=False, gated=False):
    partition = (317, 241, 607, 14) if alternate else (299, 233, 587, 13)
    with TemporaryDirectory() as directory:
        windows, polygon = compile_checks(directory)
        _, events, steps = trial_data(windows, partition)
        target = 58*j.S**2//25
        floor = isqrt(j.S**2-PITCH_LIMIT**2)
        stride = 270 if alternate else 300
        lower_pitch = 5600 if gated else 0
        pitches = [(p,min(p+stride,PITCH_LIMIT)) for p in range(lower_pitch,PITCH_LIMIT,stride)]
        cap = j.polygon_volume(polygon, target, events, steps, pitches, (),
                               ((3,45),) if alternate else ((2,45),),
                               tight=True, adaptive=True, longitudinal_floor=floor, cyclic=True,
                               marked_slab=True, progressive=True, span_pitch=PITCH_LIMIT,
                               span_left=Fraction(1), chord_spans=True, sweep_pitch=PITCH_LIMIT,
                               sector_transition=not one_sided and not gated, half_transition=one_sided,
                               gated_transition=gated,
                               absolute_slabs=True)
    if cap is None:
        raise ArithmeticError("unresolved angular box on the slab sector transition")
    if gated:
        condition = "both endpoints gated in the high-ratio sector"
    else:
        condition = "one endpoint ratio at most 4/5" if one_sided else "both endpoint ratios at most 4/5"
    print(f"Full-slab direction change with {condition}, cap {cap}/{j.S**2}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    method = parser.add_mutually_exclusive_group()
    method.add_argument("--orthogonal-pair", type=Fraction)
    method.add_argument("--small-pitch-bisector", action="store_true",
                        help="test an exact bisector with absolute pitch at most 1/50")
    method.add_argument("--bisector-pitch", type=int,
                        help="test an exact bisector at 9279/4000 up to this pitch in units of 1/100000")
    method.add_argument("--transverse-sector", type=Fraction,
                        help="test a unit slab of zero pitch at or above the given ratio")
    method.add_argument("--pitch-sector", nargs=2, type=int, metavar=("LO", "HI"),
                        help="test the pitch-dependent sector at 58/25, in units of 1/100000")
    method.add_argument("--sector-transition", action="store_true",
                        help="test a continuous full-slab direction change at 58/25")
    method.add_argument("--sector-half-transition", action="store_true",
                        help="test a change with one endpoint ratio at most 4/5 at 58/25")
    method.add_argument("--gated-slab-transition", action="store_true",
                        help="test the residual high-ratio full-slab arc with gated endpoints at 58/25")
    parser.add_argument("--one-wing-boundary", action="store_true",
                        help="restrict the pitch-sector test to actual one-wing boundary poses")
    parser.add_argument("--early-boundary-check", action="store_true",
                        help="try the lateral tilt cover before refining a boundary box")
    parser.add_argument("--alternate", action="store_true")
    arguments = parser.parse_args()
    if arguments.one_wing_boundary and arguments.pitch_sector is None:
        parser.error("--one-wing-boundary requires --pitch-sector")
    if arguments.early_boundary_check and not arguments.one_wing_boundary:
        parser.error("--early-boundary-check requires --one-wing-boundary")
    if arguments.pitch_sector:
        lo, hi = arguments.pitch_sector
        if not 0 <= lo < hi <= PITCH_LIMIT:
            parser.error(f"pitch endpoints must satisfy 0 <= LO < HI <= {PITCH_LIMIT}")
        check_pitch_sector(lo, hi, arguments.alternate, arguments.one_wing_boundary,
                           arguments.early_boundary_check)
    elif arguments.sector_transition or arguments.sector_half_transition or arguments.gated_slab_transition:
        check_sector_transition(arguments.alternate, arguments.sector_half_transition,
                                arguments.gated_slab_transition)
    elif arguments.small_pitch_bisector:
        check_small_pitch_bisector(arguments.alternate)
    elif arguments.bisector_pitch is not None:
        if not 1 <= arguments.bisector_pitch <= PITCH_LIMIT:
            parser.error(f"bisector pitch must lie in [1,{PITCH_LIMIT}]")
        check_small_pitch_bisector(arguments.alternate, pitch_limit=arguments.bisector_pitch,
                                   upper_trial=Fraction(9279, 4000),
                                   layer_group=1 if arguments.alternate else 2)
    elif arguments.transverse_sector is not None:
        if not 0 <= arguments.transverse_sector <= 1:
            parser.error("a transverse ratio must lie in [0,1]")
        check_small_pitch_bisector(arguments.alternate,arguments.transverse_sector)
    elif arguments.orthogonal_pair is None:
        check_fixtures()
    elif 0 <= arguments.orthogonal_pair <= 1:
        check_orthogonal_pair(arguments.orthogonal_pair, arguments.alternate)
    else:
        parser.error("a transverse ratio must lie in [0,1]")
