"""Exact narrow-sector checks at trial volume 23/10."""

from argparse import ArgumentParser
from fractions import Fraction as F
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from bridge_intercept import NATIVE_SCALE, core_groups, intercept_limits
import joint_turns as j
from verify_staged import compile_checks
from window_bands import selected_poses


THRESHOLD, LENGTH = F(23,10), F(3999,1000)
PITCH, SECTOR = 9000, F(7,20)
TARGET = int(THRESHOLD*j.S**2)


def yaw_data(alternate, sine):
    angles, rolls, pitches = (317,241,607) if alternate else (299,233,587)
    events = j.angular_data(
        int(THRESHOLD*j.S), theta_den=angles, roll_den=rolls, pitch_den=pitches,
        include_diagonal=True, max_pitch=PITCH,
        roll_limits=[SECTOR]*j.up(pitches*PITCH,j.S),
        extra_turn=j.later_angles(LENGTH,THRESHOLD,SECTOR,angles,sine),
    )
    steps = j.mixed_steps(events,j.tail_steps(events),late_turn=True,sector=SECTOR)
    base = list(j.span_steps(events,PITCH,steps,late_left=F(1),chord_spans=True))
    forward, reverse = selected_poses(events,PITCH,1024)
    return events, base, forward, reverse


def prove(alternate):
    events, base, forward, reverse = yaw_data(alternate,F(866025,1000000))
    same = j.S*(1-SECTOR**2)//(1+SECTOR**2)
    cross = (2*j.S*SECTOR/(1+SECTOR**2)).__ceil__()
    with TemporaryDirectory() as storage:
        windows, polygon = compile_checks(storage)
        perpendicular = j.native_case(
            windows,TARGET,forward,reverse,base,28,same,(-cross,cross),loss_bands=True)
        cap = j.crossed_diagonal_slabs(
            polygon,events,PITCH,perpendicular,SECTOR,target=TARGET,near_axes=True,chord_spans=True)
    if cap >= TARGET:
        raise ArithmeticError("a crossed sector remains at the trial volume")
    print(f"Crossed-sector cap {F(cap,j.S**2)}")


def low_layers(alternate):
    events, base, forward, reverse = yaw_data(alternate,F(69,80))
    same = j.S*(1-SECTOR**2)//(1+SECTOR**2)
    with TemporaryDirectory() as storage:
        windows = Path(storage)/"windows"
        bridge = Path(storage)/"bridge"
        for binary, source in ((windows,"window_bands.cpp"),(bridge,"bridge_joint_wings.cpp")):
            subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3",
                            Path(__file__).with_name(source), "-o", binary], check=True)
        aligned = j.native_case(
            windows,TARGET,forward,reverse,base,28,same,(same,j.S),loss_bands=True)
        limits = intercept_limits(events,PITCH,aligned,int(THRESHOLD*j.S),F(1),TARGET,NATIVE_SCALE)
        if not limits:
            print("The aligned sector is excluded by the span-intercept test.")
            return
        profile = f"2300000 91000 350000 0 0\n{len(limits)}\n"
        profile += "".join(" ".join(map(str,row))+"\n" for row in limits)
        profile += core_groups(events,aligned)
        command = [bridge,"--intercept-range","--end-band-inclination","--absolute-mask",
                   "--record-inclination","--point-wings","--k4-low-layers"]
        if alternate:
            command.append("--alternate")
        subprocess.run(command,input=profile,text=True,check=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--alternate", action="store_true")
    parser.add_argument("--low-layers", action="store_true",
                        help="check the low-inclination aligned sector for exact K4")
    args = parser.parse_args()
    method = low_layers if args.low_layers else prove
    method(args.alternate)
