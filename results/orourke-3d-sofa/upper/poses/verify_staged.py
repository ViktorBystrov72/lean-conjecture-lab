"""Reproduce the all-trajectory bounds by staged exact enclosures."""

import argparse
from fractions import Fraction as F
from functools import partial
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import joint_turns as j
from bridge_intercept import INTERCEPT_CASES, check


STAGES = {F(297,125): (11585,False), F(2373,1000): (12006,True)}
CROSSING_THRESHOLD = F(237,100)
END_BAND_TRIAL = F(2369,1000)
ABSOLUTE_BRIDGE_TRIAL = F(59,25)
CHORD_TRIAL = F(47,20)
ABSOLUTE_CHORD_TRIAL = F(117,50)
HEIGHT_ANCHOR_TRIAL = F(233,100)
PLACED_DENSITY_TRIAL = F(2329,1000)
ROUNDED_THRESHOLD = CROSSING_THRESHOLD-F(1,j.S**2)


def compile_checks(storage):
    windows, polygon = (Path(storage)/name for name in ("windows", "polygon"))
    for binary, file in ((windows, "window_bands.cpp"), (polygon, "bisector_polygon.cpp")):
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3",
                        Path(__file__).with_name(file), "-o", binary], check=True)
    return windows, polygon


def prove(threshold, alternate):
    if threshold == CROSSING_THRESHOLD:
        prove_first_crossing(alternate)
        return
    if threshold in (END_BAND_TRIAL,ABSOLUTE_BRIDGE_TRIAL):
        prove_end_band_trial(alternate,threshold)
        return
    if threshold in (CHORD_TRIAL, ABSOLUTE_CHORD_TRIAL, HEIGHT_ANCHOR_TRIAL, PLACED_DENSITY_TRIAL):
        prove_chord_trial(alternate, threshold=threshold)
        return
    target = int(threshold*j.S*j.S)
    proof = INTERCEPT_CASES[threshold]
    angles, rolls, pitches, relative = (317,241,607,14) if alternate else (299,233,587,13)
    length = F(39999,10000) if alternate else F(3999,1000)
    samples = 1024
    prefix_pitch, marked_prefix = STAGES[threshold]
    settings = (threshold,length,angles,rolls,pitches,relative,samples,100)
    shared = dict(extra_sectors=tuple(map(F,("7/10","3/5","1/2","2/5"))),
                  use_continuous_spans=True,use_paired_spans=True,
                  use_corner=True,use_oriented_sectors=True,use_slab_endpoints=True,
                  prefer_bisectors=True,use_diagonal_offsets=True)
    polygon_options = dict(tight=True,adaptive=True,end_bands=True,cyclic=True)
    with TemporaryDirectory() as storage:
        windows, polygon = compile_checks(storage)
        band_steps = partial(j.native_steps,windows,target,loss_bands=True)
        pitch_check = partial(j.native_pitch_band,polygon,target,**polygon_options,
                              marked_slab=marked_prefix)
        bisector_check = partial(j.native_bisectors,polygon,target,**polygon_options,
                                 marked_slab=marked_prefix)

        def finish():
            initial_sector, cut = F(1), F(4,5)
            events = j.angular_data(
                int(threshold*j.S),theta_den=angles,roll_den=rolls,pitch_den=pitches,
                include_diagonal=True,extra_turn=j.later_angles(length,threshold,initial_sector,angles),
                max_pitch=prefix_pitch,roll_limits=[initial_sector]*j.up(pitches*prefix_pitch,j.S))
            steps = j.span_steps(
                events,prefix_pitch,
                j.mixed_steps(events,j.tail_steps(events),late_turn=True,sector=initial_sector),
                late_left=F(1))
            bands = list(band_steps(events,prefix_pitch,steps,samples,relative*2,sector=initial_sector))
            cap = j.native_sector_band(polygon,target,events,bands,prefix_pitch,cut,initial_sector)
            if cap is not None:
                print(f"Volume cap {F(cap,j.S*j.S)} for ratios at least {cut}.")
                initial_sector = cut
            marked_bands = partial(band_steps,crossed_check=partial(j.crossed_diagonal_slabs,polygon))
            updated_pitch = partial(pitch_check,marked_slab=True)
            updated_bisector = partial(bisector_check,marked_slab=True)
            if not j.certify(
                *settings,**shared,band_steps=marked_bands,
                pitch_check=updated_pitch,bisector_check=updated_bisector,
                sector_check=partial(j.native_sector_band,polygon,target),
                initial_slab=(prefix_pitch,initial_sector),
                bridge_pitch=proof.pitch,bridge_sector=proof.sector,
                bridge_check=partial(check,angles,rolls,pitches,intercept_case=threshold)
            ):
                raise ArithmeticError("the concluding refinement did not exclude the target")

        first_bands = partial(band_steps,crossed_check=partial(j.crossed_diagonal_slabs,polygon)) \
            if marked_prefix else band_steps
        if not j.certify(
            *settings,**shared,band_steps=first_bands,
            pitch_check=pitch_check,bisector_check=bisector_check,
            bridge_pitch=prefix_pitch,bridge_sector=F(1),bridge_check=finish
        ):
            raise ArithmeticError("the initial slab refinement did not reach the required pitch")
    print(f"Certified upper bound {threshold}.")


def check_rounded_geometry():
    """Keep the geometric cutoffs valid at one volume lattice step below the trial."""
    threshold = CROSSING_THRESHOLD
    bound = ROUNDED_THRESHOLD
    pitch = F(j.up(j.S**2,int(threshold*j.S)),j.S)
    if not (1/bound < pitch and bound > F(473,200) and bound > F(117,50)):
        raise ArithmeticError("insufficient initial or terminal margin")
    for denominator in (587,607):
        if (denominator/bound).__ceil__() != (denominator/threshold).__ceil__():
            raise ArithmeticError("initial pitch partition changes")
    cosines = [F(935,1657)]
    for denominator in (299,317):
        cosines.extend(F(denominator**2-i*i,denominator**2+i*i)
                       for i in range(1,denominator))
    if any(threshold*cosine > 1 >= bound*cosine for cosine in cosines):
        raise ArithmeticError("a compulsory angle loses its height comparison")
    if not F(56,65) < F(69,80):
        raise ArithmeticError("the first-crossing angle does not cover the replay")


def prove_first_crossing(alternate, rounded=False):
    """Certify the slab prefix, then use the longer compulsory yaw range."""
    threshold = CROSSING_THRESHOLD
    if rounded:
        check_rounded_geometry()
    length = F(3999,1000)
    target = int(threshold*j.S**2)
    pitch_prefix, ratio_prefix = 12596, F(19,20)
    samples = 1024
    shared = dict(use_continuous_spans=True,use_paired_spans=True,use_corner=True,
                  use_oriented_sectors=True,use_slab_endpoints=True,prefer_bisectors=True,
                  use_diagonal_offsets=not rounded)
    polygon_options = dict(tight=True,adaptive=True,end_bands=True,cyclic=True,marked_slab=True)
    with TemporaryDirectory() as storage:
        windows, polygon = compile_checks(storage)
        plain_bands = partial(j.native_steps,windows,target,loss_bands=True)
        marked_bands = partial(plain_bands,crossed_check=partial(j.crossed_diagonal_slabs,polygon))
        options = dict(
            band_steps=marked_bands,
            pitch_check=partial(j.native_pitch_band,polygon,target,**polygon_options),
            bisector_check=partial(j.native_bisectors,polygon,target,**polygon_options),
            sector_check=partial(j.native_sector_band,polygon,target),
        )
        if not j.certify(
            threshold,length,299,233,587,13,samples,100,**shared,**options,
            extra_sectors=tuple(map(F,("7/10","3/5","1/2","2/5"))),
            bridge_pitch=pitch_prefix,bridge_sector=F(1),bridge_check=lambda: None,
        ):
            raise ArithmeticError("the slab-pitch prefix did not certify its bound")

        # The wider pitch enclosure used for this separate ratio calculation.
        pitch_for_ratio = 12846
        events = j.angular_data(int(threshold*j.S),theta_den=299,roll_den=233,pitch_den=587,
            include_diagonal=True,extra_turn=j.later_angles(length,threshold,F(1),299),
            max_pitch=pitch_for_ratio,roll_limits=[None]*j.up(587*pitch_for_ratio,j.S))
        base = j.span_steps(events,pitch_for_ratio,j.tail_steps(events),late_left=F(1))
        steps = list(plain_bands(events,pitch_for_ratio,base,samples,26))
        cap = j.native_sector_band(polygon,target,events,steps,pitch_for_ratio,ratio_prefix,F(1))
        if cap is None:
            raise ArithmeticError("the slab-ratio prefix did not certify its bound")
        print(f"Volume cap {F(cap,j.S**2)} for ratios at least {ratio_prefix}.")

        angles, rolls, pitches, relative = (317,241,607,14) if alternate else (299,233,587,13)
        bridge_bound = F(473,200) if rounded else threshold
        proof = INTERCEPT_CASES[bridge_bound]
        if not j.certify(
            threshold,length,angles,rolls,pitches,relative,samples,70,**shared,**options,
            extra_sectors=tuple(map(F,("4/5","7/10","3/5","1/2","2/5"))),
            initial_slab=(pitch_prefix,ratio_prefix),first_crossing=F(56,65),
            bridge_pitch=proof.pitch,bridge_sector=proof.sector,
            bridge_check=partial(check,angles,rolls,pitches,intercept_case=bridge_bound),
        ):
            raise ArithmeticError("the first-crossing refinement did not exclude the target")
    print(f"Certified upper bound {ROUNDED_THRESHOLD if rounded else threshold}.")


def prove_end_band_trial(alternate, threshold=END_BAND_TRIAL, initial_slab=None, prefix_only=False):
    target = int(threshold*j.S**2)
    length = F(3999,1000)
    proof = INTERCEPT_CASES[threshold]
    ratio_pitch = 12846
    reverse_windows = threshold == ABSOLUTE_BRIDGE_TRIAL
    with TemporaryDirectory() as storage:
        windows, polygon = compile_checks(storage)
        polygon_options = dict(tight=True, adaptive=True, end_bands=True, cyclic=True,
                               marked_slab=True, use_diameter_cap=reverse_windows)
        shared = dict(
            extra_sectors=tuple(map(F, ("19/20", "4/5", "7/10", "3/5", "1/2", "2/5"))),
            use_continuous_spans=True, use_paired_spans=True, use_corner=True,
            use_oriented_sectors=True, use_slab_endpoints=True, prefer_bisectors=True,
            use_diagonal_offsets=True, use_reverse_windows=reverse_windows,
            band_steps=partial(j.native_steps, windows, target, loss_bands=True,
                               crossed_check=partial(j.crossed_diagonal_slabs, polygon)),
            pitch_check=partial(j.native_pitch_band, polygon, target, **polygon_options),
            bisector_check=partial(j.native_bisectors, polygon, target, **polygon_options),
            sector_check=partial(j.native_sector_band, polygon, target, workers=4),
        )
        def pitch_stage(start, finish, wider, workers=1, use_both_slabs=False,
                        partition=(299,233,587,13)):
            progressive = workers>1 or use_both_slabs
            options = dict(polygon_options,use_diameter_cap=wider,offsets=progressive)
            checkers = dict(shared,use_reverse_windows=wider,
                pitch_check=partial(j.native_pitch_band,polygon,target,**options,
                                    workers=workers,progressive=progressive,
                                    wider_parallel=progressive,absolute_slabs=use_both_slabs),
                bisector_check=partial(j.native_bisectors,polygon,target,**options))
            if not j.certify(
                threshold, length, *partition, 1024, 90, **checkers,
                first_crossing=F(69,80), bridge_pitch=finish, bridge_sector=None,
                bridge_check=lambda: None, initial_slab=start,
            ):
                raise ArithmeticError(f"the pitch refinement did not reach {F(finish,j.S)}")

        if reverse_windows and initial_slab is None:
            stages = ((20028,False,1,False),(16028,True,1,False),
                      (15428,True,3,False),(14828,True,3,True),(14628,True,1,True))
            for finish, wider, workers, use_both_slabs in stages:
                pitch_stage(initial_slab,finish,wider,workers,use_both_slabs)
                initial_slab = (finish,None)
            if prefix_only:
                print(f"Certified pitch cap {F(initial_slab[0],j.S)} at trial volume {threshold}.")
                return

        if reverse_windows:
            if initial_slab[0]>14628:
                pitch_stage(initial_slab,14628,True,3,True)
                initial_slab = (14628,initial_slab[1])
            ratio_pitch, sector = initial_slab
            cuts = (*map(F,("4/5","7/10","3/5")),proof.sector)
            check_sector = partial(j.native_sector_band,polygon,target,workers=3,
                                   progressive=True,paired_strips=True,absolute_slabs=True)
        else:
            pitch_stage(initial_slab,proof.pitch,False)
            sector = None
            cuts = (*map(F,("19/20","9/10","4/5","7/10","3/5")),proof.sector)
            check_sector = shared["sector_check"]
        for cut in cuts:
            if sector is not None and cut>=sector:
                continue
            angles, rolls, pitches, relative = (317,241,607,14) if alternate and (reverse_windows or cut == proof.sector) \
                else (299,233,587,13)
            events = j.angular_data(
                int(threshold*j.S), theta_den=angles, roll_den=rolls, pitch_den=pitches,
                include_diagonal=True, max_pitch=ratio_pitch,
                roll_limits=[sector]*j.up(pitches*ratio_pitch,j.S),
                extra_turn=j.later_angles(length,threshold,sector or F(1),angles,
                                          F(69,80) if reverse_windows else True),
            )
            if any(not event[2] for event in events):
                print(f"A mandatory yaw is impossible. Certified upper bound {threshold}.")
                return
            steps = j.tail_steps(events)
            if sector is not None:
                steps = j.mixed_steps(events,steps,late_turn=True,sector=sector)
            base = j.span_steps(events,ratio_pitch,steps,late_left=F(1))
            bands = list(shared["band_steps"](events,ratio_pitch,base,1024,2*relative,sector=sector))
            cap = check_sector(events,bands,ratio_pitch,cut,sector or F(1))
            if cap is None:
                raise ArithmeticError(f"the end-band trial did not certify slab ratio {cut}")
            print(f"Volume cap {F(cap,j.S**2)} for ratios at least {cut}.")
            sector = cut

        if reverse_windows and ratio_pitch>proof.pitch:
            partition = (317,241,607,14) if alternate else (299,233,587,13)
            pitch_stage((ratio_pitch,sector),proof.pitch,True,3,True,partition)

        angles, rolls, pitches = (317,241,607) if alternate else (299,233,587)
        check(angles, rolls, pitches, intercept_case=threshold)
    scope = " for clear lengths from 3999/1000 through 4" if reverse_windows else ""
    print(f"Certified upper bound {threshold}{scope}.")


def prove_chord_trial(alternate, initial_pitch=None, threshold=CHORD_TRIAL,
                      pitch_prefix_only=False, angular_only=False):
    length = F(3999,1000)
    target = int(threshold*j.S**2)
    absolute = threshold == ABSOLUTE_CHORD_TRIAL
    primary = (299,233,587,13)
    partition = (317,241,607,14) if alternate else primary
    with TemporaryDirectory() as storage:
        windows, polygon = compile_checks(storage)
        band_steps = partial(j.native_steps,windows,target,loss_bands=True,
                             crossed_check=partial(j.crossed_diagonal_slabs,polygon))
        shared = dict(use_continuous_spans=True,use_paired_spans=True,use_corner=True,
                      use_oriented_sectors=True,use_slab_endpoints=True,prefer_bisectors=True,
                      use_diagonal_offsets=True,use_reverse_windows=True,band_steps=band_steps,
                      extra_sectors=tuple(map(F,("19/20","4/5","7/10","3/5","1/2","2/5"))))

        def pitch_stage(start, finish, angles, chord, sector=None, *, sine=F(69,80),
                        band_step=None, refine_sectors=True, absolute_slabs=True):
            options = dict(tight=True,adaptive=True,end_bands=True,cyclic=True,marked_slab=True,
                           use_diameter_cap=True,offsets=True,chord_spans=chord)
            step = band_step or (600 if chord else 200)

            def check_pitch(events, steps, limit):
                workers = 3 if refine_sectors else max(1,min(3,j.up(limit-finish,step)))
                return j.native_pitch_band(
                    polygon,target,events,steps,limit,workers=workers,progressive=True,
                    absolute_slabs=absolute_slabs,band_step=step,**options)

            check_sector = partial(j.native_sector_band,polygon,target,workers=3,
                                   progressive=True,paired_strips=True,absolute_slabs=True,
                                   chord_spans=chord)
            if not j.certify(
                threshold,length,*angles,1024,90,**shared,use_chord_spans=chord,
                pitch_check=check_pitch,
                bisector_check=partial(j.native_bisectors,polygon,target,**options),
                sector_check=check_sector if refine_sectors else None,
                first_crossing=sine,initial_slab=start,bridge_pitch=finish,
                bridge_sector=sector,bridge_check=lambda: None,
            ):
                raise ArithmeticError(f"the chord trial did not reach pitch {F(finish,j.S)}")

        def sector_stage(pitch, cuts, angle_partition):
            angles, rolls, pitches, relative = angle_partition
            sector = None
            for cut in cuts:
                events = j.angular_data(
                    int(threshold*j.S),theta_den=angles,roll_den=rolls,pitch_den=pitches,
                    include_diagonal=True,max_pitch=pitch,roll_limits=[sector]*j.up(pitches*pitch,j.S),
                    extra_turn=j.later_angles(length,threshold,sector or F(1),angles,F(69,80)))
                if any(not event[2] for event in events):
                    return None
                steps = j.tail_steps(events)
                if sector is not None:
                    steps = j.mixed_steps(events,steps,late_turn=True,sector=sector)
                base = j.span_steps(events,pitch,steps,late_left=F(1),chord_spans=True)
                bands = list(band_steps(events,pitch,base,1024,2*relative,sector=sector))
                cap = j.native_sector_band(polygon,target,events,bands,pitch,cut,sector or F(1),
                    workers=3,progressive=True,absolute_slabs=True,paired_strips=True,chord_spans=True)
                if cap is None:
                    raise ArithmeticError(f"the chord trial did not certify slab ratio {cut}")
                print(f"Volume cap {F(cap,j.S**2)} for ratios at least {cut}.")
                sector = cut
            return sector

        if pitch_prefix_only:
            # A slab containing a large subset need not contain the marked elbow supports.
            pitch_stage(None,15976,primary,True,absolute_slabs=False)
            return

        bridge = INTERCEPT_CASES[threshold]
        if threshold in (HEIGHT_ANCHOR_TRIAL, PLACED_DENSITY_TRIAL):
            sine = F(866025,1000000)
            pitch_stage(None,14272,primary,True)
            sector = sector_stage(15391,(F(4,5),),primary)
            if sector is None:
                print(f"A compulsory yaw is impossible. Certified upper bound {threshold}.")
                return
            pitch_stage((14272,sector),12472,primary,True,F(3,5),sine=sine)
            pitch_stage((12472,F(3,5)),9672,primary,True,sine=sine,
                        band_step=400,refine_sectors=False)
            pitch_stage((9672,F(3,5)),bridge.pitch,partition,True,bridge.sector,sine=sine)
            if angular_only:
                print(f"Certified the angular assumptions at trial {threshold}.")
                return
            check(*partition[:3],intercept_case=threshold)
            scope = ("for exact K4" if threshold == PLACED_DENSITY_TRIAL
                     else "for all clear lengths at least 3999/1000")
            print(f"Certified upper bound {threshold} {scope}.")
            return

        if initial_pitch is None:
            initial_pitch = 15391 if absolute else 23109
            pitch_stage(None,initial_pitch,partition if absolute else primary,absolute)
        ratio_pitch = 15391 if absolute else 15909
        if initial_pitch > ratio_pitch:
            pitch_stage((initial_pitch,None),ratio_pitch,partition,True)
        sector_cuts = (F(4,5), F(7,10), F(3,5))
        if not absolute:
            sector_cuts += (F(5001,10000),)
        sector = sector_stage(ratio_pitch,sector_cuts,partition)
        if sector is None:
            print(f"A compulsory yaw is impossible. Certified upper bound {threshold}.")
            return

        pitch_stage((ratio_pitch,sector),bridge.pitch,partition,True,bridge.sector)
        check(*partition[:3],intercept_case=threshold)
    print(f"Certified upper bound {threshold} for all clear lengths at least 3999/1000.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    method = parser.add_mutually_exclusive_group()
    method.add_argument("--threshold", type=F,
                        choices=(*STAGES,CROSSING_THRESHOLD,END_BAND_TRIAL,ABSOLUTE_BRIDGE_TRIAL,
                                 CHORD_TRIAL,ABSOLUTE_CHORD_TRIAL,HEIGHT_ANCHOR_TRIAL,PLACED_DENSITY_TRIAL),
                        default=F(2373,1000), help="use the corresponding slab and bridge stages")
    parser.add_argument("--alternate", action="store_true",
                        help="use the independent angular partition")
    parser.add_argument("--angular-only", action="store_true",
                        help="check the angular hypotheses of the exact K4 bridge trial")
    method.add_argument("--strict-rounded", action="store_true",
                        help="keep the strict margin of the integer volume caps at 237/100")
    method.add_argument("--absolute-pitch-prefix", action="store_true",
                        help="reproduce the verified pitch cap at trial volume 59/25")
    method.add_argument("--pitch-prefix-230", action="store_true",
                        help="reproduce the first pitch cap at trial volume 23/10")
    args = parser.parse_args()
    if args.angular_only:
        if args.threshold != PLACED_DENSITY_TRIAL:
            parser.error("--angular-only requires --threshold 2329/1000")
        prove_chord_trial(args.alternate,threshold=args.threshold,angular_only=True)
    elif args.strict_rounded:
        prove_first_crossing(args.alternate,rounded=True)
    elif args.absolute_pitch_prefix:
        prove_end_band_trial(False,ABSOLUTE_BRIDGE_TRIAL,prefix_only=True)
    elif args.pitch_prefix_230:
        prove_chord_trial(False,threshold=F(23,10),pitch_prefix_only=True)
    else:
        prove(args.threshold,args.alternate)
