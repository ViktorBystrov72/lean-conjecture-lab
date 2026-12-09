"""Refine the admissible slab normals using common fibers at both turns."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from functools import partial
from math import isqrt
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from calipers import widest
from diagonal_offsets import diagonal_upper_ranges, offset_cap
from first_turn import concentration, crossing_yaw_sine, later_angles, probability, small_component_estimates
from mixed_times import mixed_steps
from overlap import S, angular_data, tail_steps, unit, up
from section_spans import paired_range, reverse_end_window, span_steps
from window_bands import selected_poses, window_steps


def diagonal_steps(events, steps):
    c = max(a for a, *_ in events[-1][2])
    comparisons = []
    for _, _, boxes in events:
        longer = max(max(a, b) for a, b, *_ in boxes)
        shorter = max(min(a, b) for a, b, *_ in boxes)
        cutoff = max(c, min(c, longer)+min(c, shorter))
        comparisons.append((cutoff, longer+shorter))
    for u, weight, bound in steps:
        eligible = [total for cutoff, total in comparisons if u >= cutoff]
        width = min(S, max(0, up(2*c+min(eligible)-2*u, 2))) if eligible else S
        yield u, weight, bound, width


def sum_concentration(width, component_sum):
    """Upper centered square mass from a lower bound on the absolute sum."""
    if width <= 0:
        return 0
    if width >= component_sum:
        return S
    return S - S*(component_sum-width)**2//component_sum**2


def diamond_cap(width, diagonal, slope, determinant):
    """Upper area of the centered diamond intersected with a strip."""
    if slope*diagonal <= width*S:
        return up(2*S*width*diagonal-slope*diagonal**2, 2*S*determinant)
    return up(S*width**2, 2*slope*determinant)


def slab_windows(events, pitch_end, pitch_den, relative_angle_bins, steps,
                 sector=None, use_endpoints=False, use_corner=False):
    """Integrate a tail simultaneously cut by two bands with known angle."""
    c = max(a for a, *_ in events[-1][2])
    gamma = isqrt(c*c//2-S*S)+1
    material_span = min(6*S, 4*c) if use_corner and (S+pitch_end)**2 <= 2*S*S else 6*S
    layers = tuple(diagonal_steps(events, steps))
    forbidden = small_component_estimates(sector) if sector is not None else None
    if sector is not None:
        a, b = sector.numerator, sector.denominator
        spread = isqrt(S*S*(b-a)**2//(2*(a*a+b*b)))+1

    for i in range(up(pitch_den*pitch_end, S)):
        lo = i*S//pitch_den
        hi = min(up((i+1)*S, pitch_den), pitch_end)
        k_lo = isqrt(S*S-hi*hi)
        k_hi = isqrt(S*S-lo*lo)+1
        error = up(hi*gamma, S)
        if forbidden is not None:
            component_sum = forbidden[1]*k_lo//S
            if use_corner:
                excursion = up(hi*c, 141421)
                smallest = forbidden[0]*k_lo//S - error - excursion
                sum_lower = component_sum - up(141422*error, S)
                square_upper = 2*((k_hi+error)**2 + excursion**2)
        inactive = 0
        active = []
        for u, weight, base, diagonal in layers:
            if u >= 2*c or u*lo >= S*S:
                continue
            span_width = widest(lo, hi, material_span-2*u)
            bound = min(base, probability(span_width, k_lo, k_hi, 0, forbidden))
            if forbidden is not None:
                bound = min(bound, sum_concentration(span_width, component_sum))
                if use_corner:
                    corner_width = widest(lo, hi, 3*c-2*u)
                    gap = max(0, min(smallest, sum_lower-corner_width))
                    bound = min(bound, S-gap*gap*S//square_upper)
            if u < c:
                inactive += weight*bound
                continue
            width = widest(lo, hi, 2*c-2*u)
            bound = min(bound, probability(width, k_lo, k_hi, error, forbidden))
            if bound:
                active.append((weight, bound, width, diagonal))

        upper = inactive
        for relative in range(relative_angle_bins):
            eta_lo = relative*S//relative_angle_bins
            eta_hi = up((relative+1)*S, relative_angle_bins)
            determinant = k_lo*eta_lo//S - error
            projection = up(k_lo*eta_hi, S)
            minimum_at = min(error, projection)
            square = 0
            if k_lo >= error:
                square = max(0, k_lo*k_lo + minimum_at**2-2*projection*minimum_at)
            norm = isqrt(square + (lo*lo if use_endpoints else 0))
            if forbidden is not None:
                angle_error = min(S, eta_hi+spread)
                projected_sum = component_sum - up(141422*error*angle_error, S*S)
                if use_endpoints:
                    cosine = isqrt(max(0, S*S-eta_hi*eta_hi))
                    endpoint_gain = max(0, forbidden[1]*cosine//S
                                        - up(141422*spread*eta_hi, S*S))
                    projected_sum += lo*endpoint_gain//S
            total = inactive
            for weight, original, width, diagonal in active:
                bound = min(original, concentration(width, norm))
                if forbidden is not None:
                    bound = min(bound, sum_concentration(width, projected_sum))
                if determinant > 0:
                    if use_endpoints:
                        breadth = diagonal if diagonal < S else 141422
                        bound = min(bound, diamond_cap(width, breadth, lo, determinant))
                    elif diagonal < S:
                        bound = min(bound, up(width*diagonal, determinant))
                total += weight*bound
            upper = max(upper, total)
        yield hi, upper


def native_case(executable, target, poses, reverse, steps, angle_bins, same_lo, cross,
                loss_bands=False):
    rows = [(angle_bins, len(poses), len(reverse), len(steps), target, same_lo, *cross)]
    rows.extend((a, b, *cotangent, *tangent, pitch)
                for a, b, cotangent, tangent, pitch in poses + reverse)
    rows.extend(steps)
    payload = "".join(" ".join(map(str, row))+"\n" for row in rows)
    command = [executable, "--loss-bands"] if loss_bands else [executable]
    output = subprocess.check_output(command, input=payload, text=True)
    result = [tuple(map(int, row.split())) for row in output.splitlines()]
    if len(result) != len(steps) or any(
        len(new) != 3 or new[:2] != old[:2] or not 0 <= new[2] <= old[2]
        for old, new in zip(steps, result)
    ):
        raise ArithmeticError("invalid tail refinement from the native verifier")
    return result


def crossed_diagonal_slabs(executable, events, pitch_limit, steps, sector,
                           direction_step=1200, stride=3, target=None, near_axes=False,
                           chord_spans=False):
    """Intersect both diagonal span strips with the slabs at the two marked poses."""
    window = max(max(a,b) for a,b,*_ in events[-1][2])
    layers = list(diagonal_upper_ranges(events,pitch_limit,steps,F(1),chord_spans))
    coarse = []
    for i in range(0,len(layers),stride):
        u, _, cap, span = layers[i]
        if cap:
            coarse.append((u,sum(row[1] for row in layers[i:i+stride]),cap,span))
    if not coarse:
        return 0

    def direction(lo, hi):
        far, near = max(abs(lo),abs(hi)), max(lo,-hi,0)
        c_lo = S*S//(isqrt(S*S+far*far)+1)
        c_hi = up(S*S,isqrt(S*S+near*near))
        div_lo = isqrt(S*S+lo*lo)+(lo>=0)
        div_hi = isqrt(S*S+hi*hi)+(hi<0)
        return c_lo, c_hi, lo*S//div_lo, up(hi*S,div_hi)

    limit = (sector*S).__ceil__()
    boxes = [direction(lo,min(lo+direction_step,limit))
             for lo in range(-limit,limit,direction_step)] if limit else [direction(0,0)]
    header = (window,len(boxes),len(coarse))
    method = "--crossed-diagonals"
    if target is not None:
        header += (target,up(2*S*S,isqrt(S*S-pitch_limit**2)))
        method = "--crossed-near-axis" if near_axes and pitch_limit<=12596 else "--crossed-windows"
    rows = [header, *boxes, *coarse]
    payload = "".join(" ".join(map(str,row))+"\n" for row in rows)
    cap = int(subprocess.check_output([executable,method],input=payload,text=True))
    if not 0 <= cap <= sum(weight*area for _,weight,area,_ in coarse):
        raise ArithmeticError("invalid crossed diagonal integral")
    return cap


def native_steps(executable, target, events, pitch_limit, steps, samples, angle_bins,
                 sector=None, slab_cover=False, loss_bands=False, crossed_check=None):
    poses, reverse = selected_poses(events, pitch_limit, samples)
    steps = list(steps)
    if sector is None:
        return native_case(executable, target, poses, reverse, steps, angle_bins, -S, (-S, S),
                           loss_bands=loss_bands)
    numerator, denominator = sector.numerator, sector.denominator
    divisor = denominator**2+numerator**2
    same = S*(denominator**2-numerator**2)//divisor
    cross = up(2*S*numerator*denominator, divisor)
    cross_cases = ((same, S), (-S, -same), (-cross, cross))
    if slab_cover and (denominator**2-numerator**2)*S*S >= 2*denominator**2*pitch_limit**2:
        cross_cases = ((-cross, cross),)
    survivors = []
    for interval in cross_cases:
        refined = native_case(executable, target, poses, reverse, steps, angle_bins, same, interval,
                              loss_bands=loss_bands)
        if sum(weight*cap for _, weight, cap in refined) >= target:
            if (crossed_check is not None and interval == (-cross,cross)
                    and sector <= F(4,5) and 37*pitch_limit**2 <= S*S
                    and crossed_check(events,pitch_limit,refined,sector) < target):
                continue
            survivors.append(refined)
    return [(u, weight, max((branch[i][2] for branch in survivors), default=0))
            for i, (u, weight, _) in enumerate(steps)]


def middle_angles(pitch_limit, denominator):
    """Late yaws forced at a middle-tube pose, sampled up to tan(yaw/2)=4/5."""
    extra = []
    for i in range(1, 4*denominator//5+1):
        cosine = F(denominator**2-i*i, denominator**2+i*i)
        if 2*cosine**2 < 1 and cosine**2*(S*S-pitch_limit**2) > pitch_limit**2:
            extra.append(i)
    return extra


def compulsory_end_window(events, length, threshold, first_crossing=False):
    """An upper bound on the incoming window at a compulsory late yaw."""
    sine, cosine = F(1368, 1657), F(935, 1657)
    reach = length*cosine-sine
    if threshold*cosine > 1 and reach > 0 and reach**2 > 2:
        bound = 1/sine
    else:
        bound = F(S, max(sine_hi-1 for sine_hi, _, _ in events))
    crossing_sine = crossing_yaw_sine(length, threshold, first_crossing)
    return min(bound, 1/crossing_sine) if crossing_sine else bound


def grouped_polygon_layers(layers, stride, span_layers=None):
    coarse = []
    for i in range(0, len(layers), stride):
        u, _, cap, diagonal = layers[i]
        weight = sum(row[1] for row in layers[i:i+stride])
        if span_layers is None:
            coarse.append((u,weight,cap,diagonal))
        else:
            _, _, span_cap, span = span_layers[i]
            coarse.append((u,weight,min(cap,span_cap),diagonal,span))
    return coarse


def polygon_volume(executable, target, events, steps, pitches, normals, meshes,
                   tight=False, adaptive=False, longitudinal_floor=0, cyclic=False,
                   offsets_pitch=None, marked_slab=False, progressive=False, wider_parallel=False,
                   absolute_slabs=False, span_pitch=None, near_axis=False, span_left=F(1),
                   chord_spans=False, sweep_pitch=None, first_sector_crossing=False,
                   orthogonal_pair=False, one_wing_boundary=False, sector_transition=False,
                   early_boundary_check=False, half_transition=False, gated_transition=False):
    layers = list(diagonal_steps(events, steps))
    rolls = sorted({(max(a,b), c, cu, d, du) for a,b,c,d,cu,du in events[-1][2]})
    span_layers = None
    command = [executable, "--tight"] if tight else [executable]
    if adaptive:
        command.append("--adaptive")
    if cyclic:
        command.append("--cyclic-clipping")
    if longitudinal_floor:
        command.extend(("--longitudinal-floor", str(longitudinal_floor)))
    if offsets_pitch is not None:
        command.append("--slab-offsets")
        span_pitch = offsets_pitch
    if span_pitch is not None:
        command.append("--paired-span-strips")
        span_layers = list(diagonal_upper_ranges(events,span_pitch,steps,span_left,chord_spans))
    if marked_slab:
        command.append("--marked-slab")
    if progressive:
        command.append("--progressive-layers")
        meshes = (meshes[-1],)
    if wider_parallel:
        command.append("--wider-parallel-exclusion")
    if absolute_slabs:
        command.append("--absolute-slab-fallback")
    if near_axis:
        command.append("--near-axis-exclusion")
    if sweep_pitch is not None:
        command.extend(("--swept-slab-strips", str(sweep_pitch)))
    if first_sector_crossing:
        command.append("--first-slab-sector-crossing")
    if orthogonal_pair:
        command.append("--orthogonal-slab-pair")
    if one_wing_boundary:
        command.append("--one-wing-boundary")
    if early_boundary_check:
        command.append("--early-boundary-check")
    if sector_transition:
        command.append("--slab-sector-transition")
    if half_transition:
        command.append("--slab-half-transition")
    if gated_transition:
        command.append("--slab-gated-transition")
    for stride, fineness in meshes:
        coarse = grouped_polygon_layers(layers, stride, span_layers)
        rows = [(target, len(coarse), len(rolls), len(pitches), fineness, len(normals)),
                *coarse, *rolls, *pitches, *normals]
        payload = "".join(" ".join(map(str, row))+"\n" for row in rows)
        result = subprocess.run(command, input=payload, text=True,
                                stdout=subprocess.PIPE, check=False)
        if result.returncode == 2:
            continue
        result.check_returncode()
        upper = int(result.stdout)
        if not 0 <= upper < target:
            raise ArithmeticError("invalid upper bound from polygon clipping")
        return upper
    return None


def native_bisectors(executable, target, events, steps, pitch_limit, denominator, restrictions,
                     tight=False, adaptive=False, end_bands=False, cyclic=False, offsets=False,
                     marked_slab=False, use_diameter_cap=False, progressive=False,
                     absolute_slabs=False, chord_spans=False):
    """Test the remaining equal-component slab normals by centered clipping."""
    pitches = [(i*S//denominator, min(up((i+1)*S, denominator), pitch_limit))
               for i, ratio in enumerate(restrictions) if ratio is None]
    meshes = ((4,150), (2,75), (1,25)) if adaptive else ((4,150), (2,75))
    paired = paired_range(pitch_limit,use_diameter_cap)
    floor = isqrt(S*S-pitch_limit**2) if end_bands and paired else 0
    offset_pitch = pitch_limit if offsets and (paired or chord_spans) else None
    return polygon_volume(executable, target, events, steps, pitches, (), meshes,
                          tight, adaptive, floor, cyclic, offset_pitch, marked_slab,
                          progressive=progressive,absolute_slabs=absolute_slabs and
                          use_diameter_cap and 125*pitch_limit<=27*S,
                          span_pitch=pitch_limit if chord_spans else None,
                          span_left=F(1) if paired else None,chord_spans=chord_spans)


def native_pitch_band(executable, target, events, steps, pitch_limit, tight=False,
                      adaptive=False, end_bands=False, cyclic=False, offsets=False,
                      marked_slab=False, use_diameter_cap=False, workers=1,
                      progressive=False, wider_parallel=False, absolute_slabs=False,
                      chord_spans=False, band_step=200):
    """Try to exclude a band of pitches for all transverse slab directions."""
    normals = normal_boxes(48)
    setbacks = (2000, 1000, 500, 250) if tight else (2000, 1000)
    meshes = ((4,200), (2,100), (1,50)) if tight else ((4,200),)
    if adaptive:
        meshes = ((4,200), (2,75), (1,25))
    paired = paired_range(pitch_limit,use_diameter_cap)
    floor = isqrt(S*S-pitch_limit**2) if end_bands and paired else 0
    offset_pitch = pitch_limit if offsets and (paired or chord_spans) else None
    wide_range = use_diameter_cap and 125*pitch_limit<=27*S

    def check_pitches(pitches):
        return polygon_volume(executable, target, events, steps, pitches, normals, meshes,
                              tight, adaptive, floor, cyclic, offset_pitch, marked_slab,
                              progressive=progressive,wider_parallel=wider_parallel and wide_range,
                              absolute_slabs=absolute_slabs and wide_range,
                              span_pitch=pitch_limit if chord_spans else None,
                              span_left=F(1) if paired else None,chord_spans=chord_spans)

    if workers>1 or progressive:
        # A proved subinterval stays excluded while the surrounding trial is fixed.
        # Test from the top so an unresolved lower box never repeats covered work.
        lower = max(0,pitch_limit-setbacks[0])
        bands = [(max(lower,hi-band_step),hi) for hi in range(pitch_limit,lower,-band_step)][:workers]
        endpoint, peak = pitch_limit, 0
        with ThreadPoolExecutor(max_workers=workers) as pool:
            for (lo,hi), cap in zip(bands,pool.map(lambda band: check_pitches([band]),bands)):
                if cap is None:
                    if endpoint<pitch_limit:
                        return endpoint,peak
                    while hi-lo>50:
                        lo = (lo+hi)//2
                        cap = check_pitches([(lo,hi)])
                        if cap is not None:
                            return lo,cap
                    return None
                endpoint, peak = lo, max(peak,cap)
        return (endpoint,peak) if endpoint<pitch_limit else None

    for setback in setbacks:
        lower = max(0, pitch_limit-setback)
        pitches = [(i, min(i+200, pitch_limit)) for i in range(lower, pitch_limit, 200)]
        cap = check_pitches(pitches)
        if cap is not None:
            return lower, cap
    return None


def normal_boxes(denominator, minimum=F(0), maximum=None):
    """Cover normals with the larger absolute transverse component first."""
    normals = []
    for i in range(up(5*denominator,12)):
        s0, c0 = unit(i,denominator)
        s1, c1 = unit(i+1,denominator)
        if (s1+1)*minimum.denominator < c1*minimum.numerator:
            continue
        if maximum is not None and s0*maximum.denominator > (c0+1)*maximum.numerator:
            continue
        normals.append((c1,c0+1,s0,s1+1))
    return normals


def native_sector_band(executable, target, events, steps, pitch_limit, lower, upper, workers=1,
                       progressive=False, absolute_slabs=False, paired_strips=False,
                       chord_spans=False):
    """Try to exclude only the projected normal ratios in the given range."""
    normals = normal_boxes(320,lower,upper)
    pitches = [(i,min(i+300,pitch_limit)) for i in range(0,pitch_limit,300)] or [(0,0)]
    floor = isqrt(S*S-pitch_limit**2)
    steps = tuple(steps)

    def check_pitches(group):
        return polygon_volume(executable,target,events,steps,group,normals,
                              ((5,150),(3,75),(2,45)),tight=True,adaptive=True,
                              longitudinal_floor=floor,cyclic=True,marked_slab=True,
                              progressive=progressive,absolute_slabs=absolute_slabs,
                              span_pitch=pitch_limit if paired_strips or chord_spans else None,
                              near_axis=paired_strips and pitch_limit<=16028 and target>=23600000000,
                              span_left=F(1) if paired_strips else None,chord_spans=chord_spans)

    if workers <= 1:
        return check_pitches(pitches)
    workers = min(workers,len(pitches))
    groups = [pitches[index::workers] for index in range(workers)]
    with ThreadPoolExecutor(max_workers=workers) as pool:
        caps = list(pool.map(check_pitches,groups))
    return None if None in caps else max(caps)


def certify(threshold, length, angle_den, roll_den, pitch_den, relative_bins,
            window_samples, sweeps, report=print, extra_sectors=(), band_steps=window_steps,
            use_middle=False, use_spans=False, use_oriented_sectors=False,
            use_slab_endpoints=False, use_continuous_spans=False, use_corner=False,
            bisector_check=None, pitch_check=None, use_paired_spans=False,
            prefer_bisectors=False, use_diagonal_offsets=False, bridge_check=None,
            bridge_pitch=S//10, bridge_sector=F(2,5), sector_check=None, initial_slab=None,
            first_crossing=False, use_reverse_windows=False, use_chord_spans=False):
    scaled = threshold*S
    if scaled.denominator != 1:
        raise ValueError("threshold must have a terminating expansion at the verifier scale")
    if use_reverse_windows and (length<F(3999,1000) or threshold<F(15,8)):
        raise ValueError("the wider paired envelope requires the marked-chord diameter cap")
    if use_chord_spans and length<F(3999,1000):
        raise ValueError("the chord span envelope requires clear length at least 3999/1000")
    scaled = int(scaled)
    target = scaled*S
    pitch_limit, ratio = initial_slab if initial_slab else (up(S*S,scaled),None)
    restrictions = [ratio]*up(pitch_den*pitch_limit,S)
    sectors = (F(1), F(4,5))

    for sweep in range(sweeps):
        sector = None if None in restrictions else max(restrictions)
        if (bridge_check is not None and pitch_limit <= bridge_pitch
                and (bridge_sector is None or (sector is not None and sector <= bridge_sector))):
            report(f"Bridge assumptions reached after {sweep} refinements, "
                   f"pitch at most {F(pitch_limit,S)}, sector {sector}.")
            bridge_check()
            return True
        late = set(later_angles(length, threshold, sector or F(1), angle_den, first_crossing))
        if use_middle:
            late.update(middle_angles(pitch_limit, angle_den))
        events = angular_data(scaled, theta_den=angle_den, roll_den=roll_den,
                              pitch_den=pitch_den, include_diagonal=True,
                              extra_turn=sorted(late),
                              max_pitch=pitch_limit, roll_limits=restrictions)
        if any(not event[2] for event in events):
            report("A compulsory yaw has no remaining orientation.")
            return True

        steps = tail_steps(events)
        if sector is not None:
            steps = mixed_steps(events, steps, late_turn=True, sector=sector)
        late_left = None
        if use_spans or use_continuous_spans or use_chord_spans:
            late_left = (compulsory_end_window(events, length, threshold, first_crossing)
                         if use_continuous_spans else None)
            if use_paired_spans and paired_range(pitch_limit,use_reverse_windows):
                # Both signed yaw ranges cover the active gaps after reversal.
                late_left = F(1)
            elif use_reverse_windows and 3*pitch_limit*pitch_limit <= S*S:
                reverse = reverse_end_window(pitch_limit,threshold)
                late_left = reverse if late_left is None else min(late_left,reverse)
            steps = span_steps(events,pitch_limit,steps,late_left=late_left,chord_spans=use_chord_spans)
        if window_samples:
            options = {"sector": sector} if use_oriented_sectors else {}
            steps = band_steps(events, pitch_limit, steps, window_samples, relative_bins*2,
                               **options)
        steps = list(steps)
        upper = sum(weight*cap for _, weight, cap in steps)
        report(f"Pass {sweep+1}, pitch at most {F(pitch_limit,S)}, sector {sector},"
               f" volume at most {F(upper,S*S)}.")
        if upper < target:
            return True

        caps = list(slab_windows(events, pitch_limit, pitch_den, relative_bins, steps,
                                 use_endpoints=use_slab_endpoints, use_corner=use_corner))
        survivors = [limit for i, (limit, cap) in enumerate(caps)
                     if restrictions[i] != 0 and cap >= target]
        if not survivors:
            report(f"All pitches excluded. Largest remaining slab cap "
                   f"{F(max(cap for _,cap in caps),S*S)}.")
            return True
        new_limit = max(survivors)
        new_restrictions = [old if cap >= target else F(0)
                            for old, (_, cap) in zip(restrictions, caps)
                            ][:up(pitch_den*new_limit, S)]
        trials = sectors if sector is None else sectors + extra_sectors
        for ratio in trials:
            if all(old is not None and old <= ratio for old in new_restrictions):
                continue
            for i, (_, cap) in enumerate(slab_windows(events, new_limit, pitch_den,
                                                       relative_bins, steps, ratio,
                                                       use_endpoints=use_slab_endpoints,
                                                       use_corner=use_corner)):
                old = new_restrictions[i]
                if cap < target and (old is None or ratio < old):
                    new_restrictions[i] = ratio
        if (pitch_limit, restrictions) == (new_limit, new_restrictions):
            if (use_diagonal_offsets and late_left is not None and new_limit <= S//6
                    and upper-target <= 3*S*S//20):
                offset = offset_cap(events,new_limit,steps,scaled,late_left,target)
                if offset is not None:
                    report(f"Fixed diagonal intercept volume at most {F(offset,S*S)}.")
                    return True
            if (S+new_limit)**2 > 2*S*S:
                break
            if sector_check is not None and sector is not None and new_limit <= S//8:
                cut = next((ratio for ratio in (F(9,10),F(4,5),*extra_sectors)
                            if ratio < sector),None)
                if cut is not None:
                    cap = sector_check(events,steps,new_limit,cut,sector)
                    if cap is not None:
                        report(f"Centered polygon volume at most {F(cap,S*S)} "
                               f"for transverse ratios at least {cut}.")
                        restrictions = [min(ratio,cut) for ratio in restrictions]
                        continue
            bisector_first = (prefer_bisectors and new_limit <= S//8 and
                              bisector_check is not None and sector is None)
            clipped = (bisector_check(events, steps, new_limit, pitch_den, new_restrictions)
                       if bisector_first else None)
            reduced = (pitch_check(events, steps, new_limit)
                       if clipped is None and pitch_check is not None and new_limit > S//10
                       else None)
            if reduced is not None:
                new_limit, clipped = reduced
                report(f"Centered polygon volume at most {F(clipped,S*S)} for pitches "
                       f"from {F(new_limit,S)} to {F(pitch_limit,S)}.")
                new_restrictions = new_restrictions[:up(pitch_den*new_limit,S)]
            else:
                if bisector_check is None or sector is not None:
                    break
                if not bisector_first:
                    clipped = bisector_check(events, steps, new_limit, pitch_den, new_restrictions)
                if clipped is None:
                    break
                report(f"Centered polygon volume at most {F(clipped,S*S)} for bisector normals.")
                new_restrictions = [F(1) if ratio is None else ratio for ratio in new_restrictions]
        pitch_limit, restrictions = new_limit, new_restrictions
    return False


def run(args):
    settings = (args.threshold, args.length, args.angle_den, args.roll_den,
                args.pitch_den, args.relative_bins, args.window_samples, args.sweeps)
    extra = (F(7,10), F(3,5), F(1,2), F(2,5)) if args.narrow_sectors else ()
    use_middle = args.middle_angle or args.slab_cover
    options = dict(extra_sectors=extra, use_middle=use_middle, use_spans=args.span_caps,
                   use_slab_endpoints=args.slab_endpoints,
                   use_continuous_spans=(args.continuous_spans or args.paired_spans
                                         or args.diagonal_offsets),
                   use_corner=args.corner_bands, use_paired_spans=args.paired_spans,
                   prefer_bisectors=args.adaptive_polygons,
                   use_diagonal_offsets=args.diagonal_offsets, first_crossing=args.first_crossing)
    if args.bridge_intercept:
        from bridge_intercept import INTERCEPT_CASES, check
        use_intercepts = args.threshold in INTERCEPT_CASES and args.threshold != F(1189,500)
        if use_intercepts:
            case = INTERCEPT_CASES[args.threshold]
            options["bridge_pitch"] = case.pitch
            options["bridge_sector"] = case.sector
        options["bridge_check"] = partial(check,299,233,587,
                                          anchored=args.threshold == F(1189,500),
                                          intercept_case=args.threshold if use_intercepts else None)
    if args.native:
        with TemporaryDirectory() as directory:
            executable = Path(directory) / "windows"
            source = Path(__file__).with_name("window_bands.cpp")
            compiler = os.environ.get("CXX", "c++")
            subprocess.run([compiler, "-std=c++17", "-O3", source, "-o", executable], check=True)
            band_steps = partial(native_steps, executable, int(args.threshold*S*S),
                                 slab_cover=args.slab_cover, loss_bands=args.loss_bands)
            if args.bisector_polygons or args.pitch_polygons:
                polygon = Path(directory) / "bisector"
                source = Path(__file__).with_name("bisector_polygon.cpp")
                subprocess.run([compiler, "-std=c++17", "-O3", source, "-o", polygon], check=True)
                target = int(args.threshold*S*S)
                if args.marked_slabs:
                    band_steps = partial(band_steps,
                                         crossed_check=partial(crossed_diagonal_slabs,polygon))
                    options["sector_check"] = partial(native_sector_band,polygon,target)
                if args.bisector_polygons:
                    options["bisector_check"] = partial(native_bisectors, polygon, target,
                                                        tight=args.tight_polygons,
                                                        adaptive=args.adaptive_polygons,
                                                        end_bands=args.paired_end_bands,
                                                        cyclic=args.cyclic_clipping,
                                                        offsets=args.slab_offsets,
                                                        marked_slab=args.marked_slabs)
                if args.pitch_polygons:
                    options["pitch_check"] = partial(native_pitch_band, polygon, target,
                                                     tight=args.tight_polygons,
                                                     adaptive=args.adaptive_polygons,
                                                     end_bands=args.paired_end_bands,
                                                     cyclic=args.cyclic_clipping,
                                                     offsets=args.slab_offsets,
                                                     marked_slab=args.marked_slabs)
            return certify(*settings, band_steps=band_steps,
                           use_oriented_sectors=args.oriented_sectors, **options)
    return certify(*settings, **options)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--threshold", type=F, default=F(123,50))
    parser.add_argument("--length", type=F, default=F(4))
    parser.add_argument("--angle-den", type=int, default=151)
    parser.add_argument("--roll-den", type=int, default=119)
    parser.add_argument("--pitch-den", type=int, default=311)
    parser.add_argument("--relative-bins", type=int, default=8)
    parser.add_argument("--window-samples", type=int, default=15)
    parser.add_argument("--sweeps", type=int, default=30)
    parser.add_argument("--narrow-sectors", action="store_true",
                        help="try smaller transverse ratios once the sector is fixed")
    parser.add_argument("--native", action="store_true",
                        help="use a C++17 compiler and test one relative window angle across the tail")
    parser.add_argument("--middle-angle", action="store_true",
                        help="use the middle-tube pose guaranteed at length six or above")
    parser.add_argument("--first-crossing", action="store_true",
                        help="use the additional yaws from the first-crossing volume bound")
    parser.add_argument("--slab-cover", action="store_true",
                        help="assume at each time the body is wholly in the x or z unit slab")
    parser.add_argument("--span-caps", action="store_true",
                        help="use continuity between two compulsory yaws to bound section spans")
    parser.add_argument("--oriented-sectors", action="store_true",
                        help="test a common relation between the sectors of the two turns")
    parser.add_argument("--slab-endpoints", action="store_true",
                        help="use both outer endpoints in the unit slab tests")
    parser.add_argument("--continuous-spans", action="store_true",
                        help="use the analytic line-section bound throughout the forced yaw range")
    parser.add_argument("--paired-spans", action="store_true",
                        help="join the two forced yaw ranges in each material line")
    parser.add_argument("--paired-end-bands", action="store_true",
                        help="apply the joint yaw envelope to each occupied end in the polygon caps")
    parser.add_argument("--loss-bands", action="store_true",
                        help="couple the two common endpoint bands through their missing lengths")
    parser.add_argument("--diagonal-offsets", action="store_true",
                        help="keep the same outer-span intercept at all section heights")
    parser.add_argument("--corner-bands", action="store_true",
                        help="use connectedness at the diagonal to refine the slab tests")
    parser.add_argument("--bisector-polygons", action="store_true",
                        help="use exact polygon areas for equal-component slab normals")
    parser.add_argument("--tight-polygons", action="store_true",
                        help="condition polygon widths on the diagonal tilt and corner contact")
    parser.add_argument("--adaptive-polygons", action="store_true",
                        help="subdivide all polygon orientation parameters when needed")
    parser.add_argument("--pitch-polygons", action="store_true",
                        help="use exact polygon areas to eliminate larger slab inclinations")
    parser.add_argument("--cyclic-clipping", action="store_true",
                        help="clip the material polygon in cyclic order instead of enumerating vertices")
    parser.add_argument("--slab-offsets", action="store_true",
                        help="also keep a fixed diagonal intercept in unresolved slab boxes")
    parser.add_argument("--marked-slabs", action="store_true",
                        help="also impose each mandatory diagonal's own slab")
    parser.add_argument("--bridge-intercept", action="store_true",
                        help="use the bridge intercept proof once its slab assumptions are certified")
    args = parser.parse_args()
    if args.length <= 2 or (args.length-2)**2 <= 2:
        parser.error("the diameter and sign estimates require length greater than 2 + sqrt(2)")
    if args.middle_angle and args.length < 6 and not args.slab_cover:
        parser.error("below length six the middle angle requires the slab-cover hypothesis")
    if args.oriented_sectors and (not args.native or not args.window_samples):
        parser.error("oriented sectors require the native window comparison")
    if (args.bisector_polygons or args.pitch_polygons) and not args.native:
        parser.error("polygon areas require the native verifier")
    if args.paired_end_bands and not (
        args.paired_spans and (args.bisector_polygons or args.pitch_polygons)
    ):
        parser.error("paired endpoint bands require paired spans and a polygon check")
    if args.slab_offsets and not (
        args.paired_spans and (args.bisector_polygons or args.pitch_polygons)
    ):
        parser.error("slab offsets require paired spans and a polygon check")
    if args.marked_slabs and not (
        args.paired_spans and (args.bisector_polygons or args.pitch_polygons)
        and args.length >= F(3999,1000)
    ):
        parser.error("marked slabs require paired spans, a polygon check and length at least 3999/1000")
    if args.cyclic_clipping and not (args.bisector_polygons or args.pitch_polygons):
        parser.error("cyclic clipping requires a polygon check")
    if args.bridge_intercept and (
        args.threshold not in (F(119,50), F(1189,500), F(297,125), F(2373,1000),
                               F(237,100), F(473,200), F(47,20))
        or args.length < F(3999,1000)
    ):
        parser.error("the bridge proof supports 119/50, 1189/500, 297/125, 2373/1000, "
                     "237/100, 473/200 and 47/20 at length at least 3999/1000")
    if args.threshold <= F(9,5) or args.window_samples < 0:
        parser.error("supply a threshold greater than 9/5 and a nonnegative sample count")
    if min(args.angle_den, args.roll_den, args.pitch_den) < 64:
        parser.error("angular denominators must be at least 64")
    if min(args.relative_bins, args.sweeps) <= 0:
        parser.error("the bin and pass counts must be positive")
    assert 141422**2 > 2*S*S
    assert 141421**2 < 2*S*S
    if not run(args):
        parser.exit(1, "The refinement did not exclude this threshold.\n")
    scope = " under the slab-cover hypothesis" if args.slab_cover else ""
    print(f"Certified upper bound {args.threshold}{scope}.")
