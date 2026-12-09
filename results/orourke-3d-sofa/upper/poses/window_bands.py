"""Joint bounds on affine bands supplied by two coverings of a fiber."""

from math import isqrt

from first_turn import concentration
from overlap import S, up


def window_bounds(event):
    sine, cosine, boxes = event
    a = max(box[0] for box in boxes)
    b = max(box[1] for box in boxes)
    cotangent = ((cosine-1)*S//sine, up(a*cosine, S))
    tangent = ((sine-1)*S//cosine, up(b*sine, S))
    scale = min(up(a*sine, S), up(b*cosine, S))
    return a, b, cotangent, tangent, isqrt(max(0, scale**2-S*S))+1


def squared_length_lower(first, second, cosine):
    """Lower bound on the squared norm of a sum of two vectors."""
    a, a_upper = first
    b, b_upper = second
    if cosine >= 0:
        square = a*a + b*b + (2*cosine*a*b)//S
    else:
        # The quadratic is homogeneous. A minimum occurs on one of the
        # two lower edges, where the minimizer in the other variable is
        # the stationary point clamped to that edge.
        y = max(b*S, min(b_upper*S, -cosine*a))
        x = max(a*S, min(a_upper*S, -cosine*b))
        square = min(a*a + (y*y+2*cosine*a*y)//(S*S),
                     b*b + (x*x+2*cosine*b*x)//(S*S))
    return max(0, square)


def two_poses(first, second, angle_bins):
    a, b, cot_i, tan_i, pitch_i = first
    c, d, cot_j, tan_j, pitch_j = second
    error = pitch_i + pitch_j
    bounds = []
    for k in range(angle_bins):
        lo = 2*S*k//angle_bins - S
        hi = up(2*S*(k+1), angle_bins) - S
        cosine_upper = max(abs(lo), abs(hi))
        cosine_lower = 0 if lo <= 0 <= hi else min(abs(lo), abs(hi))
        sine = isqrt(max(0, S*S-cosine_upper**2))
        sine_upper = isqrt(max(0, S*S-cosine_lower**2))+1
        norms = []
        for x, y, cosine in ((cot_i, tan_j, lo), (cot_i, cot_j, -hi),
                              (tan_i, tan_j, -hi), (tan_i, cot_j, lo)):
            square = squared_length_lower(x, y, cosine)
            # Pitch is perpendicular to its own horizontal vector. Only
            # the two cross terms can decrease the squared length.
            loss = up(2*(x[1]*pitch_j+y[1]*pitch_i)*sine_upper, S)
            norms.append(max(0, isqrt(square)-error, isqrt(max(0, square-loss))))
        i_sum, j_sum = cot_i[0]+tan_i[0], cot_j[0]+tan_j[0]
        # The masks select the pairs of bands sharing a left or right end.
        error_i = pitch_i + up(pitch_j*cosine_upper, S)
        error_j = pitch_j + up(pitch_i*cosine_upper, S)
        dets = tuple((mask, coefficient*max(0, base*sine//S-loss))
                     for mask, coefficient, base, loss in
                     ((3, j_sum, cot_i[0], error_j), (5, i_sum, tan_j[0], error_i),
                      (10, i_sum, cot_j[0], error_i), (12, j_sum, tan_i[0], error_j)))
        bounds.append((tuple(norms), dets))
    return a+b+c+d, (b+c, max(b,d), max(a,c), d+a), bounds


def selected_poses(events, pitch_limit, samples):
    ordered = sorted(events, key=lambda event: event[0])
    stride = max(1, len(ordered)//samples)
    indices = sorted(set(range(0, len(ordered), stride)) | {len(ordered)-1})
    poses = [window_bounds(ordered[i]) for i in indices]
    reverse = []
    for i, (a, b, cotangent, tangent, pitch) in zip(indices, poses):
        sine_lo = ordered[i][0]-1
        if sine_lo**2*(S*S-pitch_limit**2) > pitch_limit**2*S*S:
            # Reverse motion changes sign of the material coordinate. The
            # positive-yaw window on the left becomes the one on the right.
            reverse.append((b, a, tangent, cotangent, pitch))
    return poses, reverse


def pose_pairs(events, pitch_limit, samples, angle_bins):
    poses, reverse = selected_poses(events, pitch_limit, samples)
    same_elbow = [two_poses(first, second, angle_bins)
                  for i, first in enumerate(poses) for j, second in enumerate(poses) if i != j]
    opposite_elbows = [two_poses(first, second, angle_bins)
                       for first in poses for second in reverse]
    return same_elbow + opposite_elbows


def window_steps(events, pitch_limit, steps, samples, angle_bins):
    """Tighten each tail bound using several bands from the same two poses."""
    comparisons = pose_pairs(events, pitch_limit, samples, angle_bins)
    for u, weight, cap in steps:
        for total, cutoffs, bounds in comparisons:
            active = tuple(j for j, cutoff in enumerate(cutoffs) if cutoff <= u)
            if not active:
                continue
            width = total - 2*u
            if width <= 0:
                cap = 0
                break
            mask = sum(1 << i for i in active)
            worst = 0
            for norms, dets in bounds:
                gradient = max(norms[j] for j in active)
                candidate = concentration(width, gradient)
                det = max((value for pair_mask, value in dets if mask & pair_mask == pair_mask),
                          default=0)
                if det:
                    candidate = min(candidate, up(S*width**2, det))
                worst = max(worst, candidate)
                if worst >= cap:
                    break
            cap = min(cap, worst)
        yield u, weight, cap
