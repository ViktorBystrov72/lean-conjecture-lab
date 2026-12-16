#include "polar_interval.hpp"

#include <algorithm>
#include <iostream>
#include <string_view>
#include <vector>

namespace {

using polar_interval::Bounds;
using polar_interval::down;
using polar_interval::integer_sqrt;
using polar_interval::min_abs;
using polar_interval::up;
using polar_interval::Wide;
using Int = polar_interval::Integer;
constexpr Int S = polar_interval::scale;

struct Partition {
    Int transverse, sine, height, offset, diameter, yaw;
};

Bounds bin(Bounds range, Int index, Int count) {
    const Int width = range.hi - range.lo;
    return {range.lo + down(Wide(width) * index, count),
            range.lo + up(Wide(width) * (index + 1), count)};
}

Int max_abs(Bounds interval) {
    return std::max(std::abs(interval.lo), std::abs(interval.hi));
}

Bounds divide(Bounds numerator, Bounds denominator) {
    return {down(Wide(numerator.lo) * S, numerator.lo < 0 ? denominator.lo : denominator.hi),
            up(Wide(numerator.hi) * S, numerator.hi < 0 ? denominator.hi : denominator.lo)};
}

Bounds intersect(Bounds first, Bounds second) {
    return {std::max(first.lo, second.lo), std::min(first.hi, second.hi)};
}

Int remaining_length(Bounds interval, Int hole) {
    return std::max<Int>(0, std::min(interval.hi, S / 2 - hole) - interval.lo)
         + std::max<Int>(0, interval.hi - std::max(interval.lo, S / 2 + hole));
}

struct YawWall {
    Int reach_x, reach_y, normal_x, normal_y;
};

std::vector<Int> angular_holes(Int diameter, Int step, Int yaw_denominator) {
    const Int horizontal_span = integer_sqrt(diameter * diameter - S * S);
    std::vector<YawWall> walls;
    const auto add_yaw = [&](Int x, Int y) {
        if (std::min(x, y) <= S) return;
        const Int px = down(Wide(x) * S, diameter);
        const Int py = down(Wide(y) * S, diameter);
        walls.push_back({x, y, integer_sqrt(S * S - px * px) + 1,
                              integer_sqrt(S * S - py * py) + 1});
    };
    for (Int a = 1; a * a + 2 * yaw_denominator * a <= yaw_denominator * yaw_denominator; ++a) {
        const Int b = yaw_denominator;
        add_yaw(down(Wide(horizontal_span) * (b * b - a * a), b * b + a * a),
                down(Wide(horizontal_span) * 2 * a * b, b * b + a * a));
    }
    const Int diagonal = integer_sqrt((diameter * diameter - S * S) / 2);
    add_yaw(diagonal, diagonal);

    std::vector<Int> half_widths(1 + up(2 * S, step));
    std::vector<Bounds> gaps;
    for (std::size_t index = 0; index < half_widths.size(); ++index) {
        const Int radius = Int(index) * step;
        gaps.clear();
        for (const auto& wall : walls) {
            const Int low = up(Wide(S + up(Wide(radius) * wall.normal_y, S)) * S, wall.reach_y);
            const Int high = S - up(Wide(S + up(Wide(radius) * wall.normal_x, S)) * S, wall.reach_x);
            if (low >= high) continue;
            gaps.push_back({low, high});
            gaps.push_back({S - high, S - low});
        }
        std::sort(gaps.begin(), gaps.end(), [](Bounds a, Bounds b) { return a.lo < b.lo; });
        // Component containing the midpoint. Touching open gaps can leave a
        // single point, which contributes zero length in each transverse slice.
        Bounds component{S, 0};
        for (const Bounds gap : gaps) {
            if (gap.lo > component.hi) {
                if (component.lo <= S / 2 && S / 2 <= component.hi) break;
                component = gap;
            } else {
                component.hi = std::max(component.hi, gap.hi);
            }
        }
        if (component.lo <= S / 2 && S / 2 <= component.hi) {
            half_widths[index] = std::min(S / 2 - component.lo, component.hi - S / 2);
        }
    }
    return half_widths;
}

Int marked_pose_cap(const Partition& grid, Bounds diameter, Bounds z, Bounds pz,
                    const std::vector<Int>& half_widths, bool high_volume) {
    diameter.hi = std::min(diameter.hi, integer_sqrt(32 * S * S + z.hi * z.hi) + 1);
    const Bounds h{
        integer_sqrt(down(Wide(diameter.lo) * diameter.lo - Wide(z.hi) * z.hi, 2)),
        std::min(4 * S, integer_sqrt(up(Wide(diameter.hi) * diameter.hi - Wide(z.lo) * z.lo, 2)) + 1)};
    const Int epsilon = 4 * S - h.lo;
    const Int sqrt2 = integer_sqrt(2 * S * S);
    const Int root_depth = integer_sqrt(2 * S * epsilon) + 1;
    const Int normal = down(sqrt2 - up(Wide(epsilon) * S, sqrt2) - root_depth, 2);
    const Int weight = std::min(down(2 * S - 2 * epsilon - root_depth, 4),
                                S - up(Wide(2 * S + root_depth) * S, h.lo));
    if (normal <= 0 || weight <= 0) throw std::logic_error("corner comparison lost positivity");
    Int endpoint = up(Wide(epsilon) * S * S * S, sqrt2 * normal * weight);
    if (high_volume) endpoint = std::min<Int>(endpoint,1040000);
    const Int difference = high_volume ? std::min<Int>(endpoint,736000) : endpoint;
    const Int axis_cos = integer_sqrt(S * S -
        up(Wide(difference) * difference * S * S, diameter.lo * diameter.lo));
    const Int plane_error = up(Wide(sqrt2 + 1) * (S - axis_cos), axis_cos);
    const Int sine_max = integer_sqrt(S * (epsilon + 2 * (S - axis_cos))) + 1;
    const Bounds side{-endpoint - plane_error, S + plane_error};
    const Bounds pitch = divide(z, diameter);
    const Bounds z_gain = divide({2 * h.lo, 2 * h.hi}, diameter);
    const Int step = S / grid.transverse;
    Int best = 0;

    for (Int k = 0; k < grid.sine; ++k) {
        const Bounds sn = bin({-sine_max, sine_max}, k, grid.sine);
        const Int sn_lo = min_abs(sn), sn_hi = max_abs(sn);
        const Bounds cs{integer_sqrt(S * S - sn_hi * sn_hi),
                        integer_sqrt(S * S - sn_lo * sn_lo) + 1};
        Int total = 0;
        for (Int i = down(side.lo, step); i < up(side.hi, step); ++i) {
            const Bounds u{i * step, (i + 1) * step};
            // Every line with side.lo <= u±v <= side.hi is covered.
            const Int limit = std::min({u.hi - side.lo, side.hi - u.lo, up(side.hi - side.lo, 2)});
            for (Int j = down(-limit, step); j < up(limit, step); ++j) {
                const Bounds v{j * step, (j + 1) * step};
                const Int deficit1 = std::max<Int>(0,-u.hi-v.hi-plane_error);
                const Int deficit2 = std::max<Int>(0,-u.hi+v.lo-plane_error);
                const Int deficit = deficit1+deficit2;
                const Int individual = std::max(deficit1,deficit2);
                if (deficit>endpoint || (high_volume && individual>520000)) continue;
                Int shift_hole = endpoint > 0 ? down(Wide(deficit)*S,endpoint)-S/2 : 0;
                if (high_volume) shift_hole=std::max(shift_hole,down(Wide(individual)*S,520000)-S/2);
                const Int ru = max_abs(u), rv = max_abs(v);
                const Int radial_hi = integer_sqrt(2 * (ru * ru + rv * rv)) + 1;
                const Int hole = std::max(shift_hole, half_widths.at(up(radial_hi, step)));

                const Bounds U = cs * u - sn * v;
                const Bounds V = sn * u + cs * v;
                const Bounds correction = pitch * V;
                const Bounds incoming = U + correction, outgoing = -U + correction;
                const Bounds left{S + divide(incoming - Bounds{4*S,4*S}, h).lo,
                                  divide(incoming + Bounds{S,S}, h).hi};
                const Bounds right{S + divide(outgoing - Bounds{S,S}, h).lo,
                                   divide(outgoing + Bounds{4*S,4*S}, h).hi};

                const Int lu = min_abs(u), lv = min_abs(v);
                const Int sphere = integer_sqrt(S * S -
                    down(Wide(2) * (lu * lu + lv * lv) * S * S, diameter.hi * diameter.hi)) + 1;
                const Bounds slab_rhs=Bounds{0,S}-pz-z_gain*V;
                if (slab_rhs.hi<0 || (z.hi==0 && slab_rhs.lo>0)) continue;
                const Bounds slab = z.lo>0 ? divide(slab_rhs,z) : Bounds{
                    (z.hi>0 && slab_rhs.lo>0)?down(Wide(slab_rhs.lo)*S,z.hi):0,S};
                const Bounds common = intersect(intersect({left.lo, right.hi}, {S - sphere, sphere}), slab);
                const Bounds a = intersect(left, common), b = intersect(right, common);
                total += remaining_length(a, hole) + remaining_length(b, hole)
                       - remaining_length(intersect(a, b), hole);
            }
        }
        best = std::max(best, total);
    }
    return up(Wide(2) * diameter.hi * best, S * grid.transverse * grid.transverse);
}

Int certify(const Partition& grid, bool high_volume) {
    const Int step = S / grid.transverse;
    const Bounds diameters{high_volume?5640000:5670000,integer_sqrt(33*S*S)+1};
    Int best = 0;
    for (Int i = 0; i < grid.diameter; ++i) {
        const Bounds diameter = bin(diameters, i, grid.diameter);
        const Bounds vertical{integer_sqrt(std::max<Int>(0,diameter.lo*diameter.lo-32*S*S)),S};
        const auto holes = angular_holes(diameter.lo, step, grid.yaw);
        for (Int j = 0; j < grid.height; ++j) {
            const Bounds z = bin(vertical, j, grid.height);
            for (Int k = 0; k < grid.offset; ++k) {
                const Bounds pz = (Bounds{S,S} - z) * bin({0,S}, k, grid.offset);
                best = std::max(best,marked_pose_cap(grid,diameter,z,pz,holes,high_volume));
            }
        }
    }
    return best;
}

}  // namespace

int main(int argc, char** argv) {
    bool alternate=false, high_volume=false;
    for (int i=1; i<argc; ++i) {
        const std::string_view arg(argv[i]);
        if (arg=="--alternate") alternate=true;
        else if (arg=="--high-volume") high_volume=true;
        else return 2;
    }
    const Partition grid = high_volume
        ? (alternate ? Partition{320,29,13,4,7,509} : Partition{300,28,13,4,9,512})
        : (alternate ? Partition{320,29,13,4,5,509} : Partition{250,24,12,3,4,512});
    const Int cap = certify(grid,high_volume);
    std::cout << cap << '/' << S << '\n';
    return cap < (high_volume?23*S/10:15*S/8) ? 0 : 1;
}
