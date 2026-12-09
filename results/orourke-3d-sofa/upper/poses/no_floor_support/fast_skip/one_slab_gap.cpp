// Bound the volume at positive-tilt bridge poses with both wall supports.
#include <array>
#include <iostream>
#include <optional>
#include <string>
#include <vector>

#include "polar_moments.hpp"

namespace {

using namespace polar_interval;

constexpr Bounds one{scale,scale};
constexpr Bounds three{3*scale,3*scale};
constexpr Integer gap_step = 1000;
constexpr Integer root_two_hi = 1414214;

struct Frame {
    Bounds vertical, advance, z_pitch;
    std::array<Bounds,2> crossing, level;
    std::array<std::array<Bounds,2>,3> rows{};
};

struct Orientation {
    Bounds advance, z_pitch, ratio;
    int perpendicular_sign;
};

std::optional<Frame> enclose(const Orientation& orientation) {
    const auto [advance,pitch,ratio,sign] = orientation;
    Bounds tilt_sq = square(advance)+square(pitch);
    if (tilt_sq.lo>260400) return std::nullopt;
    tilt_sq.hi = std::min<Integer>(tilt_sq.hi,260400);
    const Bounds vertical = sqrt(one-tilt_sq);
    const Bounds transverse = sqrt(one-square(pitch));
    const Bounds major = one/sqrt(one+square(ratio));
    const std::array<Bounds,2> normal{major,major*ratio};
    const std::array<Bounds,2> perpendicular = sign>0
        ? std::array<Bounds,2>{-normal[1],normal[0]}
        : std::array<Bounds,2>{normal[1],-normal[0]};
    Frame frame{vertical,advance,pitch,{}, {}};
    const Bounds crossing = -transverse/advance;
    const Bounds shear = pitch*advance/(vertical*transverse);
    for (int i=0; i<2; ++i) {
        frame.crossing[i] = crossing*perpendicular[i];
        frame.level[i] = normal[i]/transverse+shear*perpendicular[i];
        frame.rows[0][i] = ((-advance*pitch)*normal[i]+vertical*perpendicular[i])/transverse;
        frame.rows[1][i] = ((-vertical*pitch)*normal[i]-advance*perpendicular[i])/transverse;
        frame.rows[2][i] = transverse*normal[i];
    }
    return frame;
}

std::optional<Frame> enclose_low_polar(Bounds advance, Bounds pitch,
                                       Bounds tilt_range = {225600,260400}) {
    if (pitch.lo>advance.hi) return std::nullopt;
    pitch.hi = std::min(pitch.hi,advance.hi);
    Bounds tilt_sq = square(advance)+square(pitch);
    if (tilt_sq.hi<tilt_range.lo || tilt_sq.lo>tilt_range.hi) return std::nullopt;
    tilt_sq = {std::max(tilt_sq.lo,tilt_range.lo),std::min(tilt_sq.hi,tilt_range.hi)};
    const Bounds vertical = sqrt(one-tilt_sq);
    const Bounds inverse_root_two{707106,707107};
    const Bounds xx = one-square(advance)/(one+vertical);
    const Bounds xz = -advance*pitch/(one+vertical);
    const Bounds zz = one-square(pitch)/(one+vertical);
    const std::array<Bounds,2> x{(xx-xz)*inverse_root_two,(xx+xz)*inverse_root_two};
    const std::array<Bounds,2> y{(pitch-advance)*inverse_root_two,-(advance+pitch)*inverse_root_two};
    const std::array<Bounds,2> z{(xz-zz)*inverse_root_two,(xz+zz)*inverse_root_two};
    Frame frame{vertical,advance,pitch,{}, {},{x,y,z}};
    const Bounds width = vertical/advance, slope = pitch/vertical;
    for (int i=0; i<2; ++i) {
        frame.crossing[i] = y[i]-width*x[i];
        frame.level[i] = z[i]-slope*y[i];
    }
    return frame;
}

Frame reference_frame(Integer error) {
    const Bounds transverse = rational(9991,10009);
    const Bounds vertical = rational(149865,170153);
    const Bounds advance = rational(79928,170153);
    const Bounds z_pitch = rational(600,10009);
    const std::array<Bounds,2> normal{rational(8319,11681),rational(8200,11681)};
    const std::array<Bounds,2> perpendicular{-normal[1],normal[0]};
    const auto widen = [error](Bounds x) { return Bounds{x.lo-error,x.hi+error}; };
    Frame frame{widen(vertical),widen(advance),widen(z_pitch),{}, {}};
    const Bounds shear = z_pitch*advance/(vertical*transverse);
    for (int i=0; i<2; ++i) {
        frame.crossing[i] = widen(-rational(17,8)*perpendicular[i]);
        frame.level[i] = widen(normal[i]/transverse+shear*perpendicular[i]);
    }
    return frame;
}

Integer magnitude(Bounds x) { return std::max(std::abs(x.lo),std::abs(x.hi)); }

// Use the inverse rotation rows on the world horizontal square. The test
// allows a non-bisector polar angle when the two rows cut distinct corners.
std::optional<Integer> clear_volume_cap(const Frame& frame,
                                        const std::array<Bounds,2>* offsets = nullptr) {
    constexpr Bounds half{scale/2,scale/2}, zero{0,0};
    const auto& x = frame.rows[0];
    const auto& y = frame.rows[1];
    const auto& z = frame.rows[2];
    const auto sign = [](Bounds value) { return value.lo>0 ? 1 : value.hi<0 ? -1 : 0; };
    if (sign(x[0])*sign(z[0])*sign(x[1])*sign(z[1])!=-1) return std::nullopt;
    const auto absolute = [](Bounds value) {
        return Bounds{min_abs(value),magnitude(value)};
    };
    const std::array<Bounds,2> a{absolute(x[0]),absolute(x[1])};
    const std::array<Bounds,2> b{absolute(z[0]),absolute(z[1])};
    const std::array<Bounds,2> denominator{a[0]*b[0],a[1]*b[1]};
    if (denominator[0].lo<=0 || denominator[1].lo<=0) return std::nullopt;
    const auto volume = [&](Bounds half_height) {
        const Bounds height = half_height+half_height;
        Integer total = height.hi;
        for (int i=0; i<2; ++i) {
            const Bounds drift = absolute(y[i])*half_height;
            const Bounds loss = offsets
                ? placed_quadrant_pair_numerator(a[i],b[i],drift,half,(*offsets)[i])
                : quadrant_pair_numerator(a[i],b[i],drift,half);
            total -= (height*loss/denominator[i]).lo;
        }
        return total;
    };
    Integer section = scale;
    for (int i=0; i<2; ++i)
        section -= (quadrant_pair_numerator(a[i],b[i],zero,half)/denominator[i]).lo;
    const Integer u1 = volume(one);
    const Integer u125 = volume(rational(5,4));
    const Integer linear = up(27*Wide(u1)+25*Wide(u125),52)+up(17439*Wide(section),35152);
    if (!offsets) return linear;
    const Integer nonlinear = up(1131*Wide(section)+750*Wide(std::min(u1,2*section)),1000);
    return std::min(linear,nonlinear);
}

Integer radius(const std::array<Bounds,2>& coefficients) {
    return up(magnitude(coefficients[0])+magnitude(coefficients[1]),2);
}

struct Placement {
    Bounds crossing, level;
    Bounds mark_intercept{0,0};
};

Bounds axis_x_at_three(const Frame& frame, const Placement& shift) {
    return (Bounds{2*scale,2*scale}-shift.crossing)*frame.advance/frame.vertical;
}

std::array<Bounds,2> horizontal_offsets(const Frame& frame, const Placement& shift) {
    constexpr Bounds half{scale/2,scale/2};
    const Bounds x = half-axis_x_at_three(frame,shift), z = half-shift.level;
    return {frame.rows[0][0]*x+frame.rows[2][0]*z,frame.rows[0][1]*x+frame.rows[2][1]*z};
}

struct Mark {
    std::array<Bounds,2> gradient;
    Integer window;
};

Placement all_placements(const Frame& frame) {
    const Integer crossing_radius = radius(frame.crossing);
    const Integer level_radius = radius(frame.level)+magnitude(three*frame.z_pitch/frame.vertical);
    // Use only the upper z=1 wall contact to bound the level translation.
    // The original lower endpoint is still forced by that contact; the upper
    // endpoint is enlarged to 1+level_radius because no z=0 support is assumed.
    return {{4*scale-(frame.vertical/frame.advance).hi-crossing_radius,crossing_radius},
            {scale-level_radius,scale+level_radius}};
}

Bounds support_bounds(const Frame& frame, Integer twice_weight) {
    const Bounds weight = rational(twice_weight,2);
    const std::array<Bounds,2> combined{frame.crossing[0]+weight*frame.level[0],
                                        frame.crossing[1]+weight*frame.level[1]};
    const Bounds drift = weight*frame.z_pitch/frame.vertical;
    // The upper support has y in [5,6] and the lower support has y in [0,1].
    const Bounds minimum = rational(4,1)-frame.vertical/frame.advance
                         +weight*(one-rational(2,1)*frame.z_pitch/frame.vertical);
    const Bounds rising = one-drift;
    const Integer lo = minimum.lo+std::min<Integer>(0,rising.lo);
    const Integer hi = (weight+rational(2,1)*drift).hi+std::max<Integer>(0,-rising.lo);
    const Integer excursion = radius(combined);
    return {lo-excursion,hi+excursion};
}

struct PlacementStrip {
    Bounds crossing_weight, level_weight, range;
};

struct WallRanges {
    Integer lower_y_min = 0, lower_z_max = scale;
    Integer upper_x_min = 0, upper_y_max = 6*scale;
};

std::vector<PlacementStrip> wall_support_strips(const Frame& frame,
                                                Integer lower_wall_z, Integer zero_support_y,
                                                const WallRanges& ranges) {
    const Bounds q = frame.z_pitch/frame.vertical, width = frame.vertical/frame.advance;
    const Bounds twice{2*scale,2*scale}, zero{0,0};
    const Bounds q2 = twice*q, q3 = three*q, five{5*scale,5*scale};
    const Bounds wall_z{lower_wall_z,lower_wall_z};
    const Bounds low_y{ranges.lower_y_min,ranges.lower_y_min};
    const Bounds low_z_max{ranges.lower_z_max,ranges.lower_z_max};
    const Bounds low_shift = q*(three-low_y);
    const std::array<std::array<Bounds,2>,4> low{{{low_y-one,wall_z+low_shift},
        {low_y-one,low_z_max+low_shift},{zero,wall_z+q2},{zero,low_z_max+q2}}};
    const Bounds high_x{ranges.upper_x_min,ranges.upper_x_min};
    const Bounds high_y{ranges.upper_y_max,ranges.upper_y_max};
    const auto upper_corner = [&](Bounds x, Bounds y) {
        return std::array<Bounds,2>{y-one-width*x,one+q*(three-y)};
    };
    const std::array<std::array<Bounds,2>,4> high{{
        upper_corner(high_x,five),upper_corner(one,five),
        upper_corner(high_x,high_y),upper_corner(one,high_y)}};
    const auto midpoint = [](Bounds a) { return (a.lo+a.hi)/2; };
    const std::array<std::array<Integer,2>,5> directions{{
        {-midpoint(frame.level[0]),midpoint(frame.crossing[0])},
        {-midpoint(frame.level[1]),midpoint(frame.crossing[1])},
        {midpoint(q),scale},{scale,0},{0,scale}}};
    std::vector<PlacementStrip> strips;
    for (const auto& [x,y] : directions) {
        if (!x && !y) continue;
        const Bounds a{x,x}, b{y,y};
        const auto support = [&](const auto& vertices) {
            Bounds result = a*vertices[0][0]+b*vertices[0][1];
            for (const auto& point : vertices) {
                const Bounds value = a*point[0]+b*point[1];
                result = {std::min(result.lo,value.lo),std::max(result.hi,value.hi)};
            }
            return result;
        };
        const std::array<Bounds,2> combined{a*frame.crossing[0]+b*frame.level[0],
                                            a*frame.crossing[1]+b*frame.level[1]};
        const Integer reach = radius(combined);
        const auto given_low = support(low), given_high = support(high);
        Bounds range{std::max(given_low.lo,given_high.lo),std::min(given_low.hi,given_high.hi)};
        if (zero_support_y) {
            const Bounds height{zero_support_y,zero_support_y};
            const Bounds z_at_low = q*(three-height), z_at_high = -q3;
            const Bounds bottom = height-one, top = rational(5,1);
            const std::array<std::array<Bounds,2>,4> support_at_zero{{
                {bottom-width,z_at_low},{bottom,z_at_low},
                {top-width,z_at_high},{top,z_at_high}}};
            const Bounds at_zero = support(support_at_zero);
            range = {std::max(range.lo,at_zero.lo),std::min(range.hi,at_zero.hi)};
        }
        strips.push_back({a,b,{range.lo-reach,range.hi+reach}});
    }
    return strips;
}

void restrict_coordinate(Bounds& coordinate, Bounds rest, Integer weight, Bounds range) {
    if (!weight) return;
    Bounds value = range-rest;
    if (weight<0) { value = -value; weight = -weight; }
    coordinate.lo = std::max(coordinate.lo,down(Wide(value.lo)*scale,weight));
    coordinate.hi = std::min(coordinate.hi,up(Wide(value.hi)*scale,weight));
}

// If the occupied line has length ell > 2/kappa and an internal gap g,
// the paired yaw bound implies (t+kappa*g)^2 (t^2-1) <= t^2 at t=kappa*ell/2.
Integer length_with_gap(Integer gap) {
    const Integer offset = down(Wide(987)*gap,1000);
    Integer lo = scale, hi = root_two_hi;
    while (hi-lo>1) {
        const Integer t = (lo+hi)/2;
        const Wide lhs = Wide(t+offset)*(t+offset)*(Wide(t)*t-Wide(scale)*scale);
        const Wide rhs = Wide(t)*t*scale*scale;
        if (lhs<=rhs) lo = t;
        else hi = t;
    }
    return up(Wide(2000)*hi,987);
}

Integer tetrahedron_headroom(const Frame& frame, Integer slope, Integer mass_factor) {
    // G^3 >= 6 k u m slope^2, with 6 m >= mass_factor/scale.
    const Wide bound = Wide(mass_factor)*slope*slope*frame.advance.lo*frame.vertical.lo;
    Integer lo = 0, hi = scale;
    while (hi-lo>1) {
        const Integer mid = (lo+hi)/2;
        if (Wide(mid)*mid*mid*scale*scale<=bound) lo = mid;
        else hi = mid;
    }
    return lo;
}

struct ZeroPitchWing {
    static constexpr Integer small_slope = 50000, large_slope = 163000;
    Integer small_offset, large_offset;
    Bounds height_slope, advance_squared;
    Integer advance_upper;

    explicit ZeroPitchWing(const Frame& frame) :
        small_offset(tetrahedron_headroom(frame,small_slope,72000)-1415),
        large_offset(tetrahedron_headroom(frame,large_slope,72000)-1415),
        height_slope(frame.vertical), advance_squared(square(frame.advance)),
        advance_upper(frame.advance.hi) {}

    Integer lower_wall_z() const {
        return down(Wide(small_slope)*(4*height_slope.lo-81000),scale)+small_offset;
    }

    Integer minimum_height(Integer z_upper, bool lower_wing) const {
        const Integer lateral_allowance = lower_wing ? 81000 : 81000+advance_upper;
        const auto height = [&](Integer slope, Integer offset) {
            const Integer reach = lateral_allowance+up(Wide(z_upper-offset)*scale,slope);
            const Integer k = reach>=0 ? height_slope.lo : height_slope.hi;
            return 5*scale-up(Wide(reach)*scale,k);
        };
        const Integer small = height(small_slope,small_offset);
        if (lower_wing) return small;
        // The floor is concave in the slope, so one endpoint permits the height.
        return std::min(small,height(large_slope,large_offset));
    }

    Integer minimum_line_height(Bounds crossing, Integer z_upper) const {
        const auto ratio = [&](Integer slope, Integer offset) {
            const Integer penalty = up(Wide(slope)*slope,2*scale);
            return down(Wide(offset-penalty-z_upper)*scale,slope);
        };
        const Integer least = std::min(ratio(small_slope,small_offset),
                                       ratio(large_slope,large_offset));
        const Bounds height = rational(5,1)+advance_squared*(crossing-rational(4,1))
                            +height_slope*Bounds{least,least};
        return height.lo;
    }
};

struct NegativePitchWing {
    struct Endpoint {
        Bounds denominator, constant, crossing_weight;

        Integer minimum_height(Bounds crossing, Bounds level) const {
            return ((constant+crossing_weight*crossing-level)/denominator).lo;
        }
    };
    std::array<Endpoint,2> endpoints;

    static Endpoint enclose(const Frame& frame, Bounds earlier_pitch, bool matched) {
        const Bounds kappa = sqrt(one-square(frame.z_pitch));
        const Bounds earlier_kappa = sqrt(one-square(earlier_pitch));
        const Bounds cosine = earlier_kappa*kappa+earlier_pitch*frame.z_pitch;
        const Bounds lambda = (earlier_pitch-earlier_kappa*frame.z_pitch/kappa)/cosine;
        const Bounds lateral = square(frame.advance)/frame.vertical;
        const Integer g = tetrahedron_headroom(frame,lambda.lo,matched ? 60000 : 48000);
        const Bounds error = matched ? Bounds{0,0} : rational(3,2000);
        const Bounds offset = Bounds{g,g}-square(lambda)*rational(1,2)-error;
        return {earlier_pitch/(frame.vertical*cosine),
                lambda*(rational(5,1)*frame.vertical+lateral)+offset
                    +three*frame.z_pitch/frame.vertical,
                lambda*lateral};
    }

    NegativePitchWing(const Frame& frame, bool matched) :
        endpoints{enclose(frame,rational(1,matched ? 100 : 20),matched),
                  enclose(frame,rational(4,25),matched)} {}

    Integer minimum_height(Bounds crossing, Bounds level) const {
        return std::min(endpoints[0].minimum_height(crossing,level),
                        endpoints[1].minimum_height(crossing,level));
    }
};

struct Cell {
    Bounds crossing, level, mark_span;
};

struct LineScores {
    Integer length = 0, ends = 0, wing = 0, joint = 0;

    void consider(Integer cap, Integer available_ends, Integer available_wing) {
        const Integer e = std::min(cap,available_ends), w = std::min(cap,available_wing);
        length = std::max(length,cap);
        ends = std::max(ends,e);
        wing = std::max(wing,w);
        joint = std::max(joint,cap+e+w);
    }
};

Integer interval_length(Bounds interval) {
    return std::max<Integer>(0,interval.hi-interval.lo);
}

Integer interval_union_length(std::array<Bounds,4> intervals, std::size_t count,
                              Integer lower, Integer upper) {
    for (std::size_t i=0; i<count; ++i) {
        intervals[i].lo = std::max(intervals[i].lo,lower);
        intervals[i].hi = std::min(intervals[i].hi,upper);
    }
    std::sort(intervals.begin(),intervals.begin()+count,
              [](Bounds a, Bounds b) { return a.lo<b.lo; });
    Integer total = 0, current_lo = 0, current_hi = 0;
    bool active = false;
    for (std::size_t i=0; i<count; ++i) {
        const Bounds interval = intervals[i];
        if (interval.hi<=interval.lo) continue;
        if (!active) {
            current_lo = interval.lo;
            current_hi = interval.hi;
            active = true;
        } else if (interval.lo<=current_hi) {
            current_hi = std::max(current_hi,interval.hi);
        } else {
            total += current_hi-current_lo;
            current_lo = interval.lo;
            current_hi = interval.hi;
        }
    }
    return active ? total+current_hi-current_lo : total;
}

Integer height_in_end_bands(Bounds interval) {
    return interval_length({interval.lo,std::min(interval.hi,scale)})
           +interval_length({std::max(interval.lo,5*scale),interval.hi});
}

Integer line_gap_cap(Integer gap) {
    static const std::vector<Integer> caps = [] {
        std::vector<Integer> values;
        for (Integer step=0; step<=6*scale; step+=gap_step) values.push_back(length_with_gap(step));
        return values;
    }();
    return caps[std::min(static_cast<std::size_t>(gap/gap_step),caps.size()-1)];
}

// Classify by the first and last occupied pieces. Each intervening
// gap raises the span, while material in intermediate pieces is optional.
LineScores one_wing_line(Bounds left, Bounds core, std::array<Bounds,2> holes,
                         Integer lower_gap, Bounds vertical) {
    std::array<Bounds,4> pieces;
    int count = 0;
    const bool has_left = interval_length(left)>0;
    if (has_left) pieces[count++] = left;
    if (interval_length(core)>0) {
        if (holes[1].lo<holes[0].lo) std::swap(holes[0],holes[1]);
        Integer start = core.lo;
        for (const Bounds hole : holes) {
            const Integer lo = std::max(core.lo,hole.lo), hi = std::min(core.hi,hole.hi);
            if (hi<=lo) continue;
            if (start<lo) pieces[count++] = {start,lo};
            start = std::max(start,hi);
        }
        if (start<core.hi) pieces[count++] = {start,core.hi};
    }
    const auto length = [&](Integer height) { return up(Wide(height)*scale,vertical.lo); };
    LineScores result;
    for (int first=0; first<count; ++first) {
        const Integer wing = has_left && first==0 ? length(interval_length(left)) : 0;
        Integer total_height = 0, end_height = 0, gap_height = 0;
        for (int last=first; last<count; ++last) {
            total_height += interval_length(pieces[last]);
            end_height += height_in_end_bands(pieces[last]);
            if (last>first) {
                const Integer crossing_gap = has_left && last==1 ? lower_gap : 0;
                gap_height += std::max(crossing_gap,pieces[last].lo-pieces[last-1].hi);
            }
            const Integer gap = down(Wide(gap_height)*scale,vertical.hi);
            const Integer cap = std::min(length(total_height),line_gap_cap(gap));
            result.consider(cap,length(end_height),wing);
        }
    }
    return result;
}

struct CoreBox {
    Bounds x, y, z;
};

struct CoreSphere {
    Integer x, z, radius;
};

struct PolarChordBox {
    bool possible;
    CoreBox hole;
    CoreSphere sphere;
    WallRanges ranges;
    CoreSphere placed_sphere{};
};

bool tighten_wall_coordinate(Bounds& coordinate, Bounds coefficient, Bounds rest, Bounds required) {
    const Bounds image = coefficient*coordinate+rest;
    if (image.hi<required.lo || image.lo>required.hi) return false;
    if (coefficient.hi<0) {
        coefficient = -coefficient;
        rest = -rest;
        required = -required;
    }
    if (coefficient.lo>0) {
        const Bounds allowed = (required-rest)/coefficient;
        coordinate = {std::max(coordinate.lo,allowed.lo),std::min(coordinate.hi,allowed.hi)};
    }
    return coordinate.lo<=coordinate.hi;
}

// At a fixed placement, use the inverse rotation to locate both wall
// witnesses in the same carried material tube before cutting its core.
std::optional<CoreSphere> placed_wall_sphere(const Frame& frame, const Placement& shift) {
    constexpr Bounds unit{0,scale}, half_unit{-scale/2,scale/2}, full_unit{-scale,scale};
    const auto& [x,y,z] = frame.rows;
    const Bounds x_at_three = axis_x_at_three(frame,shift);
    const Bounds z_at_three = shift.level;
    Bounds lower_height{-3*scale,-2*scale}, upper_height{2*scale,3*scale};
    Bounds lower_z = unit, upper_x = unit;
    for (int sweep=0; sweep<2; ++sweep) {
        for (int i=0; i<2; ++i) {
            const Bounds offset = -x[i]*x_at_three-z[i]*z_at_three;
            if (!tighten_wall_coordinate(lower_height,y[i],offset+z[i]*lower_z,half_unit)
                || !tighten_wall_coordinate(lower_z,z[i],offset+y[i]*lower_height,half_unit)
                || !tighten_wall_coordinate(upper_height,y[i],offset+z[i]+x[i]*upper_x,half_unit)
                || !tighten_wall_coordinate(upper_x,x[i],offset+z[i]+y[i]*upper_height,half_unit))
                return std::nullopt;
            const Bounds dy = upper_height-lower_height;
            Bounds dz = one-lower_z;
            if (!tighten_wall_coordinate(upper_x,x[i],y[i]*dy+z[i]*dz,full_unit)
                || !tighten_wall_coordinate(dz,z[i],y[i]*dy+x[i]*upper_x,full_unit))
                return std::nullopt;
            lower_z = one-dz;
        }
    }
    const Integer center_x = (upper_x.lo+upper_x.hi)/4;
    const Integer center_z = (2*scale+lower_z.lo+lower_z.hi)/4;
    const Integer dx = std::max(center_x-down(upper_x.lo,2),up(upper_x.hi,2)-center_x);
    const Integer dz = std::max(center_z-down(scale+lower_z.lo,2),up(scale+lower_z.hi,2)-center_z);
    const Integer dy = up(magnitude(lower_height+upper_height),2);
    const Integer d_sq = dx*dx+dz*dz;
    const Integer small_gap = scale/2-integer_sqrt(d_sq)-1;
    const Integer large_gap = 7*scale/8-integer_sqrt(d_sq+scale*scale/4)-1;
    const Integer height_gap = upper_height.lo-lower_height.hi;
    const Integer with_height = down(Wide(3)*height_gap,8)-scale-integer_sqrt(d_sq+dy*dy)-1;
    const Integer radius = std::max<Integer>(std::min(small_gap,large_gap),with_height);
    const Integer span_upper = upper_height.hi-lower_height.lo;
    const Integer distance_upper = integer_sqrt(span_upper*span_upper+2*scale*scale)+1;
    const Integer min_dz = scale-lower_z.hi;
    const Integer gain = down(Wide(3)*(upper_x.lo*upper_x.lo+min_dz*min_dz),
                              8*(span_upper+distance_upper));
    return CoreSphere{center_x,center_z,std::max<Integer>(0,radius+gain)};
}

PolarChordBox polar_chord_box(const Frame& frame) {
    const Bounds tilt_sum = frame.advance+frame.z_pitch;
    // The ordered entrance-square wall chord forces advance + pitch < 0.773.
    if (tilt_sum.lo>=773000) return {false,{},{},{}};
    const Bounds x_weight = one-frame.advance*tilt_sum/(one+frame.vertical);
    const Bounds z_weight = one-frame.z_pitch*tilt_sum/(one+frame.vertical);
    const Integer required = (rational(4,1)*tilt_sum).lo-root_two_hi;
    if (required>x_weight.hi+z_weight.hi) return {false,{},{},{}};
    if (x_weight.hi<=0 || z_weight.hi<=0 || tilt_sum.lo<=0) return {true,{},{},{}};
    const Integer x_min = std::max<Integer>(0,down(Wide(required-z_weight.hi)*scale,x_weight.hi));
    const Integer z_min = std::max<Integer>(0,down(Wide(required-x_weight.hi)*scale,z_weight.hi));
    const Bounds midpoint_x{down(x_min,2),scale/2};
    const Bounds midpoint_z{scale/2,scale-down(z_min,2)};
    const Integer x = (midpoint_x.lo+midpoint_x.hi)/2;
    const Integer z = (midpoint_z.lo+midpoint_z.hi)/2;
    const Integer dx = std::max(x-midpoint_x.lo,midpoint_x.hi-x);
    const Integer dz = std::max(z-midpoint_z.lo,midpoint_z.hi-z);
    const Integer horizontal = integer_sqrt(dx*dx+dz*dz)+1;
    const Integer extreme = integer_sqrt(horizontal*horizontal+scale*scale/4)+1;
    const Integer radius = std::max<Integer>(0,std::min(scale/2-horizontal,7*scale/8-extreme));
    const Integer half = down(Wide(radius)*scale,1732051);
    const Integer y_max = std::min(6*scale,
        up(Wide(root_two_hi+x_weight.hi+z_weight.hi)*scale,tilt_sum.lo));
    const Integer diameter = integer_sqrt(y_max*y_max+2*scale*scale)+1;
    const Integer positive_required = std::max<Integer>(0,required);
    Integer cauchy_square_lower = 0;
    // The earlier feasibility guard bounds positive_required by the sum of
    // these endpoints. The cap keeps the squared wide denominator and its
    // quotient in range; otherwise retain the older safe coordinate bound.
    if (x_weight.hi<=10*scale && z_weight.hi<=10*scale) {
        const Wide coefficient_square = Wide(x_weight.hi)*x_weight.hi
                                      + Wide(z_weight.hi)*z_weight.hi;
        cauchy_square_lower = down_wide_denominator(
            Wide(positive_required)*positive_required*scale,coefficient_square);
    }
    const Wide transverse_square_lower = std::max<Wide>(
        Wide(x_min)*x_min+Wide(z_min)*z_min,Wide(cauchy_square_lower)*scale);
    const Integer gain = down(Wide(3)*transverse_square_lower,8*(y_max+diameter));
    return {true,{{x-half,x+half},{3*scale-half,3*scale+half},{z-half,z+half}},
            {x,z,radius ? radius+gain : 0},
            {std::max<Integer>(0,5*scale-y_max),scale-z_min,x_min,
             std::min<Integer>(6*scale,scale+y_max)}};
}

std::vector<Cell> transverse_cells(const Frame& frame, int mesh, const Mark* mark) {
    std::vector<Bounds> intervals;
    for (int i=0; i<mesh; ++i)
        intervals.push_back({down(Wide(i)*scale,mesh)-scale/2,
                             up(Wide(i+1)*scale,mesh)-scale/2});
    std::vector<Cell> cells;
    cells.reserve(mesh*mesh);
    for (Bounds u : intervals) for (Bounds v : intervals) {
        const Bounds span = mark ? rational(2,1)*(mark->gradient[0]*u+mark->gradient[1]*v)
                                 : Bounds{0,0};
        cells.push_back({frame.crossing[0]*u+frame.crossing[1]*v,
                         frame.level[0]*u+frame.level[1]*v,span});
    }
    return cells;
}

struct Integrator {
    const Frame& frame;
    Bounds height_to_right_wall, x_per_height, height_per_z, z_height_change;
    Integer right_width, vertical_squared_lower;
    bool reverse_z;

    explicit Integrator(const Frame& frame) : frame(frame),
        height_to_right_wall(frame.vertical/frame.advance),
        x_per_height(frame.advance/frame.vertical),
        height_per_z{0,0},
        z_height_change(Bounds{-3*scale,3*scale}*frame.z_pitch/frame.vertical),
        right_width((one/frame.advance).hi),
        vertical_squared_lower(square(frame.vertical).lo),
        reverse_z(frame.z_pitch.hi<0) {
        const Bounds pitch = reverse_z ? -frame.z_pitch : frame.z_pitch;
        if (pitch.lo>0) height_per_z = frame.vertical/pitch;
    }

    Bounds missing_box_section(Bounds t, Bounds z, Bounds possible_z, const CoreBox& box) const {
        const Bounds at_wall = one+t;
        Bounds hole{
            std::max(box.y.lo,(at_wall+height_to_right_wall*Bounds{box.x.lo,box.x.lo}).hi),
            std::min(box.y.hi,(at_wall+height_to_right_wall*Bounds{box.x.hi,box.x.hi}).lo)};
        if (height_per_z.hi>0) {
            const Bounds level = reverse_z ? one-z : z;
            const Integer low = reverse_z ? scale-box.z.hi : box.z.lo;
            const Integer high = reverse_z ? scale-box.z.lo : box.z.hi;
            hole.lo = std::max(hole.lo,(three+height_per_z*(Bounds{low,low}-level)).hi);
            hole.hi = std::min(hole.hi,(three+height_per_z*(Bounds{high,high}-level)).lo);
        } else if (possible_z.lo<box.z.lo || possible_z.hi>box.z.hi) return {0,0};
        return hole;
    }

    Bounds missing_sphere_section(Bounds t, Bounds z, const CoreSphere& sphere) const {
        if (!sphere.radius) return {0,0};
        const Bounds x_offset = x_per_height*(rational(2,1)-t)-Bounds{sphere.x,sphere.x};
        const Bounds z_offset = z-Bounds{sphere.z,sphere.z};
        const Integer nearest_x = min_abs(x_offset), nearest_z = min_abs(z_offset);
        const Integer offset_sq_lower = down(Wide(nearest_x)*nearest_x+
                                             Wide(nearest_z)*nearest_z,scale);
        const Integer perpendicular_sq_lower = down(
            Wide(vertical_squared_lower)*offset_sq_lower,scale);
        const Integer radius_sq_upper = up(Wide(sphere.radius)*sphere.radius,scale);
        if (radius_sq_upper<=perpendicular_sq_lower) return {0,0};
        const Bounds along = frame.advance*x_offset+frame.z_pitch*z_offset;
        const Bounds across = frame.z_pitch*x_offset-frame.advance*z_offset;
        const Bounds offset_sq = square(x_offset)+square(z_offset);
#ifdef POLAR_CORNER_DISTANCE
        // For every exact frame, the squared distance to the line axis is
        // k^2(x^2+z^2)+(p*x-u*z)^2, a convex quadratic in (x,z). Its maximum
        // on the offset rectangle is attained at a corner. Enclose each exact
        // corner value outward, then keep the best of the three valid upper
        // bounds (this one and the two algebraic forms below).
        Integer corner_upper = 0;
        for (const Integer x : {x_offset.lo,x_offset.hi})
            for (const Integer z : {z_offset.lo,z_offset.hi}) {
                const Bounds xb{x,x}, zb{z,z};
                const Bounds perpendicular = frame.z_pitch*xb-frame.advance*zb;
                const Bounds distance_sq = square(frame.vertical)*(square(xb)+square(zb))
                                         + square(perpendicular);
                corner_upper = std::max(corner_upper,distance_sq.hi);
            }
        const Integer miss_sq = std::min({
            (offset_sq-square(along)).hi,
            (square(frame.vertical)*offset_sq+square(across)).hi,
            corner_upper});
#else
        const Integer miss_sq = std::min((offset_sq-square(along)).hi,
            (square(frame.vertical)*offset_sq+square(across)).hi);
#endif
        const Integer available = down(Wide(sphere.radius)*sphere.radius,scale)-miss_sq;
        if (available<=0) return {0,0};
        constexpr Integer step = 500;
        static const auto roots = [] {
            std::array<Integer,801> table{};
            for (std::size_t i=1;i<table.size();++i)
                table[i] = integer_sqrt(static_cast<Integer>(i)*step*scale);
            return table;
        }();
        const auto bin = std::min(static_cast<std::size_t>(available/step),roots.size()-1);
        const Integer half = down(Wide(frame.vertical.lo)*roots[bin],scale);
        const Bounds center = three-frame.vertical*along;
        return {center.hi-half,center.lo+half};
    }

    Integer cap(const Placement& shift, const std::vector<Cell>& cells, const Mark* mark,
                bool wall_box, const std::optional<ZeroPitchWing>& wing,
                const std::optional<NegativePitchWing>& negative_wing, bool wing_volume,
                bool polar_data, const PolarChordBox& polar, Integer both_wings_limit,
                bool one_wing, bool placed, std::optional<Integer> clear_cap,
                bool direct_masses) const {
        constexpr CoreBox upper_box{{170000,330000},{2790000,3210000},{670000,830000}};
        constexpr CoreBox lower_box{{170000,330000},{2790000,3210000},{170000,330000}};
        const bool reflected = wing && frame.advance.hi<=440000;
        const bool count_lower = wing_volume && frame.advance.lo>159760;
        const bool count_upper = wing_volume && min_abs(frame.z_pitch)>159760;
        const Integer wing_count = count_lower+count_upper;
        const auto material_length = [&](Integer height) {
            return up(Wide(height)*scale,frame.vertical.lo);
        };
        Wide sum = 0, weighted_sum = 0, end_sum = 0, joint_sum = 0;
        Wide wing_capacity_sum = 0, end_capacity_sum = 0;
        for (const Cell& cell : cells) {
            const Bounds t = shift.crossing+cell.crossing;
            const Bounds z = shift.level+cell.level;
            const Bounds possible_z = z+z_height_change;
            if (possible_z.hi<0) continue;
            Integer low = 0, high = 6*scale;
            Integer upper_low = 5*scale, upper_high = 6*scale;
            Integer upper_gap_low = 5*scale;
            if (height_per_z.hi>0) {
                const Bounds level = reverse_z ? one-z : z;
                const Bounds bottom = three-height_per_z*level;
                const Bounds top = three+height_per_z*(one-level);
                low = std::max<Integer>(0,bottom.lo);
                high = std::min(6*scale,top.hi);
                if (reverse_z) upper_high = std::min(upper_high,bottom.hi);
                else {
                    upper_low = std::max(upper_low,top.lo);
                    if (wing_volume) upper_gap_low = std::min(upper_gap_low,top.hi);
                }
            }
            Integer left_low = low;
            if (wing) {
                low = std::max({low,wing->minimum_height(possible_z.hi,false),
                                wing->minimum_line_height(t,possible_z.hi)});
                left_low = std::max(low,wing->minimum_height(possible_z.hi,true));
            }
            if (negative_wing) {
                const Integer floor = negative_wing->minimum_height(t,z);
                low = std::max(low,floor);
                left_low = std::max(left_low,floor);
                upper_low = std::max(upper_low,floor);
            }
            if (possible_z.lo>scale) high = low;
            if (possible_z.hi<scale) upper_high = upper_low;
            const Integer right_wall = scale+t.hi+height_to_right_wall.hi;
            const Integer left_hi = std::min({high,scale,scale+t.hi});
            const Integer right_lo = std::max(low,scale+t.lo), right_hi = std::min(high,right_wall);
            if (one_wing) {
                const std::array<Bounds,2> holes = wall_box ? std::array<Bounds,2>{
                    missing_box_section(t,z,possible_z,upper_box),
                    missing_sphere_section(t,z,polar.placed_sphere)} : std::array<Bounds,2>{};
                const auto scores = one_wing_line({left_low,left_hi},{right_lo,right_hi},holes,
                                                  std::max<Integer>(0,t.lo),frame.vertical);
                sum += scores.length;
                end_sum += scores.ends;
                weighted_sum += scores.wing;
                joint_sum += scores.joint;
                continue;
            }
            const Integer left = std::max<Integer>(0,left_hi-left_low);
            Integer right = std::max<Integer>(0,right_hi-right_lo);
            if (wall_box && right>0) {
                const bool use_lower = reflected && possible_z.lo>=lower_box.z.lo
                                               && possible_z.hi<=lower_box.z.hi;
                std::array<Bounds,4> holes{};
                std::size_t hole_count = 0;
                holes[hole_count++] = missing_box_section(t,z,possible_z,use_lower ? lower_box : upper_box);
                if (polar_data) {
                    holes[hole_count++] = missing_box_section(t,z,possible_z,polar.hole);
                    holes[hole_count++] = missing_sphere_section(t,z,polar.sphere);
                }
                if (placed) holes[hole_count++] = missing_sphere_section(t,z,polar.placed_sphere);
                right -= interval_union_length(holes,hole_count,right_lo,right_hi);
            }
            const Integer exit = std::max<Integer>(0,std::min(upper_high,right_wall)
                                               -std::max(upper_low,scale+t.lo));
            const Integer single = std::min(line_gap_cap(0),
                up(Wide(std::max(left,right))*scale,frame.vertical.lo));
            const Integer lower_gap_high = scale+std::max<Integer>(0,t.lo);
            const auto gap_length = [&](Integer height) {
                return down(Wide(height)*scale,frame.vertical.hi);
            };
            const Integer gap = gap_length(lower_gap_high-scale);
            const Integer together = std::min(line_gap_cap(gap),
                up(Wide(left+right)*scale,frame.vertical.lo));
            Integer best = std::max(single,together);
            const Integer left_length = wing_volume ? material_length(left) : 0;
            const Integer weighted_left = count_lower ? left_length : 0;
            Integer weighted_best = best+std::min(best,weighted_left);
            const Integer core_ends = clear_cap ? material_length(
                std::max<Integer>(0,std::min(right_hi,scale)-right_lo)
                +std::max<Integer>(0,right_hi-std::max(right_lo,5*scale))) : 0;
            Integer end_best = best+std::min(best,core_ends+left_length);
            Integer wing_capacity = std::min(best,weighted_left);
            Integer end_capacity = std::min(best,core_ends+left_length);
            if (exit>0) {
                const Integer exit_length = wing_volume ? material_length(exit) : 0;
                const Integer weighted_exit = count_upper ? exit_length : 0;
                Integer without_lower = std::min({right_width,line_gap_cap(0),
                    up(Wide(right+exit)*scale,frame.vertical.lo)});
                const Integer upper_gap = 5*scale-upper_gap_low;
                if (upper_gap>0) {
                    const Integer alone = std::min({right_width,line_gap_cap(0),material_length(exit)});
                    without_lower = std::max(alone,std::min(without_lower,line_gap_cap(gap_length(upper_gap))));
                }
                best = std::max(best,without_lower);
                weighted_best = std::max(weighted_best,
                    without_lower+std::min(without_lower,weighted_exit));
                end_best = std::max(end_best,
                    without_lower+std::min(without_lower,core_ends+exit_length));
                if (direct_masses) {
                    wing_capacity = std::max(wing_capacity,std::min(without_lower,weighted_exit));
                    end_capacity = std::max(end_capacity,std::min(without_lower,core_ends+exit_length));
                }
                if (left>0) {
                    // The low-polar cover uses the stronger span lower bound 4/k.
                    const Integer overlap = std::max<Integer>(0,
                        std::min(lower_gap_high,5*scale)-std::max(scale,upper_gap_low));
                    const Integer joined_gap = gap_length(lower_gap_high-scale+upper_gap-overlap);
                    const Integer both_wings = std::min({both_wings_limit,line_gap_cap(joined_gap),
                        up(Wide(left+right+exit)*scale,frame.vertical.lo)});
                    best = std::max(best,both_wings);
                    weighted_best = std::max(weighted_best,
                        both_wings+std::min(both_wings,weighted_left+weighted_exit));
                    end_best = std::max(end_best,
                        both_wings+std::min(both_wings,core_ends+left_length+exit_length));
                    if (direct_masses) {
                        wing_capacity = std::max(wing_capacity,std::min(both_wings,weighted_left+weighted_exit));
                        end_capacity = std::max(end_capacity,std::min(both_wings,core_ends+left_length+exit_length));
                    }
                }
            }
            if (mark) {
                const Bounds span = shift.mark_intercept+cell.mark_span;
                const Integer missed = std::max<Integer>(0,span.lo-2*mark->window);
                const Integer span_cap = std::max<Integer>(0,span.hi);
                const Integer mark_cap = std::max(std::min(span_cap,mark->window),
                    std::min({span_cap,2*mark->window,line_gap_cap(missed)}));
                best = std::min(best,mark_cap);
            }
            sum += best;
            if (wing_count) weighted_sum += weighted_best;
            if (clear_cap) end_sum += end_best;
            if (direct_masses) {
                wing_capacity_sum += wing_capacity;
                end_capacity_sum += end_capacity;
            }
        }
        const Integer cell_count = static_cast<Integer>(cells.size());
        Integer result = up(sum,cell_count);
        if (one_wing) {
            result = std::min(result,2300000+up(weighted_sum,cell_count));
            if (clear_cap) {
                result = std::min(result,*clear_cap+up(end_sum,cell_count));
                result = std::min(result,up(joint_sum+Wide(cell_count)*(2300000+*clear_cap),
                                            3*cell_count));
            }
            return result;
        }
        if (wing_count) {
            // Each counted wing has volume at least V-23/10.
            const Integer weighted = up(weighted_sum+Wide(cell_count)*2300000*wing_count,
                                        cell_count*(1+wing_count));
            result = std::min(result,weighted);
            if (direct_masses)
                result = std::min(result,2300000+up(wing_capacity_sum,cell_count*wing_count));
        }
        if (clear_cap) {
            const Integer by_ends = up(end_sum+Wide(cell_count)*(*clear_cap),2*cell_count);
            result = std::min(result,by_ends);
            if (direct_masses) result = std::min(result,*clear_cap+up(end_capacity_sum,cell_count));
        }
        return result;
    }
};

struct Cover {
    bool proved;
    Integer boxes, peak;
    Placement last{};
};

enum class WallTests {
    upper_support, both_supports, zero_pitch, negative_pitch, matched, wing_volume, bridge_gaps,
    one_wing_gate, ordered_wings, placed_polar
};

Cover cover_placements(const Frame& frame, Integer target, int mesh, Integer budget,
                       const Mark* mark = nullptr, bool wall_box = false,
                       WallTests walls = WallTests::upper_support, Integer both_wings_limit = 2212000) {
    const bool lower_support = walls!=WallTests::upper_support;
    const bool zero_pitch_wing = walls==WallTests::zero_pitch;
    const bool matched = walls==WallTests::matched;
    const bool negative_pitch_wing = walls==WallTests::negative_pitch || matched;
    const bool placed_polar = walls==WallTests::placed_polar;
    const bool polar_data = walls==WallTests::wing_volume || placed_polar;
    const bool one_wing = walls==WallTests::one_wing_gate;
    const bool placed = one_wing || walls==WallTests::ordered_wings || placed_polar;
    const bool wing_volume = polar_data || walls==WallTests::bridge_gaps || placed;
    std::optional<Integer> clear_cap;
    if (polar_data || placed) clear_cap = clear_volume_cap(frame);
    if (polar_data)
        clear_cap = std::min<Integer>(clear_cap.value_or(2129999),2129999);
    if (zero_pitch_wing && (frame.z_pitch.lo!=0 || frame.z_pitch.hi!=0))
        throw std::logic_error("the wing constraints require zero pitch");
    if (negative_pitch_wing && (zero_pitch_wing || frame.z_pitch.hi>0 || frame.z_pitch.lo<-120000))
        throw std::logic_error("the signed wing constraints require pitch in [-3/25,0]");
    const PolarChordBox polar = polar_data ? polar_chord_box(frame) : PolarChordBox{true,{},{},{}};
    if (!polar.possible) return {true,0,0};
    constexpr std::array<Integer,4> support_weights{3,4,5,6};
    std::array<Bounds,support_weights.size()> supports;
    for (std::size_t i=0; i<supports.size(); ++i)
        supports[i] = support_bounds(frame,support_weights[i]);
    const Integrator integrator(frame);
    std::optional<ZeroPitchWing> wing;
    std::optional<NegativePitchWing> negative_wing;
    if (zero_pitch_wing) wing.emplace(frame);
    if (negative_pitch_wing) negative_wing.emplace(frame,matched);
    const Integer lower_wall_z = wing ? std::max<Integer>(198000,wing->lower_wall_z())
                                     : negative_wing ? (matched ? 46000 : 189000) : 0;
    const Integer support_y_floor = frame.advance.hi<=440000 ? 5020000 : 4500000;
    const Integer zero_support_y = wing ? std::max(support_y_floor,wing->minimum_height(0,false))
                                        : negative_wing ? 4500000 : 0;
    if (zero_support_y>6*scale) return {true,0,0};
    const auto strips = lower_support ? wall_support_strips(frame,lower_wall_z,zero_support_y,polar.ranges)
                                     : std::vector<PlacementStrip>{};
    const std::array<std::vector<Cell>,3> grids{transverse_cells(frame,mesh,mark),
                                               transverse_cells(frame,2*mesh,mark),
                                               transverse_cells(frame,4*mesh,mark)};
    std::vector<Placement> pending{all_placements(frame)};
    if (mark) pending.back().mark_intercept = {target,3*mark->window};
    Integer peak = 0, visited = 0;
    while (!pending.empty()) {
        Placement shift = pending.back();
        pending.pop_back();
        ++visited;
        for (std::size_t i=0; i<supports.size(); ++i) {
            const Integer weight = support_weights[i], rhs = 2*supports[i].lo;
            shift.crossing.lo = std::max(shift.crossing.lo,down(rhs-weight*shift.level.hi,2));
            shift.level.lo = std::max(shift.level.lo,down(rhs-2*shift.crossing.hi,weight));
            if (lower_support) {
                const Integer upper = 2*supports[i].hi;
                shift.crossing.hi = std::min(shift.crossing.hi,up(upper-weight*shift.level.lo,2));
                shift.level.hi = std::min(shift.level.hi,up(upper-2*shift.crossing.lo,weight));
            }
        }
        for (const auto& strip : strips) {
            restrict_coordinate(shift.crossing,strip.level_weight*shift.level,
                                strip.crossing_weight.lo,strip.range);
            if (shift.crossing.lo>shift.crossing.hi) break;
            restrict_coordinate(shift.level,strip.crossing_weight*shift.crossing,
                                strip.level_weight.lo,strip.range);
            if (shift.level.lo>shift.level.hi) break;
        }
        if (shift.crossing.lo>shift.crossing.hi || shift.level.lo>shift.level.hi) continue;
        PolarChordBox placement_hole = polar;
        auto placed_clear_cap = clear_cap;
        if (placed && wall_box) {
            const auto sphere = placed_wall_sphere(frame,shift);
            if (!sphere) continue;
            placement_hole.placed_sphere = *sphere;
            if (placed_clear_cap) {
                const auto offsets = horizontal_offsets(frame,shift);
                if (const auto cap = clear_volume_cap(frame,&offsets))
                    placed_clear_cap = std::min(*placed_clear_cap,*cap);
            }
        }
        Integer upper = target;
        for (const auto& grid : grids) {
            upper = integrator.cap(shift,grid,mark,wall_box,wing,negative_wing,
                                   wing_volume,polar_data,placement_hole,both_wings_limit,one_wing,
                                   placed,placed_clear_cap,placed_polar);
            if (upper<target) break;
        }
        if (upper<target) {
            peak = std::max(peak,upper);
            continue;
        }
        Placement left = shift, right = shift;
        const auto width = [](Bounds interval) { return interval.hi-interval.lo; };
        auto axis = width(shift.crossing)>=width(shift.level) ? &Placement::crossing : &Placement::level;
        if (mark && width(shift.mark_intercept)>width(shift.*axis)) axis = &Placement::mark_intercept;
        const Bounds next = shift.*axis;
        if (next.hi-next.lo<=250 || (budget && visited>=budget))
            return {false,visited,upper,shift};
        const Integer mid = (next.lo+next.hi)/2;
        (left.*axis).hi = mid;
        (right.*axis).lo = mid;
        pending.push_back(left);
        pending.push_back(right);
    }
    return {true,visited,peak};
}

bool certify_reference(bool alternate, bool wall_box) {
    constexpr Integer error = 2000;
    const Cover cover = cover_placements(reference_frame(error),2200000,alternate ? 47 : 40,0,
                                         nullptr,wall_box);
    if (!cover.proved) return false;
    std::cout << cover.boxes << " placement boxes, cap " << cover.peak << '/' << scale
              << ", coefficient error " << error << '/' << scale << ".\n";
    return true;
}

bool certify_marked_reference(bool alternate, bool wall_box) {
    const auto frame = enclose({{439800,440200},{119800,120200},{800000,802000},1});
    if (!frame) return false;
    const std::array<Bounds,2> gradient{Bounds{599500,608500},Bounds{-811100,-799500}};
    const Integer window = (Bounds{1414213,root_two_hi}*sqrt(square(gradient[0])+square(gradient[1]))).hi;
    const Mark mark{gradient,window};
    const Cover cover = cover_placements(*frame,2320000,alternate ? 61 : 55,0,&mark,wall_box);
    std::cout << cover.boxes << " placement boxes with a marked gap, cap "
              << cover.peak << '/' << scale << ".\n";
    return cover.proved;
}

bool certify_positive_residual(bool alternate) {
    Integer boxes = 0, peak = 0;
    for (int sign : {-1,1}) {
        const auto frame = enclose({{460000,460099},{140000,140078},{864647,864843},sign});
        if (!frame) continue;
        const auto cover = cover_placements(*frame,2320000,alternate ? 67 : 61,0,
                                            nullptr,true,WallTests::bridge_gaps,2118000);
        if (!cover.proved) {
            std::cerr << "Unresolved placement at cap " << cover.peak << '/' << scale << '\n';
            for (Bounds interval : {cover.last.crossing,cover.last.level})
                std::cerr << '[' << interval.lo << ',' << interval.hi << "] ";
            std::cerr << '\n';
            return false;
        }
        boxes += cover.boxes;
        peak = std::max(peak,cover.peak);
    }
    std::cout << boxes << " placement boxes at the positive residual, cap " << peak << '/' << scale << ".\n";
    return true;
}

bool certify_orientations(std::vector<Orientation>& pending, bool alternate, bool wall_box,
                          WallTests walls, const std::string& scope) {
    constexpr Integer target = 2320000;
    Integer tested = 0, placements = 0, peak = 0;
    while (!pending.empty()) {
        Orientation orientation = pending.back();
        pending.pop_back();
        ++tested;
        if (walls==WallTests::one_wing_gate) {
            orientation.ratio.lo = std::max(orientation.ratio.lo,
                scale-up(Wide(14)*magnitude(orientation.z_pitch),25));
            if (orientation.ratio.lo>orientation.ratio.hi) continue;
        }
        const auto frame = enclose(orientation);
        if (!frame) continue;
        const std::array<Integer,3> widths{
            3*(orientation.advance.hi-orientation.advance.lo),
            2*(orientation.z_pitch.hi-orientation.z_pitch.lo),
            orientation.ratio.hi-orientation.ratio.lo};
        const auto axis = std::max_element(widths.begin(),widths.end())-widths.begin();
        const int mesh = widths[axis]<=8000 ? (alternate ? 49 : 46) : (alternate ? 23 : 20);
        const bool full_placement_cover = walls==WallTests::one_wing_gate || walls==WallTests::ordered_wings;
        const Integer budget = full_placement_cover && widths[axis]<=300 ? 0
                             : widths[axis]<=4000 ? 220 : 48;
        const auto cover = cover_placements(*frame,target,mesh,budget,
                                            nullptr,wall_box,walls);
        placements += cover.boxes;
        if (tested%256==0)
            std::clog << tested << " orientations, " << placements << " placement boxes\n";
        if (cover.proved) {
            peak = std::max(peak,cover.peak);
            continue;
        }
        if (widths[axis]<=300) {
            std::cerr << "Unresolved tilt at upper cap " << cover.peak << '/' << scale << '\n';
            for (const Bounds interval : {orientation.advance,orientation.z_pitch,orientation.ratio})
                std::cerr << '[' << interval.lo << ',' << interval.hi << "] ";
            if (walls==WallTests::one_wing_gate) {
                std::cerr << "perpendicular sign " << orientation.perpendicular_sign << ", placement ";
                for (const Bounds interval : {cover.last.crossing,cover.last.level})
                    std::cerr << '[' << interval.lo << ',' << interval.hi << "] ";
            }
            std::cerr << '\n';
            return false;
        }
        Orientation left = orientation, right = orientation;
        const std::array<Bounds Orientation::*,3> members{
            &Orientation::advance,&Orientation::z_pitch,&Orientation::ratio};
        const Bounds interval = orientation.*members[axis];
        const Integer mid = (interval.lo+interval.hi)/2;
        (left.*members[axis]).hi = mid;
        (right.*members[axis]).lo = mid;
        pending.push_back(left);
        pending.push_back(right);
    }
    std::cout << tested << " orientations, " << placements << " placement boxes, cap "
              << peak << '/' << scale << ", " << scope << ".\n";
    return true;
}

bool certify_advance(Integer minimum, bool alternate, bool wall_box, bool zero_pitch_wing,
                     Integer negative_limit, bool matched) {
    const Integer pitch_limit = sqrt(Bounds{0,260400-square({minimum,minimum}).lo}).hi;
    std::vector<Orientation> pending;
    const Integer pitch_stride = alternate ? 48000 : 40000;
    const WallTests walls = zero_pitch_wing ? WallTests::zero_pitch
        : matched ? WallTests::matched
        : negative_limit ? WallTests::negative_pitch : WallTests::upper_support;
    if (zero_pitch_wing) {
        for (int sign : {-1,1}) for (Integer r : {800000,900000})
            pending.push_back({{minimum,511000},{0,0},{r,r+100000},sign});
    } else if (negative_limit) {
        const Integer stride = alternate ? 24000 : 20000;
        for (int sign : {-1,1}) for (Integer r : {800000,900000})
            for (Integer p=-negative_limit; p<0; p+=stride)
                pending.push_back({{minimum,511000},{p,std::min<Integer>(0,p+stride)},
                                   {r,r+100000},sign});
    } else {
        for (int sign : {-1,1}) for (int side : {-1,1})
            for (Integer p=0; p<pitch_limit; p+=pitch_stride) {
                Bounds pitch{p,std::min(p+pitch_stride,pitch_limit)};
                if (side<0) pitch = -pitch;
                for (Integer r : {800000,900000})
                    pending.push_back({{minimum,511000},pitch,{r,r+100000},sign});
            }
    }
    return certify_orientations(pending,alternate,wall_box,walls,
        "longitudinal x component at least "+std::to_string(minimum)+"/"+std::to_string(scale));
}

bool certify_one_wing_gate(Bounds pitch_band, bool alternate) {
    std::vector<Orientation> pending;
    const Integer stride = alternate ? 9000 : 10000;
    for (int sign : {-1,1}) for (int side : {-1,1})
        for (Integer p=pitch_band.lo;p<pitch_band.hi;p+=stride) {
            const Bounds pitch{p,std::min(p+stride,pitch_band.hi)};
            pending.push_back({{6250,480000},side>0 ? pitch : -pitch,{910000,scale},sign});
        }
    return certify_orientations(pending,alternate,true,WallTests::one_wing_gate,
        "one-wing boundary pitch band ["+std::to_string(pitch_band.lo)+","+
        std::to_string(pitch_band.hi)+"]/"+std::to_string(scale));
}

bool certify_wall_residuals(bool alternate, bool allow_both_wings) {
    constexpr std::array<Orientation,2> residuals{{
        {{435585,435642},{70906,71000},{966917,967073},1},
        {{435931,435989},{73906,74000},{999838,1000000},1}
    }};
    for (const auto& orientation : residuals) {
        const auto frame = enclose(orientation);
        if (!frame) return false;
        const auto clear = clear_volume_cap(*frame);
        if (!clear) return false;
        const auto walls = allow_both_wings ? WallTests::ordered_wings : WallTests::one_wing_gate;
        const auto cover = cover_placements(*frame,2300000,alternate ? 53 : 46,0,nullptr,true,walls);
        if (!cover.proved) {
            std::cerr << "Unresolved at cap " << cover.peak << '/' << scale
                      << " after " << cover.boxes << " placements. Last shift ";
            for (const Bounds interval : {cover.last.crossing,cover.last.level})
                std::cerr << '[' << interval.lo << ',' << interval.hi << "] ";
            std::cerr << '\n';
            return false;
        }
        std::cout << "Clear height cap " << *clear << '/' << scale << ", "
                  << cover.boxes << " placements, cap " << cover.peak << '/' << scale << ".\n";
    }
    return true;
}

bool certify_ordered_wing_neighborhood(bool alternate) {
    std::vector<Orientation> pending{{{435585,435989},{70906,74000},{966917,1000000},1}};
    return certify_orientations(pending,alternate,true,WallTests::ordered_wings,
                                "joint neighborhood of the two ordered wall boxes");
}

bool certify_polar_residual(bool alternate, Integer mesh_override) {
    const auto frame = enclose_low_polar({329667,329751},{297500,297617},{190000,225600});
    if (!frame) return false;
    const auto clear = clear_volume_cap(*frame);
    if (!clear) return false;
    const int mesh = mesh_override ? static_cast<int>(mesh_override) : alternate ? 89 : 83;
    const auto cover = cover_placements(*frame,2320000,mesh,0,nullptr,true,
                                        WallTests::placed_polar,2124000);
    if (!cover.proved) {
        std::cerr << "Unresolved placement cap " << cover.peak << '/' << scale << ".\n";
        return false;
    }
    std::cout << "Clear volume cap " << *clear << '/' << scale << ", "
              << cover.boxes << " placements, volume cap " << cover.peak << '/' << scale << ".\n";
    return true;
}

bool certify_low_polar(bool alternate, std::optional<Integer> small_component, bool wing_volume,
                       Integer small_trial, bool next_band, bool neighborhood) {
    const Integer target = small_component ? small_trial : 2320000;
    struct Tilt { Bounds advance, pitch; };
    std::vector<Tilt> pending;
    const Integer step = alternate ? 26000 : 30000;
    const Integer maximum_pitch = small_component.value_or(361000);
    const Integer largest_pitch = std::max<Integer>(120000,maximum_pitch);
    const Integer minimum_advance = small_component
        ? sqrt(Bounds{225600,225600}-square({largest_pitch,largest_pitch})).lo
        : next_band ? 308000 : 335000;
    const Integer maximum_advance = small_component ? 511000 : 480000;
    const Integer minimum_pitch = next_band ? -190000 : wing_volume && !small_component ? 120000 : -120000;
    const Bounds tilt_range = next_band ? Bounds{190000,225600} : Bounds{225600,260400};
    const Integer both_wings_limit = wing_volume ? (next_band ? 2124000 : 2118000) : 2212000;
    if (neighborhood) pending.push_back({{339500,342500},{291500,296000}});
    else {
        for (Integer p=minimum_pitch; p<maximum_pitch; p+=step)
            pending.push_back({{minimum_advance,maximum_advance},{p,std::min(maximum_pitch,p+step)}});
    }
    Integer tested = 0, placements = 0, peak = 0;
    while (!pending.empty()) {
        const Tilt tilt = pending.back();
        pending.pop_back();
        ++tested;
        const auto frame = enclose_low_polar(tilt.advance,tilt.pitch,tilt_range);
        if (!frame) continue;
        const auto axis = tilt.advance.hi-tilt.advance.lo>=tilt.pitch.hi-tilt.pitch.lo
                        ? &Tilt::advance : &Tilt::pitch;
        const Bounds range = tilt.*axis;
        const Integer width = range.hi-range.lo;
        // Mesh 32 is the accelerated no-floor full-band replay. The fixed
        // residual box has an outward cap below target on this mesh.
        const int mesh = width<=800 ? 32
            : width<=6000 ? (alternate ? 43 : 40) : (alternate ? 24 : 21);
        const Integer budget = width<=800 ? (next_band && width>160 ? 900 : 0)
                             : width<=4000 ? 180 : 48;
        const WallTests walls = next_band ? WallTests::placed_polar
            : wing_volume ? WallTests::wing_volume : WallTests::both_supports;
        const auto cover = cover_placements(*frame,target,mesh,budget,nullptr,true,
                                            walls,both_wings_limit);
        placements += cover.boxes;
        if (tested%256==0)
            std::clog << tested << " polar tilts, " << placements << " placement boxes\n";
        if (cover.proved) {
            peak = std::max(peak,cover.peak);
            continue;
        }
        if (width<=160) {
            std::cerr << "Unresolved polar tilt cap " << cover.peak << '/' << scale << '\n';
            for (const Bounds interval : {tilt.advance,tilt.pitch,cover.last.crossing,cover.last.level})
                std::cerr << '[' << interval.lo << ',' << interval.hi << "] ";
            std::cerr << '\n';
            return false;
        }
        Tilt left = tilt, right = tilt;
        const Integer mid = (range.lo+range.hi)/2;
        (left.*axis).hi = mid;
        (right.*axis).lo = mid;
        pending.push_back(left);
        pending.push_back(right);
    }
    std::cout << tested << " polar tilts, " << placements << " placement boxes, cap "
              << peak << '/' << scale << ".\n";
    return true;
}

}  // namespace

int main(int argc, char** argv) {
    bool alternate = false, marked_reference = false, wall_box = false, low_polar = false;
    bool zero_pitch_wing = false, matched = false, wing_volume = false, positive_residual = false;
    bool next_band = false, one_wing_residual = false, both_wings_residual = false;
    bool ordered_neighborhood = false, polar_neighborhood = false, polar_residual = false;
    Integer polar_residual_mesh = 0;
    Integer minimum = 0, negative_limit = 0;
    std::optional<Integer> small_component;
    std::optional<Integer> small_trial;
    std::optional<Bounds> boundary_pitch;
    for (int i=1; i<argc; ++i) {
        const std::string flag = argv[i];
        if (flag=="--alternate") alternate = true;
        else if (flag=="--marked-reference") marked_reference = true;
        else if (flag=="--wall-box") wall_box = true;
        else if (flag=="--low-polar") low_polar = true;
        else if (flag=="--zero-pitch-wing") zero_pitch_wing = true;
        else if (flag=="--matched-slab") matched = true;
        else if (flag=="--wing-volume") wing_volume = true;
        else if (flag=="--positive-residual") positive_residual = true;
        else if (flag=="--next-polar-band") next_band = true;
        else if (flag=="--one-wing-residual") one_wing_residual = true;
        else if (flag=="--both-wings-residual") both_wings_residual = true;
        else if (flag=="--ordered-wings-neighborhood") ordered_neighborhood = true;
        else if (flag=="--placed-polar-residual") polar_residual = true;
        else if (flag=="--placed-polar-residual-mesh" && i+1<argc) {
            polar_residual = true;
            polar_residual_mesh = std::stoll(argv[++i]);
            if (polar_residual_mesh<32 || polar_residual_mesh>256) return 1;
        }
        else if (flag=="--placed-polar-neighborhood") {
            low_polar = wing_volume = next_band = polar_neighborhood = true;
        }
        else if (flag=="--one-wing-gate" && i+2<argc) {
            if (boundary_pitch) return 1;
            const Integer lo = std::stoll(argv[++i]);
            const Integer hi = std::stoll(argv[++i]);
            if (lo<0 || lo>=hi || hi>159760) return 1;
            boundary_pitch = Bounds{lo,hi};
        }
        else if (flag=="--small-component" && i+1<argc) {
            if (small_component) return 1;
            small_component = std::stoll(argv[++i]);
            if (*small_component<0 || *small_component>200000) return 1;
        }
        else if (flag=="--small-component-trial" && i+1<argc) {
            if (small_trial) return 1;
            small_trial = std::stoll(argv[++i]);
            if (*small_trial<2300000 || *small_trial>2320000) return 1;
        }
        else if (flag=="--negative-pitch-wing" && i+1<argc) {
            if (negative_limit) return 1;
            negative_limit = std::stoll(argv[++i]);
            if (negative_limit<=0 || negative_limit>120000) return 1;
        }
        else if (flag=="--min-advance" && i+1<argc) {
            if (minimum) return 1;
            minimum = std::stoll(argv[++i]);
            if (minimum<=0 || minimum>510000) return 1;
        }
        else return 1;
    }
    if ((zero_pitch_wing && negative_limit) || ((zero_pitch_wing || negative_limit) && !minimum)
        || (matched && !negative_limit) || ((small_component || wing_volume) && !low_polar)
        || (small_trial && !small_component) || (next_band && (!low_polar || !wing_volume || small_component)))
        return 1;
    if (minimum && minimum<(zero_pitch_wing || negative_limit ? 200000 : 460000)) return 1;
    if (static_cast<int>(minimum!=0)+marked_reference+low_polar+positive_residual+
        boundary_pitch.has_value()+one_wing_residual+both_wings_residual+ordered_neighborhood+
            polar_residual>1)
        return 1;
    if (positive_residual) return certify_positive_residual(alternate) ? 0 : 2;
    if (one_wing_residual || both_wings_residual)
        return certify_wall_residuals(alternate,both_wings_residual) ? 0 : 2;
    if (ordered_neighborhood) return certify_ordered_wing_neighborhood(alternate) ? 0 : 2;
    if (polar_residual) return certify_polar_residual(alternate,polar_residual_mesh) ? 0 : 2;
    if (boundary_pitch) return certify_one_wing_gate(*boundary_pitch,alternate) ? 0 : 2;
    if (low_polar)
        return certify_low_polar(alternate,small_component,wing_volume,
                                 small_trial.value_or(2300000),next_band,polar_neighborhood) ? 0 : 2;
    if (marked_reference) return certify_marked_reference(alternate,wall_box) ? 0 : 2;
    const bool proved = minimum ?
        certify_advance(minimum,alternate,wall_box,zero_pitch_wing,negative_limit,matched)
                                : certify_reference(alternate,wall_box);
    return proved ? 0 : 2;
}
