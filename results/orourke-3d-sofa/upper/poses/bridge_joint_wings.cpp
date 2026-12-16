// Certify a shared upper capacity for the two wings at a polar bisector.
#include <array>
#include <iostream>
#include <string>
#include <vector>

#include "bridge_absolute.hpp"
#include "bridge_displacement.hpp"
#include "polar_moments.hpp"

using namespace polar_interval;
using bridge_absolute::TailGroup;

namespace {

constexpr Integer length_floor = 3999000;
constexpr Bounds one{scale,scale};
constexpr Bounds inverse_sqrt_two{707106,707107};
constexpr std::array<Integer,6> wing_pitch_ticks{0,30000,80000,120000,180000,342000};

struct Affine {
    Integer center, x, y;
};

struct Box {
    Bounds x, z, roll, pitch;
    int axis, depth;
};

struct InclinationRange {
    Integer component, radial_min, radial_max, wing_mass;
};

struct RollLimit {
    Integer lo, hi, intercept;
};

struct Problem {
    Integer intercept_limit;
    Integer target;
    Integer pitch_correction;
    Integer roll_radius;
    bool use_lower_intercept;
    Integer window = 0;
    std::vector<TailGroup> core_tail;
    std::vector<RollLimit> roll_intercepts;
    std::array<std::array<Integer,wing_pitch_ticks.size()-1>,2> wing_caps;
};

Integer absolute_upper(Bounds value) {
    return std::max(std::abs(value.lo),std::abs(value.hi));
}

Affine majorant(Integer center, Bounds x, Bounds y) {
    const Integer xmid = (x.lo+x.hi)/2, ymid = (y.lo+y.hi)/2;
    const Integer error = up(std::max(xmid-x.lo,x.hi-xmid)
                             +std::max(ymid-y.lo,y.hi-ymid),2);
    return {center+error,xmid,ymid};
}

// On a dyadic sub-square, the convex maximum lies below the bilinear
// interpolant of its corner values. If one affine form wins everywhere
// on the corners the integral is already exact there.
Integer quadrature(Affine left, Affine right, Integer grid,
                   Integer x0, Integer y0, Integer side) {
    int common = 7;
    Integer sum = 0;
    for (Integer x : {x0,x0+side}) {
        for (Integer y : {y0,y0+side}) {
            const Integer a = 2*grid*left.center+left.x*x+left.y*y;
            const Integer b = 2*grid*right.center+right.x*x+right.y*y;
            const Integer largest = std::max({Integer(0),a,b});
            common &= ((largest==0) | ((largest==a)<<1) | ((largest==b)<<2));
            sum += largest;
        }
    }
    if (common || side==1) return sum*side*side;
    const Integer half = side/2;
    return quadrature(left,right,grid,x0,y0,half)
           +quadrature(left,right,grid,x0+half,y0,half)
           +quadrature(left,right,grid,x0,y0+half,half)
           +quadrature(left,right,grid,x0+half,y0+half,half);
}

Integer joint_average(Affine left, Affine right, Integer grid) {
    // The coordinate represented by grid point x is x/(2*grid).
    return up(quadrature(left,right,grid,-grid,-grid,2*grid),32*grid*grid*grid);
}

Integer overlap_cap(const Box& box, Bounds radial, Bounds k, Bounds gap, Bounds span) {
    const Integer product = std::min(
        up(Wide(std::max<Integer>(0,box.x.hi))*std::max<Integer>(0,box.z.hi),scale),
        up(radial.hi,2));
    if (!product || span.hi<=gap.lo) return 0;
    const Bounds determinant = k - Bounds{0,absolute_upper(box.pitch)}*sqrt(radial);
    const Bounds cube_difference = span*span*span - gap*gap*gap;
    return up(Wide(product)*cube_difference.hi,6*determinant.lo);
}

struct Corner {
    Integer drift_lo, drift_hi, deficit, max_height;
    Integer slope_product, coupled_product;
};

Corner core_corner(Bounds component, Bounds first, Bounds second, Bounds gx, Bounds gy,
                   Integer height_limit) {
    const Integer drift = absolute_upper(component);
    const Integer first_coupled = first.hi+up(Wide(drift)*absolute_upper(gx),scale);
    const Integer second_coupled = second.hi+up(Wide(drift)*absolute_upper(gy),scale);
    return {min_abs(component),drift,down(first.lo+second.lo,2)-scale/2,
            std::clamp(down(std::min(first.lo,second.lo),2),Integer(0),height_limit),
            std::max<Integer>(1,first.hi*second.hi),
            std::max<Integer>(1,first_coupled*second_coupled)};
}

Integer corner_deficit(const Corner& corner, Integer margin) {
    const Integer drift = margin>=0 ? corner.drift_hi : corner.drift_lo;
    return std::clamp(corner.deficit-up(Wide(margin)*drift,scale),
                      Integer(0),corner.max_height);
}

bool core_and_wings_excluded(const Problem& problem, const Box& box, Bounds k,
                             Bounds span, Bounds intercept, Integer wings,
                             Bounds hx, Bounds hy, Bounds gx, Bounds gy) {
    const Integer budget = problem.target-wings;
    const Bounds ax = one-square(box.x)/(one+k), az = one-square(box.z)/(one+k);
    const Bounds cross = -box.x*box.z/(one+k);
    const Bounds xq = box.x*box.pitch, zq = box.z*box.pitch;
    const Integer height_limit = problem.use_lower_intercept ? scale : 207106;
    const Corner x = core_corner(box.x,(ax-cross)*inverse_sqrt_two-xq*hy,
                                 (ax+cross)*inverse_sqrt_two+xq*hx,gx,gy,height_limit);
    const Corner z = core_corner(box.z,(az-cross)*inverse_sqrt_two+zq*hy,
                                 (az+cross)*inverse_sqrt_two+zq*hx,gx,gy,height_limit);
    Integer total = 0;
    for (const TailGroup& row : problem.core_tail) {
        Integer extent = up(span.hi,2);
        if (row.height>=problem.window) extent = std::min(extent,problem.window);
        const Integer margin = extent-row.height;
        Integer corner_margin = up(intercept.hi,2)-row.height;
        if (problem.use_lower_intercept && row.height>=problem.window) {
            const Integer opposite = 2*problem.window-row.height-down(intercept.lo,2);
            corner_margin = std::min(corner_margin,opposite);
        }
        Integer area = scale;
        for (const Corner& corner : {x,z}) {
            const Integer plain = corner_deficit(corner,margin);
            const Integer coupled = corner_deficit(corner,corner_margin);
            area -= std::max(down(Wide(plain)*plain*scale,corner.slope_product),
                             down(Wide(coupled)*coupled*scale,corner.coupled_product));
        }
        total += std::min(row.prior,up(Wide(row.weight)*area,scale));
        if (total>budget) return false;
    }
    return true;
}

Integer diagonal_intercept(const Problem& problem, Bounds roll) {
    if (problem.roll_intercepts.empty()) return problem.intercept_limit;
    const Integer lo = min_abs(roll), hi = absolute_upper(roll);
    Integer intercept = 0;
    for (const RollLimit& limit : problem.roll_intercepts) {
        if (limit.lo<=hi && lo<=limit.hi) intercept = std::max(intercept,limit.intercept);
    }
    return intercept;
}

Integer clear_volume_cap(Bounds k) {
    // The inclination-table bounds cover exact K4. The general caps also
    // cover a box crossing the edge of a tabulated interval.
    constexpr std::array<std::array<Integer,3>,4> bands{{
        {860000,900000,2129999}, {900000,925000,2140999},
        {925000,950000,2163998}, {950000,970000,2193998}}};
    Integer cap = k.lo >= 925000 ? 2181000 : 2208000;
    for (const auto& band : bands)
        if (band[0] <= k.lo && k.hi <= band[1]) cap = std::min(cap,band[2]);
    return cap;
}

Integer wing_mass_from_pitch(const Problem& problem, Bounds component, const InclinationRange& range) {
    const Integer first = min_abs(component), last = absolute_upper(component);
    if (last > wing_pitch_ticks.back()) return range.wing_mass;
    const auto& caps = problem.wing_caps[range.radial_max <= 116400 ? 1 : 0];
    Integer cap = 0;
    for (std::size_t i=0; i<caps.size(); ++i)
        if (wing_pitch_ticks[i] <= last && first <= wing_pitch_ticks[i+1])
            cap = std::max(cap,caps[i]);
    return std::max(range.wing_mass,problem.target-cap);
}

bool certify(const Problem& problem, InclinationRange range, bool alternate, bool absolute_mask,
             bool ordered, bool height_anchors, bool check_displacements, Integer clear_cap = -1,
             bool wall_switch = false, int seed = -1, bool wing_pitches = false) {
    const Integer grid = alternate ? 64 : 32;
    const Integer initial = alternate ? range.component/2 : range.component;
    std::vector<Box> pending;
    int origin = 0;
    for (int axis : {0,1}) {
        for (Integer x=-range.component;x<range.component;x+=initial) {
            for (Integer z=-range.component;z<range.component;z+=initial) {
                const int current = origin++;
                if (seed >= 0 && current != seed) continue;
                pending.push_back({{x,x+initial},{z,z+initial},
                                   {-problem.roll_radius,problem.roll_radius},{-problem.pitch_correction,
                                                     problem.pitch_correction},axis,0});
            }
        }
    }
    if (pending.empty()) return false;

    Integer seen = 0, outside = 0, headrooms = 0, joint = 0, core = 0, largest_cap = 0;
    Integer absolute = 0, absolute_boxes = 0, absolute_cap = 0, displacements = 0;
    int deepest = 0;
    while (!pending.empty()) {
        Box box = pending.back();
        pending.pop_back();
        ++seen;
        const Integer report_stride = range.wing_mass ? 32768 : 1024;
        if (absolute_mask && seen%report_stride==0)
            std::clog << "Visited " << seen << " orientation boxes. Absolute masks accepted "
                      << absolute << " using " << absolute_boxes << " placement boxes.\n";
        Bounds radial = square(box.x)+square(box.z);
        if (radial.lo>range.radial_max || radial.hi<range.radial_min) {
            ++outside;
            continue;
        }
        radial.lo = std::max(radial.lo,range.radial_min);
        radial.hi = std::min(radial.hi,range.radial_max);
        // The orientation-free material-line estimate in BRIDGE_ROLL.md.
        if (check_displacements && problem.target >= 2300000 && radial.hi <= 49) {
            ++displacements;
            continue;
        }
        const Integer intercept = diagonal_intercept(problem,box.roll);
        if (!intercept) {
            ++outside;
            continue;
        }
        const Bounds k = sqrt(one-radial);
        if (check_displacements && (bridge_displacement::excluded_tilt(box.x,box.z,k,length_floor)
                || bridge_displacement::excluded_mixed_anchor(box.x,box.z,k,length_floor))) {
            ++displacements;
            continue;
        }
        const Bounds gap = Bounds{length_floor,length_floor}/k;
        const Integer sum = intercept-gap.lo;

        const Bounds cosine = one/sqrt(one+square(box.roll));
        Bounds hx = -cosine, hy = -cosine*box.roll;
        if (box.axis) std::swap(hx,hy);
        const Bounds factor = sqrt(one+square(box.pitch));
        if (check_displacements && bridge_displacement::excluded_with_slab(
                box.x,box.z,k,hx,hy,box.pitch,factor,length_floor)) {
            ++displacements;
            continue;
        }
        const Bounds gx = factor*hx, gy = factor*hy;
        const Bounds rx = -box.pitch*hy-(box.x-box.z)*inverse_sqrt_two/k;
        const Bounds ry = box.pitch*hx-(box.x+box.z)*inverse_sqrt_two/k;
        const Bounds ax = gx-rx, ay = gy-ry, bx = gx+rx, by = gy+ry;
        const Integer lower_mass = wing_pitches
            ? wing_mass_from_pitch(problem,box.x,range) : range.wing_mass;
        const Integer upper_mass = wing_pitches
            ? wing_mass_from_pitch(problem,box.z,range) : range.wing_mass;
        const auto headroom = [](Bounds a, Bounds b, Integer mass) {
            return mass ? wing_headroom(a,b,mass) : wing_point_headroom(a,b);
        };
        const Integer low_left = headroom(ax,ay,lower_mass);
        const Integer low_right = headroom(bx,by,upper_mass);
        const Integer wing_intercept = gap.lo+low_left+low_right;
        const Integer lower_intercept = wall_switch
            ? std::max<Integer>(3170000,wing_intercept) : wing_intercept;
        if (intercept<lower_intercept || (range.wing_mass && intercept==lower_intercept)) {
            ++headrooms;
            continue;
        }

        const Bounds roll{absolute_upper(box.roll),absolute_upper(box.roll)};
        const Bounds width = (one+roll)/sqrt(one+square(roll))*factor;
        const Bounds span = Bounds{intercept,intercept}+width;
        const Integer overlap = overlap_cap(box,radial,k,gap,span);
        const Integer cap_left = joint_average(majorant(low_left,ax,ay),
                                                majorant(sum-low_left,bx,by),grid);
        const Integer cap_right = joint_average(majorant(sum-low_right,ax,ay),
                                                 majorant(low_right,bx,by),grid);
        Integer cap = std::max(cap_left,cap_right)+overlap;
        const Integer clear_here = wall_switch ? clear_volume_cap(k) : clear_cap;
        if (!problem.core_tail.empty()) {
            const auto sum_moments = [&](Integer h, Integer j) {
                return positive_average(h,absolute_upper(ax),absolute_upper(ay))
                       +positive_average(j,absolute_upper(bx),absolute_upper(by));
            };
            const Integer ends = std::max(sum_moments(low_left,sum-low_left),
                                          sum_moments(sum-low_right,low_right));
            if (wall_switch && ends+clear_here < problem.target) {
                ++core;
                continue;
            }
            cap = std::min(cap,ends);
        }
        if (range.wing_mass && cap<=lower_mass+upper_mass) {
            ++joint;
            largest_cap = std::max(largest_cap,cap);
            continue;
        }
        if (!problem.core_tail.empty()
            && core_and_wings_excluded(problem,box,k,span,{lower_intercept,intercept},
                                       cap,hx,hy,gx,gy)) {
            ++core;
            continue;
        }

        std::array<Bounds*,4> axes{&box.x,&box.z,&box.roll,&box.pitch};
        const std::array<Integer,4> weights = alternate ? std::array<Integer,4>{7,6,2,4}
                                                       : std::array<Integer,4>{6,6,3,3};
        auto width_at = [&](std::size_t i) { return weights[i]*(axes[i]->hi-axes[i]->lo); };
        std::size_t widest = 0;
        for (std::size_t i=1;i<axes.size();++i) {
            if (width_at(i)>width_at(widest)) widest = i;
        }
        const Integer mask_width = range.wing_mass ? 120000 : 80000;
        if (absolute_mask && width_at(widest)<=mask_width) {
            const bool last = width_at(widest)<=32;
            const Integer budget = range.wing_mass ? 160 : 56;
            const auto cover = bridge_absolute::certify(
                {box.x,box.z,box.roll,box.pitch,box.axis}, {lower_intercept,intercept},
                problem.target, std::min(lower_mass,upper_mass),
                last ? 47 : (alternate ? 31 : 26),
                alternate, true, last ? 0 : budget, problem.core_tail, true, ordered,
                height_anchors, clear_here, wall_switch);
            absolute_boxes += cover.seen;
            if (cover.proved) {
                ++absolute;
                absolute_cap = std::max(absolute_cap,cover.peak);
                continue;
            }
            if (last && clear_here >= 0) {
                std::cerr << "Remaining end cap " << cover.remaining_cap.ends << '/' << scale
                          << " in placement intervals for span, x, y, z: ";
                for (Bounds interval : {cover.remaining.span,cover.remaining.bx,
                                        cover.remaining.by,cover.remaining.bz})
                    std::cerr << interval.lo << ',' << interval.hi << ' ';
                std::cerr << '\n';
            }
        }
        if (width_at(widest)<=32) {
            std::cerr<<"Unresolved capacity "<<cap<<'/'<<scale<<'\n';
            std::cerr<<"Axis "<<box.axis<<", intercept "<<lower_intercept<<','<<intercept
                     <<", wing floor "<<range.wing_mass<<".\n";
            for (Bounds b : {box.x,box.z,box.roll,box.pitch,k}) std::cerr<<b.lo<<','<<b.hi<<' ';
            std::cerr<<'\n';
            return false;
        }
        Bounds& split = *axes[widest];
        const Bounds original = split;
        const Integer middle = (original.lo+original.hi)/2;
        deepest = std::max(deepest,++box.depth);
        split.hi = middle;
        pending.push_back(box);
        split = {middle,original.hi};
        pending.push_back(box);
    }
    std::cout<<"Squared transverse tilt "<<range.radial_min<<'/'<<scale<<" to "
             <<range.radial_max<<'/'<<scale<<": "
             <<seen<<" boxes, "<<outside<<" outside the parameter range, "<<headrooms
             <<" excluded by headroom alone, "<<joint<<" by joint capacity, "<<core
             <<" by the combined core and wings, depth "<<deepest<<". Largest joint leaf cap "
             <<largest_cap<<'/'<<scale<<".\n";
    if (absolute_mask)
        std::cout<<absolute<<" further exclusions by the absolute masks across "<<absolute_boxes
                 <<" placement boxes. Largest volume leaf cap "<<absolute_cap<<'/'<<scale<<".\n";
    if (check_displacements)
        std::cout<<displacements<<" further exclusions by the bridge displacement constraints.\n";
    return true;
}

}  // namespace

int main(int argc, char** argv) {
    bool alternate = false, core = false, wide = false, intercept_range = false, end_bands = false;
    bool absolute_mask = false, record_inclination = false, point_wings = false;
    bool check_displacements = false, layer_low = false, wall_switch = false;
    bool low_only = false, high_only = false, wing_pitches = false;
    int seed = -1;
    Bounds high_tilt{0,116400};
    for (int i=1;i<argc;++i) {
        const std::string option = argv[i];
        if (option=="--alternate") alternate = true;
        else if (option=="--core") core = true;
        else if (option=="--wide") wide = true;
        else if (option=="--intercept-range") intercept_range = true;
        else if (option=="--end-band-inclination") end_bands = true;
        else if (option=="--absolute-mask") absolute_mask = true;
        else if (option=="--record-inclination") record_inclination = true;
        else if (option=="--point-wings") point_wings = true;
        else if (option=="--displacements") check_displacements = true;
        else if (option=="--k4-low-layers") layer_low = true;
        else if (option=="--k4-wall-switch") wall_switch = true;
        else if (option=="--low-only") low_only = true;
        else if (option=="--high-only") high_only = true;
        else if (option=="--wing-pitches") wing_pitches = true;
        else if (option=="--seed" && i+1<argc) seed = std::stoi(argv[++i]);
        else if (option=="--tilt-band" && i+2<argc) {
            high_tilt.lo = std::stoll(argv[++i]);
            high_tilt.hi = std::stoll(argv[++i]);
        }
        else return 1;
    }
    if (int(core)+int(wide)+int(intercept_range)>1 || (end_bands&&!intercept_range)
        || (absolute_mask&&!end_bands) || (record_inclination&&!absolute_mask)
        || (point_wings&&!record_inclination) || (layer_low&&!point_wings)
        || (wall_switch && (!record_inclination || point_wings))
        || ((low_only || high_only || seed>=0 || wing_pitches) && !wall_switch)
        || (low_only && high_only)) return 1;
    if ((high_tilt.lo!=0 || high_tilt.hi!=116400) && !high_only) return 1;
    if (high_tilt.lo<0 || high_tilt.lo>high_tilt.hi || high_tilt.hi>116400) return 1;
    Problem problem{core ? 3726000 : 3718000,wide ? 2376000 : (core ? 2373000 : 2375000),
                    wide ? 111000 : 101000,400100,intercept_range,0,{},{},{}};
    Integer high_mass = wide ? 60300 : (core ? 60980 : 62980);
    Integer low_mass = wide ? 56900 : (core ? 57500 : 59500);
    if (intercept_range) {
        if (!(std::cin>>problem.target>>problem.pitch_correction>>problem.roll_radius
                      >>high_mass>>low_mass)
            || problem.target<2*scale || problem.target>3*scale
            || problem.pitch_correction<0 || problem.pitch_correction>scale/5
            || problem.roll_radius<0 || problem.roll_radius>4*scale/5
            || (point_wings ? (high_mass!=0 || low_mass!=0)
                            : (high_mass<=0 || high_mass>scale/4 || low_mass<=0 || low_mass>scale/4))
            || (end_bands && problem.target<(point_wings ? 1888000 : wall_switch ? 2300000 :
                                           (record_inclination ? 2330000 : 2360000)))) return 1;
    }
    if (wide || intercept_range) {
        int count = 0;
        if (!(std::cin>>count) || count<1 || count>4000) return 1;
        for (int i=0;i<count;++i) {
            RollLimit row;
            if (!(std::cin>>row.lo>>row.hi>>row.intercept) || row.lo<0
                || row.lo>row.hi || row.hi>scale || row.intercept<=0
                || row.intercept>5*scale) return 1;
            problem.roll_intercepts.push_back(row);
        }
    }
    if (core || wide || intercept_range) {
        int groups = 0;
        if (!(std::cin>>problem.window>>groups) || problem.window<scale
            || problem.window>2*scale || groups<1 || groups>4000) return 1;
        for (int i=0;i<groups;++i) {
            TailGroup row;
            if (!(std::cin>>row.height>>row.weight>>row.prior) || row.height<0
                || row.height>4*scale || row.weight<=0 || row.weight>4*scale
                || row.prior<0 || row.prior>row.weight) return 1;
            problem.core_tail.push_back(row);
        }
    }
    if (wing_pitches) {
        for (auto& row : problem.wing_caps)
            for (Integer& cap : row)
                if (!(std::cin>>cap) || cap<0 || cap>3*scale) return 1;
    }
    if (layer_low) {
        if (problem.target != 2300000) return 1;
        // Exact K4. The closed interval 0.86 <= k <= 0.90 is the one
        // certified at clear-volume cap 2129999 in BRIDGE_LAYERS.md.
        return certify(problem,{511000,190000,260400,0},alternate,true,true,true,true,
                       2129999) ? 0 : 2;
    }
    // The common footprint estimate starts the polar tilt above 0.023.
    // Its extended comparison gives 0.029 at the exact K4 volume trial.
    const Integer tilt_floor = wall_switch ? (problem.target>=2329000 ? 841 : 529) : 0;
    if (high_tilt.hi < tilt_floor) return 1;
    const InclinationRange high{342000,std::max(tilt_floor,high_tilt.lo),high_tilt.hi,high_mass};
    // At the 2.33 trial the larger chord ellipsoid forces k > 0.855.
    const bool height_anchors = wall_switch
        || (record_inclination && !point_wings && problem.target<2340000);
    const Integer component = wall_switch ? 511000 : height_anchors ? 519000 :
        (record_inclination ? 558000 : (end_bands ? 511000 : 630000));
    const Integer radial = wall_switch ? 260400 : height_anchors ? 268975 :
        (record_inclination ? 311100 : (end_bands ? 260400 : 396271));
    const InclinationRange low{component,116400,radial,low_mass};
    static_assert(342000LL*342000 >= 116400LL*scale);
    static_assert(630000LL*630000 >= 396271LL*scale);
    static_assert(511000LL*511000 >= 260400LL*scale);
    static_assert(558000LL*558000 >= 311100LL*scale);
    static_assert(519000LL*519000 >= 268975LL*scale);
    return (low_only || certify(problem,high,alternate,absolute_mask,record_inclination,
                                height_anchors,check_displacements,-1,wall_switch,seed,wing_pitches))
        && (high_only || certify(problem,low,alternate,absolute_mask,record_inclination,
                                 height_anchors,check_displacements,-1,wall_switch,seed,wing_pitches)) ? 0 : 2;
}
