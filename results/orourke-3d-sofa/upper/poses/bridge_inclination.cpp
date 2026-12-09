// Upper enclosures for a pose with both exterior wings and small axial tilt.
#include <array>
#include <iostream>
#include <string>
#include <vector>

#include "polar_interval.hpp"

using namespace polar_interval;

namespace {

Integer upper_ratio(Wide numerator, Wide denominator) {
    if (numerator < 0 || denominator <= 0)
        throw std::logic_error("invalid nonnegative ratio");
    return numerator/denominator + (numerator%denominator != 0);
}

Wide cube(Integer x) { return Wide(x)*x*x; }
Wide positive_cube(Integer x) { return cube(std::max<Integer>(0,x)); }

Wide positive_square(Integer x) {
    x = std::max<Integer>(0,x);
    return Wide(x)*x;
}

struct Angle {
    Bounds cosine, sine;
};

Angle half_angle(Bounds t) {
    auto sine_num = [](Integer x) { return Wide(2)*x*scale*scale; };
    auto cosine_num = [](Integer x) { return Wide(scale*scale-x*x)*scale; };
    auto den = [](Integer x) { return scale*scale+x*x; };
    return {{down(cosine_num(t.hi),den(t.hi)),up(cosine_num(t.lo),den(t.lo))},
            {down(sine_num(t.lo),den(t.lo)),up(sine_num(t.hi),den(t.hi))}};
}

// The published four-uniform formula, evaluated at lower width endpoints.
Integer core_peak(std::array<Integer,4> widths) {
    std::sort(widths.begin(),widths.end());
    const auto [a,b,c,d] = widths;
    if (a <= 0) throw std::logic_error("nonpositive core width");
    const Integer total = a+b+c+d;
    if (2*d >= total) return up(scale*scale,d);
    Wide numerator = cube(total);
    for (Integer w : widths) numerator -= cube(total-2*w);
    for (Integer w : {b,c,d}) numerator += cube(std::abs(total-2*(a+w)));
    return upper_ratio(numerator*scale*scale,Wide(48)*a*b*c*d);
}

// Average length of the admissible height interval for w in [0,1]^2.
Integer wing_fraction(Integer a, Integer b, Integer base, Integer slope) {
    const Integer center = base+up(a+b,2);
    a = std::abs(a);
    b = std::abs(b);
    if (a < b) std::swap(a,b);
    if (slope <= 0) throw std::logic_error("nonpositive wing slope");

    Wide difference, denominator;
    if (a == 0) {
        difference = std::max<Integer>(0,center)-std::max<Integer>(0,center-slope);
        denominator = slope;
    } else if (b == 0) {
        auto moment = [=](Integer h) { return positive_square(2*h+a)-positive_square(2*h-a); };
        difference = moment(center)-moment(center-slope);
        denominator = Wide(8)*a*slope;
    } else {
        auto moment = [=](Integer h) {
            return positive_cube(2*h+a+b)-positive_cube(2*h+a-b)
                 - positive_cube(2*h-a+b)+positive_cube(2*h-a-b);
        };
        difference = moment(center)-moment(center-slope);
        denominator = Wide(48)*a*b*slope;
    }
    return std::min(scale,upper_ratio(difference*scale,denominator));
}

struct Wing {
    Bounds a, b, slope;
    Integer reduction;
    Integer required;
    bool possible;
};

Wing wing_data(Bounds a, Bounds b, Bounds slope, Angle material) {
    const Integer reduction = std::max<Integer>({
        0, up(-Wide(a.lo)*scale,material.cosine.lo), up(-Wide(b.lo)*scale,material.sine.lo)});
    const Integer deficit = std::max<Integer>(
        0,4*slope.lo-scale-std::max<Integer>(0,a.hi)-std::max<Integer>(0,b.hi));
    const Integer required = reduction ? down(Wide(deficit)*scale,reduction) : 0;
    return {a,b,slope,reduction,required,deficit == 0 || reduction > 0};
}

Integer wing_cap(const Wing& wing, Integer allowance) {
    const Integer intercept = scale-4*wing.slope.lo+up(Wide(allowance)*wing.reduction,scale);
    return wing_fraction(wing.a.hi,wing.b.hi,intercept,wing.slope.lo);
}

Integer core_separation(const Wing& wing, Integer allowance) {
    return std::max<Integer>(0,4*wing.slope.lo-wing.a.hi-wing.b.hi
                              -up(Wide(allowance)*wing.reduction,scale));
}

// Spherical-cap volumes in units of pi/3, before the scale correction.
Wide cap_volume3(Integer radius, Integer height) {
    height = std::max<Integer>(0,height);
    return Wide(height)*height*(3*radius-height);
}

Wide outside_volume3(Integer radius, Integer deficit) {
    const Integer shift = up(deficit,2);
    const Integer height = radius-scale/2;
    return cap_volume3(radius,height+shift)+cap_volume3(radius,height-shift);
}

template <std::size_t N>
Wide slab_caps3(Integer radius, std::array<Integer,N> weights, Integer budget) {
    std::sort(weights.begin(),weights.end());
    const Wide baseline = outside_volume3(radius,0);
    const Wide increment = outside_volume3(radius,scale)-baseline;
    Wide worst = N*baseline;
    for (const Integer weight : weights) {
        if (weight <= budget) {
            budget -= weight;
            worst += increment;
        } else {
            const Integer fraction = up(Wide(budget)*scale,weight);
            worst += outside_volume3(radius,fraction)-baseline;
            break;
        }
    }
    return worst;
}

struct Ellipsoid {
    Integer support, axial, transverse;
};

Ellipsoid midpoint_ellipsoid(Bounds k, Bounds eta, Angle material) {
    const Bounds four{4*scale,4*scale};
    const Bounds material_width = material.cosine+material.sine;
    const Integer horizontal = std::max<Integer>(0,((four*eta-material_width)/k).lo);
    const Integer diameter = std::max<Integer>(4*scale,
        integer_sqrt(16*scale*scale+horizontal*horizontal));
    const Integer transverse = 3*diameter/8-scale, axial = 17*diameter/40-scale;
    const Integer support = integer_sqrt(transverse*transverse+up(
        Wide(axial*axial-transverse*transverse)*scale*scale,diameter*diameter))+1;
    return {support,axial,transverse};
}

Integer midpoint_hole(Ellipsoid ellipsoid, Wide outside) {
    const Wide sphere = cube(ellipsoid.support);
    const Wide inside = std::max<Wide>(0,4*sphere-outside);
    // Round down before multiplying by the certified lower bound for pi/3.
    const Integer base = inside*ellipsoid.axial*ellipsoid.transverse*ellipsoid.transverse/
        (sphere*scale*scale);
    return base*157/150;
}

Integer joint_wing_cap(const Wing& x, const Wing& z, Integer total, int pieces) {
    const Integer free = total-x.required-z.required;
    Integer best = 0;
    for (int i=0; i<pieces; ++i) {
        const Integer lower = x.required+free*i/pieces;
        const Integer upper = x.required+up(Wide(free)*(i+1),pieces);
        best = std::max(best,wing_cap(x,upper)+wing_cap(z,total-lower));
    }
    return best;
}

struct Box {
    Bounds height_component, horizontal_angle, material_angle;
    int sign, depth = 0;
};

Integer volume_cap(const Box& box, bool wide, bool midpoint, Integer target, int pieces) {
    const Bounds one{scale,scale}, four{4*scale,4*scale};
    const Bounds k = box.height_component;
    const Bounds eta = sqrt(one-square(k));
    const auto [nx,nz] = half_angle(box.horizontal_angle);
    const Angle material = half_angle(box.material_angle);
    const auto [u,v] = material;
    const Bounds slack = u+v+k*(nx+nz)-four*eta;
    if (slack.hi < 0) return 0;

    const Bounds ju = box.sign > 0 ? -v : v;
    const Bounds jv = box.sign > 0 ? u : -u;
    const Bounds nx_over_k = nx/k, nz_over_k = nz/k;
    const Wing x = wing_data(nx_over_k*u-nz*ju,nx_over_k*v-nz*jv,eta*nx_over_k,material);
    const Wing z = wing_data(nz_over_k*u+nx*ju,nz_over_k*v+nx*jv,eta*nz_over_k,material);
    if (!x.possible || !z.possible || x.required+z.required > slack.hi) return 0;
    const Integer wings = wing_cap(x,slack.hi-z.required)+wing_cap(z,slack.hi-x.required);
    const Integer core = core_peak({(eta*nx).lo,(eta*nz).lo,(eta*u).lo,(eta*v).lo});
    if (midpoint) {
        const Ellipsoid ellipsoid = midpoint_ellipsoid(k,eta,material);
        const Integer r = ellipsoid.support;
        const std::array<Integer,2> world{(k*nx).lo,(k*nz).lo}, body{u.lo,v.lo};
        const Wide all_caps = slab_caps3(r,std::array<Integer,4>{
            world[0],world[1],body[0],body[1]},slack.hi);
        const Integer remaining = std::max<Integer>(0,core-midpoint_hole(ellipsoid,all_caps));
        const Integer coarse = remaining+up(Wide(wings)*scale,k.lo);
        if (coarse < target) return coarse;

        const Integer required = x.required+z.required;
        const Integer free = slack.hi-required;
        Integer best = 0;
        for (int i=0; i<pieces; ++i) {
            const Integer lower = required+free*i/pieces;
            const Integer upper = required+up(Wide(free)*(i+1),pieces);
            const Wide caps = slab_caps3(r,body,upper)+slab_caps3(r,world,slack.hi-lower);
            const Integer core_at_budget = std::max<Integer>(0,core-midpoint_hole(ellipsoid,caps));
            const Integer wing_at_budget = up(Wide(joint_wing_cap(x,z,upper,pieces))*scale,k.lo);
            best = std::max(best,std::min(remaining,core_at_budget)+wing_at_budget);
        }
        return std::min(coarse,best);
    }
    const Integer x_separation = core_separation(x,slack.hi);
    const Integer z_separation = core_separation(z,slack.hi);
    if (x_separation > scale || z_separation > scale) return 0;
    const Integer x_radius = scale-x_separation/2, z_radius = scale-z_separation/2;
    const Integer y_radius = 2*scale+up(Wide(slack.hi)*scale,eta.lo);
    const Integer norm_squared = 4*(x_radius*x_radius+z_radius*z_radius)
                                 +up(Wide(196)*y_radius*y_radius,73);
    const Integer contraction = std::max(
        wide ? scale/5 : 3*scale/14, scale*scale/(integer_sqrt(norm_squared)+1));
    const Wide cube_scale = cube(scale);
    const Integer remainder = upper_ratio(Wide(core)*(cube_scale-cube(contraction)),cube_scale);
    return remainder+up(Wide(wings)*scale,k.lo);
}

}  // namespace

int main(int argc, char** argv) {
    bool wide = false, alternate = false, midpoint = false;
    for (int i=1; i<argc; ++i) {
        const std::string arg(argv[i]);
        if (arg == "--wide-tilt") wide = true;
        else if (arg == "--alternate") alternate = true;
        else if (arg == "--midpoint-caps") midpoint = true;
        else return 1;
    }
    const Integer target = midpoint ? (wide ? 2370000 : 1888000) : (wide ? 2380000 : 1880000);
    const Integer k_max = midpoint ? (wide ? 827500 : 818500) : (wide ? 812000 : 800000);
    const Integer angle_min = midpoint ? (wide ? 122 : 31250) : 62500;
    const int pieces = alternate ? 20 : 16;
    const Bounds k{rational(7,9).lo,k_max};
    const Bounds angles{angle_min,rational(5,12).hi};
    std::vector<Box> pending;
    for (int sign : {-1,1}) {
        if (alternate) {
            const Integer split = 242000;
            pending.push_back({k,{angles.lo,split},angles,sign});
            pending.push_back({k,{split,angles.hi},angles,sign});
        } else pending.push_back({k,angles,angles,sign});
    }
    Integer visited = 0, excluded = 0, largest = 0;
    int deepest = 0;
    while (!pending.empty()) {
        Box box = pending.back();
        pending.pop_back();
        ++visited;
        const Integer bound = volume_cap(box,wide,midpoint,target,pieces);
        if (bound < target) {
            if (bound == 0) ++excluded;
            largest = std::max(largest,bound);
            continue;
        }
        const std::array<Bounds*,3> coordinates{
            &box.height_component,&box.horizontal_angle,&box.material_angle};
        const std::array<Integer,3> weights = alternate ? std::array<Integer,3>{3,2,1}
                                                        : std::array<Integer,3>{4,1,1};
        Bounds* split = nullptr;
        Integer score = 0;
        for (int i=0; i<3; ++i) {
            const Bounds range = *coordinates[i];
            if (range.hi-range.lo <= 4) continue;
            const Integer next = weights[i]*(range.hi-range.lo);
            if (next > score) {
                split = coordinates[i];
                score = next;
            }
        }
        if (!split) {
            std::cout<<"Uncertified "<<bound<<'/'<<scale<<" on box";
            for (auto range : coordinates) std::cout<<' '<<range->lo<<' '<<range->hi;
            std::cout<<" sign "<<box.sign<<'\n';
            return 2;
        }
        const auto [lo,hi] = *split;
        const Integer middle = (lo+hi)/2;
        deepest = std::max(deepest,++box.depth);
        *split = {lo,middle};
        pending.push_back(box);
        *split = {middle,hi};
        pending.push_back(box);
    }
    std::cout<<visited<<" boxes, "<<excluded<<" geometrically excluded, depth "
             <<deepest<<", volume <= "<<largest<<'/'<<scale<<'\n';
}
