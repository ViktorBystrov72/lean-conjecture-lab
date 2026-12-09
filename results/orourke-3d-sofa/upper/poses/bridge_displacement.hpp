#ifndef OROURKE_SOFA_BRIDGE_DISPLACEMENT_HPP
#define OROURKE_SOFA_BRIDGE_DISPLACEMENT_HPP

// Necessary two-point constraints at the clear heights and in the two wings.
#include <array>

#include "polar_interval.hpp"

namespace bridge_displacement {

using namespace polar_interval;

constexpr Bounds one{scale, scale};
constexpr Bounds root_two{1414213, 1414214};
constexpr Bounds root_half{707106, 707107};

inline bool excluded_tilt(Bounds dx, Bounds dz, Bounds k, Integer clear_length) {
    if (k.lo < scale/2 || clear_length < 3*scale) return false;
    const Bounds length{clear_length, clear_length};
    const Bounds length_sq = square(length);
    if (dx.hi + dz.hi <= 0 && k.hi <= ((length_sq-one)/(length_sq+one)).lo) return true;
    if (dx.hi <= 0 && dz.hi <= 0 && (length*(-dx-dz)).lo >= root_two.hi) return true;

    const Bounds highest{k.hi,k.hi};
    for (Bounds component : {dx,dz}) {
        if (component.hi >= 0) continue;
        const Bounds magnitude{-component.hi,-component.hi};
        const Bounds support = root_two*(highest+square(magnitude)/(one+highest));
        if ((length*magnitude).lo >= support.hi) return true;
    }
    return false;
}

// A positive combined wing mass strengthens the signed point test at a polar bisector.
inline bool excluded_polar_wing_mass(Bounds dx, Bounds dz, Bounds k,
                                     Integer clear_length, Integer mass_floor) {
    const Bounds opposing = -dx-dz;
    if (opposing.lo<=0 || k.lo<scale/2 || clear_length<3*scale || mass_floor<=0)
        return false;
    const Bounds x_weight = one+opposing*dx/(one+k);
    const Bounds z_weight = one+opposing*dz/(one+k);
    const Integer weight = std::min(x_weight.lo,z_weight.lo);
    if (weight<=0) return false;
    const Bounds length{clear_length,clear_length};
    const Bounds radical = rational(2,1)*opposing*Bounds{weight,weight}
                           *Bounds{mass_floor,mass_floor};
    return (length*opposing+sqrt(radical)).lo > root_two.hi;
}

// The lower wing lies in a tetrahedron when the opposite support is on z=1.
inline bool excluded_lower_boundary_wing_mass(Bounds x_weight, Bounds y_weight,
                                              Bounds z_weight, Bounds width,
                                              Integer clear_length, Integer mass_floor) {
    if (x_weight.lo<=0 || y_weight.lo<=0 || z_weight.lo<=0 || mass_floor<=0)
        return false;
    const Bounds length{clear_length,clear_length};
    const Integer budget = std::max<Integer>(0,(width-length*y_weight).hi);
    return Wide(budget)*budget*budget*scale
         < Wide(6)*x_weight.lo*y_weight.lo*z_weight.lo*mass_floor;
}

inline bool excluded_mixed_anchor(Bounds dx, Bounds dz, Bounds k, Integer clear_length) {
    if (k.lo < scale/2 || clear_length < 3*scale) return false;
    // A wing and the opposite core anchor must fit the same transverse wall.
    if (clear_length >= 3999000 && k.hi <= 880000 && std::min(dx.hi,dz.hi) <= -120000)
        return true;
    const Bounds length{clear_length,clear_length}, highest{k.hi,k.hi};
    const auto violates = [&](Bounds negative, Bounds positive) {
        if (negative.hi >= 0 || positive.lo <= 0) return false;
        const Bounds a{-negative.hi,-negative.hi}, b{positive.lo,positive.lo};
        return ((length+b/(one+highest))*(a+b)).lo >= scale+root_two.hi;
    };
    return violates(dx,dz) || violates(dz,dx);
}

struct Row {
    Bounds constant;
    std::array<Bounds,2> linear;
};

inline Row operator+(Row a, Row b) {
    return {a.constant+b.constant, {a.linear[0]+b.linear[0], a.linear[1]+b.linear[1]}};
}

inline Row operator-(Row a) {
    return {-a.constant, {-a.linear[0],-a.linear[1]}};
}

inline Integer midpoint(Bounds bounds) {
    return (bounds.lo+bounds.hi)/2;
}

inline Integer absolute_upper(Bounds bounds) {
    return std::max(std::abs(bounds.lo),std::abs(bounds.hi));
}

inline bool excluded_by_row(Row horizontal, Row slab, Integer width) {
    // These rational weights are suggestions from the midpoint row. The
    // comparison itself encloses the complete input box for any chosen weight.
    std::array<Integer,3> weights{};
    for (int i=0; i<2; ++i) {
        const Integer b = midpoint(slab.linear[i]);
        if (!b) continue;
        const Wide weight = Wide(midpoint(horizontal.linear[i]))*scale/b;
        if (weight >= -8*scale && weight <= 8*scale) weights[i+1] = weight;
    }
    for (Integer weight : weights) {
        const Bounds value{weight,weight};
        const Integer residual = absolute_upper(value*slab.linear[0]-horizontal.linear[0])
                               + absolute_upper(value*slab.linear[1]-horizontal.linear[1]);
        const Integer lower = (value*slab.constant-horizontal.constant).lo-residual;
        const Integer bound = std::abs(weight)+width;
        if (width == 0 ? lower >= bound : lower > bound) return true;
    }
    return false;
}

inline bool excluded_with_slab(Bounds dx, Bounds dz, Bounds k, Bounds hu, Bounds hv,
                               Bounds pitch_correction, Bounds stretch, Integer clear_length) {
    const Bounds gap = Bounds{clear_length,clear_length}/k;
    const Bounds denom = k*(one+k);
    const Bounds xx = one+square(dx)/denom, zz = one+square(dz)/denom;
    const Bounds cross = dx*dz/denom;
    const Row x{gap*dx, {(xx-cross)*root_half,(xx+cross)*root_half}};
    const Row z{gap*dz, {(cross-zz)*root_half,(cross+zz)*root_half}};
    const Bounds p = pitch_correction/stretch;
    const Bounds wu = (dz-dx)*root_half/k, wv = -(dx+dz)*root_half/k;
    const Row slab{gap*p, {-hv/stretch-p*wu, hu/stretch-p*wv}};

    if (excluded_by_row(x,slab,0) || excluded_by_row(z,slab,0) || excluded_by_row(x+z,slab,0))
        return true;
    for (Row row : {x,-x,z,-z})
        if (excluded_by_row(row,slab,scale)) return true;
    for (Row row : {x+z,x+(-z),-x+z,-(x+z)})
        if (excluded_by_row(row,slab,2*scale)) return true;
    return false;
}

}  // namespace bridge_displacement

#endif
