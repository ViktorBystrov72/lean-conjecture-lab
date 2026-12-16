#ifndef OROURKE_SOFA_POLAR_MOMENTS_HPP
#define OROURKE_SOFA_POLAR_MOMENTS_HPP

#include "polar_interval.hpp"

namespace polar_interval {

inline Wide positive_cube(Integer value) {
    return value>0 ? Wide(value)*value*value : 0;
}

// Mean of (center + amplitude*t)_+^2 for t uniform in [-1,1].
inline Bounds positive_square_average(Integer center, Integer amplitude) {
    if (center <= -amplitude) return {0,0};
    if (center >= amplitude) {
        const Wide numerator = 3*Wide(center)*center + Wide(amplitude)*amplitude;
        return {down(numerator,3*scale), up(numerator,3*scale)};
    }
    const Wide end = center+amplitude;
    const Integer denominator = 6*amplitude*scale;
    return {down(end*end*end,denominator), up(end*end*end,denominator)};
}

inline Bounds positive_square_average(Bounds center, Bounds amplitude) {
    return {positive_square_average(center.lo,amplitude.lo).lo,
            positive_square_average(center.hi,amplitude.hi).hi};
}

// The average quadratic numerator for a pair of cuts at opposite corners.
// Divide by a*b for their average total area inside the two quadrants.
inline Bounds quadrant_pair_numerator(Bounds a, Bounds b, Bounds amplitude, Bounds wall) {
    constexpr Bounds half{scale/2,scale/2};
    const Bounds excess = (a+b)*half-wall;
    const Bounds half_a = a*half, half_b = b*half;
    const Bounds loss = positive_square_average(excess,amplitude)
        - positive_square_average(excess-half_a,amplitude)
        - positive_square_average(excess-half_b,amplitude)
        + positive_square_average(excess-half_a-half_b,amplitude);
    return {std::max<Integer>(0,loss.lo),std::max<Integer>(0,loss.hi)};
}

inline Bounds placed_quadrant_pair_numerator(Bounds a, Bounds b, Bounds amplitude, Bounds wall,
                                             Bounds offset) {
    constexpr Bounds half{scale/2,scale/2};
    const Bounds excess = (a+b)*half-wall;
    const Bounds half_a = a*half, half_b = b*half;
    const auto cut = [&](Bounds headroom) {
        const Bounds loss = positive_square_average(headroom,amplitude)
            - positive_square_average(headroom-half_a,amplitude)
            - positive_square_average(headroom-half_b,amplitude)
            + positive_square_average(headroom-half_a-half_b,amplitude);
        return Bounds{std::max<Integer>(0,loss.lo),std::max<Integer>(0,loss.hi)};
    };
    return half*(cut(excess+offset)+cut(excess-offset));
}

// Outward upper bound on E[(center + a*U + b*V)_+] for centered independent
// unit uniforms. All three inputs use the shared integer scale.
inline Integer positive_average(Integer center, Integer a, Integer b) {
    if (!a) std::swap(a,b);
    if (!a) return std::max<Integer>(0,center);
    if (!b) {
        const Integer upper = std::max<Integer>(0,2*center+a);
        const Integer lower = std::max<Integer>(0,2*center-a);
        return up(Wide(upper)*upper-Wide(lower)*lower,8*a);
    }
    return up(positive_cube(2*center+a+b)-positive_cube(2*center+a-b)
              -positive_cube(2*center-a+b)+positive_cube(2*center-a-b),48*a*b);
}

// If a wing has volume strictly above target, its true center is above
// the returned value. The larger absolute widths only enlarge the average.
inline Integer wing_headroom(Bounds first, Bounds second, Integer target = 50000) {
    const Integer a = std::max(std::abs(first.lo),std::abs(first.hi));
    const Integer b = std::max(std::abs(second.lo),std::abs(second.hi));
    Integer lo = -10*scale, hi = 10*scale;
    while (hi-lo>1) {
        const Integer center = (hi+lo)/2;
        if (positive_average(center,a,b)<=target) lo = center;
        else hi = center;
    }
    return lo;
}

// A single point of the wing suffices for this closed headroom bound.
inline Integer wing_point_headroom(Bounds first, Bounds second) {
    const Integer a = std::max(std::abs(first.lo),std::abs(first.hi));
    const Integer b = std::max(std::abs(second.lo),std::abs(second.hi));
    return -up(a+b,2);
}

}  // namespace polar_interval

#endif
