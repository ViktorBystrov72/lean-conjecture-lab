#ifndef OROURKE_SOFA_POLAR_INTERVAL_HPP
#define OROURKE_SOFA_POLAR_INTERVAL_HPP

#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <limits>
#include <stdexcept>

namespace polar_interval {

using Integer = std::int64_t;
using Wide = __int128_t;
constexpr Integer scale = 1000000;

struct Bounds {
    Integer lo, hi;
};

inline Integer down(Wide value, Integer positive_denominator) {
    if (value>=std::numeric_limits<Integer>::min() &&
        value<=std::numeric_limits<Integer>::max()) {
        const Integer narrow = static_cast<Integer>(value);
        return narrow/positive_denominator-(narrow%positive_denominator<0);
    }
    return value/positive_denominator - (value%positive_denominator<0);
}

// Floor division when an exact geometric denominator is wider than Integer.
inline Integer down_wide_denominator(Wide value, Wide positive_denominator) {
    if (positive_denominator<=0) throw std::logic_error("expected a positive wide divisor");
    const Wide quotient = value/positive_denominator;
    const Wide remainder = value%positive_denominator;
    const Wide result = quotient-(remainder<0);
    if (result<std::numeric_limits<Integer>::min() || result>std::numeric_limits<Integer>::max())
        throw std::overflow_error("wide quotient does not fit Integer");
    return static_cast<Integer>(result);
}

inline Integer up(Wide value, Integer positive_denominator) {
    if (value>=std::numeric_limits<Integer>::min() &&
        value<=std::numeric_limits<Integer>::max()) {
        const Integer narrow = static_cast<Integer>(value);
        return narrow/positive_denominator+(narrow%positive_denominator>0);
    }
    return value/positive_denominator + (value%positive_denominator>0);
}

inline Bounds rational(Integer numerator, Integer denominator) {
    return {down(Wide(numerator)*scale,denominator),up(Wide(numerator)*scale,denominator)};
}

inline Bounds operator+(Bounds a, Bounds b) {
    return {a.lo+b.lo,a.hi+b.hi};
}

inline Bounds operator-(Bounds a) {
    return {-a.hi,-a.lo};
}

inline Bounds operator-(Bounds a, Bounds b) {
    return a + (-b);
}

inline Bounds operator*(Bounds a, Bounds b) {
    const auto [lo,hi] = std::minmax({Wide(a.lo)*b.lo,Wide(a.lo)*b.hi,
                                      Wide(a.hi)*b.lo,Wide(a.hi)*b.hi});
    return {down(lo,scale),up(hi,scale)};
}

inline Bounds operator/(Bounds a, Bounds b) {
    if (b.lo <= 0) throw std::logic_error("expected a positive divisor");
    return a*Bounds{down(scale*scale,b.hi),up(scale*scale,b.lo)};
}

inline Integer min_abs(Bounds value) {
    return std::max<Integer>(0,std::max(value.lo,-value.hi));
}

inline Bounds square(Bounds value) {
    const auto abs_wide = [](Integer x) { return x < 0 ? -Wide(x) : Wide(x); };
    const Wide lo = std::max<Wide>(0,std::max<Wide>(value.lo,-Wide(value.hi)));
    const Wide hi = std::max(abs_wide(value.lo),abs_wide(value.hi));
    return {down(lo*lo,scale),up(hi*hi,scale)};
}

inline Integer integer_sqrt(Integer value) {
    Integer root = 0;
    for (Integer bit = 1LL<<30; bit; bit >>= 1) {
        const Integer candidate = root+bit;
        if (Wide(candidate)*candidate <= value) root = candidate;
    }
    return root;
}

inline Bounds sqrt(Bounds value) {
    if (value.lo < 0) throw std::logic_error("expected a nonnegative radicand");
    return {integer_sqrt(value.lo*scale),integer_sqrt(value.hi*scale)+1};
}

}  // namespace polar_interval

#endif
