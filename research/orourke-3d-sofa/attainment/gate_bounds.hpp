// Shared arithmetic for the finite volume covers.
#pragma once

// All geometric quantities use units of 2^-20. The initial square root
// guess is checked and corrected by integer comparisons.
#include <algorithm>
#include <array>
#include <atomic>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <thread>
#include <vector>

namespace {
using std::max;
using std::min;
using Int = std::int64_t;

constexpr Int D = 1 << 20;
constexpr Int volume = 19294 * D / 10000;  // rounded down
constexpr Int height = 4745 * D / 1000 + 1;
Int down(Int a, Int b) {
    if (b <= 0) std::abort();
    return a / b - (a % b < 0);
}
Int up(Int a, Int b) { return -down(-a, b); }
Int mul_lo(Int a, Int b) { return (a * b) >> 20; }
Int mul_hi(Int a, Int b) { return -mul_lo(-a, b); }
Int div_lo(Int a, Int b) { return down(a * D, b); }
Int div_hi(Int a, Int b) { return up(a * D, b); }

Int root(Int a) {
    if (a < 0 || a > 256 * D) std::abort();
    Int v = static_cast<Int>(std::sqrt(static_cast<double>(a * D)));
    if (v < 0 || v > 17 * D) std::abort();
    while (v * v > a * D) --v;
    while ((v+1) * (v+1) <= a * D) ++v;
    return v;
}

struct Range {
    Int lo, hi;
    Int mid() const { return (lo + hi) >> 1; }
    Int radius() const { return hi - mid(); }
    Int width() const { return hi - lo; }
    bool empty() const { return lo > hi; }
    Range operator-() const { return {-hi, -lo}; }
    Int magnitude() const { return max(hi, -lo); }
    Range square() const {
        const Int v = max({lo, -hi, Int(0)});
        return {mul_lo(v, v), mul_hi(magnitude(), magnitude())};
    }
    Range operator*(Range r) const {
        const Int a = lo*r.lo, b = lo*r.hi, c = hi*r.lo, d = hi*r.hi;
        return {down(min({a,b,c,d}), D), up(max({a,b,c,d}), D)};
    }
    Range operator-(Range r) const { return {lo - r.hi, hi - r.lo}; }
    Range operator+(Range r) const { return {lo + r.lo, hi + r.hi}; }
    Range scale(Int a, Int b) const { return {down(lo*a, b), up(hi*a, b)}; }
    Range over(Range r) const {
        return *this * Range{div_lo(D, r.hi), div_hi(D, r.lo)};
    }
    Range sqrt_range() const { return {root(lo), root(hi)+1}; }
};
constexpr Range one{D,D};

// An affine function c + x X + u U on the unit square.
// Coefficientwise division is valid since both coordinates are nonnegative.
struct Plane {
    Int c, x, u;
    Plane operator-() const { return {-c, -x, -u}; }
    Plane lower(Int a) const { return {div_lo(c,a), div_lo(x,a), div_lo(u,a)}; }
    Plane upper(Int a) const { return {div_hi(c,a), div_hi(x,a), div_hi(u,a)}; }
};

// On a cell, multiply the heights by 2*n. The two local coordinates
// run from -1 to 1, so x and u below are still the original coefficients.
struct Local {
    Int y, x, u;
};
Local smaller(Local a, Local b) { return a.y < b.y ? a : b; }
Local larger(Local a, Local b) { return a.y > b.y ? a : b; }

// Four times an upper bound on the mean of the positive part.
// Convexity reduces the two uniform variables to one of radius r.
Int part(Local a, Local b) {
    const Int c = a.y - b.y, r = std::abs(a.x-b.x) + std::abs(a.u-b.u);
    if (c >= r) return 4*c;
    if (c <= -r) return 0;
    const Int gap = r - std::abs(c);
    return 4*max<Int>(c,0) + (gap*gap + r - 1)/r;
}

// On [0,1] this gives the entire closed first quadrant, with
// increasing sine and decreasing cosine. Both entries round down.
std::array<Int,2> circle(Int t) {
    const Int d = D*D + t*t;
    return {down((D*D-t*t)*D,d), down(2*D*D*t,d)};
}

}  // namespace
