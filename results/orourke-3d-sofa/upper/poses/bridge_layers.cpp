// Bound the joint horizontal-layer integral at a polar bisector.
#include <array>
#include <iostream>
#include <string_view>
#include <vector>

#include "polar_moments.hpp"

namespace {

using namespace polar_interval;

constexpr Bounds one{scale, scale};
constexpr Bounds half{scale/2, scale/2};
constexpr Bounds root_half{707106, 707107};
constexpr Integer root_two_upper = 1414214;

struct Box {
    Bounds k, ratio;
};

struct Row {
    Bounds a, b, slope;
};

Integer removed_pair_volume(Row row, Bounds height) {
    const Bounds loss = quadrant_pair_numerator(row.a,row.b,row.slope*height,root_half);
    return ((height+height)*loss/(row.a*row.b)).lo;
}

Integer clear_cap(Bounds k, Bounds v1, Bounds v2) {
    const Bounds lean = sqrt(one-square(k));
    const Bounds contraction = one-k;
    const auto row = [&](Bounds second) {
        const Bounds sum = v1+second;
        const Bounds reach{std::max<Integer>(0,sum.lo),sum.hi};
        return Row{one-contraction*v1*sum, one-contraction*second*sum, lean*reach};
    };
    const Row plus = row(v2), minus = row(-v2);
    constexpr Bounds wider{5*scale/4, 5*scale/4};
    const auto centered_volume = [&](Bounds height) {
        return 2*height.hi - removed_pair_volume(plus,height)
                           - removed_pair_volume(minus,height);
    };
    const Integer x = scale+k.lo-root_two_upper;
    const Integer section_cap = scale-down(Wide(x)*x,2*k.lo);
    const Integer centered = up(27*Wide(centered_volume(one))+
                                25*Wide(centered_volume(wider)),52);
    return centered+up(17439*Wide(section_cap),35152);
}

Integer upper_clear(Box box) {
    const Bounds v1 = one/sqrt(one+square(box.ratio));
    return clear_cap(box.k,v1,box.ratio*v1);
}

Integer total_at_complementary_yaws(Box box, Bounds p) {
    const Bounds large = rational(40,37), small = rational(37,40);
    const Bounds sum = large+small;
    const Bounds length = sqrt(one+square(small))*(one+large);
    const Bounds kappa = sqrt(one-square(p));
    const Bounds span = (length+sum*half*(one+p))/kappa;
    const Bounds correction = sum*half*((one+p+square(p))/kappa-one)+p*(one+p)/kappa;
    const Bounds base = span+correction+sum*half-Bounds{4*scale,4*scale}/box.k;

    // The ratio here is between the absolute material components of Y/k.
    // The polar clear-volume estimate only uses the ordered world magnitudes.
    const Bounds u = one/sqrt(one+square(box.ratio));
    const Bounds v = u*box.ratio;
    const Bounds world_first = (u+v)*root_half;
    const Bounds delta = u-v;
    const Bounds world_second = Bounds{std::max<Integer>(0,delta.lo),delta.hi}*root_half;
    const Integer clear = clear_cap(box.k,world_first,world_second);

    const Bounds radius = sqrt(one-square(box.k))/box.k;
    const auto end_at = [&](Bounds major, Bounds minor) {
        const Integer a = (large-radius*major).lo;
        const Integer b = (radius*minor).hi;
        // The physical headroom contains +b, so the row grows with b.
        return positive_average(base.hi+b+up(-Wide(a+b),2),a,b);
    };
    return clear+std::max(end_at(u,v),end_at(v,u));
}

struct Trial {
    Bounds k;
    Integer target;
};

template<class Evaluate>
bool certify(Trial trial, bool alternate, Evaluate evaluate) {
    std::vector<Box> pending{{trial.k,{0,scale}}};
    Integer seen = 0, largest = 0;
    while (!pending.empty()) {
        Box box = pending.back();
        pending.pop_back();
        ++seen;
        const Integer cap = evaluate(box);
        if (cap < trial.target) {
            largest = std::max(largest,cap);
            continue;
        }
        const Integer pitch_width = box.k.hi-box.k.lo;
        const Integer ratio_width = box.ratio.hi-box.ratio.lo;
        if (seen > 1000000 || (pitch_width <= 1 && ratio_width <= 1)) {
            std::cerr << "Unresolved box " << box.k.lo << ',' << box.k.hi << ' '
                      << box.ratio.lo << ',' << box.ratio.hi << " with cap " << cap << '\n';
            return false;
        }
        const bool pitch = ratio_width <= 1 ||
            (pitch_width > 1 && pitch_width*(alternate ? 23 : 12) >= ratio_width);
        Bounds& lower = pitch ? box.k : box.ratio;
        Box upper = box;
        Bounds& right = pitch ? upper.k : upper.ratio;
        const Integer midpoint = lower.lo+(lower.hi-lower.lo)/2;
        lower.hi = midpoint;
        right.lo = midpoint;
        pending.push_back(box);
        pending.push_back(upper);
    }
    std::cout << trial.k.lo << ',' << trial.k.hi << "  " << seen << " boxes  <= "
              << largest << '/' << scale << '\n';
    return true;
}

}  // namespace

int main(int argc, char** argv) {
    bool alternate = false, paired = false;
    for (int i=1; i<argc; ++i) {
        const std::string_view option = argv[i];
        if (option == "--alternate") alternate = true;
        else if (option == "--complementary-yaws") paired = true;
        else return 1;
    }
    if (paired) {
        const auto check = [&](Integer maximum, Bounds error) {
            return certify({{860000,maximum},2300000},alternate,
                            [&](Box box) { return total_at_complementary_yaws(box,error); });
        };
        return check(879000,rational(1,125)) && check(870000,rational(1,50)) ? 0 : 2;
    }
    constexpr std::array<Trial,7> trials{{
        {{860000,900000},2130000}, {{900000,925000},2141000},
        {{925000,950000},2164000}, {{950000,970000},2194000},
        {{970000,980000},2215000}, {{980000,990000},2241000},
        {{990000,1000000},2269000},
    }};
    for (Trial trial : trials) {
        if (!certify(trial,alternate,upper_clear)) return 2;
    }
}
