// Combine the clear-layer bound and the two end capacities at K4.
#include <array>
#include <iostream>
#include <string_view>
#include <vector>

#include "polar_moments.hpp"

namespace {

using namespace polar_interval;

constexpr Bounds one{scale,scale};
constexpr Bounds four{4*scale,4*scale};

struct Box {
    Bounds k, span_ratio, pitch, lean_ratio;
    bool swap_lean;
};

struct Trial {
    Bounds k;
    Integer span, clear;
};

Integer max_abs(Bounds value) {
    return std::max(std::abs(value.lo),std::abs(value.hi));
}

// Integral of (height-a*u-b*v)_+ over [0,1]^2. This increases in
// height and decreases in each nonnegative coefficient.
Integer end_capacity(Integer height, Integer a, Integer b) {
    if (height <= 0) return 0;
    if (a == 0) std::swap(a,b);
    if (a == 0) return height;
    if (b == 0) {
        const Integer end = std::max<Integer>(0,height-a);
        return up(Wide(height)*height-Wide(end)*end,2*a);
    }
    return up(positive_cube(height)-positive_cube(height-a)-positive_cube(height-b)
              +positive_cube(height-a-b),6*a*b);
}

Integer upper_ends(Box box, Integer span) {
    const Bounds cosine = one/sqrt(one+square(box.span_ratio));
    const Bounds sine = box.span_ratio*cosine;
    const Bounds stretch = sqrt(one+square(box.pitch));
    const Bounds g1 = stretch*cosine, g2 = stretch*sine;
    const Bounds max_lean = sqrt(one-square(box.k))/box.k;
    Bounds lean1 = max_lean/sqrt(one+square(box.lean_ratio));
    Bounds lean2 = lean1*box.lean_ratio;
    if (box.swap_lean) std::swap(lean1,lean2);
    const Bounds w1 = lean1-box.pitch*sine, w2 = lean2+box.pitch*cosine;
    const Integer height = span-(four/box.k).lo+
        std::max(max_abs(g1),max_abs(w1))+std::max(max_abs(g2),max_abs(w2));
    return std::max(end_capacity(height,min_abs(g1-w1),min_abs(g2-w2)),
                    end_capacity(height,min_abs(g1+w1),min_abs(g2+w2)));
}

bool certify(Trial trial, bool alternate) {
    constexpr Bounds roll{0,350000}, pitch{-91000,91000}, lean{-scale,scale};
    std::vector<Box> pending{{trial.k,roll,pitch,lean,false},
                             {trial.k,roll,pitch,lean,true}};
    const auto weights = alternate ? std::array<int,4>{83,12,15,3}
                                   : std::array<int,4>{108,10,10,4};
    Integer seen = 0, largest = 0;
    while (!pending.empty()) {
        Box box = pending.back();
        pending.pop_back();
        ++seen;
        const Integer cap = trial.clear+upper_ends(box,trial.span);
        if (cap < 2300000) {
            largest = std::max(largest,cap);
            continue;
        }
        Box upper = box;
        const std::array<Bounds*,4> left{&box.k,&box.span_ratio,&box.pitch,&box.lean_ratio};
        const std::array<Bounds*,4> right{&upper.k,&upper.span_ratio,&upper.pitch,&upper.lean_ratio};
        int axis = 0;
        const auto score = [&](int index) {
            const Integer width = left[index]->hi-left[index]->lo;
            return width > 1 ? weights[index]*width : 0;
        };
        for (int i=1; i<4; ++i) if (score(i)>score(axis)) axis=i;
        if (seen > 3000000 || !score(axis)) {
            std::cerr << "Unresolved end capacity at span " << trial.span << " with cap " << cap << '\n';
            return false;
        }
        const Integer midpoint = left[axis]->lo+(left[axis]->hi-left[axis]->lo)/2;
        left[axis]->hi = midpoint;
        right[axis]->lo = midpoint;
        pending.push_back(box);
        pending.push_back(upper);
    }
    std::cout << trial.k.lo << ',' << trial.k.hi << "  span " << trial.span << "  "
              << seen << " boxes  <= " << largest << '/' << scale << '\n';
    return true;
}

}  // namespace

int main(int argc, char** argv) {
    const bool alternate = argc == 2 && std::string_view(argv[1]) == "--alternate";
    if (argc > 1 && !alternate) return 1;
    constexpr std::array<Trial,3> trials{{
        {{860000,900000},3550000,2130000}, {{900000,925000},3470000,2141000},
        {{925000,950000},3370000,2164000},
    }};
    for (Trial trial : trials) {
        if (!certify(trial,alternate)) return 2;
    }
}
