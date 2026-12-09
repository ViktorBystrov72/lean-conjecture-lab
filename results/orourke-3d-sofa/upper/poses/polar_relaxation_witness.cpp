// A lower sum for the length-only polar relaxation, at fixed rational parameters.
#include <algorithm>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

#include "polar_interval.hpp"

using namespace polar_interval;
constexpr Integer tail_scale = 100000;

struct InnerWindow {
    Integer lo = 0, hi = 5740000;

    // The coordinate of s is nonnegative. Tighten each wall with the
    // restrictive interval endpoints to give a whole guaranteed subinterval.
    void lower(Bounds slope, Bounds start, Integer threshold) {
        if (slope.lo > 0) lo = std::max(lo,up(Wide(threshold-start.lo)*scale,slope.lo));
        else if (slope.lo < 0) hi = std::min(hi,down(Wide(start.lo-threshold)*scale,-slope.lo));
        else if (start.lo < threshold) hi = -1;
    }

    void upper(Bounds slope, Bounds start, Integer threshold) {
        if (slope.hi > 0) hi = std::min(hi,down(Wide(threshold-start.hi)*scale,slope.hi));
        else if (slope.hi < 0) lo = std::max(lo,up(Wide(start.hi-threshold)*scale,-slope.hi));
        else if (start.hi > threshold) hi = -1;
    }

    void inside(Bounds slope, Bounds start, Integer bottom, Integer top) {
        lower(slope,start,bottom);
        upper(slope,start,top);
    }

    Integer length() const { return std::max<Integer>(0,hi-lo); }
};

int main(int argc, char** argv) {
    if (argc != 2) return 1;
    const Integer grid = std::stoll(argv[1]);
    if (grid<=0 || grid>1000 || scale%grid)
        throw std::invalid_argument("grid must divide scale");
    std::vector<Integer> levels, weights, tail, neg_upper;
    Integer level, weight, prior, span;
    while (std::cin>>level>>weight>>prior>>span) {
        levels.push_back(10*level);
        weights.push_back(weight);
        tail.push_back(prior);
        neg_upper.push_back(-10*span);
    }
    if (levels.empty() || !std::is_sorted(levels.begin(),levels.end()) ||
        !std::is_sorted(neg_upper.begin(),neg_upper.end())) return 2;

    // Stereographic tilt parameters 78/1000 and 81/1000 yield the unit axis.
    const Bounds dx = rational(156000,1012645), dz = rational(162000,1012645);
    const Bounds k = rational(987355,1012645);
    const Bounds bx = rational(445,1000), by = rational(5881,2000), bz = rational(566,1000);
    const Bounds middle{2870000,2870000};
    const Bounds gain = rational(401,200), d0 = rational(13,4);
    const Bounds gx = gain*rational(-200,641), gy = gain*rational(609,641);
    const Bounds reciprocal_sqrt_two{707106,707107}, one{scale,scale};
    const Bounds first_x = bx-dx*middle, first_y = by-k*middle, first_z = bz-dz*middle;
    const Bounds shrink_x = dx/(one+k), shrink_z = dz/(one+k);
    const Integer step = scale/grid;
    std::vector<Integer> expiry(levels.size()+1);
    Integer lower_wing = 0, upper_wing = 0;

    for (Integer i=0; i<grid; ++i) {
        const Bounds v1{i*step-scale/2,(i+1)*step-scale/2};
        for (Integer j=0; j<grid; ++j) {
            const Bounds v2{j*step-scale/2,(j+1)*step-scale/2};
            const Bounds a = (v1+v2)*reciprocal_sqrt_two;
            const Bounds b = (-v1+v2)*reciprocal_sqrt_two;
            const Bounds tilt = dx*a+dz*b;
            const Bounds x = first_x+a-shrink_x*tilt;
            const Bounds y = first_y-tilt;
            const Bounds z = first_z+b-shrink_z*tilt;

            InnerWindow entry, core, exit;
            entry.upper(dx,x,0);
            entry.inside(k,y,0,scale);
            entry.inside(dz,z,0,scale);
            core.inside(dx,x,0,scale);
            core.inside(k,y,0,6*scale);
            core.inside(dz,z,0,scale);
            exit.inside(dx,x,0,scale);
            exit.inside(k,y,5*scale,6*scale);
            exit.lower(dz,z,scale);
            lower_wing += entry.length();
            upper_wing += exit.length();

            const Bounds span = d0+gx*v1+gy*v2;
            const Integer minimum_length = std::min(span.lo,entry.length()+core.length()+exit.length());
            const auto last_length = std::lower_bound(levels.begin(),levels.end(),minimum_length)-levels.begin();
            const auto last_span = std::upper_bound(neg_upper.begin(),neg_upper.end(),-span.hi)-neg_upper.begin();
            ++expiry[std::min(last_length,last_span)];
        }
    }

    Integer count = grid*grid;
    Wide total = 0;
    for (std::size_t j=0; j<levels.size(); ++j) {
        count -= expiry[j];
        total += Wide(weights[j])*std::min(count*tail_scale,tail[j]*grid*grid);
    }
    const Integer denominator = tail_scale*tail_scale*grid*grid;
    std::cout<<down(total*scale,denominator)<<'/'<<scale<<'\n'
             <<lower_wing<<'/'<<scale*grid*grid<<'\n'
             <<upper_wing<<'/'<<scale*grid*grid<<'\n';
}
