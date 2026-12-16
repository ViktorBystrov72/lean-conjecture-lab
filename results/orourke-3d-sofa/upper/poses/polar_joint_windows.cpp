// Upper sums for the intersection of the polar pose and the marked diagonal.
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

#include "polar_interval.hpp"

using namespace polar_interval;

struct OuterWindow {
    Integer lo, hi;

    // The longitudinal coordinate is shifted to be nonnegative. Use the
    // least restrictive endpoints to enclose every allowed longitudinal point.
    void lower(Bounds slope, Bounds start, Integer threshold) {
        if (slope.hi > 0) lo = std::max(lo,down(Wide(threshold-start.hi)*scale,slope.hi));
        else if (slope.hi < 0) hi = std::min(hi,up(Wide(start.hi-threshold)*scale,-slope.hi));
        else if (start.hi < threshold) hi = -1;
    }

    void upper(Bounds slope, Bounds start, Integer threshold) {
        if (slope.lo > 0) hi = std::min(hi,up(Wide(threshold-start.lo)*scale,slope.lo));
        else if (slope.lo < 0) lo = std::max(lo,down(Wide(start.lo-threshold)*scale,-slope.lo));
        else if (start.lo > threshold) hi = -1;
    }

    void inside(Bounds slope, Bounds start, Integer bottom, Integer top) {
        lower(slope,start,bottom);
        upper(slope,start,top);
    }

    Integer length() const { return std::max<Integer>(0,hi-lo); }
};

OuterWindow overlap(OuterWindow a, OuterWindow b) {
    return {std::max(a.lo,b.lo),std::min(a.hi,b.hi)};
}

Integer overlap_length(OuterWindow polar, OuterWindow first, OuterWindow second) {
    const OuterWindow a = overlap(polar,first), b = overlap(polar,second);
    return a.length()+b.length()-overlap(a,b).length();
}

struct Parameters {
    Bounds dx, dz, bx, by, bz, span, hx, hy;
};

struct MaterialCell {
    Bounds v1, v2;
    std::array<OuterWindow,3> polar;
};

std::vector<MaterialCell> polar_cells(Parameters p, Integer step, Integer width, Integer grid) {
    const Bounds k = sqrt(Bounds{scale,scale}-square(p.dx)-square(p.dz));
    const Bounds reciprocal_sqrt_two{707106,707107}, one{scale,scale};
    const Bounds half = rational(width,2*scale);
    const Bounds x_at_start = p.bx-p.dx*half;
    const Bounds y_at_start = p.by-k*half;
    const Bounds z_at_start = p.bz-p.dz*half;
    const Bounds shrink_x = p.dx/(one+k), shrink_z = p.dz/(one+k);
    std::vector<MaterialCell> cells;
    cells.reserve(grid*grid);
    for (Integer i=0; i<grid; ++i) {
        const Bounds v1{i*step-scale/2,(i+1)*step-scale/2};
        for (Integer j=0; j<grid; ++j) {
            const Bounds v2{j*step-scale/2,(j+1)*step-scale/2};
            const Bounds a = (v1+v2)*reciprocal_sqrt_two;
            const Bounds b = (-v1+v2)*reciprocal_sqrt_two;
            const Bounds tilt = p.dx*a+p.dz*b;
            const Bounds x = x_at_start+a-shrink_x*tilt;
            const Bounds y = y_at_start-tilt;
            const Bounds z = z_at_start+b-shrink_z*tilt;
            OuterWindow entry{0,width}, core{0,width}, exit{0,width};
            entry.upper(p.dx,x,0);
            entry.inside(p.dz,z,0,scale);
            entry.inside(k,y,0,scale);
            core.inside(p.dx,x,0,scale);
            core.inside(p.dz,z,0,scale);
            core.inside(k,y,0,6*scale);
            exit.inside(p.dx,x,0,scale);
            exit.lower(p.dz,z,scale);
            exit.inside(k,y,5*scale,6*scale);
            cells.push_back({v1,v2,{entry,core,exit}});
        }
    }
    return cells;
}

Integer cap_box(Parameters p, Integer grid) {
    const Bounds one{scale,scale}, two{2*scale,2*scale}, sqrt_two{1414213,1414214};
    const Bounds one_half{scale/2,scale/2};
    const Integer center_limit = 720000 - down(std::max<Integer>(0,4100000-p.span.hi),2);
    Integer best = 0;
    for (Integer center_lo=-center_limit; center_lo<center_limit; center_lo+=12500) {
        const Bounds center{center_lo,std::min(center_limit,center_lo+12500)};
        const Integer width = std::min<Integer>(5740000,p.span.hi+1440000-2*min_abs(center));
        const Bounds half = rational(width,2*scale);
        const auto cells = polar_cells(p,scale/grid,width,grid);
        for (Integer q_lo=-101000; q_lo<101000; q_lo+=17000) {
            const Bounds q{q_lo,std::min<Integer>(101000,q_lo+17000)};
            const Bounds factor = sqrt(one+square(q));
            const Bounds window_size = factor*sqrt_two, gain = factor*two;
            const Bounds gx = gain*p.hx, gy = gain*p.hy;
            Integer total = 0;
            for (const auto& cell : cells) {
                const Bounds span = p.span+gx*cell.v1+gy*cell.v2;
                const Bounds midpoint = center+q*(-p.hy*cell.v1+p.hx*cell.v2)+half;
                const Bounds low = midpoint-span*one_half, high = midpoint+span*one_half;
                const OuterWindow left{low.lo,low.hi+window_size.hi};
                const OuterWindow right{high.lo-window_size.hi,high.hi};
                for (OuterWindow region : cell.polar) total += overlap_length(region,left,right);
            }
            best = std::max(best,total);
        }
    }
    return up(best,grid*grid);
}

int main(int argc, char** argv) {
    const Integer grid = argc>=2 ? std::stoll(argv[1]) : 100;
    const bool wide = argc==3 && std::string(argv[2])=="--wide";
    if (argc>3 || (argc==3 && !wide) || grid<=0 || grid>1000 || scale%grid)
        throw std::invalid_argument("expected grid denominator and optional --wide");
    Integer bound = 0;
    if (wide) {
        for (Integer x : {145000,155000}) for (Integer z : {150000,160000}) {
            for (Integer bx : {420000,445000}) for (Integer bz : {540000,565000}) {
                const Parameters p{{x,x+10000},{z,z+10000},{bx,bx+25000},
                                   {2900000,2990000},{bz,bz+25000},{3220000,3280000},
                                   {-330000,-290000},{940000,960000}};
                bound = std::max(bound,cap_box(p,grid));
            }
        }
    } else {
        const Parameters p{rational(156000,1012645),rational(162000,1012645),
                           rational(445,1000),rational(5881,2000),rational(566,1000),
                           rational(13,4),rational(-200,641),rational(609,641)};
        bound = cap_box(p,grid);
    }
    std::cout<<bound<<'/'<<scale<<'\n';
    return bound<119*scale/50?0:2;
}
