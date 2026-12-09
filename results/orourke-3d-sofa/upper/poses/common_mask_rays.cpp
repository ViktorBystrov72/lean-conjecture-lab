// Measure the radial deficit from an anchor in the specified two-pose mask.
#include "polar_interval.hpp"

#include <array>
#include <iostream>
#include <string_view>
#include <vector>

namespace {
using namespace polar_interval;
using Point = std::array<Bounds, 3>;
using Wall = std::array<Bounds, 4>;
using Region = std::vector<Wall>;
constexpr Bounds zero{0,0}, one{scale,scale};

struct Example {
    Bounds half_span;
    Integer outer_volume;
    Integer trial;
    Integer tolerance;
};

// These independent polytope bounds are checked in END_BANDS.md.
constexpr Example fixed_span{{1775000,1775000},1895410,1884440,1};
constexpr Example span_band{{1765000,1785000},1896957,1886983,1};

struct SpanInterval {
    Integer lower, upper, outer_volume;
};

// Intercept endpoints are in thousandths and volumes in millionths.
constexpr std::array<SpanInterval,17> upper_anchor_spans{{
    {3150,3190,1888314}, {3190,3230,1891156}, {3230,3270,1893452},
    {3270,3310,1895256}, {3310,3350,1896624}, {3350,3390,1897610},
    {3390,3430,1898259}, {3430,3470,1898574}, {3470,3510,1898605},
    {3510,3550,1898538}, {3550,3590,1898147}, {3590,3630,1897404},
    {3630,3670,1896327}, {3670,3710,1894944}, {3710,3750,1893285},
    {3750,3790,1891376}, {3790,3830,1889248},
}};

struct Mask {
    Region block;
    std::array<Region,3> bridge;
    std::array<Region,2> diagonal;
};

Wall above(Wall wall, Integer level) {
    wall[3] = wall[3] - Bounds{level,level};
    return wall;
}

Wall below(Wall wall, Integer level) {
    wall = above(wall,level);
    for (Bounds& coefficient : wall) coefficient = -coefficient;
    return wall;
}

Integer dot_bound(const Wall& wall, const Point& point, Integer offset,bool outward) {
    for (int axis=0; axis<3; ++axis) {
        const Bounds bound=wall[axis]*point[axis];
        offset += outward?bound.hi:bound.lo;
    }
    return offset;
}

Bounds ray_interval(const Region& region, const Point& anchor, const Point& direction,
                    Bounds interval,bool outward) {
    for (const Wall& wall : region) {
        const Integer constant=dot_bound(wall,anchor,outward?wall[3].hi:wall[3].lo,outward);
        const Integer slope=dot_bound(wall,direction,0,outward);
        if (slope>0) interval.lo=std::max(interval.lo,
            outward?down(-Wide(constant)*scale,slope):up(-Wide(constant)*scale,slope));
        else if (slope<0) interval.hi=std::min(interval.hi,
            outward?up(Wide(constant)*scale,-slope):down(Wide(constant)*scale,-slope));
        else if (constant<0) interval.hi = -1;
        if (interval.hi<interval.lo) break;
    }
    return interval;
}

std::vector<Bounds> ray_windows(const Mask& mask, const Point& anchor, const Point& direction,bool outward) {
    const Bounds block=ray_interval(mask.block,anchor,direction,{0,6*scale},outward);
    if (block.hi<block.lo) return {};
    const std::array<Bounds,2> diagonal{
        ray_interval(mask.diagonal[0],anchor,direction,block,outward),
        ray_interval(mask.diagonal[1],anchor,direction,block,outward),
    };
    std::vector<Bounds> pieces;
    for (const Region& region : mask.bridge) {
        const Bounds bridge = ray_interval(region,anchor,direction,block,outward);
        for (Bounds window : diagonal) {
            const Bounds overlap{std::max(window.lo,bridge.lo),std::min(window.hi,bridge.hi)};
            if (overlap.lo<=overlap.hi) pieces.push_back(overlap);
        }
    }
    std::sort(pieces.begin(),pieces.end(),[](Bounds a,Bounds b){return a.lo<b.lo;});
    std::vector<Bounds> merged;
    for (Bounds piece : pieces) {
        if (merged.empty() || piece.lo>merged.back().hi) merged.push_back(piece);
        else merged.back().hi = std::max(merged.back().hi,piece.hi);
    }
    return merged;
}

Wide cube(Integer x) { return Wide(x)*x*x; }

Wide cubed_span(const std::vector<Bounds>& intervals, Integer lower, Integer upper) {
    Wide result=0;
    for (Bounds interval : intervals) {
        const Integer first = std::max(lower,interval.lo);
        const Integer last = std::min(upper,interval.hi);
        if (first<last) result += cube(last)-cube(first);
    }
    return result;
}

Wide radial_missing(const std::vector<Bounds>& outside,const std::vector<Bounds>& inside,
                    Integer norm,Integer depth_step) {
    const Wide available=cubed_span(inside,0,6*scale);
    Wide missing=available;
    if(!available) return 0;
    for (Bounds candidate : outside) {
        for (Integer lower=candidate.lo; lower<=candidate.hi;) {
            const Integer upper=std::min(candidate.hi,lower+depth_step);
            const Integer chord=down(Wide(lower)*norm,scale);
            Wide allowed;
            if (chord<=3*scale) allowed=cubed_span(inside,0,upper);
            else {
                const Integer fraction=down(Wide(chord-3*scale)*scale,chord+scale);
                const Integer end=up(Wide(upper)*(scale-integer_sqrt(fraction*scale)),2*scale);
                const Integer right=std::max(end,lower-end);
                allowed=cubed_span(inside,0,end)+cubed_span(inside,right,upper);
            }
            missing=std::min(missing,available-allowed);
            if (upper==candidate.hi) break;
            lower=upper;
        }
    }
    return missing;
}

Mask masks(Bounds half_span,Integer tolerance) {
    const Bounds tilt=rational(900,5081),longitudinal=rational(4919,5081);
    const Bounds root_half{707106,707107},root_two{1414213,1414214};
    const Wall x{tilt,root_half,longitudinal*root_half,rational(2,5)};
    const Wall y{longitudinal,zero,-root_two*tilt,{3*scale,3*scale}};
    const Wall z{tilt,-root_half,longitudinal*root_half,rational(3,5)};
    Mask mask{
        {{one,zero,zero,{3*scale,3*scale}},{-one,zero,zero,{3*scale,3*scale}},
         {zero,one,zero,{scale/2,scale/2}},{zero,-one,zero,{scale/2,scale/2}},
         {zero,zero,one,{scale/2,scale/2}},{zero,zero,-one,{scale/2,scale/2}}},
        {{{below(x,0),y,below(y,scale),z,below(z,scale)},
          {x,below(x,scale),y,below(y,6*scale),z,below(z,scale)},
          {x,below(x,scale),above(y,5*scale),below(y,6*scale),above(z,scale)}}},
        {{{{one,-one,zero,half_span},{-one,one,zero,root_two-half_span}},
          {{one,one,zero,root_two-half_span},{-one,-one,zero,half_span}}}}};
    const auto add_wall_tolerance=[tolerance](auto& regions) {
        for (Region& region : regions) for (Wall& wall : region)
            wall[3]=wall[3]+Bounds{tolerance,tolerance};
    };
    add_wall_tolerance(mask.bridge);
    add_wall_tolerance(mask.diagonal);
    return mask;
}

bool possible_anchor(const Mask& mask, const Point& anchor) {
    const auto possible=[&](const Region& region){
        return std::all_of(region.begin(),region.end(),[&](const Wall& wall){
            return dot_bound(wall,anchor,wall[3].hi,true)>=0;
        });
    };
    return possible(mask.bridge.back()) && (possible(mask.diagonal[0])||possible(mask.diagonal[1]));
}

Integer volume_cap(const Mask& mask, const Point& anchor, Integer grid, Integer depth,
                   Integer outer_volume) {
    const Integer step=2*scale/grid;
    Wide total=0;
    for (int axis=0; axis<3; ++axis) for (int sign : {-1,1}) {
        for (Integer i=-scale;i<scale;i+=step) for (Integer j=-scale;j<scale;j+=step) {
            Point direction;
            direction[axis]={sign*scale,sign*scale};
            direction[(axis+1)%3]={i,i+step};
            direction[(axis+2)%3]={j,j+step};
            const Integer a=min_abs(direction[(axis+1)%3]), b=min_abs(direction[(axis+2)%3]);
            const Integer norm=integer_sqrt(scale*scale+a*a+b*b);
            const auto inside=ray_windows(mask,anchor,direction,false);
            if(!inside.empty()) total+=radial_missing(ray_windows(mask,anchor,direction,true),inside,norm,depth);
        }
    }
    const Wide numerator=total*step*step, denominator=Wide(3)*scale*scale*scale*scale;
    return outer_volume-numerator/denominator;
}
bool certify_anchors(const Example& example, const Point& anchor_block,bool alternate) {
    const Mask mask=masks(example.half_span,example.tolerance);
    std::vector<Point> pending{anchor_block};
    Integer visited=0, certified=0, empty=0, largest=0;
    while (!pending.empty()) {
        Point anchor=pending.back();
        pending.pop_back();
        ++visited;
        if (!possible_anchor(mask,anchor)) { ++empty; continue; }
        int axis=0;
        for (int i=1;i<3;++i) {
            const Integer old=anchor[axis].hi-anchor[axis].lo;
            const Integer width=anchor[i].hi-anchor[i].lo;
            if (width>old || (alternate&&width==old)) axis=i;
        }
        const Integer width=anchor[axis].hi-anchor[axis].lo;
        if (width<=62500) {
            Integer cap=volume_cap(mask,anchor,width>7813?(alternate?200:250):400,5000,
                                   example.outer_volume);
            if (cap>=example.trial && width<=1954)
                cap=volume_cap(mask,anchor,1000,2500,example.outer_volume);
            if (cap<example.trial) {
                ++certified;
                largest=std::max(largest,cap);
                continue;
            }
            if (width<=1954) {
                std::cerr<<"Unresolved anchor ";
                for (Bounds coordinate : anchor)
                    std::cerr<<coordinate.lo<<','<<coordinate.hi<<' ';
                std::cerr<<"with volume cap "<<cap<<'/'<<scale<<'\n';
                return false;
            }
        }
        const Integer middle=(anchor[axis].lo+anchor[axis].hi)/2;
        Point other=anchor;
        anchor[axis].hi=other[axis].lo=middle;
        pending.push_back(anchor);
        pending.push_back(other);
    }
    std::cout<<visited<<" boxes, "<<empty<<" empty, "<<certified
             <<" volume caps, largest "<<largest<<'/'<<scale<<'\n';
    return true;
}
} // namespace

int main(int argc,char** argv) {
    bool alternate=false, band=false, upper_anchors=false;
    for (int i=1;i<argc;++i) {
        const std::string_view option(argv[i]);
        if (option=="--alternate") alternate=true;
        else if (option=="--span-band") band=true;
        else if (option=="--upper-anchors") upper_anchors=true;
        else return 2;
    }
    if (band && upper_anchors) return 2;
    if (upper_anchors) {
        constexpr Integer bottom=1920000;
        for (const SpanInterval& span : upper_anchor_spans) {
            const Integer half_upper=span.upper*500;
            const Example example{{span.lower*500,half_upper},span.outer_volume,1888000,200};
            const Point anchor_block{{{bottom,half_upper+500201},
                {-500000,half_upper+201-bottom},{-500000,500000}}};
            std::cout<<"Span "<<span.lower<<','<<span.upper<<" / 1000\n";
            if (!certify_anchors(example,anchor_block,alternate)) return 1;
        }
        return 0;
    }
    const Point anchor_block{{{2030000,2220000},{-470000,-240000},{-400000,400000}}};
    return certify_anchors(band?span_band:fixed_span,anchor_block,alternate)?0:1;
}
