// Verify the common diagonal and slab windows in a nearly parallel bearing.
#include <array>
#include <iostream>
#include <string>
#include <vector>

#include "bridge_absolute.hpp"

using namespace polar_interval;

namespace {

constexpr Integer diagonal_window = 1414400;
constexpr Bounds one{scale,scale};
constexpr Bounds half{scale/2,scale/2};

struct Box {
    Bounds intercept, center, pitch;
    int depth;
};

struct Column {
    Bounds coordinate;
    Integer mass;
};

struct Projection {
    std::vector<Column> columns;
    Integer span_error, center_error, center_bound, target;
    bool packed = false;
    bool wider_pitch = false;
};

struct Statistics {
    Integer seen = 0, largest = 0;
    int depth = 0;
};

bool exceeds_span_envelope(Integer span, Integer length, Integer squared_floor) {
    const Integer doubled = 2*(span-2*diagonal_window)+length;
    const Wide discriminant=Wide(squared_floor)*length*length-Wide(40000)*scale*scale;
    if (doubled<=0 || discriminant<=0) return false;
    return Wide(doubled)*doubled*discriminant>Wide(40000)*scale*scale*length*length;
}

Integer span_limit(Bounds span, Integer squared_floor) {
    Integer lo=0, hi=std::min(2*diagonal_window,span.hi);
    if (!exceeds_span_envelope(span.lo,hi,squared_floor)) return hi;
    while (hi-lo>1) {
        const Integer middle=(lo+hi)/2;
        if (exceeds_span_envelope(span.lo,middle,squared_floor)) hi=middle;
        else lo=middle;
    }
    return hi;
}

Integer interval_length(Integer lo, Integer hi) {
    return std::max<Integer>(0,hi-lo);
}

Integer column_mass(Integer left, Integer right, Integer a, Integer b) {
    if (!b) {
        const Integer length=interval_length(std::max(2*left,-a),std::min(2*right,a));
        return up(Wide(scale)*length,2*a);
    }
    auto positive_square=[](Integer x) {
        x=std::max<Integer>(0,x);
        return Wide(x)*x;
    };
    auto cdf=[&](Integer x) {
        return positive_square(2*x+a+b)-positive_square(2*x+a-b)
               -positive_square(2*x-a+b)+positive_square(2*x-a-b);
    };
    return up(Wide(scale)*(cdf(right)-cdf(left)),8*a*b);
}

std::vector<Column> projected_columns(Bounds ratio, Integer step) {
    const Bounds cx=one/sqrt(one+square(ratio)), cy=cx*ratio;
    const Integer a=(cx.lo+cx.hi)/2, b=(cy.lo+cy.hi)/2;
    const Integer error=up(std::max(a-cx.lo,cx.hi-a)+std::max(b-cy.lo,cy.hi-b),2);
    const Integer outer=up(a+b,2*step)*step;
    std::vector<Column> result;
    for (Integer x=-outer;x<outer;x+=step) {
        const Integer mass=column_mass(x,x+step,a,b);
        if (mass) result.push_back({{x-error,x+step+error},mass});
    }
    return result;
}

Wide volume_cap(const Box& box,const Projection& projection) {
    const Bounds k=sqrt(one-square(box.pitch));
    constexpr Integer wide_floor = 976000;
    static_assert(wide_floor*wide_floor+216000LL*216000LL<=scale*scale);
    static const auto make_tests = [](Integer first, Integer floor) {
        std::vector<bridge_absolute::SpanTest> tests;
        for (Integer width : std::array<Integer,6>{first,2950000,3050000,3200000,3400000,3650000})
            tests.push_back(bridge_absolute::split_span(width,floor));
        return tests;
    };
    static const auto standard_tests = make_tests(2880000,bridge_absolute::kappa_floor);
    static const auto wide_tests = make_tests(2910000,wide_floor);
    const auto& tests = projection.wider_pitch ? wide_tests : standard_tests;
    const Integer short_cap = bridge_absolute::short_span_limit(
        projection.wider_pitch ? wide_floor : bridge_absolute::kappa_floor);
    const Integer squared_floor = projection.wider_pitch ? 9525 : 9831;
    Wide total=0;
    for (const auto& column:projection.columns) {
        const Bounds coordinate=column.coordinate;
        const Bounds center=box.center+k*coordinate
                            +Bounds{-projection.center_error,projection.center_error};
        const Integer slab_lo=((-half-center)/box.pitch).lo;
        const Integer slab_hi=((half-center)/box.pitch).hi;
        const Bounds span=box.intercept+coordinate+coordinate
                          +Bounds{-projection.span_error,projection.span_error};
        const Integer inside_half=down(span.lo,2);
        const Integer outside_half=up(span.hi,2);
        const Integer left_lo=std::max(slab_lo,-outside_half);
        const Integer left_hi=std::min(slab_hi,-inside_half+diagonal_window);
        const Integer right_lo=std::max(slab_lo,inside_half-diagonal_window);
        const Integer right_hi=std::min(slab_hi,outside_half);
        const Integer overlap=interval_length(std::max(left_lo,right_lo),std::min(left_hi,right_hi));
        Integer length=interval_length(left_lo,left_hi)+interval_length(right_lo,right_hi)-overlap;
        if (projection.packed) {
            bridge_absolute::Pieces pieces;
            pieces.add({left_lo,left_hi});
            pieces.add({right_lo,right_hi});
            pieces.merge();
            if (pieces.count==1) length=std::min(length,short_cap);
            if (pieces.count==2) length=std::min(length,bridge_absolute::packed_capacity(pieces,tests,short_cap));
        }
        total+=Wide(column.mass)*std::min(length,span_limit(span,squared_floor));
        if (total>=Wide(projection.target)*scale) break;
    }
    return total;
}

bool certify(const Projection& projection, bool alternate, Statistics& stats) {
    const Bounds pitch = projection.wider_pitch ? Bounds{130000,216000} : Bounds{100000,130000};
    std::vector<Box> pending{{{projection.target,3*diagonal_window},
                              {-projection.center_bound,projection.center_bound},
                              pitch,0}};
    while (!pending.empty()) {
        Box box=pending.back();
        pending.pop_back();
        ++stats.seen;
        const Wide cap=volume_cap(box,projection);
        if (cap<Wide(projection.target)*scale) {
            stats.largest=std::max(stats.largest,static_cast<Integer>(cap));
            continue;
        }
        const std::array<Bounds*,3> ranges{&box.intercept,&box.center,&box.pitch};
        const std::array<Integer,3> weights=alternate ? std::array<Integer,3>{1,3,25}
                                                      : std::array<Integer,3>{1,4,20};
        const auto width=[&](std::size_t i){return weights[i]*(ranges[i]->hi-ranges[i]->lo);};
        std::size_t widest=0;
        for (std::size_t j=1;j<ranges.size();++j) if (width(j)>width(widest)) widest=j;
        if (width(widest)<60) {
            std::cerr<<"Unresolved intercept or pitch box\n";
            return false;
        }
        Bounds& interval=*ranges[widest];
        const Bounds original=interval;
        const Integer middle=(original.lo+original.hi)/2;
        stats.depth=std::max(stats.depth,++box.depth);
        interval.hi=middle;
        pending.push_back(box);
        interval={middle,original.hi};
        pending.push_back(box);
    }
    return true;
}

}  // namespace

int main(int argc,char** argv) {
    bool alternate=false, all_directions=false, packed=false, wider_pitch=false;
    for (int i=1;i<argc;++i) {
        const std::string option=argv[i];
        if (option=="--alternate") alternate=true;
        else if (option=="--all-directions") all_directions=true;
        else if (option=="--packed") packed=true;
        else if (option=="--wider-pitch") wider_pitch=true;
        else return 1;
    }
    if ((packed && !all_directions) || (wider_pitch && !packed)) return 1;
    Statistics stats;
    if (all_directions) {
        const Integer ratio_step=alternate ? 12500 : 10000;
        const Integer step=alternate ? 2500 : 2000;
        for (Integer lo=0;lo<scale;lo+=ratio_step) {
            const Projection projection{projected_columns({lo,lo+ratio_step},step),
                                        200,wider_pitch ? 8800 : 8200,1220000,
                                        packed ? 2360000 : 2370000,packed,wider_pitch};
            if (!certify(projection,alternate,stats)) {
                std::cerr<<"Ratio bin beginning at "<<lo<<'/'<<scale<<'\n';
                return 2;
            }
        }
    } else {
        const Integer step=alternate ? 2000 : 1000;
        Projection projection{{},11000,7000,1010000,2350000};
        for (Integer lo=-scale/2;lo<scale/2;lo+=step)
            projection.columns.push_back({{lo,lo+step},step});
        if (!certify(projection,alternate,stats)) return 2;
    }
    std::cout<<stats.seen<<" parameter boxes, depth "<<stats.depth<<", largest cap "
             <<stats.largest<<'/'<<scale*scale<<'\n';
}
