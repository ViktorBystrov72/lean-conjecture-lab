// Certify an axial marked diagonal and a nearly vertical polar bridge,
// with all absolute translations retained.
#include <array>
#include <iostream>
#include <string_view>
#include <vector>

#include "polar_interval.hpp"

namespace {

using namespace polar_interval;
constexpr Integer half = scale/2;
constexpr Integer root_two = 1414214;
constexpr Integer error = 1000;
constexpr Integer radius = (root_two*(half+error)+scale-1)/scale;
constexpr Integer minimum_k = 999000;

Integer positive(Integer value) { return std::max<Integer>(0,value); }

Wide positive_square(Integer value) {
    value = positive(value);
    return Wide(value)*value;
}

struct Box {
    Bounds d, e, a, b;
};

// The pointwise largest core width when the diamond center ranges over the
// placement box. Its primitive on each piece is a sum of squared hinges.
struct CoreWidth {
    Bounds a;
    Integer v_center;

    Wide twice_primitive(Integer h) const {
        if (v_center <= half)
            return 2*positive_square(h)-positive_square(h-half+v_center)
                                      -positive_square(h-half-v_center);
        return positive_square(h+half-v_center)-positive_square(h-half-v_center);
    }

    Integer width(Integer h) const {
        if (v_center <= half)
            return 2*positive(h)-positive(h-half+v_center)-positive(h-half-v_center);
        return positive(h+half-v_center)-positive(h-half-v_center);
    }

    // Exact integral numerator at denominator 2*scale^2.
    Wide area(Bounds interval) const {
        if (interval.lo >= interval.hi) return 0;
        const Integer left_end = std::min(interval.hi,a.lo);
        const Integer right_start = std::max(interval.lo,a.hi);
        Wide result = 0;
        if (interval.lo < left_end)
            result += twice_primitive(radius+left_end-a.lo)-twice_primitive(radius+interval.lo-a.lo);
        if (right_start < interval.hi)
            result += twice_primitive(radius+a.hi-right_start)-twice_primitive(radius+a.hi-interval.hi);
        result += 2*Wide(positive(std::min(interval.hi,a.hi)-std::max(interval.lo,a.lo)))*width(radius);
        return result;
    }
};

struct Line {
    Integer slope, bias;
    Integer twice_value(Integer doubled_coordinate) const { return slope*doubled_coordinate+2*bias; }
    bool operator==(const Line& other) const { return slope==other.slope && bias==other.bias; }
};

Line operator-(Line a, Line b) { return {a.slope-b.slope,a.bias-b.bias}; }

// Coordinates are doubled so that every intersection of these slopes lies on
// an integer when the absolute slope is at most two.
void retain_nonnegative(Bounds& domain, Line line) {
    if (line.slope > 0) domain.lo = std::max(domain.lo,-2*line.bias/line.slope);
    else if (line.slope < 0) domain.hi = std::min(domain.hi,2*line.bias/(-line.slope));
    else if (line.bias < 0) domain.hi = domain.lo-1;
}

Wide product_integral(Bounds interval, std::array<Line,2> uppers,
                      std::array<Line,2> lowers, Line length) {
    Wide result = 0;
    for (int i=0; i<2; ++i) for (int j=0; j<2; ++j) {
        if ((i && uppers[0] == uppers[1]) || (j && lowers[0] == lowers[1])) continue;
        Bounds domain{2*interval.lo,2*interval.hi};
        retain_nonnegative(domain,uppers[1-i]-uppers[i]);
        retain_nonnegative(domain,lowers[j]-lowers[1-j]);
        const Line width = uppers[i]-lowers[j];
        retain_nonnegative(domain,width);
        retain_nonnegative(domain,length);
        if (domain.lo >= domain.hi) continue;
        const Integer w0 = width.twice_value(domain.lo), w1 = width.twice_value(domain.hi);
        const Integer h0 = length.twice_value(domain.lo), h1 = length.twice_value(domain.hi);
        result += Wide(domain.hi-domain.lo)*(Wide(w0)*(2*h0+h1)+Wide(w1)*(h0+2*h1));
    }
    return result;
}

Integer end_volume(Box box) {
    const Line bottom_length{-1,box.d.hi+2*error-2*scale-box.e.lo};
    const Line top_length{-1,box.d.hi+2*error-2*scale+box.e.hi};
    const Line bottom_lower{1,box.b.lo-radius-box.a.hi};
    const Line top_upper{-1,box.b.hi+radius+box.a.hi};
    Wide numerator = 0;
    const auto add = [&](Bounds u, Line distance) {
        u.lo = std::max(u.lo,-half);
        u.hi = std::min(u.hi,half);
        if (u.lo >= u.hi) return;
        const Line bottom_upper = Line{0,box.b.hi+radius}-distance;
        const Line top_lower{-bottom_upper.slope,box.b.lo-radius+distance.bias};
        numerator += product_integral(u,{{{0,half},bottom_upper}},{{{0,-half},bottom_lower}},bottom_length);
        numerator += product_integral(u,{{{0,half},top_upper}},{{{0,-half},top_lower}},top_length);
    };
    add({-half,box.a.lo},{-1,box.a.lo});
    add(box.a,{0,0});
    add({box.a.hi,half},{1,-box.a.hi});
    return up(numerator,48LL*scale*scale);
}

struct Triple { int i, j, k, weight_num, weight_den; };
using Combination = std::array<Triple,4>;
constexpr Combination balanced{{{0,5,13,19,20},{2,10,15,19,20},
                                 {1,6,14,2,3},{1,9,14,2,3}}};
constexpr Combination shifted_first{{{0,5,13,1,1},{0,6,13,1,5},
                                      {1,6,14,4,5},{2,7,15,1,1}}};
constexpr Combination shifted_last{{{0,5,13,1,1},{1,6,14,19,20},
                                     {2,7,15,1,1},{2,10,15,3,20}}};

Integer station_cap(Box box, const CoreWidth& width, Bounds residue) {
    std::array<Bounds,16> windows;
    std::array<Integer,16> areas;
    Integer raw = 0;
    for (int i=0; i<16; ++i) {
        const Bounds s = residue+Bounds{i*scale/4-2*scale,i*scale/4-2*scale}-box.e;
        windows[i] = {std::max(-half,box.d.lo-root_two-3*error-std::max(std::abs(s.lo),std::abs(s.hi))),
                      std::min(half,box.d.hi+2*error-min_abs(s))};
        if (windows[i].lo > windows[i].hi) return 0;
        areas[i] = up(width.area(windows[i]),2*scale);
        raw += areas[i];
    }
    const auto combine = [&](const Combination& triples) {
        std::array<Integer,16> collected{};
        Integer result = 0;
        for (const auto& triple : triples) {
            const auto [i,j,k,num,den] = triple;
            const int t = j-i, u = k-j;
            const int numerator = 2*t*u;
            const Bounds average{down(u*windows[i].lo+t*windows[k].lo,13),
                                 up(u*windows[i].hi+t*windows[k].hi,13)};
            const Bounds common{std::max(average.lo,windows[j].lo),
                                std::min(average.hi,windows[j].hi)};
            const Integer target = up(width.area(windows[j])+width.area(average)-width.area(common),2*scale);
            const Integer root = integer_sqrt(areas[i]*areas[k]);
            const Integer coupling = down(numerator*Wide(root),169);
            const auto factor = [coupling](int q, Integer area, int weight_num, int weight_den) {
                const Integer extra = area>0 ? down(Wide(coupling)*scale,area) : 0;
                return down(Wide(weight_num)*(down(Wide(q*q)*scale,169)+extra),weight_den);
            };
            collected[i] += factor(u,areas[i],num,den);
            collected[k] += factor(t,areas[k],num,den);
            collected[j] += down(Wide(num)*scale,den);
            result += up(Wide(num)*(target+up(numerator*Wide(root),169)),den);
        }
        for (int i=0; i<16; ++i)
            result += up(Wide(positive(scale-collected[i]))*areas[i],scale);
        return result;
    };
    Integer result = std::min(raw,combine(balanced));
    if (box.e.hi >= scale/5)
        result = std::min({result,combine(shifted_first),combine(shifted_last)});
    return result;
}

Integer upper_volume(Box box, int bins) {
    const Integer v_center = min_abs(box.b);
    const Integer reach = radius-positive(v_center-half);
    if (box.d.hi < 3*half+box.e.lo-2*error
        || std::min(half,box.a.hi+reach) < box.d.lo-root_two-2*error
        || std::max(-half,box.a.lo-reach) > box.d.hi-2*scale-box.e.lo+2*error)
        return 0;
    const CoreWidth width{box.a,v_center};
    const Integer ends = end_volume(box);
    const Integer easy = up(96193*width.area({-half,half}),35152LL*2*scale);
    if (Wide(easy+ends)*scale < Wide(2300000)*minimum_k)
        return up(Wide(easy+ends)*scale,minimum_k);
    Integer clear = 0;
    for (int i=0; i<bins; ++i)
        clear += station_cap(box,width,{down(Wide(i)*scale,4*bins),up(Wide(i+1)*scale,4*bins)});
    return up(Wide(ends+up(clear,4*bins))*scale,minimum_k);
}

bool prove(bool alternate) {
    std::vector<Box> pending{{{1498000,1917000},{0,420000},{-630000,630000},{-920000,920000}}};
    const auto weights = alternate ? std::array<int,4>{4,3,5,2} : std::array<int,4>{5,4,4,2};
    const int bins = alternate ? 37 : 32;
    Integer count = 0, peak = 0;
    while (!pending.empty()) {
        Box current = pending.back(); pending.pop_back();
        ++count;
        const Integer cap = upper_volume(current,bins);
        if (cap < 2300000) { peak = std::max(peak,cap); continue; }
        Box upper = current;
        const std::array<Bounds*,4> low{&current.d,&current.e,&current.a,&current.b};
        const std::array<Bounds*,4> high{&upper.d,&upper.e,&upper.a,&upper.b};
        int axis = 0;
        const auto score = [&](int i) { return (low[i]->hi-low[i]->lo)*weights[i]; };
        for (int i=1; i<4; ++i) if (score(i)>score(axis)) axis=i;
        if (count > 4000000 || low[axis]->hi-low[axis]->lo <= 1) {
            std::cerr << "Unresolved placement with cap " << cap << '/' << scale << ": ";
            for (const auto* bound : low) std::cerr << bound->lo << ',' << bound->hi << ' ';
            std::cerr << '\n';
            return false;
        }
        const Integer mid = low[axis]->lo+(low[axis]->hi-low[axis]->lo)/2;
        low[axis]->hi = mid;
        high[axis]->lo = mid;
        pending.push_back(current);
        pending.push_back(upper);
    }
    std::cout << count << " placement boxes, cap " << peak << '/' << scale << ".\n";
    return true;
}

}  // namespace

int main(int argc, char** argv) {
    const bool alternate = argc == 2 && std::string_view(argv[1]) == "--alternate";
    if (argc > 1 && !alternate) return 1;
    return prove(alternate) ? 0 : 2;
}
