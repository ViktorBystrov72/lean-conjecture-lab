#ifndef OROURKE_SOFA_SLAB_ABSOLUTE_HPP
#define OROURKE_SOFA_SLAB_ABSOLUTE_HPP

#include "bridge_absolute.hpp"

namespace slab_absolute {

using namespace polar_interval;
namespace mask = bridge_absolute;

struct Orientation {
    Bounds test_pitch, correction, hx, hy, nx, ny;
};

struct Placement {
    Bounds span, test_offset, marked_offset;
};

struct Frame {
    Bounds gu, gv, window;
    mask::Linear test, marked;
};

inline Frame make_frame(const Orientation& o) {
    const Bounds factor = sqrt(mask::one+square(o.correction));
    const Bounds k = sqrt(mask::one-square(o.test_pitch));
    const Bounds drift = o.test_pitch*o.correction;
    return {factor*o.hx, factor*o.hy, mask::root_two*factor,
            {o.test_pitch, k*o.nx-drift*o.hy, k*o.ny+drift*o.hx},
            {o.correction/factor, -factor*o.hy, factor*o.hx}};
}

inline Integer reach(const Frame& f, Bounds span) {
    return up(span.hi+mask::magnitude(f.gu)+mask::magnitude(f.gv),2);
}

struct Mask {
    std::array<mask::Row,6> common;
    std::array<mask::Row,2> inner, outer_supports, inner_boundaries;
    Integer reach;
};

inline Mask joined_mask(const Frame& f, const Placement& p) {
    const Integer limit = reach(f,p.span);
    const auto wall = [limit](mask::Linear form, Bounds bias) {
        return mask::outward(form,bias,limit);
    };
    const Bounds span = p.span*mask::half;
    const mask::Linear left{mask::one,f.gu,f.gv}, right{-mask::one,f.gu,f.gv};
    const mask::Linear inner_left{-mask::one,-f.gu,-f.gv}, inner_right{mask::one,-f.gu,-f.gv};
    return {{wall(left,span), wall(right,span),
             wall(f.test,mask::half+p.test_offset), wall(mask::reverse(f.test),mask::half-p.test_offset),
             wall(f.marked,mask::half+p.marked_offset), wall(mask::reverse(f.marked),mask::half-p.marked_offset)},
            {wall(inner_left,f.window-span),wall(inner_right,f.window-span)},
            {wall(mask::reverse(left),-span),wall(mask::reverse(right),-span)},
            {wall(mask::reverse(inner_left),span-f.window),wall(mask::reverse(inner_right),span-f.window)},
            limit};
}

inline Integer integrate(const Mask& walls, int mesh, const std::vector<mask::SpanTest>& tests,
                         Integer short_cap, const std::vector<mask::TailGroup>& tail, bool supports) {
    Integer volume = 0;
    std::vector<Integer> lengths;
    if (!tail.empty()) lengths.reserve(mesh*mesh);
    std::array<bool,2> outer{!supports,!supports}, inner{!supports,!supports};
    bool midpoint = !supports;
    for (int i=0;i<mesh;++i) for (int j=0;j<mesh;++j) {
        const Bounds u{down(i*scale,mesh)-scale/2,up((i+1)*scale,mesh)-scale/2};
        const Bounds v{down(j*scale,mesh)-scale/2,up((j+1)*scale,mesh)-scale/2};
        mask::Segment section{-walls.reach,walls.reach};
        for (const auto row : walls.common) section = mask::clip(section,row,u,v);
        mask::Pieces pieces;
        const auto left = mask::clip(mask::intersect(section,{-walls.reach,0}),walls.inner[0],u,v);
        const auto right = mask::clip(mask::intersect(section,{0,walls.reach}),walls.inner[1],u,v);
        pieces.add(left);
        pieces.add(right);
        if (supports) {
            if (!outer[0]) outer[0] = mask::clip(left,walls.outer_supports[0],u,v).nonempty();
            if (!outer[1]) outer[1] = mask::clip(right,walls.outer_supports[1],u,v).nonempty();
            if (!midpoint || !inner[0] || !inner[1]) {
                const auto overlap = mask::clip(mask::clip(section,walls.inner[0],u,v),walls.inner[1],u,v);
                if (!midpoint) midpoint = mask::intersect(overlap,{0,0}).nonempty();
                for (int side=0;side<2;++side)
                    if (!inner[side]) inner[side] = mask::clip(overlap,walls.inner_boundaries[side],u,v).nonempty();
            }
        }
        pieces.merge();
        const Integer cap = pieces.count==2 ? mask::packed_capacity(pieces,tests,short_cap)
                                           : std::min(pieces.length(),short_cap);
        volume += cap;
        if (!tail.empty()) lengths.push_back(cap);
    }
    if (!outer[0] || !outer[1] || !midpoint || !inner[0] || !inner[1]) return 0;
    volume = up(volume,mesh*mesh);
    if (!tail.empty()) volume = std::min(volume,mask::clipped_tail(lengths,mesh,tail));
    return volume;
}

struct Cover {
    bool proved = false;
    Integer seen = 0, peak = 0, remaining_cap = 0;
    Placement remaining{};
};

inline Cover certify(const Orientation& orientation, Integer target, Integer floor, int mesh,
                     bool alternate, Integer box_budget = 0,
                     const std::vector<mask::TailGroup>& tail = {}, bool supports = false) {
    const Frame f = make_frame(orientation);
    Cover result;
    if (target<=f.window.hi) return result;
    const Integer short_cap = mask::short_span_limit(floor);
    std::vector<mask::SpanTest> tests;
    for (Integer width : std::array<Integer,10>{short_cap+12000,2920000,2970000,3030000,
                                               3110000,3210000,3350000,3530000,3750000,4000000})
        if (width>short_cap+2000) tests.push_back(mask::split_span(width,floor));
    const Bounds span{target,3*f.window.hi};
    const Integer limit = reach(f,span);
    const Integer test = scale/2+mask::row_range(f.test,limit);
    const Integer marked = scale/2+mask::row_range(f.marked,limit);
    std::vector<Placement> pending{{span,{-test,test},{-marked,marked}}};
    const std::array<int,3> weights = alternate ? std::array<int,3>{1,5,4} : std::array<int,3>{1,4,4};
    while (!pending.empty()) {
        Placement p = pending.back();
        pending.pop_back();
        ++result.seen;
        const Integer cap = integrate(joined_mask(f,p),mesh,tests,short_cap,tail,supports);
        if (cap<target) {
            result.peak = std::max(result.peak,cap);
            continue;
        }
        const std::array<Bounds*,3> axes{&p.span,&p.test_offset,&p.marked_offset};
        const auto width = [&](int i) { return weights[i]*(axes[i]->hi-axes[i]->lo); };
        int widest = 0;
        for (int i=1;i<3;++i) if (width(i)>width(widest)) widest = i;
        Bounds& next = *axes[widest];
        if (next.hi-next.lo<=250 || (box_budget && result.seen>=box_budget)) {
            result.remaining = p;
            result.remaining_cap = cap;
            return result;
        }
        const Integer hi = next.hi, midpoint = (next.lo+hi)/2;
        next.hi = midpoint;
        pending.push_back(p);
        next = {midpoint,hi};
        pending.push_back(p);
    }
    result.proved = true;
    return result;
}

}  // namespace slab_absolute

#endif
