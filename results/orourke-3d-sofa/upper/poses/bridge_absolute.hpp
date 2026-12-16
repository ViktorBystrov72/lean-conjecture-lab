#ifndef OROURKE_SOFA_BRIDGE_ABSOLUTE_HPP
#define OROURKE_SOFA_BRIDGE_ABSOLUTE_HPP

// Enclose the two absolute pose masks and their longitudinal sections.
#include <array>
#include <vector>

#include "polar_moments.hpp"

namespace bridge_absolute {

using namespace polar_interval;

constexpr Bounds one{scale, scale};
constexpr Bounds half{scale/2, scale/2};
constexpr Bounds root_half{707106, 707107};
constexpr Bounds root_two{1414213, 1414214};
constexpr Integer kappa_floor = 991000;
static_assert(kappa_floor*kappa_floor+130000LL*130000LL<=scale*scale);
constexpr Integer short_span_limit(Integer floor) {
    return (2*root_two.hi*scale+floor-1)/floor;
}
constexpr Integer short_limit = short_span_limit(kappa_floor);
constexpr Integer min_upper_height = 4999000;
constexpr Integer max_height = 6000000;

inline Integer magnitude(Bounds bound) {
    return std::max(std::abs(bound.lo), std::abs(bound.hi));
}

struct Orientation {
    Bounds dx, dz, roll, pitch;
    int axis;
};

struct Placement {
    Bounds span, bx, by, bz;
};

struct Linear {
    Bounds s, u, v;
};

struct Frame {
    Linear x, y, z;
    Bounds mu, mv, gu, gv, c;
};

inline Frame make_frame(const Orientation& o) {
    const Bounds k = sqrt(one-square(o.dx)-square(o.dz));
    const Bounds xx = one-square(o.dx)/(one+k);
    const Bounds zz = one-square(o.dz)/(one+k);
    const Bounds xz = -o.dx*o.dz/(one+k);
    const Bounds cosine = one/sqrt(one+square(o.roll));
    Bounds hu = -cosine, hv = -cosine*o.roll;
    if (o.axis) std::swap(hu, hv);
    const Bounds factor = sqrt(one+square(o.pitch));
    return {{o.dx, (xx-xz)*root_half, (xx+xz)*root_half},
            {k, (o.dz-o.dx)*root_half, -(o.dx+o.dz)*root_half},
            {o.dz, (xz-zz)*root_half, (xz+zz)*root_half},
            -o.pitch*hv, o.pitch*hu, factor*hu, factor*hv, root_two*factor};
}

inline Integer longitudinal_bound(const Frame& f, Bounds span) {
    return up(span.hi+magnitude(f.mu)+magnitude(f.mv)+magnitude(f.gu)+magnitude(f.gv), 2);
}

inline Integer row_range(const Linear& row, Integer reach) {
    return up(Wide(magnitude(row.s))*reach, scale)+up(magnitude(row.u)+magnitude(row.v), 2);
}

inline Placement translation_domain(const Frame& f, Bounds span) {
    const Integer reach = longitudinal_bound(f, span);
    const Integer x = row_range(f.x, reach), y = row_range(f.y, reach), z = row_range(f.z, reach);
    return {span, {-x, x}, {min_upper_height-y, scale+y}, {scale-z, scale+z}};
}

inline std::array<Integer,2> headroom(const Frame& f, Integer mass) {
    const Bounds u = f.mu+f.y.u/f.y.s, v = f.mv+f.y.v/f.y.s;
    const auto bound = [mass](Bounds a, Bounds b) {
        return mass ? wing_headroom(a,b,mass-1) : wing_point_headroom(a,b);
    };
    return {bound(f.gu-u,f.gv-v),bound(f.gu+u,f.gv+v)};
}

inline void restrict_height(Placement& p, Bounds k, const std::array<Integer,2>& head) {
    const Bounds half_span = p.span*half;
    const Bounds low = k*(Bounds{head[1],head[1]}-half_span);
    const Bounds high = k*(half_span-Bounds{head[0],head[0]});
    p.by.lo = std::max(p.by.lo,min_upper_height+low.lo);
    p.by.hi = std::min(p.by.hi,scale+high.hi);
}

inline bool restrict_core_placements(const Frame& frame, Placement& p, Bounds upper_height) {
    // Both core anchors must fit the world square with the same horizontal
    // translation. Apply its support intervals at both heights.
    const auto strip = [&](Linear row, Bounds square_projection) {
        const Bounds drift = row.s/frame.y.s;
        const Bounds u = row.u-drift*frame.y.u, v = row.v-drift*frame.y.v;
        const Integer radius = up(magnitude(u)+magnitude(v),2);
        const Bounds low_shift = drift*(one-p.by);
        const Bounds high_shift = drift*(upper_height-p.by);
        return Bounds{square_projection.lo-radius-std::min(low_shift.hi,high_shift.hi),
                      square_projection.hi+radius-std::max(low_shift.lo,high_shift.lo)};
    };
    const auto intersect = [](Bounds& place, Bounds constraint) {
        place.lo = std::max(place.lo,constraint.lo);
        place.hi = std::min(place.hi,constraint.hi);
        return place.lo <= place.hi;
    };
    const auto combine = [&](Bounds sign) {
        return Linear{frame.x.s+sign*frame.z.s, frame.x.u+sign*frame.z.u,
                      frame.x.v+sign*frame.z.v};
    };
    const auto constrain_sum = [&](Bounds& other, Bounds sum) {
        return intersect(p.bx,sum-other) && intersect(other,sum-p.bx);
    };
    if (!intersect(p.bx,strip(frame.x,{0,scale})) || !intersect(p.bz,strip(frame.z,{0,scale})))
        return false;
    if (!constrain_sum(p.bz,strip(combine(one),{0,2*scale}))) return false;
    Bounds negative_z = -p.bz;
    if (!constrain_sum(negative_z,strip(combine(-one),{-scale,scale}))) return false;
    p.bz = -negative_z;
    return true;
}

struct Row {
    Integer s, u, v, b;
};

// On |s| <= reach, |u|,|v| <= 1/2, the returned row dominates
// every affine row in the input intervals.
inline Row outward(Linear form, Bounds bias, Integer reach) {
    const Integer s = (form.s.lo+form.s.hi)/2;
    const Integer u = (form.u.lo+form.u.hi)/2;
    const Integer v = (form.v.lo+form.v.hi)/2;
    const auto error = [](Bounds p, Integer value) { return std::max(value-p.lo, p.hi-value); };
    return {s, u, v, bias.hi+up(Wide(error(form.s,s))*reach,scale)
                     +up(error(form.u,u)+error(form.v,v),2)};
}

inline Linear reverse(Linear a) { return {-a.s, -a.u, -a.v}; }

struct Mask {
    std::array<Row, 2> span, inner, midpoint, inner_boundaries;
    std::array<std::array<Row, 6>, 3> bridge;
    std::array<std::array<Row, 2>, 2> support_heights;
    Integer reach, window;
    std::array<Bounds,3> gap;
};

inline Mask joined_mask(const Frame& f, const Placement& p) {
    const Integer reach = longitudinal_bound(f, p.span);
    const auto wall = [reach](Linear a, Bounds b) { return outward(a,b,reach); };
    const auto xl = wall(f.x,p.bx), xh = wall(reverse(f.x),one-p.bx);
    const auto yl = wall(f.y,p.by), yh = wall(reverse(f.y),Bounds{max_height,max_height}-p.by);
    const auto zl = wall(f.z,p.bz), zh = wall(reverse(f.z),one-p.bz);
    const auto xwing = wall(reverse(f.x),-p.bx), zwing = wall(f.z,p.bz-one);
    const auto yin = wall(reverse(f.y),one-p.by);
    const auto yout = wall(f.y,p.by-Bounds{min_upper_height,min_upper_height});
    const auto low_support = wall(f.y,p.by-one);
    const auto high_support = wall(reverse(f.y),Bounds{5*scale,5*scale}-p.by);
    const Bounds d = p.span*half;
    const Linear midpoint{one,-f.mu,-f.mv};
    const Linear inner_left{-one,f.mu-f.gu,f.mv-f.gv};
    const Linear inner_right{one,-f.gu-f.mu,-f.gv-f.mv};
    constexpr Bounds zero{0,0};
    return {{wall({one, f.gu-f.mu, f.gv-f.mv},d), wall({-one, f.gu+f.mu, f.gv+f.mv},d)},
            {wall(inner_left,f.c-d),wall(inner_right,f.c-d)},
            {wall(midpoint,zero),wall(reverse(midpoint),zero)},
            {wall(reverse(inner_left),d-f.c),wall(reverse(inner_right),d-f.c)},
            {{{xwing,yl,yin,zl,zh,xh}, {xl,xh,yl,yh,zl,zh}, {xl,xh,yout,yh,zwing,zl}}},
            {{{yin,low_support},{yout,high_support}}},
            reach,f.c.hi,{p.span-f.c-f.c,f.gu+f.gu,f.gv+f.gv}};
}

struct Segment {
    Integer lo, hi;
    Integer length() const { return std::max<Integer>(0,hi-lo); }
    bool nonempty() const { return lo<=hi; }
};

inline Segment clip(Segment s, Row wall, Bounds u, Bounds v) {
    if (!s.nonempty()) return s;
    const Integer upper = wall.b+up(Wide(wall.u)*(wall.u>=0 ? u.hi : u.lo)
                                   +Wide(wall.v)*(wall.v>=0 ? v.hi : v.lo),scale);
    if (wall.s>0) s.lo = std::max(s.lo,down(-Wide(upper)*scale,wall.s));
    else if (wall.s<0) s.hi = std::min(s.hi,up(Wide(upper)*scale,-wall.s));
    else if (upper<0) s.hi = s.lo-1;
    return s;
}

inline Segment intersect(Segment a, Segment b) {
    return {std::max(a.lo,b.lo), std::min(a.hi,b.hi)};
}

struct Pieces {
    std::array<Segment,6> segments{};
    int count = 0;

    void add(Segment s) {
        if (s.length()) segments[count++] = s;
    }

    void merge() {
        std::sort(segments.begin(), segments.begin()+count,
                  [](Segment a, Segment b) { return a.lo<b.lo; });
        int joined = 0;
        for (int i=0;i<count;++i) {
            if (joined && segments[i].lo<=segments[joined-1].hi)
                segments[joined-1].hi = std::max(segments[joined-1].hi, segments[i].hi);
            else
                segments[joined++] = segments[i];
        }
        count = joined;
    }

    Integer length() const {
        Integer result = 0;
        for (int i=0;i<count;++i) result += segments[i].length();
        return result;
    }

    Integer sliding_capacity(Integer width) const {
        Integer result = 0;
        for (int i=0;i<count;++i) {
            const auto [lo,hi] = segments[i];
            for (Integer start : {lo,hi,lo-width,hi-width}) {
                Integer occupied = 0;
                for (int j=0;j<count;++j)
                    occupied += intersect({start,start+width},segments[j]).length();
                result = std::max(result,occupied);
            }
        }
        return result;
    }
};

struct SpanTest {
    Integer width;
    Integer long_cap;
};

inline Integer chord_capacity(Integer gap) {
    // The occupied span is at least gap + length. The chord limit is decreasing
    // above three, so the feasible occupied lengths form an initial interval.
    const auto possible = [gap](Integer length) {
        const Integer span = gap+length;
        return span<=3*scale || Wide(gap)*gap*(span+scale)>=Wide(span)*span*(span-3*scale);
    };
    Integer lo = 0, hi = 3*scale;
    while (hi-lo>1) {
        const Integer midpoint = (lo+hi)/2;
        if (possible(midpoint)) lo = midpoint;
        else hi = midpoint;
    }
    return hi;
}

constexpr Integer gap_stride = 2000;

inline SpanTest split_span(Integer width, Integer floor = kappa_floor) {
    // The paired yaw envelope uses one lower projected length at every yaw.
    const Bounds kappa{floor,floor};
    const Bounds d = Bounds{width,width}*kappa;
    if (d.lo<=2*root_two.hi) throw std::logic_error("span below the yaw-envelope threshold");
    const Bounds gap = sqrt(square(d)+Bounds{4*scale,4*scale}
                            -Bounds{4*scale,4*scale}*sqrt(one+square(d)));
    return {width,((d-gap)/kappa).hi};
}

struct Capacity {
    Integer lower_wing = 0, total = 0, upper_wing = 0;
    bool core_witnesses = true;
    bool wing_points = true;
    Integer ends = 0;
};

struct TailGroup {
    Integer height, weight, prior;
};

inline Integer packed_capacity(const Pieces& all, const std::vector<SpanTest>& tests,
                               Integer short_cap = short_limit) {
    const Segment left = all.segments[0], right = all.segments[1];
    const Integer one_side = std::min(short_cap,std::max(left.length(),right.length()));
    const Integer gap = right.lo-left.hi;
    Integer bulk = all.length();
    for (const SpanTest& test : tests) {
        const Integer arm = up(test.long_cap,2);
        const Integer long_cap = std::min(arm,left.length())+std::min(arm,right.length());
        bulk = std::min(bulk,std::max(test.width-gap,long_cap));
    }
    return std::max(one_side,bulk);
}

inline Integer clipped_tail(std::vector<Integer>& lengths, int mesh,
                            const std::vector<TailGroup>& tail) {
    std::sort(lengths.begin(),lengths.end());
    std::vector<Integer> sums(lengths.size()+1);
    for (std::size_t i=0;i<lengths.size();++i) sums[i+1] = sums[i]+lengths[i];
    const auto excess = [&](Integer level) {
        const std::size_t first = std::upper_bound(lengths.begin(),lengths.end(),level)-lengths.begin();
        return sums.back()-sums[first]-Integer(lengths.size()-first)*level;
    };
    Integer total = 0;
    for (const TailGroup& group : tail) {
        const Integer cap = excess(group.height)-excess(group.height+group.weight);
        total += std::min(group.prior,up(cap,mesh*mesh));
    }
    return total;
}

inline Capacity integrate(const Mask& mask, int mesh, const std::vector<SpanTest>& tests,
                          const std::vector<TailGroup>& tail, bool packed, bool ordered,
                          const std::vector<Integer>& chords = {}, bool height_anchors = false,
                          Integer clear_cap = -1) {
    if (clear_cap >= 0 && !ordered) throw std::logic_error("end caps require ordered windows");
    Capacity cap;
    std::array<bool,3> witnesses{!ordered,!ordered,!ordered};
    std::array<bool,2> supports{!height_anchors,!height_anchors};
    std::array<bool,2> wing_points{};
    const auto all_witnesses = [&] { return witnesses[0] && witnesses[1] && witnesses[2]; };
    std::vector<Integer> lengths;
    if (!tail.empty()) lengths.reserve(mesh*mesh);
    for (int i=0;i<mesh;++i) for (int j=0;j<mesh;++j) {
        const Bounds u{down(i*scale,mesh)-scale/2,up((i+1)*scale,mesh)-scale/2};
        const Bounds v{down(j*scale,mesh)-scale/2,up((j+1)*scale,mesh)-scale/2};
        Segment outer{-mask.reach,mask.reach};
        for (Row row : mask.span) outer = clip(outer,row,u,v);
        const Segment left = clip(outer,mask.inner[0],u,v);
        const Segment right = clip(outer,mask.inner[1],u,v);
        Pieces all;
        std::array<Pieces,2> ends;
        for (int region=0;region<3;++region) {
            Segment section = outer;
            for (Row row : mask.bridge[region]) section = clip(section,row,u,v);
            const Segment l = intersect(section,left), r = intersect(section,right);
            const Segment both = intersect(l,r);
            if (region==1) for (int side=0;side<2;++side) {
                if (supports[side]) continue;
                Segment anchor = side==0 ? l : r;
                for (Row row : mask.support_heights[side]) anchor = clip(anchor,row,u,v);
                supports[side] = anchor.nonempty();
            }
            if (region==1 && !all_witnesses() && both.nonempty()) {
                if (!witnesses[0]) {
                    Segment midpoint = both;
                    for (Row row : mask.midpoint) midpoint = clip(midpoint,row,u,v);
                    witnesses[0] = midpoint.nonempty();
                }
                for (int side=0;side<2;++side) {
                    if (!witnesses[side+1])
                        witnesses[side+1] = clip(both,mask.inner_boundaries[side],u,v).nonempty();
                }
            }
            const bool use_left = !ordered || region!=2;
            const bool use_right = !ordered || region!=0;
            if (clear_cap >= 0) {
                if (region == 0) ends[0].add(l);
                if (region == 2) ends[1].add(r);
                if (region == 1) {
                    ends[0].add(clip(l,mask.bridge[0][2],u,v));
                    ends[1].add(clip(r,mask.bridge[2][2],u,v));
                }
            }
            const bool contains_point = (use_left && l.nonempty()) || (use_right && r.nonempty());
            if (region==0 && contains_point) wing_points[0] = true;
            if (region==2 && contains_point) wing_points[1] = true;
            if (use_left) all.add(l);
            if (use_right) all.add(r);
            Integer wing = (use_left ? l.length() : 0)+(use_right ? r.length() : 0);
            if (use_left && use_right) wing -= both.length();
            if (region==0) cap.lower_wing += wing;
            if (region==2) cap.upper_wing += wing;
        }
        if (clear_cap >= 0) for (Pieces& part : ends) {
            part.merge();
            cap.ends += part.length();
        }
        all.merge();
        Integer length = all.length();
        if (packed && all.count==1 && !tests.empty()) {
            length = std::min(length,short_limit);
        } else if (packed && all.count==2 && !tests.empty()) {
            length = packed_capacity(all,tests);
        } else {
            for (const SpanTest& test : tests)
                if (length>test.long_cap)
                    length = std::min(length,std::max(test.long_cap,all.sliding_capacity(test.width)));
        }
        if (!chords.empty() && length>mask.window) {
            const Integer gap = std::max<Integer>(0,(mask.gap[0]+mask.gap[1]*u+mask.gap[2]*v).lo);
            const auto index = std::min<std::size_t>(chords.size()-1,gap/gap_stride);
            length = std::min(length,std::max(mask.window,chords[index]));
        }
        cap.total += length;
        if (!tail.empty()) lengths.push_back(length);
    }
    cap = {up(cap.lower_wing,mesh*mesh),up(cap.total,mesh*mesh),up(cap.upper_wing,mesh*mesh),
           all_witnesses() && supports[0] && supports[1],wing_points[0] && wing_points[1],
           up(cap.ends,mesh*mesh)};
    if (!tail.empty()) cap.total = std::min(cap.total,clipped_tail(lengths,mesh,tail));
    if (clear_cap >= 0) cap.total = std::min(cap.total,clear_cap+cap.ends);
    return cap;
}

struct Cover {
    bool proved = false;
    Integer seen = 0, wing_leaves = 0, volume_leaves = 0, overlap_leaves = 0, peak = 0;
    Placement remaining{};
    Capacity remaining_cap{};
};

inline Integer placed_clear_cap(const Frame& f, const Placement& p) {
    const Bounds dx = f.x.s, dz = f.z.s, k = f.y.s;
    if (k.lo < scale/2) return 4*scale;
    const Bounds xx = one-square(dx)/(one+k), zz = one-square(dz)/(one+k);
    const Bounds cross = -dx*dz/(one+k);
    const Bounds bx = p.bx-half, bz = p.bz-half;
    const Bounds center_height = Bounds{3*scale,3*scale}-p.by;
    Integer loss = 0;
    for (Bounds sign : {one,-one}) {
        const Bounds a = xx+sign*cross;
        const Bounds signed_b = cross+sign*zz, b = sign*signed_b;
        if (a.lo <= 0 || b.lo <= 0) continue;
        const Bounds slope = dx+sign*dz;
        const Bounds amplitude{min_abs(slope),magnitude(slope)};
        const Bounds excess = (a+b)*half-root_half;
        const Bounds offset = a*bx+signed_b*bz+slope*center_height;
        for (Bounds side : {one,-one}) {
            const Bounds h = excess+side*offset;
            const Bounds quadrant = positive_square_average(h,amplitude)
                - positive_square_average(h-a*half,amplitude)
                - positive_square_average(h-b*half,amplitude)
                + positive_square_average(h-(a+b)*half,amplitude);
            if (quadrant.lo > 0) loss += (quadrant/(a*b)).lo;
        }
    }
    const Integer x = scale+k.lo-root_two.hi;
    Integer section = scale-down(Wide(x)*x,2*k.lo);
    if (k.lo >= 940000) {
        const Bounds radial = square(dx)+square(dz);
        const Integer cross_offset = min_abs(dz*bx-dx*bz);
        const Integer off_axis_squared = radial.hi > 0
            ? down(Wide(cross_offset)*cross_offset,radial.hi)
            : (square(bx)+square(bz)).lo;
        section -= down(Wide(7)*std::min<Integer>(10000,off_axis_squared),5);
    }
    // 2.631 times the section cap, less 3/4 of the deficit on [2,4].
    return up(Wide(1131)*section,1000)+up(Wide(3)*(2*scale-loss),4);
}

inline Integer placed_end_cap(const Frame& f, const Placement& p) {
    const Bounds h0 = p.span*half+(one-p.by)/f.y.s;
    const Bounds h1 = p.span*half+(p.by-Bounds{5*scale,5*scale})/f.y.s;
    const Bounds u = f.mu+f.y.u/f.y.s, v = f.mv+f.y.v/f.y.s;
    return positive_average(h0.hi,magnitude(f.gu-u),magnitude(f.gv-v))
         + positive_average(h1.hi,magnitude(f.gu+u),magnitude(f.gv+v));
}

inline Cover certify(Orientation orientation, Bounds span, Integer target, Integer mass,
                     int mesh, bool alternate, bool yaw, Integer box_budget = 0,
                     const std::vector<TailGroup>& tail = {}, bool packed = false,
                     bool ordered = false, bool height_anchors = false, Integer clear_cap = -1,
                     bool placed_density = false) {
    if (placed_density && clear_cap < 0)
        throw std::logic_error("the placed density test requires a clear-volume cap");
    const Frame frame = make_frame(orientation);
    const auto head = headroom(frame,mass);
    std::vector<SpanTest> tests;
    if (yaw) for (Integer width : {2880000,2950000,3050000,3200000}) tests.push_back(split_span(width));
    std::vector<Integer> chords;
    if (!mass) for (Integer gap=0;gap<=6*scale;gap+=gap_stride) chords.push_back(chord_capacity(gap));
    std::vector<Placement> pending{translation_domain(frame,span)};
    Cover cover;
    while (!pending.empty()) {
        Placement p = pending.back();
        pending.pop_back();
        ++cover.seen;
        restrict_height(p,frame.y.s,head);
        if (p.by.lo>p.by.hi) continue;
        if (clear_cap >= 0 && !restrict_core_placements(frame,p,{5*scale,5*scale})) {
            ++cover.overlap_leaves;
            continue;
        }
        Integer local_clear = clear_cap;
        if (placed_density) {
            local_clear = std::min(local_clear,placed_clear_cap(frame,p));
            const Integer total = local_clear+placed_end_cap(frame,p);
            if (total < target) {
                ++cover.volume_leaves;
                cover.peak = std::max(cover.peak,total);
                continue;
            }
        }
        const Capacity cap = integrate(joined_mask(frame,p),mesh,tests,tail,packed,ordered,chords,
                                       height_anchors,local_clear);
        if (!cap.core_witnesses) {
            ++cover.overlap_leaves;
            continue;
        }
        if (cap.lower_wing<mass || cap.upper_wing<mass || (!mass && !cap.wing_points)) {
            ++cover.wing_leaves;
            continue;
        }
        if (cap.total<target) {
            cover.peak = std::max(cover.peak,cap.total);
            ++cover.volume_leaves;
            continue;
        }
        const std::array<Bounds*,4> axes{&p.span,&p.bx,&p.by,&p.bz};
        const std::array<int,4> weights = alternate ? std::array<int,4>{2,5,2,6} : std::array<int,4>{2,6,3,6};
        int widest = 0;
        const auto score = [&](int i) { return weights[i]*(axes[i]->hi-axes[i]->lo); };
        for (int i=1;i<4;++i) if (score(i)>score(widest)) widest = i;
        Bounds& next = *axes[widest];
        if (next.hi-next.lo<=250 || (box_budget && cover.seen>=box_budget)) {
            cover.remaining = p;
            cover.remaining_cap = cap;
            return cover;
        }
        const Integer hi = next.hi, midpoint = (next.lo+hi)/2;
        next.hi = midpoint;
        pending.push_back(p);
        next = {midpoint,hi};
        pending.push_back(p);
    }
    cover.proved = true;
    return cover;
}

}  // namespace bridge_absolute

#endif
