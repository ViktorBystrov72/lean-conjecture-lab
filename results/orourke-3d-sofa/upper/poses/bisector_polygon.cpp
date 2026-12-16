// Outward section-area bounds for boxes of slab normals. Every coefficient
// and bound uses scale 100000.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

#include "slab_absolute.hpp"

using Int = std::int64_t;
using Wide = __int128_t;
constexpr Int scale = 100000;
constexpr int max_planes = 46;

struct Interval { Int lo, hi; };
struct HalfPlane { Int x, y, offset; };
struct Vertex { Int x, y, denominator; };
struct Layer { Int height, weight, prior, diagonal, span = 0; };
struct RollBox { Int diagonal; Interval x, y; };
struct NormalBox { Interval x, y; };
struct Box { RollBox roll; NormalBox normal; Interval p, omega; };
enum class ExtraSlab {
    marked_sweep, first_crossing, orthogonal_pair, sector_transition, half_transition, gated_transition
};
struct BoundaryTilt { Interval lateral; int transverse_sign; };

Int ceil_div(Wide a, Wide b) { return static_cast<Int>(a/b + (a%b > 0)); }
Int floor_div(Wide a, Wide b) { return static_cast<Int>(a/b - (a%b < 0)); }

Int integer_sqrt(Int x) {
    if (x <= 0) return 0;
    Int r = static_cast<Int>(std::sqrt(static_cast<long double>(x)));
    while (Wide(r+1)*(r+1) <= x) ++r;
    while (Wide(r)*r > x) --r;
    return r;
}

Interval add(Interval a, Interval b) { return {a.lo+b.lo, a.hi+b.hi}; }
Interval neg(Interval a) { return {-a.hi, -a.lo}; }
Interval multiply(Interval a, Interval b) {
    auto [lo,hi] = std::minmax({a.lo*b.lo, a.lo*b.hi, a.hi*b.lo, a.hi*b.hi});
    return {floor_div(lo,scale), ceil_div(hi,scale)};
}
Interval divide_positive(Interval a, Interval b) {
    const Wide lo = Wide(scale)*a.lo, hi = Wide(scale)*a.hi;
    return {std::min(floor_div(lo,b.lo),floor_div(lo,b.hi)),
            std::max(ceil_div(hi,b.lo),ceil_div(hi,b.hi))};
}
Int magnitude(Interval a) { return std::max(std::abs(a.lo),std::abs(a.hi)); }
Int min_magnitude(Interval a) { return std::max<Int>(0,std::max(a.lo,-a.hi)); }

bool wall_chord_possible(NormalBox x, NormalBox y, NormalBox z,
                         Interval dx, Interval dz, Interval vertical) {
    const auto coordinate = [](Interval a, Interval b, Interval c) {
        if (b.lo<=0 && b.hi>=0) return true;
        if (b.hi<0) { a=neg(a); c=neg(c); }
        return 4*min_magnitude(b)<=scale+std::max<Int>(0,-a.lo)+std::max<Int>(0,-c.lo);
    };
    const Int x_reach = magnitude(x.x)+magnitude(x.y);
    const Int z_reach = magnitude(z.x)+magnitude(z.y);
    const auto tilt = [&](Interval d, Int reach) {
        return 4*d.hi>=-reach && 4*d.lo<=reach+vertical.hi;
    };
    for (int sx : {-1,1}) for (int sz : {-1,1})
        if (tilt(sx>0?dx:neg(dx),z_reach) && tilt(sz>0?dz:neg(dz),x_reach) &&
            coordinate(sx>0?x.x:neg(x.x),y.x,sz>0?z.x:neg(z.x)) &&
            coordinate(sx>0?x.y:neg(x.y),y.y,sz>0?z.y:neg(z.y)))
            return true;
    return false;
}

Int slab_width(Interval p, Int slope) {
    return scale+ceil_div(std::max(p.lo*slope,p.hi*slope),scale);
}

template <typename VolumeBound>
Int cover_boundary_tilt(VolumeBound volume_bound, Int target, Int resolution, Int& visited) {
    // |w_y| >= 43/50 bounds the lateral component by 0.511 in either sign.
    std::vector<BoundaryTilt> pending{{{-51100,51100},-1},{{-51100,51100},1}};
    Int peak = 0;
    while (!pending.empty()) {
        const auto tilt = pending.back();
        pending.pop_back();
        ++visited;
        const Int cap = volume_bound(tilt);
        if (cap<target) {
            peak = std::max(peak,cap);
            continue;
        }
        const auto [lo,hi] = tilt.lateral;
        if (hi-lo<=resolution) return cap;
        const Int middle = (lo+hi)/2;
        pending.push_back({{lo,middle},tilt.transverse_sign});
        pending.push_back({{middle,hi},tilt.transverse_sign});
    }
    return peak;
}

std::vector<Layer> group_layers(const std::vector<Layer>& layers, std::size_t stride) {
    std::vector<Layer> groups;
    for (std::size_t i=0;i<layers.size();i+=stride) {
        auto group = layers[i];
        for (std::size_t j=i+1;j<std::min(i+stride,layers.size());++j)
            group.weight += layers[j].weight;
        groups.push_back(group);
    }
    return groups;
}

bool covered_by_wider_parallel_slab(const Box& box) {
    if (box.p.lo<13000 || box.p.hi>21600) return false;
    if (Wide(box.roll.diagonal)*box.roll.diagonal*9999>Wide(20000)*scale*scale) return false;
    for (const Int sign : {-1,1}) {
        const auto dx = magnitude(add(box.roll.x,sign<0 ? neg(box.normal.x) : box.normal.x));
        const auto dy = magnitude(add(box.roll.y,sign<0 ? neg(box.normal.y) : box.normal.y));
        if (Wide(dx)*dx+Wide(dy)*dy<=Wide(scale/100)*(scale/100)) return true;
    }
    return false;
}

bool covered_by_near_axis_strip(const Box& box) {
    if (box.p.hi>2000 || std::min(magnitude(box.roll.x),magnitude(box.roll.y))>1500) return false;
    if (Wide(box.roll.diagonal)*box.roll.diagonal*2500>Wide(5002)*scale*scale) return false;
    return 5*std::min(box.normal.x.lo,box.normal.y.lo)>=4*std::max(box.normal.x.hi,box.normal.y.hi);
}

slab_absolute::Cover check_absolute_slabs(const Box& box, Int target, Int longitudinal_floor,
                                          const std::vector<bridge_absolute::TailGroup>& tail) {
    using namespace polar_interval;
    const auto convert = [](Interval a) -> polar_interval::Bounds { return {10*a.lo,10*a.hi}; };
    const auto p = convert(box.p);
    const auto c = convert({box.roll.diagonal,box.roll.diagonal});
    const auto radicand = square(c)*bridge_absolute::half-bridge_absolute::one;
    const auto extent = sqrt({0,std::max<polar_interval::Integer>(0,radicand.hi)}).hi;
    Bounds correction{-extent,extent};
    if (p.lo>0) {
        const auto by_product = convert(box.omega)/p;
        correction = {std::max(correction.lo,by_product.lo),std::min(correction.hi,by_product.hi)};
        if (correction.lo>correction.hi) {
            slab_absolute::Cover empty;
            empty.proved = true;
            return empty;
        }
    }
    const slab_absolute::Orientation orientation{p,correction,convert(box.roll.x),convert(box.roll.y),
                                                  convert(box.normal.x),convert(box.normal.y)};
    return slab_absolute::certify(orientation,target/10000,10*longitudinal_floor,44,false,4500,tail,true);
}

// A unit direction lies on the circle. Each refinement preserves all
// possibilities, including the common endpoints of adjacent boxes.
bool refine_circle(Interval& x, Interval& y) {
    const bool flip_y = y.hi <= 0;
    if (flip_y) y = neg(y);
    x = {std::max<Int>(x.lo,0),std::min<Int>(x.hi,scale)};
    y = {std::max<Int>(y.lo,0),std::min<Int>(y.hi,scale)};
    if (x.lo>x.hi || y.lo>y.hi) return false;
    const Int xmin = integer_sqrt(scale*scale-y.hi*y.hi);
    const Int xmax = integer_sqrt(scale*scale-y.lo*y.lo)+1;
    x = {std::max(x.lo,xmin),std::min(x.hi,xmax)};
    if (x.lo>x.hi) return false;
    const Int ymin = integer_sqrt(scale*scale-x.hi*x.hi);
    const Int ymax = integer_sqrt(scale*scale-x.lo*x.lo)+1;
    y = {std::max(y.lo,ymin),std::min(y.hi,ymax)};
    if (y.lo>y.hi) return false;
    if (flip_y) y = neg(y);
    return true;
}

bool lower_half(const Vertex& p) { return p.y<0 || (p.y==0 && p.x<0); }
Wide cross(const Vertex& a, const Vertex& b) { return Wide(a.x)*b.y-Wide(a.y)*b.x; }

Vertex intersection(HalfPlane a, HalfPlane b) {
    Int d = a.x*b.y-a.y*b.x;
    Int x = a.offset*b.y-a.y*b.offset;
    Int y = a.x*b.offset-a.offset*b.x;
    if (d<0) { d=-d; x=-x; y=-y; }
    return {x,y,d};
}

bool satisfies(Vertex v, HalfPlane p) {
    return Wide(p.x)*v.x+Wide(p.y)*v.y <= Wide(p.offset)*v.denominator;
}

Int area_contribution(Vertex a, Vertex b) {
    return ceil_div(scale*cross(a,b),Wide(8)*a.denominator*b.denominator);
}

// Work in coordinates twice as large as the centered material square.
// Enumerating feasible pair intersections gives all the polygon vertices.
Int polygon_area(const HalfPlane* planes, int count) {
    std::array<Vertex,max_planes*(max_planes-1)/2> boundary;
    int size = 0;
    for (int i=0;i<count;++i) {
        for (int j=i+1;j<count;++j) {
            const Vertex v = intersection(planes[i],planes[j]);
            if (v.denominator && std::all_of(planes,planes+count,[&](HalfPlane p) {
                    return satisfies(v,p);
                })) boundary[size++] = v;
        }
    }
    if (size<3) return 0;
    // The origin belongs to the polygon's interior. Order vertices by angle.
    std::sort(boundary.begin(),boundary.begin()+size,[](const Vertex& a,const Vertex& b) {
        if (lower_half(a)!=lower_half(b)) return lower_half(a)<lower_half(b);
        return cross(a,b)>0;
    });
    Int result = 0;
    for (int j=0;j<size;++j) {
        result += area_contribution(boundary[j],boundary[(j+1)%size]);
    }
    return std::min(scale,result);
}

// Clip the same square in cyclic order. Each edge remembers its supporting
// line, so new vertices use pair intersections and denominators stay bounded.
Int clipped_area(const HalfPlane* planes, int count) {
    struct Corner { Vertex vertex; int incoming; };
    std::array<Corner,64> buffer{{{{-1,-1,1},1},{{1,-1,1},3},
                                 {{1,1,1},0},{{-1,1,1},2}}};
    std::array<Corner,64> next;
    Corner* current = buffer.data();
    Corner* output = next.data();
    int size = 4;
    for (int cut=4;cut<count;++cut) {
        int used = 0;
        bool previous_inside = satisfies(current[size-1].vertex,planes[cut]);
        for (int i=0;i<size;++i) {
            const Corner corner = current[i];
            const bool inside = satisfies(corner.vertex,planes[cut]);
            if (inside != previous_inside) {
                const Vertex crossing = intersection(planes[corner.incoming],planes[cut]);
                if (!crossing.denominator) throw std::logic_error("parallel clipping crossing");
                output[used++] = {crossing, previous_inside ? corner.incoming : cut};
            }
            if (inside) output[used++] = corner;
            previous_inside = inside;
        }
        if (used<3) return 0;
        size = used;
        std::swap(current,output);
    }
    Int area = 0;
    for (int i=0;i<size;++i)
        area += area_contribution(current[i].vertex,current[(i+1)%size].vertex);
    return std::min(scale,area);
}

void add_strip(HalfPlane* planes, int& count, Interval x, Interval y, Int width) {
    Int a = floor_div(x.lo+x.hi,2), b = floor_div(y.lo+y.hi,2);
    Int error_x = std::max(a-x.lo,x.hi-a), error_y = std::max(b-y.lo,y.hi-b);
    Int outer = width+error_x+error_y;
    if (outer>=std::abs(a)+std::abs(b)) return;
    planes[count++] = {a,b,outer};
    planes[count++] = {-a,-b,outer};
}

// Probability of a band in the reference projection of the unit square.
// The band endpoints are twice the coefficient scale.
Int projection_mass(Int left, Int right, Int a, Int b) {
    if (a < b) std::swap(a,b);
    if (!b) return ceil_div(Wide(scale)*(right-left),2*a);
    auto cdf_numerator = [=](Int x) {
        auto sq = [](Int z) { return Wide(std::max<Int>(z,0))*std::max<Int>(z,0); };
        return sq(x+a+b)-sq(x+a-b)-sq(x-a+b)+sq(x-a-b);
    };
    return ceil_div(scale*(cdf_numerator(right)-cdf_numerator(left)),Wide(8)*a*b);
}

// Integrate the positive diamond width in the first projection coordinate.
// Width values have scale 2*scale^2. The determinant lower bound has scale.
Int diamond_integral(Int left, Int right, Int offset_lo, Int offset_hi,
                     Int windows, Int u, Int p, Int determinant) {
    const Int center = 2*windows;
    std::array<Int,4> points{left, std::clamp(center-offset_hi,left,right),
                             std::clamp(center-offset_lo,left,right), right};
    auto width = [=](Int x) {
        const Int distance = std::max({Int(0),x+offset_lo-center,center-x-offset_hi});
        return 2*scale*scale+p*(center-4*u-distance);
    };
    Int result = 0;
    const Wide denom = Wide(8)*scale*determinant;
    for (int i=0;i<3;++i) {
        const Int count = points[i+1]-points[i];
        Int low=width(points[i]), high=width(points[i+1]);
        if (low>high) std::swap(low,high);
        if (high<=0 || !count) continue;
        if (low>=0) result += ceil_div(Wide(count)*(low+high),denom);
        else result += ceil_div(Wide(count)*high*high,denom*(high-low));
    }
    return result;
}

// Integrate the smaller of the square chord density and the available
// diamond width. The breakpoints below are exact in the doubled coordinate.
Int joint_projection_mass(Int left, Int right, Int a, Int b,
                          Int offset_lo, Int offset_hi, Int windows,
                          Int level, Int pitch, Int determinant) {
    if (a < b) std::swap(a,b);
    const Int center = 2*windows;
    std::array<Int,6> points{left,right,std::clamp(b-a,left,right),
                             std::clamp(a-b,left,right),
                             std::clamp(center-offset_hi,left,right),
                             std::clamp(center-offset_lo,left,right)};
    std::sort(points.begin(),points.end());

    auto density = [=](Int x) {
        if (!b) return ceil_div(Wide(scale)*scale,a);
        const Int numerator = std::min(2*b,a+b-std::abs(x));
        return ceil_div(Wide(scale)*scale*numerator,Wide(2)*a*b);
    };
    auto width = [=](Int x) {
        const Int distance = std::max({Int(0),x+offset_lo-center,center-x-offset_hi});
        const Int value = 2*scale*scale+pitch*(center-4*level-distance);
        return ceil_div(std::max<Int>(0,value),2*determinant);
    };

    Int result = 0;
    Int f0 = density(left), g0 = width(left);
    for (std::size_t i=1;i<points.size();++i) {
        const Int length = points[i]-points[i-1];
        if (!length) continue;
        const Int f1 = density(points[i]), g1 = width(points[i]);
        Int twice_mean = std::min(f0,g0)+std::min(f1,g1);
        const Int low = f0-g0, high = f1-g1;
        if ((low<0 && high>0) || (low>0 && high<0)) {
            const Int x = std::abs(low), y = std::abs(high);
            twice_mean += ceil_div(Wide(x)*y,x+y);
        }
        result += ceil_div(Wide(length)*twice_mean,4*scale);
        f0 = f1;
        g0 = g1;
    }
    return result;
}

Int fixed_intercept_volume(const RollBox& roll, Interval p, Interval gx, Interval gy,
                           Int c, Int intercept, const std::vector<Layer>& layers,
                           const std::vector<Int>& centered, Int target, Int fineness) {
    const Interval gradient_length{2*scale,ceil_div(Wide(141422)*c,scale)};
    const Interval ax = multiply(gradient_length,roll.x), ay = multiply(gradient_length,roll.y);
    const Int x = floor_div(ax.lo+ax.hi,2), y = floor_div(ay.lo+ay.hi,2);
    const Int error_twice = std::max(x-ax.lo,ax.hi-x) + std::max(y-ay.lo,ay.hi-y);
    auto product = [](Int a, Interval b) {
        return Interval{std::min(a*b.lo,a*b.hi),std::max(a*b.lo,a*b.hi)};
    };
    const Int determinant = min_magnitude(add(product(x,gy),neg(product(y,gx))))/scale;
    const Int width_sum = std::abs(x)+std::abs(y);
    if (!width_sum) return target;
    const Int threshold = target/scale;
    const Int radius = ceil_div(magnitude(ax)+magnitude(ay),2);
    const Int intercept_lo = radius<=threshold ? threshold : threshold-radius;
    if (intercept<intercept_lo) return 0;

    std::vector<Interval> pending{{intercept_lo,intercept}};
    Int worst = 0;
    while (!pending.empty()) {
        const auto bin = pending.back();
        pending.pop_back();
        const Int low_offset=2*bin.lo-error_twice, high_offset=2*bin.hi+error_twice;
        Int total = 0;
        for (std::size_t i=0;i<layers.size();++i) {
            const auto layer = layers[i];
            if (!centered[i]) continue;
            const Int lo = std::max(-width_sum,2*layer.height-high_offset);
            const Int hi = std::min(width_sum,2*layer.span-low_offset);
            if (hi<=lo) continue;
            Int area = std::min(centered[i],projection_mass(lo,hi,std::abs(x),std::abs(y)));
            if (determinant>0 && layer.height>=c && area) {
                area = std::min(area,diamond_integral(lo,hi,low_offset,high_offset,
                                                      2*c,layer.height,p.lo,determinant));
                area = std::min(area,joint_projection_mass(lo,hi,std::abs(x),std::abs(y),
                                                          low_offset,high_offset,2*c,
                                                          layer.height,p.lo,determinant));
            }
            total += layer.weight*area;
            if (total>=target) break;
        }
        if (total<target) {
            worst=std::max(worst,total);
        } else {
            if (bin.hi-bin.lo <= 4*fineness) return target;
            const Int middle=(bin.lo+bin.hi)/2;
            pending.push_back({bin.lo,middle});
            pending.push_back({middle,bin.hi});
        }
    }
    return worst;
}

Int volume_cap(const RollBox& roll, NormalBox normal, Interval p, Interval omega,
               const std::vector<Layer>& layers, Int target, bool bisector, bool tight,
               Int longitudinal_floor, bool cyclic, bool marked_slab,
               Int offset_fineness=0, Int extra_pitch=0,
               ExtraSlab extra_slab=ExtraSlab::marked_sweep,
               const BoundaryTilt* boundary=nullptr,
               std::vector<Int>* profile=nullptr) {
    if (profile) profile->assign(layers.size(),0);
    Int k_lo = integer_sqrt(scale*scale-p.hi*p.hi);
    Int k_hi = integer_sqrt(scale*scale-p.lo*p.lo)+1;
    Interval bx = multiply({k_lo,k_hi},normal.x), by = multiply({k_lo,k_hi},normal.y);
    Int omega_lo = min_magnitude(omega), omega_hi = magnitude(omega);
    Interval gamma{integer_sqrt(p.lo*p.lo+omega_lo*omega_lo),
                   integer_sqrt(p.hi*p.hi+omega_hi*omega_hi)+1};
    Interval gx = add(bx,multiply(omega,neg(roll.y)));
    Interval gy = add(by,multiply(omega,roll.x));
    Interval dx = multiply(gamma,roll.x), dy = multiply(gamma,roll.y);
    Interval xp = add(gx,dx), yp = add(gy,dy), xm = add(gx,neg(dx)), ym = add(gy,neg(dy));
    Int smallest = std::min({xp.lo,yp.lo,xm.lo,ym.lo});
    Int squared = 2*(magnitude(gx)*magnitude(gx)+magnitude(gy)*magnitude(gy)+gamma.hi*gamma.hi);
    Int c = roll.diagonal;
    if (tight && p.lo > 0) {
        // At the diagonal c = sqrt(2)*sqrt(1+(omega/p)^2).
        Int conditional = ceil_div(
            (integer_sqrt(2*(p.lo*p.lo+omega_hi*omega_hi))+1)*scale, p.lo);
        c = std::min(c,conditional);
    }
    Int intercept = std::min(3*c,2*c+ceil_div(c*(magnitude(roll.x)+magnitude(roll.y)),141421));
    const Int hx = magnitude(roll.x), hy = magnitude(roll.y);
    // The following products are still scaled by scale^2.
    const Int p_intercept = std::min(3*c*p.hi,2*c*p.hi+gamma.hi*(hx+hy));
    const Int p_span = p_intercept + std::max(gamma.hi*hx,omega_hi*hy)
                                   + std::max(gamma.hi*hy,omega_hi*hx);
    const Int p_corner = p_intercept + gamma.hi*(hx+hy);
    const Int envelope_window = longitudinal_floor ? ceil_div(Wide(141422)*scale,longitudinal_floor) : 0;
    // Each pair is a Pythagorean direction (cosine, sine, denominator).
    // The two branches enter the marked quadrant from its two axes.
    constexpr std::array<std::array<Int,3>,7> directions{{
        {60,11,61},{24,7,25},{35,12,37},{12,5,13},{15,8,17},{4,3,5},{21,20,29}}};
    constexpr std::array<std::array<Int,3>,4> transition_directions{{
        {253,204,325},{55,48,73},{72,65,97},{21,20,29}}};
    struct GatedDirection { std::array<Int,3> normal; Int pitch_floor; };
    constexpr std::array<GatedDirection,4> gated_directions{{
        {{697,696,985},5000},{{7809,7760,11009},4000},
        {{10528,10335,14753},2000},{{572,555,797},0}}};
    const bool first_sector_crossing = extra_slab==ExtraSlab::first_crossing;
    const bool orthogonal_pair = extra_slab==ExtraSlab::orthogonal_pair;
    const bool half_transition = extra_slab==ExtraSlab::half_transition;
    const bool gated_transition = extra_slab==ExtraSlab::gated_transition;
    const bool sector_transition = extra_slab==ExtraSlab::sector_transition || half_transition || gated_transition;
    const NormalBox swept_normal = first_sector_crossing ? normal : NormalBox{neg(roll.y),roll.x};
    const Int minor = std::min(min_magnitude(swept_normal.x),min_magnitude(swept_normal.y));
    const int direction_count = extra_pitch && !orthogonal_pair && !sector_transition
        ? static_cast<int>(std::count_if(directions.begin(),directions.end(),
            [&](auto d) { return minor*d[2]>=scale*d[1]; })) : 0;
    const int branches = direction_count && !first_sector_crossing ? 2 : 1;
    const bool swept = direction_count || sector_transition;
    const Int sweep_k = swept ? integer_sqrt(scale*scale-extra_pitch*extra_pitch) : scale;
    const Int orthogonal_k = orthogonal_pair ? integer_sqrt(
        scale*scale-p.hi*p.hi-extra_pitch*extra_pitch) : scale;
    const Int marked_pitch = swept || orthogonal_pair ? std::min(extra_pitch,1+integer_sqrt(ceil_div(
        Wide(scale)*scale*std::max<Int>(0,c*c-2*scale*scale),c*c))) : 0;
    const Int sweep_sign = sector_transition || (swept_normal.x.hi<0)==(swept_normal.y.hi<0) ? 1 : -1;
    Interval boundary_x{}, boundary_y{}, lateral_pitch{};
    Int wing_allowance = 0;
    if (boundary) {
        const Interval d = boundary->lateral;
        lateral_pitch = {min_magnitude(d),magnitude(d)};
        constexpr Int minimum_vertical = 86000;
        const Int upper_square = scale*scale-p.lo*p.lo-lateral_pitch.lo*lateral_pitch.lo;
        if (upper_square<minimum_vertical*minimum_vertical) return 0;
        const Interval vertical{std::max(minimum_vertical,
            integer_sqrt(scale*scale-p.hi*p.hi-lateral_pitch.hi*lateral_pitch.hi)),
            integer_sqrt(upper_square)+1};
        const Interval transverse{k_lo,k_hi};
        const Interval along = neg(multiply(d,divide_positive(p,transverse)));
        Interval across = divide_positive(vertical,transverse);
        if (boundary->transverse_sign<0) across = neg(across);
        const NormalBox world_x{add(multiply(along,normal.x),multiply(across,neg(normal.y))),
                                add(multiply(along,normal.y),multiply(across,normal.x))};
        const Interval height_along = neg(multiply(p,divide_positive(vertical,transverse)));
        const Interval height_across = divide_positive(
            boundary->transverse_sign<0 ? d : neg(d),transverse);
        const NormalBox world_y{
            add(multiply(height_along,normal.x),multiply(height_across,neg(normal.y))),
            add(multiply(height_along,normal.y),multiply(height_across,normal.x))};
        if (!wall_chord_possible(world_x,world_y,{bx,by},d,p,vertical)) return 0;
        const Int correction_limit = integer_sqrt(c*c/2-scale*scale)+1;
        Interval correction{-correction_limit,correction_limit};
        if (p.lo>0) {
            const Interval inferred = divide_positive(omega,p);
            correction = {std::max(correction.lo,inferred.lo),std::min(correction.hi,inferred.hi)};
            if (correction.lo>correction.hi) return 0;
        }
        const Interval center = multiply(d,correction);
        const Int a = magnitude(correction);
        const Int inverse = integer_sqrt(scale*scale+a*a)+1;
        const Interval edge = multiply(lateral_pitch,{scale,inverse});
        boundary_x = add(world_x.x,add(multiply(center,neg(roll.y)),multiply(edge,roll.x)));
        boundary_y = add(world_x.y,add(multiply(center,roll.x),multiply(edge,roll.y)));
        wing_allowance = ceil_div(scale*scale,vertical.lo);
    }
    std::array<std::vector<Int>,2> centered;
    if (offset_fineness)
        for (int branch=0;branch<branches;++branch) centered[branch].resize(layers.size());
    std::array<Int,2> totals{};
    for (std::size_t i=0;i<layers.size();++i) {
        const auto [u,weight,prior,diagonal,span] = layers[i];
        if (u>=2*c || u*p.lo>=scale*scale || !prior) continue;
        const Int measured_width = span ? slab_width(p,span-2*u) : scale;
        if (span && (span<=u || measured_width<=0)) continue;
        Int horizontal = slab_width(p,std::min(6*scale,4*c)-2*u);
        if (tight) horizontal = std::min(horizontal,scale+ceil_div(p_span-2*u*p.lo,scale));
        if (horizontal<=0) continue;
        Int cap = prior;
        if (bisector) {
            Int removed = std::max<Int>(0,2*bx.lo-horizontal);
            cap = std::min(cap,scale-floor_div(removed*removed*scale,4*bx.lo*bx.lo));
        }
        Int deficit = std::max<Int>(0,std::min(smallest,gx.lo+gy.lo-slab_width(p,intercept-2*u)));
        cap = std::min(cap,scale-floor_div(deficit*deficit*scale,squared));
        std::array<Int,2> caps{cap,cap};
        if (cap && (!bisector || u>=c)) {
            HalfPlane planes[max_planes]{{1,0,1},{-1,0,1},{0,1,1},{0,-1,1}};
            int count = 4;
            add_strip(planes,count,bx,by,horizontal);
            if (span) add_strip(planes,count,gx,gy,measured_width);
            if (tight) {
                Int corner_width = scale+ceil_div(p_corner-2*u*p.lo,scale);
                if (corner_width<=0) continue;
                for (int sx : {-1,1}) for (int sy : {-1,1}) {
                    add_strip(planes,count,add(gx,sx>0?dx:neg(dx)),
                              add(gy,sy>0?dy:neg(dy)),corner_width);
                }
            }
            if (u>=c) {
                Int width = slab_width(p,2*c-2*u);
                if (width<=0 || diagonal<=0) continue;
                add_strip(planes,count,xp,yp,width);
                add_strip(planes,count,xm,ym,width);
                if (marked_slab) add_strip(planes,count,neg(roll.y),roll.x,scale);
                if (boundary && u>wing_allowance) {
                    const Int companion = slab_width(lateral_pitch,2*c+wing_allowance-2*u);
                    if (companion<=0) continue;
                    add_strip(planes,count,boundary_x,boundary_y,companion);
                }
                if (orthogonal_pair) {
                    const Int slope = 2*c+marked_pitch-2*u;
                    const Int primary = ceil_div(Wide(scale)*scale
                        + Wide(slope)*(slope<0?p.lo:p.hi),k_lo);
                    const Int companion = std::max(scale,ceil_div(Wide(scale)*
                        (Wide(scale)*scale-Wide(p.lo)*p.lo+Wide(extra_pitch)*(p.hi+slope)),
                        Wide(k_lo)*orthogonal_k));
                    if (primary<=0) continue;
                    add_strip(planes,count,normal.x,normal.y,primary);
                    add_strip(planes,count,neg(normal.y),normal.x,companion);
                }
                const Int diagonal_width = span ? std::min(diagonal,ceil_div(span-u,2)) : diagonal;
                if (diagonal_width<scale) add_strip(planes,count,roll.x,roll.y,diagonal_width);
                if (longitudinal_floor) {
                    const Int m = floor_div(Wide(u)*longitudinal_floor,2*scale);
                    // Lower secant slopes for the complete longitudinal envelope.
                    constexpr std::array<std::pair<Int,Int>,6> slopes{{
                        {110000,40000},{115000,75000},{120000,100000},
                        {125000,150000},{130000,250000},{135000,500000}}};
                    Int gain = 0;
                    for (const auto& [level,slope] : slopes)
                        if (m >= level) gain = slope;
                    if (gain) {
                        const Int slope = c+envelope_window-2*u
                            +ceil_div(Wide(2)*gain*(c+envelope_window-u),scale);
                        const Int end_width = slab_width(p,slope);
                        if (end_width<=0) continue;
                        const Interval factor{scale+2*gain,scale+2*gain};
                        const Interval ex = multiply(factor,dx), ey = multiply(factor,dy);
                        add_strip(planes,count,add(gx,ex),add(gy,ey),end_width);
                        add_strip(planes,count,add(gx,neg(ex)),add(gy,neg(ey)),end_width);
                    }
                }
            }
            const auto clip = [&](int size) {
                return cyclic ? clipped_area(planes,size) : polygon_area(planes,size);
            };
            if (swept && u>=c) {
                const Int width = std::max(scale,ceil_div(
                    Wide(scale)*scale+Wide(extra_pitch)*(2*c+marked_pitch-2*u),sweep_k));
                for (int branch=0;branch<branches;++branch) {
                    int size = count;
                    const auto add_direction = [&](const auto& direction, bool exchange, Int slab_width) {
                        const auto [a,b,d] = direction;
                        const Int x = scale*(exchange ? b : a);
                        const Int y = scale*sweep_sign*(exchange ? a : b);
                        planes[size++] = {x,y,d*slab_width};
                        planes[size++] = {-x,-y,d*slab_width};
                    };
                    if (gated_transition) {
                        const Int slope = 2*c+marked_pitch-2*u;
                        const Int far_width = ceil_div(Wide(scale)*scale+Wide(extra_pitch)*slope,sweep_k);
                        for (const auto& direction : gated_directions) {
                            const Int pitch = direction.pitch_floor;
                            const Int k = integer_sqrt(scale*scale-pitch*pitch);
                            const Int near_width = ceil_div(Wide(scale)*scale+Wide(pitch)*slope,k);
                            const Int gated_width = std::max(far_width,near_width);
                            const auto [a,b,d] = direction.normal;
                            const Interval x{scale*a/d,ceil_div(Wide(scale)*a,d)};
                            const Interval y{scale*b/d,ceil_div(Wide(scale)*b,d)};
                            add_strip(planes,size,x,y,gated_width);
                            if (pitch) add_strip(planes,size,y,x,gated_width);
                        }
                    } else if (sector_transition) {
                        for (const auto& direction : transition_directions) {
                            add_direction(direction,false,width);
                            if (!half_transition) add_direction(direction,true,width);
                        }
                    } else {
                        for (int j=0;j<direction_count;++j)
                            add_direction(directions[j],branch!=0,width);
                    }
                    caps[branch] = std::min(cap,clip(size));
                }
            } else if (count>4) {
                caps.fill(std::min(cap,clip(count)));
            }
        }
        for (int branch=0;branch<branches;++branch) {
            if (offset_fineness) centered[branch][i]=caps[branch];
            totals[branch] += weight*caps[branch];
            if (!offset_fineness && !profile && totals[branch]>=target) return totals[branch];
        }
        if (profile) (*profile)[i] = branches==1 ? caps[0] : std::max(caps[0],caps[1]);
    }
    if (offset_fineness)
        for (int branch=0;branch<branches;++branch)
            if (totals[branch]>=target)
                totals[branch] = fixed_intercept_volume(roll,p,gx,gy,c,intercept,layers,
                                                        centered[branch],target,offset_fineness);
    return std::max(totals[0],totals[1]);
}

// Compare the two diagonal span bands and the slabs at those same poses.
std::vector<Int> crossed_centered_caps(NormalBox first, NormalBox second, Int window,
                                       const std::vector<Layer>& layers) {
    std::vector<Int> areas;
    for (const auto& l:layers) {
        Int cap = l.prior;
        if (l.height>=window && cap) {
            if (l.span<l.height) {
                areas.push_back(0);
                continue;
            }
            HalfPlane planes[16]{{1,0,1},{-1,0,1},{0,1,1},{0,-1,1}};
            int count = 4;
            const Int width = ceil_div(l.span-l.height,2);
            add_strip(planes,count,first.x,first.y,width);
            add_strip(planes,count,second.x,second.y,width);
            add_strip(planes,count,neg(first.y),first.x,scale);
            add_strip(planes,count,neg(second.y),second.x,scale);
            if (count>4) cap=std::min(cap,clipped_area(planes,count));
        }
        areas.push_back(cap);
    }
    return areas;
}

void add_affine_band(HalfPlane* planes, int& count, NormalBox normal, Interval offset,
                     Int lower, Int upper) {
    const Int a = floor_div(normal.x.lo+normal.x.hi,2);
    const Int b = floor_div(normal.y.lo+normal.y.hi,2);
    const Int error = std::max(a-normal.x.lo,normal.x.hi-a)
                    + std::max(b-normal.y.lo,normal.y.hi-b);
    const Int high = 2*(upper-offset.lo)+error, low = 2*(offset.hi-lower)+error;
    const Int peak = std::abs(a)+std::abs(b);
    if (high<peak) planes[count++]={a,b,high};
    if (low<peak) planes[count++]={-a,-b,low};
}

struct InterceptBox { Interval first, second; };

Int crossed_absolute_cap(NormalBox a, NormalBox b, const std::vector<Layer>& layers,
                         const std::vector<Int>& centered, Int window, Int target,
                         Int gradient_limit) {
    a = {multiply(a.x,{2*scale,gradient_limit}),multiply(a.y,{2*scale,gradient_limit})};
    b = {multiply(b.x,{2*scale,gradient_limit}),multiply(b.y,{2*scale,gradient_limit})};
    const NormalBox difference{add(a.x,neg(b.x)),add(a.y,neg(b.y))};
    const Interval initial{target/scale,3*window};
    std::vector<InterceptBox> pending{{initial,initial}};
    Int worst = 0;
    while (!pending.empty()) {
        InterceptBox box = pending.back();
        pending.pop_back();
        const Interval offset = add(box.first,neg(box.second));
        Int total = 0;
        for (std::size_t i=0;i<layers.size();++i) {
            const auto& layer = layers[i];
            Int cap = centered[i];
            if (!cap) continue;
            HalfPlane planes[12]{{1,0,1},{-1,0,1},{0,1,1},{0,-1,1}};
            int count = 4;
            add_affine_band(planes,count,a,box.first,layer.height,layer.span);
            add_affine_band(planes,count,b,box.second,layer.height,layer.span);
            if (layer.height>=window) {
                const Int width = 2*window-layer.height;
                if (width<0) continue;
                add_affine_band(planes,count,difference,offset,-width,width);
            }
            if (count>4) cap=std::min(cap,clipped_area(planes,count));
            total+=layer.weight*cap;
            if (total>=target) break;
        }
        if (total<target) {
            worst=std::max(worst,total);
            continue;
        }
        Interval& split=box.first.hi-box.first.lo>=box.second.hi-box.second.lo ? box.first
                                                                            : box.second;
        const Interval original=split;
        if (original.hi-original.lo<=50) return target;
        const Int middle=(original.lo+original.hi)/2;
        split.hi=middle;
        pending.push_back(box);
        split={middle,original.hi};
        pending.push_back(box);
    }
    return worst;
}

int crossed_diagonals(bool absolute, bool exclude_axes = false) {
    Int window, normal_count, layer_count;
    if (!(std::cin>>window>>normal_count>>layer_count) || window<scale || window>2*scale
        || normal_count<1 || normal_count>4000 || layer_count<1 || layer_count>4000) return 1;
    Int target = 0, gradient_limit = 0;
    if (absolute && (!(std::cin>>target>>gradient_limit) || target<=window*scale
                     || target>3*window*scale || gradient_limit<2*scale
                     || gradient_limit>3*scale)) return 1;
    Int axis_cap = 0;
    if (exclude_axes) {
        const Wide square_window = Wide(window)*window*1000000;
        if (target>=23300000000LL && square_window<=Wide(2032768)*scale*scale)
            axis_cap = 23279650000LL;
        else if (target>=23000000000LL && square_window<=Wide(2020402)*scale*scale)
            axis_cap = 22997900000LL;
        else return 1;
    }
    std::vector<NormalBox> normals(normal_count);
    for (auto& n:normals) {
        if (!(std::cin>>n.x.lo>>n.x.hi>>n.y.lo>>n.y.hi)
            || n.x.lo<0 || n.x.lo>n.x.hi || n.x.hi>scale+1
            || n.y.lo<-scale-1 || n.y.lo>n.y.hi || n.y.hi>scale+1) return 1;
    }
    std::vector<Layer> layers(layer_count);
    for (auto& l:layers) {
        if (!(std::cin>>l.height>>l.weight>>l.prior>>l.span) || l.height<0
            || l.height>4*scale || l.weight<=0 || l.weight>scale
            || l.prior<0 || l.prior>scale || l.span<0 || l.span>8*scale) return 1;
    }

    const auto near_axis = [](NormalBox direction) {
        const Int main = min_magnitude(direction.x);
        return magnitude(direction.y)<=1500 || Wide(main)*main+1500LL*1500LL>=Wide(scale)*scale;
    };
    Int largest = 0, prior = 0, axis_pairs = 0;
    if (exclude_axes) for (const Layer& row : layers) prior += row.weight*row.prior;
    for (const auto& first:normals) {
        for (const auto& second:normals) {
            if (exclude_axes && near_axis(first) && near_axis(second)) {
                largest = std::max(largest,std::min(prior,axis_cap));
                ++axis_pairs;
                continue;
            }
            for (int sign : {1,-1}) {
                if (!absolute && sign<0) break;
                const NormalBox b{second.y,sign>0 ? second.x : neg(second.x)};
                const auto areas=crossed_centered_caps(first,b,window,layers);
                Int total=0;
                for (std::size_t i=0;i<layers.size();++i) total+=layers[i].weight*areas[i];
                if (absolute && total>=target) {
                    total=crossed_absolute_cap(first,b,layers,areas,window,target,gradient_limit);
                    if (total>=target) {
                        if (exclude_axes) {
                            std::clog << "Crossed direction box remains";
                            for (Interval r : {first.x,first.y,b.x,b.y})
                                std::clog << " [" << r.lo << ',' << r.hi << ']';
                            std::clog << '\n';
                        }
                        return 2;
                    }
                }
                largest=std::max(largest,total);
            }
        }
    }
    if (exclude_axes) std::clog << axis_pairs << " pairs by the near-axis proof.\n";
    std::cout<<largest<<'\n';
    return 0;
}

int main(int argc, char** argv) {
    if (argc==2 && std::string(argv[1])=="--crossed-diagonals") return crossed_diagonals(false);
    if (argc==2 && std::string(argv[1])=="--crossed-windows") return crossed_diagonals(true);
    if (argc==2 && std::string(argv[1])=="--crossed-near-axis") return crossed_diagonals(true,true);
    bool tight = false, adaptive = false, cyclic = false, slab_offsets = false, marked_slab = false;
    bool progressive = false, wider_parallel = false, absolute_slabs = false, span_strips = false;
    bool near_axis = false, one_wing_boundary = false, early_boundary_check = false;
    Int longitudinal_floor = 0, sweep_pitch = 0;
    ExtraSlab extra_slab = ExtraSlab::marked_sweep;
    for (int i=1; i<argc; ++i) {
        const std::string flag = argv[i];
        if (flag == "--tight") tight = true;
        else if (flag == "--adaptive") adaptive = true;
        else if (flag == "--cyclic-clipping") cyclic = true;
        else if (flag == "--slab-offsets") slab_offsets = true;
        else if (flag == "--marked-slab") marked_slab = true;
        else if (flag == "--progressive-layers") progressive = true;
        else if (flag == "--wider-parallel-exclusion") wider_parallel = true;
        else if (flag == "--absolute-slab-fallback") absolute_slabs = true;
        else if (flag == "--paired-span-strips") span_strips = true;
        else if (flag == "--near-axis-exclusion") near_axis = true;
        else if (flag == "--one-wing-boundary") one_wing_boundary = true;
        else if (flag == "--early-boundary-check") early_boundary_check = true;
        else if (flag == "--first-slab-sector-crossing") extra_slab = ExtraSlab::first_crossing;
        else if (flag == "--orthogonal-slab-pair") extra_slab = ExtraSlab::orthogonal_pair;
        else if (flag == "--slab-sector-transition") extra_slab = ExtraSlab::sector_transition;
        else if (flag == "--slab-half-transition") extra_slab = ExtraSlab::half_transition;
        else if (flag == "--slab-gated-transition") extra_slab = ExtraSlab::gated_transition;
        else if (flag == "--swept-slab-strips" && i+1<argc) {
            sweep_pitch = std::stoll(argv[++i]);
            if (sweep_pitch<1 || sweep_pitch>16000) return 1;
        }
        else if (flag == "--longitudinal-floor" && i+1<argc) {
            longitudinal_floor = std::stoll(argv[++i]);
            if (longitudinal_floor < 9*scale/10 || longitudinal_floor > scale) return 1;
        }
        else return 1;
    }
    Int target, layer_count, roll_count, pitch_count, fineness, normal_count;
    if (!(std::cin>>target>>layer_count>>roll_count>>pitch_count>>fineness>>normal_count)) return 1;
    if (target<=0 || layer_count<1 || layer_count>4000 || roll_count<1 || roll_count>4000 ||
        pitch_count<1 || pitch_count>4000 || fineness<=0 || normal_count<0 || normal_count>4000) return 1;
    if (wider_parallel && (target<23600000000LL || longitudinal_floor<97600)) return 1;
    if (absolute_slabs && (target<18750000000LL || longitudinal_floor<97600 || !marked_slab)) return 1;
    if (near_axis && (target<=23507570000LL || longitudinal_floor<98700)) return 1;
    if (extra_slab!=ExtraSlab::marked_sweep && !sweep_pitch) return 1;
    if (early_boundary_check && !one_wing_boundary) return 1;
    bool bisector = normal_count==0;
    const bool asymmetric_transition = extra_slab==ExtraSlab::half_transition ||
                                       extra_slab==ExtraSlab::gated_transition;
    if ((extra_slab==ExtraSlab::sector_transition || asymmetric_transition) && !bisector) return 1;
    // The one-sided sweep fixes one of the two axes beside the bisector.
    const int roll_orders = bisector && !asymmetric_transition ? 1 : 2;
    std::vector<Layer> layers(layer_count);
    for (auto& s:layers) {
        if (!(std::cin>>s.height>>s.weight>>s.prior>>s.diagonal) || s.height<0 || s.height>4*scale ||
            s.weight<=0 || s.weight>scale || s.prior<0 || s.prior>scale ||
            s.diagonal<0 || s.diagonal>scale) return 1;
        if ((slab_offsets || span_strips) && (!(std::cin>>s.span) || s.span<0 || s.span>8*scale)) return 1;
    }
    std::vector<RollBox> rolls(roll_count);
    for (auto& r:rolls) {
        if (!(std::cin>>r.diagonal>>r.x.lo>>r.x.hi>>r.y.lo>>r.y.hi) ||
            r.diagonal<scale || r.diagonal>2*scale || r.x.lo<0 || r.x.lo>r.x.hi ||
            r.y.lo<0 || r.y.lo>r.y.hi || r.x.hi>2*scale || r.y.hi>2*scale) return 1;
    }
    std::vector<Interval> pitches(pitch_count);
    for (auto& p:pitches) {
        if (!(std::cin>>p.lo>>p.hi) || p.lo<0 || p.lo>p.hi || p.hi>41421) return 1;
    }
    std::vector<NormalBox> normals(normal_count);
    for (auto& n:normals) {
        if (!(std::cin>>n.x.lo>>n.x.hi>>n.y.lo>>n.y.hi) || n.x.lo<0 || n.x.lo>n.x.hi ||
            n.y.lo<0 || n.y.lo>n.y.hi || n.x.hi>scale+1 || n.y.hi>scale+1) return 1;
    }
    if (bisector) normals.push_back({{70710,70711},{70710,70711}});
    const auto coarse = progressive ? group_layers(layers,16) : std::vector<Layer>{};
    const auto middle_layers = progressive ? group_layers(layers,4) : std::vector<Layer>{};
    std::vector<bridge_absolute::TailGroup> absolute_tail;
    if (absolute_slabs) for (const Layer& row : group_layers(layers,4))
        absolute_tail.push_back({10*row.height,10*row.weight,ceil_div(Wide(10)*row.weight*row.prior,scale)});
    Int worst = 0, visited = 0, parallel_boxes = 0, absolute_boxes = 0, axis_boxes = 0;
    Int boundary_boxes = 0;
    for (auto p:pitches) {
        for (auto normal:normals) for (auto r:rolls) {
            for (int exchange=0;exchange<roll_orders;++exchange) for (int sign : {-1,1}) {
                RollBox direction = r;
                if (exchange) std::swap(direction.x,direction.y);
                if (sign<0) direction.y = neg(direction.y);
                Int error = ceil_div(p.hi*(integer_sqrt(r.diagonal*r.diagonal/2-scale*scale)+1),scale);
                std::vector<Box> pending{{direction,normal,p,{-error,error}}};
                while (!pending.empty()) {
                    Box box = pending.back();
                    pending.pop_back();
                    ++visited;
                    if (progressive && visited%131072==0)
                        std::clog << "Slab boxes " << visited << ", using parallel theorem "
                                  << parallel_boxes << ", using absolute slabs " << absolute_boxes
                                  << ", using near-axis theorem " << axis_boxes << '\n';
                    if (adaptive &&
                        (!refine_circle(box.roll.x,box.roll.y) ||
                         !refine_circle(box.normal.x,box.normal.y))) continue;
                    if (wider_parallel && covered_by_wider_parallel_slab(box)) {
                        ++parallel_boxes;
                        worst = std::max<Int>(worst,23599999443LL);
                        continue;
                    }
                    if (near_axis && covered_by_near_axis_strip(box)) {
                        ++axis_boxes;
                        worst = std::max<Int>(worst,23507570000LL);
                        continue;
                    }
                    const auto bound_layers = [&](const std::vector<Layer>& group) {
                        return volume_cap(box.roll,box.normal,box.p,box.omega,
                                          group,target,bisector,tight,longitudinal_floor,cyclic,
                                          marked_slab,0,sweep_pitch,extra_slab);
                    };
                    Int bound = target;
                    if (progressive) {
                        bound = bound_layers(coarse);
                        if (bound>=target) bound = bound_layers(middle_layers);
                    }
                    if (bound>=target) bound = bound_layers(layers);
                    if (bound<target) {
                        worst = std::max(worst,bound);
                        continue;
                    }
                    Interval* widest = adaptive ? &box.p : &box.omega;
                    if (adaptive) {
                        for (Interval* axis : {&box.omega,&box.roll.x,&box.roll.y,
                                               &box.normal.x,&box.normal.y}) {
                            if (axis->hi-axis->lo>widest->hi-widest->lo) widest = axis;
                        }
                    }
                    const Interval interval = *widest;
                    const auto try_boundary = [&](const std::vector<Layer>& group,
                                                  Int resolution, Int offset) {
                        return cover_boundary_tilt([&](const BoundaryTilt& tilt) {
                            return volume_cap(box.roll,box.normal,box.p,box.omega,group,target,
                                              bisector,tight,longitudinal_floor,cyclic,marked_slab,
                                              offset,sweep_pitch,extra_slab,&tilt);
                        },target,resolution,boundary_boxes);
                    };
                    if (early_boundary_check && interval.hi-interval.lo>fineness) {
                        bound = try_boundary(progressive ? middle_layers : layers,1600,0);
                        if (bound<target) {
                            worst = std::max(worst,bound);
                            continue;
                        }
                    }
                    if (interval.hi-interval.lo<=fineness) {
                        if (slab_offsets)
                            bound = volume_cap(box.roll,box.normal,box.p,box.omega,layers,target,
                                               bisector,tight,longitudinal_floor,cyclic,marked_slab,
                                               fineness,sweep_pitch,extra_slab);
                        if (bound>=target && one_wing_boundary)
                            bound = try_boundary(layers,100,slab_offsets ? fineness : 0);
                        if (bound>=target && absolute_slabs) {
                            std::vector<bridge_absolute::TailGroup> refined_tail;
                            if (sweep_pitch) {
                                std::vector<Int> profile;
                                volume_cap(box.roll,box.normal,box.p,box.omega,layers,target,
                                           bisector,tight,longitudinal_floor,cyclic,marked_slab,
                                           0,sweep_pitch,extra_slab,nullptr,&profile);
                                for (std::size_t j=0;j<layers.size();j+=4) {
                                    Int weight=0;
                                    Wide prior=0;
                                    for (std::size_t k=j;k<std::min(j+4,layers.size());++k) {
                                        weight += layers[k].weight;
                                        prior += Wide(layers[k].weight)*profile[k];
                                    }
                                    refined_tail.push_back({10*layers[j].height,10*weight,
                                                            ceil_div(10*prior,scale)});
                                }
                            }
                            const auto cover = check_absolute_slabs(box,target,longitudinal_floor,
                                refined_tail.empty() ? absolute_tail : refined_tail);
                            if (cover.proved) {
                                ++absolute_boxes;
                                bound = 10000*cover.peak;
                            }
                        }
                        if (bound>=target) {
                            if (progressive) {
                                std::clog << "Surviving cap " << bound << ", window " << box.roll.diagonal;
                                for (Interval r : {box.p,box.roll.x,box.roll.y,box.normal.x,box.normal.y,box.omega})
                                    std::clog << " [" << r.lo << ',' << r.hi << ']';
                                std::clog<<'\n';
                            }
                            return 2;
                        }
                        worst = std::max(worst,bound);
                        continue;
                    }
                    const Int middle = (interval.lo+interval.hi)/2;
                    widest->hi = middle;
                    pending.push_back(box);
                    *widest = {middle,interval.hi};
                    pending.push_back(box);
                }
            }
        }
    }
    if (progressive)
        std::clog << "Covered " << visited << " slab boxes, using parallel theorem "
                  << parallel_boxes << ", using absolute slabs " << absolute_boxes
                  << ", using near-axis theorem " << axis_boxes
                  << ", first pitch range [" << pitches.front().lo << ',' << pitches.front().hi
                  << "], cap " << worst << '\n';
    if (one_wing_boundary)
        std::clog << "Companion strip used " << boundary_boxes << " signed lateral-tilt boxes.\n";
    std::cout<<worst<<'\n';
    return 0;
}
