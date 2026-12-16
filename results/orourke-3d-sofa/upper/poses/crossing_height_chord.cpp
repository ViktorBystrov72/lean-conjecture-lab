// Check the chord between actual height extrema in a first-crossing model.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string_view>
#include <utility>
#include <vector>

namespace {

using Integer = std::int64_t;
using Wide = __int128_t;
constexpr Integer scale = 100000;
constexpr Integer diameter_limit = 567000;
constexpr Integer target = 229999;

struct Interval { Integer lo, hi; };
using PointBox = std::array<Interval,3>;
using ContactBox = std::array<Interval,5>;

constexpr Interval point(Integer x) { return {x,x}; }

Integer down(Wide x, Wide denominator) {
    return x/denominator-(x%denominator<0);
}

Integer up(Wide x, Wide denominator) {
    return x/denominator+(x%denominator>0);
}

Interval rational(Integer numerator, Integer denominator) {
    return {down(Wide(numerator)*scale,denominator),up(Wide(numerator)*scale,denominator)};
}

Interval operator+(Interval a, Interval b) { return {a.lo+b.lo,a.hi+b.hi}; }
Interval operator-(Interval a, Interval b) { return {a.lo-b.hi,a.hi-b.lo}; }

Interval product(Interval a, Interval b) {
    const auto [lower,upper] = std::minmax({a.lo*b.lo,a.lo*b.hi,a.hi*b.lo,a.hi*b.hi});
    return {lower,upper};
}

Interval operator*(Interval a, Interval b) {
    const auto p = product(a,b);
    return {down(p.lo,scale),up(p.hi,scale)};
}

Interval quotient(Interval a, Interval positive) {
    const std::array<std::pair<Integer,Integer>,4> ends{{
        {a.lo,positive.lo},{a.lo,positive.hi},{a.hi,positive.lo},{a.hi,positive.hi}}};
    Interval result{down(Wide(a.lo)*scale,positive.lo),up(Wide(a.hi)*scale,positive.hi)};
    for (const auto& [x,y] : ends) {
        result.lo=std::min(result.lo,down(Wide(x)*scale,y));
        result.hi=std::max(result.hi,up(Wide(x)*scale,y));
    }
    return result;
}

Integer max_abs(Interval a) { return std::max(std::abs(a.lo),std::abs(a.hi)); }
Integer min_abs(Interval a) { return std::max<Integer>(0,std::max(a.lo,-a.hi)); }
Integer square(Integer x) { return x*x; }

Integer root_lower(Integer square_scaled) {
    Integer root = 0;
    for (Integer bit=1<<20; bit; bit>>=1)
        if (square(root+bit)<=square_scaled) root+=bit;
    return root;
}

struct Profile {
    Interval x_offset, speed, x_u, x_v;
    Interval z_offset, z_u_magnitude, z_v;
    Integer error, inclination_numerator, inclination_denominator;
};

const Profile first_profile{rational(91,250),rational(276,493),
    rational(187*565,205*493),rational(84*565,205*493),point(scale/2),
    rational(84,205),rational(187,205),scale/1000,493000-565,565000};

const Profile later_profile{rational(4792,10000),rational(553283,1000000),
    rational(8*9088,7*9137),rational(8*945,7*9137),rational(487,1000),
    rational(945,9137),rational(9088,9137),3*scale/125,874,1000};

PointBox world(const Profile& f, Interval u, Interval v, Interval height) {
    const Interval x = f.x_offset+(height-point(3*scale))*f.speed+u*f.x_u+v*f.x_v;
    const Interval z = f.z_offset-u*f.z_u_magnitude+v*f.z_v;
    return {x+Interval{-f.error,f.error},height,z+Interval{-f.error,f.error}};
}

PointBox difference(const PointBox& a, const PointBox& b) {
    return {a[0]-b[0],a[1]-b[1],a[2]-b[2]};
}

bool misses_corridor(const PointBox& p, bool core) {
    return (core && p[0].hi<0) || p[0].lo>scale || p[2].hi<0 || p[2].lo>scale;
}

void clip_horizontal(PointBox& p, bool core) {
    if (core) p[0].lo=std::max<Integer>(0,p[0].lo);
    p[0].hi=std::min(scale,p[0].hi);
    p[2].lo=std::max<Integer>(0,p[2].lo);
    p[2].hi=std::min(scale,p[2].hi);
}

bool restrict_coordinates(const Profile& f, Interval& u, Interval& v, Interval& y, bool core) {
    // The expanded horizontal walls give necessary bounds on individual
    // material coordinates and on height within the original grid cell.
    const Interval v_lower=quotient(point(-f.error)-f.z_offset+point(u.lo)*f.z_u_magnitude,f.z_v);
    const Interval v_upper=quotient(point(scale+f.error)-f.z_offset+point(u.hi)*f.z_u_magnitude,f.z_v);
    v.lo=std::max(v.lo,v_lower.lo);
    v.hi=std::min(v.hi,v_upper.hi);
    if (v.lo>v.hi) return false;
    const Interval u_lower=quotient(f.z_offset+point(v.lo)*f.z_v-point(scale+f.error),f.z_u_magnitude);
    const Interval u_upper=quotient(f.z_offset+point(v.hi)*f.z_v+point(f.error),f.z_u_magnitude);
    u.lo=std::max(u.lo,u_lower.lo);
    u.hi=std::min(u.hi,u_upper.hi);
    if (u.lo>u.hi) return false;
    const Interval base=f.x_offset+u*f.x_u+v*f.x_v;
    const Interval y_upper=point(3*scale)+quotient(point(scale+f.error-base.lo),f.speed);
    y.hi=std::min(y.hi,y_upper.hi);
    if (core) {
        const Interval y_lower=point(3*scale)+quotient(point(-f.error-base.hi),f.speed);
        y.lo=std::max(y.lo,y_lower.lo);
    }
    return y.lo<=y.hi;
}

struct Cell { PointBox physical; Integer transverse_area; };

struct Grid {
    std::vector<Cell> cells;

    Grid(const Profile& f, int transverse, int vertical) {
        for (int j=0; j<vertical; ++j)
            for (int u=0; u<transverse; ++u) for (int v=0; v<transverse; ++v) {
                Interval y{5*scale*j/vertical,5*scale*(j+1)/vertical};
                Interval a{scale*u/transverse-scale/2,scale*(u+1)/transverse-scale/2};
                Interval b{scale*v/transverse-scale/2,scale*(v+1)/transverse-scale/2};
                const bool core=y.lo>=scale;
                if (!restrict_coordinates(f,a,b,y,core)) continue;
                PointBox p=world(f,a,b,y);
                if (misses_corridor(p,core)) continue;
                clip_horizontal(p,core);
                cells.push_back({p,(a.hi-a.lo)*(b.hi-b.lo)});
            }
    }
};

struct EllipsoidBox {
    PointBox center, chord;
    Integer radius_squared, axial_squared, diameter_squared_upper;
    Integer diameter_lower, diameter_squared_lower;
};

bool inside_ellipsoid(const PointBox& p, const EllipsoidBox& e) {
    const PointBox d=difference(p,e.center);
    const Integer upper=square(max_abs(d[0]))+square(max_abs(d[1]))+square(max_abs(d[2]));
    if (upper<=e.radius_squared) return true;
    const Integer lower=square(min_abs(d[0]))+square(min_abs(d[1]))+square(min_abs(d[2]));
    if (lower>e.axial_squared) return false;
    const Interval dot=product(d[0],e.chord[0])+product(d[1],e.chord[1])+product(d[2],e.chord[2]);
    const Integer projection=min_abs(dot);
    return Wide(upper-e.radius_squared)*e.axial_squared*e.diameter_squared_upper
        <=Wide(e.axial_squared-e.radius_squared)*projection*projection;
}

bool inside_convex_profile(const PointBox& p, const EllipsoidBox& e) {
    if (e.diameter_lower<490000) return false;
    constexpr std::array<Integer,5> radii{96000,92500,82000,62000,27000};
    const PointBox d=difference(p,e.center);
    const Interval dot=product(d[0],e.chord[0])+product(d[1],e.chord[1])+product(d[2],e.chord[2]);
    // Four interpolating pieces on |z|<=1, with z=4 (d dot chord)/D^2.
    const Integer position=16*max_abs(dot), denominator=e.diameter_squared_lower;
    if (position>4*denominator) return false;
    const Integer segment=std::min<Integer>(3,position/denominator);
    const Integer remainder=position-segment*denominator;
    const Integer reference=down(Wide(denominator-remainder)*radii[segment]
                                +Wide(remainder)*radii[segment+1],denominator);
    const Integer radius=down(Wide(reference+scale)*e.diameter_lower,490000)-scale;
    const Integer upper=square(max_abs(d[0]))+square(max_abs(d[1]))+square(max_abs(d[2]));
    return Wide(upper-square(radius))*e.diameter_squared_upper<=Wide(min_abs(dot))*min_abs(dot);
}

bool all_corners_inside(const PointBox& p, const EllipsoidBox& e) {
    for (int corner=0; corner<8; ++corner) {
        PointBox vertex{};
        for (int i=0; i<3; ++i) vertex[i]=point((corner>>i)&1 ? p[i].hi : p[i].lo);
        if (!inside_ellipsoid(vertex,e) && !inside_convex_profile(vertex,e)) return false;
    }
    return true;
}

bool exclude(const Profile& f, const ContactBox& box, const Grid& grid, Integer& cap, bool vertices) {
    auto [left_u,left_v,low,right_u,right_v]=box;
    Interval high{499900,5*scale};
    if (!restrict_coordinates(f,left_u,left_v,low,false)
        || !restrict_coordinates(f,right_u,right_v,high,true)) return true;
    auto bottom=world(f,left_u,left_v,low);
    auto top=world(f,right_u,right_v,high);
    if (misses_corridor(bottom,false) || misses_corridor(top,true)) return true;
    clip_horizontal(bottom,false);
    clip_horizontal(top,true);
    const PointBox chord=difference(top,bottom);
    const Integer height_gap=min_abs(chord[1]);
    // Orthogonal projection to the entrance tube bounds the chord component
    // along its horizontal tilt. Both model intervals have k at most 0.876.
    const Integer horizontal_gap=std::max<Integer>(0,down(Wide(482)*height_gap-1415*scale,876));
    const Integer diameter_squared_lower=square(height_gap)+
        std::max(square(min_abs(chord[0]))+square(min_abs(chord[2])),square(horizontal_gap));
    if (diameter_squared_lower>square(diameter_limit)) return true;
    const Integer diameter_squared_upper=std::min(square(diameter_limit),square(max_abs(chord[0]))
                                        +square(max_abs(chord[1]))+square(max_abs(chord[2])));
    const Integer diameter=root_lower(diameter_squared_lower);
    const bool long_chord=diameter>=490000;
    const Integer padding=(long_chord ? down(Wide(10)*diameter,49)
                                     : down(Wide(1000)*diameter,3999))-scale;
    const Integer axial=(long_chord ? diameter/4 : down(Wide(3)*diameter,16))+padding;
    const Integer radius=(long_chord ? down(Wide(19)*diameter,100) : diameter/8)+padding;
    PointBox center{};
    for (int i=0; i<3; ++i) center[i]={down(bottom[i].lo+top[i].lo,2),up(bottom[i].hi+top[i].hi,2)};
    const EllipsoidBox ellipsoid{center,chord,square(radius),square(axial),diameter_squared_upper,
                                diameter,diameter_squared_lower};

    Integer volume=0;
    for (const auto& cell : grid.cells) {
        const PointBox& p=cell.physical;
        const Integer height=std::min(p[1].hi,high.hi)-std::max(p[1].lo,low.lo);
        if (height<=0) continue;
        if (inside_ellipsoid(p,ellipsoid) || inside_convex_profile(p,ellipsoid)) continue;
        if (vertices && all_corners_inside(p,ellipsoid)) continue;
        volume+=height*cell.transverse_area;
    }
    const Wide denominator=Wide(scale)*scale*f.inclination_numerator;
    const Wide numerator=Wide(volume)*f.inclination_denominator;
    cap=up(numerator,denominator);
    return numerator<Wide(target)*denominator;
}

bool prove(const Profile& f, bool alternate) {
    const Grid coarse(f,alternate?25:20,alternate?50:40), fine(f,alternate?50:40,alternate?100:80);
    const Grid finest(f,alternate?100:80,100);
    std::vector<ContactBox> pending{{{{-scale/2,scale/2},{-scale/2,scale/2},{0,scale},
                                      {-scale/2,scale/2},{-scale/2,scale/2}}}};
    const std::array<Integer,5> weights{100,100,160,100,100};
    Integer seen=0, leaves=0, peak=0;
    while (!pending.empty()) {
        ContactBox box=pending.back();
        pending.pop_back();
        ++seen;
        int axis=0;
        for (int i=1; i<5; ++i)
            if (weights[i]*(box[i].hi-box[i].lo)>weights[axis]*(box[axis].hi-box[axis].lo)) axis=i;
        const Interval split=box[axis];
        const Integer width=split.hi-split.lo;
        Integer cap=0;
        if (exclude(f,box,coarse,cap,false) ||
            ((cap<245000 || width<scale/12) && exclude(f,box,fine,cap,true)) ||
            ((cap<234000 || width<scale/70) && exclude(f,box,finest,cap,true))) {
            ++leaves;
            peak=std::max(peak,cap);
            continue;
        }
        if (width<20 || seen>180000) {
            std::cerr<<"Unresolved contact box after "<<seen<<" nodes, cap "<<cap<<'/'<<scale<<".\n";
            for (Interval x : box) std::cerr<<x.lo<<','<<x.hi<<' ';
            std::cerr<<'\n';
            return false;
        }
        const Integer middle=(split.lo+split.hi)/2;
        box[axis].hi=middle;
        pending.push_back(box);
        box[axis]={middle,split.hi};
        pending.push_back(box);
    }
    std::cout<<seen<<" contact boxes, "<<leaves<<" terminal boxes, volume <= "<<peak<<'/'<<scale<<".\n";
    return true;
}

}  // namespace

int main(int argc, char** argv) {
    bool alternate=false, later=false;
    for (int i=1; i<argc; ++i) {
        const std::string_view option(argv[i]);
        if (option=="--alternate") alternate=true;
        else if (option=="--seven-eighths") later=true;
        else return 1;
    }
    return prove(later?later_profile:first_profile,alternate) ? 0 : 2;
}
