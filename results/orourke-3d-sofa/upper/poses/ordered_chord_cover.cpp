// Outward cover for the reference two-mark neighborhood with arbitrary spans.
#include <array>
#include <iostream>
#include <string>
#include <vector>

#include "bridge_absolute.hpp"

namespace {
using namespace polar_interval;
using bridge_absolute::Linear;
using bridge_absolute::Pieces;
using bridge_absolute::Row;
using bridge_absolute::Segment;
using bridge_absolute::clip;
using bridge_absolute::magnitude;
using bridge_absolute::outward;
using bridge_absolute::reverse;

constexpr Bounds zero{0,0}, one{scale,scale}, half{scale/2,scale/2};
constexpr Bounds square_side{-scale/2,scale/2};
constexpr Integer reference_tolerance = 250;
constexpr Integer station_limit = 6*scale;
using Vec = std::array<Bounds,2>;
using Triple = std::array<Bounds,3>;

struct ChordBox {
    Bounds dx, dy, dz, lower_u, lower_v;
};

Bounds at(Integer n) { return {n,n}; }
Bounds dot(Vec a, Vec b) { return a[0]*b[0]+a[1]*b[1]; }
Integer l1(Vec row) { return magnitude(row[0])+magnitude(row[1]); }

bool narrow(Bounds& interval, Bounds constraint) {
    interval.lo = std::max(interval.lo,constraint.lo);
    interval.hi = std::min(interval.hi,constraint.hi);
    return interval.lo<=interval.hi;
}

bool tighten_unit_vector(const std::array<Bounds*,3>& vector) {
    for (int i=0;i<3;++i) {
        Bounds squared = one-square(*vector[(i+1)%3])-square(*vector[(i+2)%3]);
        if (!narrow(squared,{0,scale})) return false;
        const Bounds absolute = sqrt(squared);
        const Bounds range = vector[i]->lo>=0 ? absolute :
            vector[i]->hi<=0 ? -absolute : Bounds{-absolute.hi,absolute.hi};
        if (!narrow(*vector[i],range)) return false;
    }
    return true;
}

bool tighten_world(std::array<Linear,3>& world, const ChordBox& box) {
    const std::array<std::array<Bounds*,3>,3> entries{{
        {&world[0].s,&world[0].u,&world[0].v},
        {&world[1].s,&world[1].u,&world[1].v},
        {&world[2].s,&world[2].u,&world[2].v}
    }};
    const Triple displacement{box.dx,box.dy,box.dz};
    const Vec lower{box.lower_u,box.lower_v};
    for (int pass=0;pass<3;++pass) {
        // The opposite wall witness must remain in the same material square.
        for (int i=0;i<2;++i) {
            const Bounds right = square_side-lower[i];
            for (int k=0;k<3;++k) {
                if (displacement[k].lo<=0) continue;
                const int l=(k+1)%3, m=(k+2)%3;
                const Bounds other = *entries[l][i+1]*displacement[l]
                                   + *entries[m][i+1]*displacement[m];
                if (!narrow(*entries[k][i+1],(right-other)/displacement[k])) return false;
            }
        }
        for (const auto& row : entries)
            if (!tighten_unit_vector(row)) return false;
        for (int j=0;j<3;++j)
            if (!tighten_unit_vector({entries[0][j],entries[1][j],entries[2][j]})) return false;
    }
    return true;
}

struct Geometry {
    std::array<Linear,3> world;
    std::array<Vec,2> half_span, midpoint, slab;
    std::array<Bounds,2> pitch;
    std::array<Integer,2> window;
};

Bounds tighten_mark(Vec& g, Vec& j) {
    // The observed diagonal has g=h/kappa and j=(p/kappa)*h-perpendicular.
    for (int pass=0;pass<2;++pass) {
        if (!narrow(j[0],-g[1]*j[1]/g[0]))
            throw std::logic_error("inconsistent midpoint gradient");
        if (g[1].lo>0 && !narrow(j[1],-g[0]*j[0]/g[1]))
            throw std::logic_error("inconsistent midpoint gradient");
        if (g[1].hi<0 && !narrow(j[1],g[0]*j[0]/(-g[1])))
            throw std::logic_error("inconsistent midpoint gradient");
        const Bounds norm = one+square(j[0])+square(j[1]);
        for (int i=0;i<2;++i) {
            Bounds squared = norm-square(g[1-i]);
            if (!narrow(squared,{0,norm.hi}))
                throw std::logic_error("inconsistent span gradient");
            const Bounds absolute = sqrt(squared);
            const Bounds range = g[i].lo>=0 ? absolute :
                g[i].hi<=0 ? -absolute : Bounds{-absolute.hi,absolute.hi};
            if (!narrow(g[i],range))
                throw std::logic_error("inconsistent span gradient");
        }
    }
    Bounds squared = square(g[0])+square(g[1]);
    if (!narrow(squared,one+square(j[0])+square(j[1])))
        throw std::logic_error("inconsistent diagonal norms");
    return squared;
}

Geometry reference_geometry(bool single_mark, Integer tolerance, bool refine_marks = false) {
    const auto around = [tolerance](Bounds value) {
        return Bounds{value.lo-tolerance,value.hi+tolerance};
    };
    const Bounds p = rational(600,10009), k = rational(9991,10009);
    const Bounds u = rational(8319,11681), v = rational(8200,11681);
    const Triple e{k,-p*u,-p*v}, f{zero,-v,u};
    const auto mix = [&](Bounds a, Bounds b) {
        return Linear{
            around(a*e[0]+b*f[0]), around(a*e[1]+b*f[1]), around(a*e[2]+b*f[2])
        };
    };
    Geometry geometry{};
    geometry.world = {
        mix(rational(5,13),rational(12,13)),
        mix(rational(12,13),rational(-5,13)),
        {around(p),around(k*u),around(k*v)}
    };
    geometry.half_span = {{{around(rational(24,25)),around(rational(7,25))},
                          {around(rational(24,25)),around(rational(-7,25))}}};
    geometry.midpoint = {{{around(zero),around(zero)},{around(zero),around(zero)}}};
    if (single_mark) geometry.half_span[1] = geometry.half_span[0];
    for (int i=0;i<2;++i) {
        Vec& g = geometry.half_span[i];
        Vec& j = geometry.midpoint[i];
        const Bounds squared = refine_marks ? tighten_mark(g,j) : square(g[0])+square(g[1]);
        const Bounds kappa_squared = one/squared;
        const Vec perpendicular{-g[1],g[0]};
        geometry.slab[i] = {kappa_squared*perpendicular[0],kappa_squared*perpendicular[1]};
        geometry.pitch[i] = kappa_squared*dot(j,perpendicular);
        geometry.window[i] = (rational(14143,10000)*sqrt(squared)).hi;
    }
    return geometry;
}

struct Wall {
    Linear coefficients;
    Bounds offset;
    Row coarse;
};

struct DiagonalWalls {
    Wall lower, upper, left, right;
    std::array<Wall,4> slabs;
    Bounds left_witness, right_witness;
    Vec left_gradient, right_gradient;
    Integer width, unused_budget;
};

struct Ellipsoid {
    Bounds station, u, v;
    Vec transverse_chord;
    Bounds radial_inverse_squared, transverse_correction, station_coefficient, mixed_coefficient;
};

struct Mask {
    std::array<DiagonalWalls,2> marks;
    Wall xlo,xhi,zlo,zhi,ylo,yhi,entry,exit,core_start,core_stop;
    Ellipsoid hole;
    Integer section_limit;
};

Wall wall(Linear row, Bounds bias) {
    return {row,bias,outward(row,bias,station_limit)};
}
Wall high(Linear row, Bounds offset, Integer limit) {
    return wall(reverse(row),at(limit)-offset);
}
Wall low(Linear row, Bounds offset, Integer limit) {
    return wall(row,offset-at(limit));
}

Integer corner_span_ceiling(Vec half_span, Bounds station, Integer window,
                            Linear xrow, Linear zrow, Bounds x_offset, Bounds z_offset) {
    Integer bound = 2*window+l1(half_span);
    for (int i=0;i<2;++i) {
        const Linear row = i ? zrow : xrow;
        const Bounds base = (i ? z_offset : x_offset)+row.s*station;
        for (int sign : {-1,1}) {
            const Vec normal = sign>0 ? Vec{row.u,row.v} : Vec{-row.u,-row.v};
            const Bounds threshold = sign>0 ? -base : base-one;
            std::array<Integer,6> weights{scale/4,scale/2,scale,2*scale,0,0};
            for (int j=0;j<2;++j) {
                const Integer denominator = (normal[j].lo+normal[j].hi)/2;
                const Integer numerator = (half_span[j].lo+half_span[j].hi)/2;
                if (denominator)
                    weights[4+j] = std::clamp<Integer>(Wide(numerator)*scale/denominator,0,4*scale);
            }
            for (Integer weight : weights) {
                const Bounds w = at(weight);
                const Integer residual = l1({
                    half_span[0]-w*normal[0], half_span[1]-w*normal[1]
                });
                const Integer candidate = 2*window-2*(w*threshold).lo+residual;
                bound = std::min(bound,candidate);
            }
        }
    }
    return bound;
}

Ellipsoid chord_ellipsoid(const ChordBox& box, Bounds sigma, Vec delta, Vec front) {
    const Bounds diameter_squared = square(box.dx)+square(box.dy)+square(box.dz);
    const Integer diameter = sqrt(diameter_squared).lo;
    const Integer padding = down(Wide(diameter)*scale,3999000)-scale;
    const Bounds inv_a = one/square(at(3*diameter/16+padding));
    const Bounds inv_b = one/square(at(diameter/8+padding));
    const Bounds factor = (inv_b-inv_a)/diameter_squared;
    Bounds coefficient = inv_b-factor*square(sigma);
    narrow(coefficient,{inv_a.lo,inv_b.hi});
    return {
        sigma*half, front[0]+delta[0]*half, front[1]+delta[1]*half, delta,
        inv_b, factor, coefficient, factor*sigma
    };
}

bool make_mask(const Geometry& geometry, ChordBox& box, Mask& mask, bool use_ellipsoid) {
    const auto& [xrow,yrow,zrow] = geometry.world;
    const auto along_chord = [&](Bounds x, Bounds y, Bounds z) {
        return x*box.dx+y*box.dy+z*box.dz;
    };
    const Bounds sigma = along_chord(xrow.s,yrow.s,zrow.s);
    Vec delta{along_chord(xrow.u,yrow.u,zrow.u),along_chord(xrow.v,yrow.v,zrow.v)};
    for (Bounds& coordinate : delta)
        if (!narrow(coordinate,{-scale,scale})) return false;
    if (!narrow(box.lower_u,square_side-delta[0]) ||
        !narrow(box.lower_v,square_side-delta[1])) return false;
    const Vec front{box.lower_u,box.lower_v};
    Vec rear{front[0]+delta[0],front[1]+delta[1]};
    if (!narrow(rear[0],square_side) || !narrow(rear[1],square_side)) return false;
    const Bounds ya{std::max<Integer>(0,5*scale-box.dy.hi),std::min<Integer>(scale,6*scale-box.dy.lo)};
    if (ya.lo>ya.hi) return false;
    const Bounds xb = -dot({xrow.u,xrow.v},front);
    const Bounds yb = ya-dot({yrow.u,yrow.v},front);
    const Bounds zb = one-box.dz-dot({zrow.u,zrow.v},front);
    mask.xlo = low(xrow,xb,0);
    mask.xhi = high(xrow,xb,scale);
    mask.zlo = low(zrow,zb,0);
    mask.zhi = high(zrow,zb,scale);
    mask.ylo = low(yrow,yb,0);
    mask.yhi = high(yrow,yb,6*scale);
    mask.entry = high(yrow,yb,scale);
    mask.exit = low(yrow,yb,5*scale);
    mask.core_start = low(yrow,yb,scale);
    mask.core_stop = high(yrow,yb,5*scale);
    mask.section_limit = 2*std::min(geometry.window[0],geometry.window[1]);
    if (use_ellipsoid) mask.hole = chord_ellipsoid(box,sigma,delta,front);

    for (int i=0;i<2;++i) {
        const Integer window = geometry.window[i];
        const Vec g = geometry.half_span[i], j = geometry.midpoint[i];
        const Vec left{j[0]-g[0],j[1]-g[1]}, right{j[0]+g[0],j[1]+g[1]};
        // Both endpoint stations in the same window differ by at most its full spread.
        const Bounds witness_station{sigma.lo-window-l1(right),window+l1(left)};
        if (witness_station.lo>witness_station.hi) return false;
        const Integer span_ceiling = corner_span_ceiling(g,witness_station,window,xrow,zrow,xb,zb);
        const auto right_reach = [&](const Linear& row) {
            return row.s-row.u*right[0]-row.v*right[1];
        };
        const Bounds station_and_transverse = along_chord(right_reach(xrow),
                                                          right_reach(yrow),right_reach(zrow));
        const Bounds left_witness = -dot(left,front);
        const Bounds right_witness = station_and_transverse-dot(right,front);
        const Integer baseline_span = (station_and_transverse
            -dot({g[0]+g[0],g[1]+g[1]},front)).lo;
        if (baseline_span>span_ceiling) return false;
        const Integer left_floor = std::max(left_witness.lo-window,right_witness.lo-span_ceiling);
        const Integer right_ceiling = std::min(right_witness.hi+window,left_witness.hi+span_ceiling);

        const Vec normal = geometry.slab[i];
        const Bounds pitch = geometry.pitch[i];
        if (min_abs(pitch*sigma+dot(normal,delta))>scale) return false;
        const Linear slab{pitch,normal[0],normal[1]};
        const Bounds lower_slab = -dot(normal,front);
        const Bounds upper_slab = -pitch*sigma-dot(normal,rear);
        const Linear left_row{one,-left[0],-left[1]}, right_row{one,-right[0],-right[1]};
        mask.marks[i] = {
            low(left_row,at(-left_floor),0), high(right_row,at(-right_ceiling),0),
            high(left_row,-left_witness-at(window),0), low(right_row,at(window)-right_witness,0),
            {low(slab,lower_slab,-scale), high(slab,lower_slab,scale),
             low(slab,upper_slab,-scale), high(slab,upper_slab,scale)},
            left_witness,right_witness,left,right,window,
            std::min(2*window,span_ceiling-baseline_span)
        };
    }
    return true;
}

Segment forbidden_interval(const Ellipsoid& hole, Bounds u, Bounds v) {
    const Vec difference{u-hole.u,v-hole.v};
    const Bounds q = dot(hole.transverse_chord,difference);
    const Bounds beta = -hole.mixed_coefficient*q;
    const Bounds remainder = hole.radial_inverse_squared*(square(difference[0])+square(difference[1]))
        -hole.transverse_correction*square(q)-square(beta)/hole.station_coefficient;
    if (remainder.hi>=scale) return {0,0};
    const Bounds center = hole.station-beta/hole.station_coefficient;
    const Integer radius = sqrt((one-at(remainder.hi))/at(hole.station_coefficient.hi)).lo;
    return {center.hi-radius,center.lo+radius};
}

Segment clip_signed(Segment s, const Wall& wall, Bounds u, Bounds v, bool positive) {
    if (!s.nonempty()) return s;
    const auto& row = wall.coefficients;
    const Integer coefficient = positive ? row.s.hi : row.s.lo;
    const Integer upper = (wall.offset+row.u*u+row.v*v).hi;
    if (coefficient>0) s.lo = std::max(s.lo,down(-Wide(upper)*scale,coefficient));
    else if (coefficient<0) s.hi = std::min(s.hi,up(Wide(upper)*scale,-coefficient));
    else if (upper<0) s.hi = s.lo-1;
    return s;
}

// Length of a fixed union of intervals inside a translated window.
class WindowSweep {
public:
    WindowSweep(const std::vector<Segment>& source, Segment start, Integer limit, int direction)
        : source(source), start(start), limit(limit), direction(direction), breaks{0,limit} {
        for (Segment piece : source)
            for (Integer endpoint : {piece.lo,piece.hi})
                for (Integer edge : {start.lo,start.hi}) {
                    const Integer shift = direction*(endpoint-edge);
                    if (0<shift && shift<limit) breaks.push_back(shift);
                }
        std::sort(breaks.begin(),breaks.end());
        breaks.erase(std::unique(breaks.begin(),breaks.end()),breaks.end());
        Integer best = 0;
        for (Integer shift : breaks) {
            best = std::max(best,length(shift));
            prefix.push_back(best);
        }
    }

    Integer length(Integer shift) const {
        const Segment window{start.lo+direction*shift,start.hi+direction*shift};
        Integer result = 0;
        for (Segment piece : source) result += bridge_absolute::intersect(piece,window).length();
        return result;
    }

    Integer maximum_until(Integer bound) const {
        bound = std::min(bound,limit);
        const auto end = std::upper_bound(breaks.begin(),breaks.end(),bound);
        return std::max(length(bound),prefix[end-breaks.begin()-1]);
    }

    const std::vector<Integer>& breakpoints() const { return breaks; }

private:
    const std::vector<Segment>& source;
    Segment start;
    Integer limit;
    int direction;
    std::vector<Integer> breaks, prefix;
};

Integer shared_window_capacity(const std::vector<Segment>& source,
                               const DiagonalWalls& mark, Bounds u, Bounds v) {
    const Bounds l = mark.left_witness+dot(mark.left_gradient,{u,v});
    const Bounds r = mark.right_witness+dot(mark.right_gradient,{u,v});
    const Integer limit = std::min(mark.width,mark.unused_budget);
    const WindowSweep left(source,{l.lo,l.hi+mark.width},limit,-1);
    const WindowSweep right(source,{r.lo-mark.width,r.hi},limit,1);
    Integer best = 0;
    // The objective is affine between consecutive breakpoints in each shift.
    for (Integer shift : left.breakpoints())
        best = std::max(best,left.length(shift)+right.maximum_until(mark.unused_budget-shift));
    for (Integer shift : right.breakpoints()) {
        const Integer other = mark.unused_budget-shift;
        if (other<=limit) best = std::max(best,left.length(other)+right.length(shift));
    }
    return best;
}

Integer integrate(const Mask& mask, int mesh, Integer target, bool use_ellipsoid,
                  bool signed_clipping = false, bool use_window_budget = false) {
    Integer sum = 0;
    std::vector<Segment> available;
    if (use_window_budget) available.reserve(14);
    const auto cell = [mesh](int index) {
        return Bounds{down(index*scale,mesh)-scale/2,up((index+1)*scale,mesh)-scale/2};
    };
    for (int i=0;i<mesh;++i) for (int j=0;j<mesh;++j) {
        const Bounds u = cell(i), v = cell(j);
        bool computed_hole = false;
        Segment forbidden{0,0};
        available.clear();
        const auto measure_column = [&](Segment domain) {
            const auto apply = [&](Segment s, const Wall& wall) {
                return signed_clipping ? clip_signed(s,wall,u,v,domain.lo>=0)
                                       : clip(s,wall.coarse,u,v);
            };
            auto common = domain;
            for (const Wall& row : {mask.xhi,mask.zlo,mask.ylo,mask.yhi})
                common = apply(common,row);
            for (const auto& mark : mask.marks) {
                common = apply(apply(common,mark.lower),mark.upper);
                for (const Wall& row : mark.slabs) common = apply(common,row);
            }
            if (!common.length()) return Integer(0);
            auto lower = apply(apply(common,mask.zhi),mask.entry);
            auto upper = apply(apply(common,mask.xlo),mask.exit);
            for (const auto& mark : mask.marks) {
                lower = apply(lower,mark.left);
                upper = apply(upper,mark.right);
            }
            auto core = common;
            for (const Wall& row : {mask.xlo,mask.zhi,mask.core_start,mask.core_stop})
                core = apply(core,row);
            Pieces all;
            all.add(lower);
            all.add(upper);
            for (const Wall& left : {mask.marks[0].left,mask.marks[0].right})
                for (const Wall& right : {mask.marks[1].left,mask.marks[1].right})
                    all.add(apply(apply(core,left),right));
            all.merge();
            Integer length = all.length();
            if (length && use_ellipsoid) {
                if (!computed_hole) {
                    forbidden = forbidden_interval(mask.hole,u,v);
                    computed_hole = true;
                }
                if (forbidden.length())
                    for (int k=0;k<all.count;++k)
                        length -= bridge_absolute::intersect(all.segments[k],forbidden).length();
            }
            if (use_window_budget) {
                for (int k=0;k<all.count;++k) {
                    const auto piece = all.segments[k];
                    if (!forbidden.length()) {
                        available.push_back(piece);
                        continue;
                    }
                    const auto left = bridge_absolute::intersect(piece,{-station_limit,forbidden.lo});
                    const auto right = bridge_absolute::intersect(piece,{forbidden.hi,station_limit});
                    if (left.length()) available.push_back(left);
                    if (right.length()) available.push_back(right);
                }
            }
            return length;
        };
        Integer occupied;
        if (signed_clipping) {
            occupied = measure_column({-station_limit,0});
            occupied += measure_column({0,station_limit});
        } else {
            occupied = measure_column({-station_limit,station_limit});
        }
        if (use_window_budget && occupied)
            for (const auto& mark : mask.marks)
                occupied = std::min(occupied,shared_window_capacity(available,mark,u,v));
        sum += std::min(occupied,mask.section_limit);
        if (sum>=target*mesh*mesh) return target;
    }
    return up(sum,mesh*mesh);
}

int check_residual_example() {
    const ChordBox recorded{{999023,1000000},{4440429,4441406},{0,976},
                            {194623,194917},{499511,500000}};
    Integer caps[2]{};
    for (int i=0;i<2;++i) {
        ChordBox box = recorded;
        Geometry geometry = reference_geometry(true,10000);
        if (i && !tighten_world(geometry.world,box)) return 2;
        Mask mask;
        if (!make_mask(geometry,box,mask,true)) return 2;
        caps[i] = integrate(mask,128,4*scale,true);
    }
    std::cout<<"Recorded box before contraction: "<<caps[0]<<"/"<<scale<<'\n'
             <<"Recorded box after contraction: "<<caps[1]<<"/"<<scale<<'\n';
    ChordBox second{{999023,1000000},{4250000,4250976},{0,976},
                    {223528,224086},{499511,500000}};
    Geometry geometry = reference_geometry(true,10000,true);
    Mask mask;
    if (!tighten_world(geometry.world,second) || !make_mask(geometry,second,mask,true)) return 2;
    const Integer cap = integrate(mask,128,4*scale,true,true);
    std::cout<<"Second box with diagonal normalization and signed clipping: "<<cap<<"/"<<scale<<'\n';
    return caps[0]==2320136 && caps[1]==1945088 && cap==2081193 ? 0 : 2;
}

int check_budget_example() {
    ChordBox box{{991210,992187},{4000000,4000976},{250000,250976},
                 {59720,60464},{453613,454101}};
    const Geometry geometry = reference_geometry(false,reference_tolerance);
    Mask mask;
    if (!make_mask(geometry,box,mask,true)) return 2;
    const Integer independent = integrate(mask,16,4*scale,true);
    const Integer shared = integrate(mask,16,4*scale,true,false,true);
    std::cout<<"Recorded box with separate lengths: "<<independent<<"/"<<scale<<'\n'
             <<"Recorded box with a shared length budget: "<<shared<<"/"<<scale<<'\n';
    return independent==2011032 && shared==1744504 ? 0 : 2;
}
}  // namespace

int main(int argc, char** argv) {
    if (argc==2 && std::string(argv[1])=="--residual-example") return check_residual_example();
    if (argc==2 && std::string(argv[1])=="--budget-example") return check_budget_example();
    Integer target = 2320000;
    Integer tolerance = reference_tolerance;
    bool use_ellipsoid = false, alternate = false, single_mark = false;
    bool tighten = false, tighten_walls = false, window_budget = false;
    for (int i=1;i<argc;++i) {
        const std::string option(argv[i]);
        if (option=="--ellipsoid") use_ellipsoid = true;
        else if (option=="--alternate") alternate = true;
        else if (option=="--single-mark") single_mark = true;
        else if (option=="--tighten-rotation") tighten = true;
        else if (option=="--tighten-walls") tighten_walls = true;
        else if (option=="--window-budget") window_budget = true;
        else if (option=="--target" && i+1<argc) target = std::stoll(argv[++i]);
        else if (option=="--tolerance" && i+1<argc) tolerance = std::stoll(argv[++i]);
        else return 1;
    }
    if (target<1875000 || target>6*scale || tolerance<0 || tolerance>scale/4) return 1;
    const auto geometry = reference_geometry(single_mark,tolerance,tighten_walls);
    if (geometry.world[1].s.lo<=0) return 1;
    for (int i=0;i<2;++i)
        if (2*geometry.window[i]+2*l1(geometry.half_span[i])+l1(geometry.midpoint[i])>station_limit)
            return 1;
    std::vector<ChordBox> pending{{{0,scale},{4*scale,6*scale},{0,scale},square_side,square_side}};
    Integer visited = 0, accepted = 0, peak = 0;
    const std::array<Integer,5> weights = alternate ? std::array<Integer,5>{11,11,9,19,18}
                                                     : std::array<Integer,5>{10,10,8,21,17};
    constexpr std::array<Integer,7> cutoffs{2*scale,160000,65000,35000,15000,7000,3500};
    constexpr std::array<int,7> primary{7,14,25,42,64,96,128};
    constexpr std::array<int,7> secondary{9,15,27,43,67,101,131};
    while (!pending.empty()) {
        ChordBox box = pending.back();
        pending.pop_back();
        ++visited;
        if (visited%32768==0)
            std::clog<<visited<<" boxes; peak "<<peak<<"; pending "<<pending.size()<<'\n';
        Mask mask;
        Geometry local = geometry;
        if (tighten && !tighten_world(local.world,box)) continue;
        if (!make_mask(local,box,mask,use_ellipsoid)) continue;
        const std::array<Bounds*,5> fields{&box.dx,&box.dy,&box.dz,&box.lower_u,&box.lower_v};
        int split = 0;
        Integer score = -1, widest = 0;
        for (int i=0;i<5;++i) {
            const Integer width = fields[i]->hi-fields[i]->lo;
            widest = std::max(widest,width);
            if (width*weights[i]>score) {
                score = width*weights[i];
                split = i;
            }
        }
        Integer cap = target;
        for (std::size_t i=0;i<cutoffs.size() && cap>=target && widest<=cutoffs[i];++i)
            cap = integrate(mask,alternate ? secondary[i] : primary[i],target,
                            use_ellipsoid,tighten_walls,window_budget && i>0);
        if (cap<target) {
            ++accepted;
            peak = std::max(peak,cap);
            continue;
        }
        if (widest<=1200) {
            std::cerr<<"Unresolved box after "<<visited<<" boxes";
            for (const auto* field : fields) std::cerr<<" ["<<field->lo<<','<<field->hi<<']';
            std::cerr<<'\n';
            return 2;
        }
        const Bounds parent = *fields[split];
        const Integer middle = (parent.lo+parent.hi)/2;
        fields[split]->hi = middle;
        pending.push_back(box);
        *fields[split] = {middle,parent.hi};
        pending.push_back(box);
    }
    std::cout<<visited<<" boxes, "<<accepted<<" accepted, upper "<<peak<<"/"<<scale<<'\n';
}
