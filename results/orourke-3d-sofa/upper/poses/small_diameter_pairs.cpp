// Bound the volumes of short bodies by pairing antipodal material sections.
#include <array>
#include <iostream>
#include <string_view>
#include <vector>

#include "polar_interval.hpp"

namespace {

using namespace polar_interval;
constexpr Bounds two{2*scale,2*scale};
constexpr Integer root_two_upper = 1414214;
static_assert(root_two_upper*root_two_upper > 2*scale*scale);

struct PoseBox {
    Bounds kappa, half_tangent, intercept;
};

struct Section {
    Integer single, split, gap;
};

Section section_bound(Bounds span, Integer window, Integer diameter) {
    const Integer gap = std::max<Integer>(0,span.lo-2*window);
    return {std::max<Integer>(0,std::min(window,span.hi)),
            std::max<Integer>(0,std::min({2*window,span.hi,diameter-gap})),gap};
}

Bounds unit_component(Integer lo, Integer hi, bool sine) {
    const auto value = [sine](Integer t) {
        const Integer square = t*t;
        const Integer numerator = sine ? 2*scale*t : scale*scale-square;
        return rational(numerator,scale*scale+square);
    };
    return sine ? Bounds{value(lo).lo,value(hi).hi} : Bounds{value(hi).lo,value(lo).hi};
}

Bounds cell(int i, int mesh) {
    return {down(Wide(i)*scale,mesh)-scale/2,up(Wide(i+1)*scale,mesh)-scale/2};
}

Integer antipodal_cap(const PoseBox& box, Integer diameter, int mesh) {
    const Integer window = up(Wide(root_two_upper)*scale,box.kappa.lo);
    if (box.intercept.lo > 3*window) return 0;
    const Bounds normal_scale = two/box.kappa;
    const Bounds a = normal_scale*unit_component(box.half_tangent.lo,box.half_tangent.hi,false);
    const Bounds b = normal_scale*unit_component(box.half_tangent.lo,box.half_tangent.hi,true);
    Integer total = 0;
    // Use the half-square u >= 0. The pair cap is invariant under (u,v) -> (-u,-v).
    std::vector<Bounds> v_cells;
    for (int j=0; j<mesh; ++j) v_cells.push_back(cell(j,mesh));
    for (int i=mesh/2; i<mesh; ++i) {
        const Bounds u = cell(i,mesh);
        const Bounds first_term = a*u;
        const Integer u_min = min_abs(u);
        for (const Bounds v : v_cells) {
            const Bounds delta = first_term+b*v;
            const Section first = section_bound(box.intercept+delta,window,diameter);
            const Section second = section_bound(box.intercept-delta,window,diameter);
            const Integer v_min = min_abs(v);
            const Integer pair_span = 2*(integer_sqrt(diameter*diameter
                -4*(u_min*u_min+v_min*v_min))+1);
            const Integer both_split = std::min(first.split+second.split,
                                                pair_span-first.gap-second.gap);
            const Integer first_single = first.single+std::max(second.single,second.split);
            const Integer second_single = second.single+std::max(first.single,first.split);
            total += std::max({both_split,first_single,second_single});
        }
    }
    return up(total,mesh*mesh);
}

Integer chord_reflection_cap(const PoseBox& box, Integer diameter, Integer target, int mesh) {
    const Integer window = up(Wide(root_two_upper)*scale,box.kappa.lo);
    if (box.intercept.lo > 3*window) return 0;
    const Bounds a = unit_component(box.half_tangent.lo,box.half_tangent.hi,false);
    const Bounds b = unit_component(box.half_tangent.lo,box.half_tangent.hi,true);
    const Bounds radius = (a+b)*Bounds{scale/2,scale/2};
    const Bounds plateau = Bounds{scale,scale}/a;
    const Bounds product = a*b;
    const Bounds slope = two*radius/box.kappa;
    Wide total = 0;
    for (int i=0; i<mesh; ++i) {
        const Bounds station = two*cell(i,mesh);
        const Bounds abs_station{min_abs(station),std::max(std::abs(station.lo),std::abs(station.hi))};
        const Bounds tip = radius*(Bounds{scale,scale}-abs_station);
        Integer width_lo = plateau.lo, width_hi = plateau.hi;
        if (product.hi>0)
            width_lo = std::min(width_lo,down(Wide(std::max<Integer>(0,tip.lo))*scale,product.hi));
        if (product.lo>0)
            width_hi = std::min(width_hi,up(Wide(std::max<Integer>(0,tip.hi))*scale,product.lo));
        const Section section = section_bound(box.intercept+slope*station,window,diameter);
        const Integer single = section.single+std::max(section.single,section.split);
        Integer sum = 0;
        for (int j=0; j<mesh; ++j) {
            const Integer distance = down(Wide(width_lo)*j,mesh);
            const Integer span = 2*(integer_sqrt(diameter*diameter-distance*distance)+1);
            sum += std::max(single,std::min(2*section.split,span-2*section.gap));
        }
        // The section weights have total mass one. Bound only the signed
        // deviation from the trial, using the correct side of the area interval.
        const Integer deviation = sum-2*mesh*target;
        if (deviation>=0) total += Wide(radius.hi)*width_hi*deviation;
        else total += Wide(radius.lo)*width_lo*deviation;
    }
    return target+up(total,scale*scale*mesh*mesh);
}

bool prove(Integer diameter, Integer target, bool alternate, bool reflect_chords=false) {
    std::vector<PoseBox> pending{{{987000,scale},{0,414214},
                                  {target,up(Wide(3)*root_two_upper*scale,987000)}}};
    Integer seen = 0, peak = 0;
    while (!pending.empty()) {
        PoseBox box = pending.back();
        pending.pop_back();
        ++seen;
        const std::array<Integer,3> weights = alternate
            ? std::array<Integer,3>{4,3,1} : std::array<Integer,3>{3,2,1};
        const std::array<Bounds*,3> coordinates{&box.kappa,&box.half_tangent,&box.intercept};
        std::size_t axis = 0;
        const auto weight = [&](std::size_t i) {
            return weights[i]*(coordinates[i]->hi-coordinates[i]->lo);
        };
        for (std::size_t i=1; i<coordinates.size(); ++i)
            if (weight(i)>weight(axis)) axis=i;
        const Integer width = weight(axis);
        const int mesh = width>80000 ? 32 : width>30000 ? 64 : (alternate ? 144 : 128);
        Integer cap = antipodal_cap(box,diameter,mesh);
        if (cap>target && reflect_chords)
            cap = std::min(cap,chord_reflection_cap(box,diameter,target,mesh));
        if (cap>target && width<=5000) {
            const int fine = alternate ? 288 : 256;
            cap = std::min(cap,antipodal_cap(box,diameter,fine));
            if (reflect_chords) cap = std::min(cap,chord_reflection_cap(box,diameter,target,fine));
        }
        if (cap<=target) {
            peak = std::max(peak,cap);
            continue;
        }
        Bounds& split = *coordinates[axis];
        if (split.hi-split.lo<=1 || seen>=1000000) {
            std::cerr<<"Unresolved diameter-pair box with cap "<<cap<<'/'<<scale<<".";
            for (Bounds value : {box.kappa,box.half_tangent,box.intercept})
                std::cerr << " [" << value.lo << ',' << value.hi << ']';
            std::cerr << '\n';
            return false;
        }
        const Bounds original = split;
        const Integer middle = original.lo+(original.hi-original.lo)/2;
        split.hi = middle;
        pending.push_back(box);
        split = {middle,original.hi};
        pending.push_back(box);
    }
    std::cout<<"Diameter "<<diameter<<'/'<<scale<<", "<<seen<<" pose boxes, cap "
             <<peak<<'/'<<scale<<".\n";
    return true;
}

} // namespace

int main(int argc, char** argv) {
    bool alternate = false, chord_reflection = false;
    for (int i=1; i<argc; ++i) {
        if (std::string_view(argv[i])=="--alternate") alternate = true;
        else if (std::string_view(argv[i])=="--chord-reflection") chord_reflection = true;
        else return 1;
    }
    if (chord_reflection) return prove(2750000,2300000,alternate,true) ? 0 : 2;
    return prove(2700000,2300000,alternate) && prove(2750000,2320000,alternate) ? 0 : 2;
}
