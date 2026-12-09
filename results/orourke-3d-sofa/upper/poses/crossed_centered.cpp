// Chord and offset bound for two perpendicular, zero-pitch marked diagonals.
#include <array>
#include <iostream>
#include <string>
#include <vector>

#include "bridge_absolute.hpp"

using namespace polar_interval;

namespace {

constexpr Integer gap_step = 1000;

struct Model {
    Integer window, center_limit, intercept_difference, transverse_error, target;
    Bounds intercepts;
};

constexpr Model perpendicular{1414214,252000,252000,0,2120000,{0,502000}};
constexpr Model near_perpendicular{1444800,292000,292000,0,2170000,{0,542000}};
constexpr Model wider_correction{1416000,445000,395000,15700,2250000,{-44000,627000}};
constexpr Model axis_with_pitch{1426000,823000,705000,11700,2330000,{-89000,789000}};
constexpr Model axis_with_narrow_pitch{1422000,641000,546000,10100,2300000,{-70000,719000}};

Integer shell_pair(Bounds a, Bounds b, const Model& model, const std::vector<Integer>& envelope) {
    a.lo = std::max<Integer>(0,a.lo);
    b.lo = std::max<Integer>(0,b.lo);
    const Integer difference = min_abs(a-b);
    const Integer gap = 2*std::max(a.lo,b.lo);
    const Integer aligned = std::min(2*std::max<Integer>(0,model.window-difference),envelope[gap/gap_step]);
    const Integer single = std::max<Integer>(0,model.window-std::max<Integer>(0,difference-model.center_limit));
    return std::max(aligned,single);
}

Integer interval_shell(Bounds interval, Bounds shell, const Model& model) {
    const Integer radius = model.window+std::min<Integer>(0,interval.hi);
    const Integer gap = std::max<Integer>(0,shell.lo);
    const Integer aligned = 2*std::max<Integer>(0,radius-gap);
    const Integer single = std::min({model.window,2*radius,std::max<Integer>(0,radius-gap+model.center_limit)});
    return std::max(aligned,single);
}

Integer section(Bounds a, Bounds b, const Model& model, const std::vector<Integer>& envelope) {
    Integer cap = 0;
    if (a.hi>=0 && b.hi>=0) cap = shell_pair(a,b,model,envelope);
    if (a.lo<=0 && b.hi>=0) cap = std::max(cap,interval_shell(a,b,model));
    if (b.lo<=0 && a.hi>=0) cap = std::max(cap,interval_shell(b,a,model));
    if (a.lo<=0 && b.lo<=0)
        cap = std::max(cap,2*(model.window+std::min({Integer(0),a.hi,b.hi})));
    return cap;
}

Integer volume(Bounds d1, Bounds d2, int mesh, const Model& model, const std::vector<Integer>& envelope) {
    std::vector<Bounds> first, second;
    for (Integer i=0;i<mesh;++i) {
        const Bounds u{down(i*scale,mesh)-model.transverse_error,
                       up((i+1)*scale,mesh)+model.transverse_error};
        first.push_back(u-d1);
        second.push_back(u-d2);
    }
    Integer total = 0;
    for (Bounds a : first) for (Bounds b : second) total += section(a,b,model,envelope);
    return up(total,mesh*mesh);
}

}  // namespace

int main(int argc, char** argv) {
    bool alternate = false;
    const Model* selected = &perpendicular;
    for (int i=1;i<argc;++i) {
        const std::string flag = argv[i];
        if (flag=="--alternate") {
            alternate = true;
            continue;
        }
        if (selected!=&perpendicular) return 1;
        if (flag=="--near-perpendicular") selected = &near_perpendicular;
        else if (flag=="--wider-correction") selected = &wider_correction;
        else if (flag=="--axis-with-pitch") selected = &axis_with_pitch;
        else if (flag=="--axis-with-narrow-pitch") selected = &axis_with_narrow_pitch;
        else return 1;
    }
    const Model& model = *selected;
    std::vector<Integer> envelope;
    const Integer max_gap = 2*(scale+model.transverse_error-model.intercepts.lo);
    for (Integer gap=0;gap<=max_gap;gap+=gap_step) envelope.push_back(bridge_absolute::chord_capacity(gap));
    using Placement = std::array<Bounds,2>;
    const Bounds start = model.intercepts;
    std::vector<Placement> pending{{start,start}};
    const std::array<int,3> meshes = alternate ? std::array<int,3>{43,97,211}
                                               : std::array<int,3>{40,88,192};
    Integer seen = 0, peak = 0, outside = 0;
    while (!pending.empty()) {
        Placement box = pending.back();
        pending.pop_back();
        ++seen;
        if (min_abs(box[0]-box[1])>model.intercept_difference) {
            ++outside;
            continue;
        }
        Integer cap = model.target;
        for (const int mesh : meshes) {
            cap = volume(box[0],box[1],mesh,model,envelope);
            if (cap<model.target) break;
        }
        if (cap<model.target) {
            peak = std::max(peak,cap);
            continue;
        }
        const Integer first_width = box[0].hi-box[0].lo;
        const Integer second_width = box[1].hi-box[1].lo;
        const bool split_second = first_width<second_width || (first_width==second_width && alternate);
        Bounds& axis = box[split_second ? 1 : 0];
        if (axis.hi-axis.lo<=250) {
            std::cerr << "Unresolved volume cap " << cap << '/' << scale << ".\n";
            for (Bounds r : box) std::cerr << r.lo << ',' << r.hi << ' ';
            std::cerr << '\n';
            return 2;
        }
        const Integer hi = axis.hi, mid = (axis.lo+hi)/2;
        axis.hi = mid;
        pending.push_back(box);
        axis = {mid,hi};
        pending.push_back(box);
    }
    std::cout << seen << " placement boxes, " << outside << " outside the intercept range, cap "
              << peak << '/' << scale << ".\n";
}
