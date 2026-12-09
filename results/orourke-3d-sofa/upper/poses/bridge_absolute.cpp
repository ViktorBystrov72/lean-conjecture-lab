// Reproduce the local covers of the saved bridge obstruction.
#include <iostream>
#include <string>

#include "bridge_absolute.hpp"

int main(int argc, char** argv) {
    using namespace bridge_absolute;
    bool alternate = false, wide = false, yaw = false, ordered = false;
    bool example = false, height_example = false;
    Integer target = 2360000;
    int mesh = 0;
    for (int i=1;i<argc;++i) {
        const std::string option = argv[i];
        if (option=="--alternate") alternate = true;
        else if (option=="--wide") wide = true;
        else if (option=="--yaw") yaw = true;
        else if (option=="--ordered-wings") ordered = true;
        else if (option=="--disconnected-example") example = true;
        else if (option=="--missing-height-example") height_example = true;
        else if (option=="--target" && i+1<argc) target = std::stoll(argv[++i]);
        else if (option=="--mesh" && i+1<argc) mesh = std::stoi(argv[++i]);
        else return 1;
    }
    if (!mesh) mesh = (example || height_example) ? 64 : (alternate ? 43 : 36);
    if (mesh<4 || mesh>512 || target<=0 || target>6*scale || (ordered && target<1875000)
        || (example && height_example)) return 1;
    if (example || height_example) {
        constexpr Bounds zero{0,0}, center{500000,500000};
        const Frame frame = make_frame({zero,zero,one,zero,0});
        const Bounds span = height_example ? Bounds{3800000,3800000} : Bounds{3900000,3900000};
        const Bounds height = height_example ? Bounds{3500000,3500000} : Bounds{3000000,3000000};
        const Mask mask = joined_mask(frame,{span,center,height,center});
        const Capacity cap = integrate(mask,mesh,{},{},false,true);
        if (height_example) {
            if (!cap.core_witnesses || !cap.wing_points ||
                integrate(mask,mesh,{},{},false,true,{},true).core_witnesses) return 2;
            std::cout << "The height anchor test excludes a mask with wing and corner witnesses.\n";
            return 0;
        }
        if (cap.core_witnesses) return 2;
        std::cout << "The common mask omits a compulsory corner witness in the bridge core.\n";
        return 0;
    }
    const Orientation seed = wide ? Orientation{{120000,140000},{90000,106000},
                                               {440000,480000},{110000,130000},1}
                                  : Orientation{{128250,128255},{96202,96207},
                                                {461783,461791},{127992,128000},1};
    const Bounds span = wide ? Bounds{3480000,3810000} : Bounds{3508839,3782370};
    const Cover cover = certify(seed,span,target,28500,mesh,alternate,yaw,0,{},false,ordered);
    if (!cover.proved) {
        const Capacity cap = cover.remaining_cap;
        const Placement p = cover.remaining;
        std::cerr << "Remaining cap at scale " << scale << ": " << cap.total
                  << ", wings " << cap.lower_wing << ' ' << cap.upper_wing << '\n';
        for (Bounds b : {p.span,p.bx,p.by,p.bz}) std::cerr << b.lo << ',' << b.hi << ' ';
        std::cerr << '\n';
        return 2;
    }
    std::cout << cover.seen << " boxes, " << cover.wing_leaves << " excluded by wing capacity, "
              << cover.volume_leaves << " by volume, largest cap " << cover.peak << '/' << scale << ".\n";
    if (ordered) std::cout << cover.overlap_leaves << " further exclusions by the compulsory overlap.\n";
}
