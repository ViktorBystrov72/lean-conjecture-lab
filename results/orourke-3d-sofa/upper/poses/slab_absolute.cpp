// Reproduce the local absolute slab and diagonal comparison.
#include <iostream>
#include <string>

#include "slab_absolute.hpp"

int main(int argc, char** argv) {
    using namespace slab_absolute;
    bool alternate = false, supports = false;
    Integer target = 2360000;
    for (int i=1;i<argc;++i) {
        const std::string option = argv[i];
        if (option=="--alternate") alternate = true;
        else if (option=="--supports") supports = true;
        else if (option=="--target" && i+1<argc) target = std::stoll(argv[++i]);
        else return 1;
    }
    if (target<1875000 || target>6*scale) return 1;
    constexpr Integer floor = 987000;
    static_assert(floor*floor+160280LL*160280LL<=scale*scale);
    const Orientation box{{146000,154000},{-20000,20000},{999000,1000000},
                          {-30000,30000},{340000,390000},{-940000,-920000}};
    const Cover cover = certify(box,target,floor,alternate ? 53 : 44,alternate,0,{},supports);
    if (!cover.proved) {
        std::cerr << "Unresolved cap " << cover.remaining_cap << '/' << scale
                  << " after " << cover.seen << " placement boxes.\n";
        const auto& p = cover.remaining;
        for (Bounds b : {p.span,p.test_offset,p.marked_offset}) std::cerr << b.lo << ',' << b.hi << ' ';
        std::cerr << '\n';
        return 2;
    }
    std::cout << cover.seen << " placement boxes, maximum volume cap "
              << cover.peak << '/' << scale << ".\n";
}
