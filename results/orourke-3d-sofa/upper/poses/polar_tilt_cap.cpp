// Exclude |w_y| <= 17/20 in the conditional two-wing branch.
#include <array>
#include <iostream>
#include <string>
#include <vector>

#include "polar_moments.hpp"

using namespace polar_interval;

struct TiltBox {
    Bounds x,z,roll,pitch;
    int axis,depth = 0;
};

int main(int argc, char** argv) {
    const bool alternate = argc==2 && std::string(argv[1])=="--alternate";
    if (argc>2 || (argc==2 && !alternate)) return 1;
    constexpr Integer radial_low = 277500, radial_high = 395062;
    constexpr Integer k_low = 777777, k_high = 850000;
    const Bounds one{scale,scale}, reciprocal_sqrt_two{707106,707107};
    const Bounds two_sqrt_two{2828427,2828428};
    const Integer initial = alternate ? 315000 : 630000;
    std::vector<TiltBox> pending;
    for (int axis : {0,1}) {
        for (Integer x=-630000; x<630000; x+=initial) {
            for (Integer z=-630000; z<630000; z+=initial) {
                pending.push_back({{x,x+initial},{z,z+initial},
                                   {-400000,400000},{-101000,101000},axis});
            }
        }
    }

    Integer seen = 0, geometric = 0, excluded = 0;
    int deepest = 0;
    while (!pending.empty()) {
        TiltBox box = pending.back();
        pending.pop_back();
        ++seen;
        const Bounds radial = square(box.x)+square(box.z);
        if (radial.hi<radial_low || radial.lo>radial_high) {
            ++geometric;
            continue;
        }
        Bounds k = sqrt({std::max<Integer>(604938,scale-radial.hi),
                         std::min<Integer>(722500,scale-radial.lo)});
        k.lo = std::max(k.lo,k_low);
        k.hi = std::min(k.hi,k_high);
        if (k.lo>k.hi) {
            ++geometric;
            continue;
        }

        const Bounds cosine = one/sqrt(one+square(box.roll));
        Bounds hx = -cosine, hy = -cosine*box.roll;
        if (box.axis) std::swap(hx,hy);
        const Bounds factor = sqrt(one+square(box.pitch));
        const Bounds world_tilt_x = (box.x-box.z)*reciprocal_sqrt_two/k;
        const Bounds world_tilt_y = (box.x+box.z)*reciprocal_sqrt_two/k;
        const Bounds wx = factor*hx, wy = factor*hy;
        const Bounds jx = -box.pitch*hy, jy = box.pitch*hx;
        const Integer left = wing_headroom(wx-jx+world_tilt_x,wy-jy+world_tilt_y);
        const Integer right = wing_headroom(wx+jx-world_tilt_x,wy+jy-world_tilt_y);
        const Integer span_min = down(4*scale*scale,k.hi)+left+right;
        const Integer square_width = std::max(std::abs(hx.lo),std::abs(hx.hi))
                                   + std::max(std::abs(hy.lo),std::abs(hy.hi));
        const Integer span_max = (factor*(two_sqrt_two+Bounds{square_width,square_width})).hi;
        if (span_min>=span_max) {
            ++excluded;
            continue;
        }

        std::array<Bounds*,4> axes{&box.x,&box.z,&box.roll,&box.pitch};
        const std::array<Integer,4> weights = alternate ? std::array<Integer,4>{5,5,3,2}
                                                       : std::array<Integer,4>{4,4,2,1};
        Bounds* widest = axes[0];
        Integer width = 0;
        for (int i=0; i<4; ++i) {
            const Integer cost = weights[i]*(axes[i]->hi-axes[i]->lo);
            if (cost>width) {
                widest = axes[i];
                width = cost;
            }
        }
        if (width<=10) {
            std::cout<<"uncertified box "<<span_min<<' '<<span_max<<'\n';
            return 2;
        }
        const Bounds original = *widest;
        const Integer mid = (original.lo+original.hi)/2;
        deepest = std::max(deepest,++box.depth);
        widest->hi = mid;
        pending.push_back(box);
        *widest = {mid,original.hi};
        pending.push_back(box);
    }
    std::cout<<seen<<" boxes, "<<geometric<<" outside the tilt range, "
             <<excluded<<" excluded, depth "<<deepest<<'\n';
}
