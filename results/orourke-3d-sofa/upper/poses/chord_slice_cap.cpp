#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>

using Int = std::int64_t;
using Wide = __int128_t;
constexpr Int S = 1000000;
struct Interval { Int lo, hi; };

// All interval endpoints use scale S. Quotients round outwards even
// when the coordinate being divided is negative.
Int down(Wide a, Int b) { return a/b-(a%b<0); }
Int up(Wide a, Int b) { return a/b+(a%b>0); }
Int root(Int x) {
    Int q=static_cast<Int>(std::sqrt(static_cast<long double>(x)));
    while(Wide(q+1)*(q+1)<=x) ++q;
    while(Wide(q)*q>x) --q;
    return q;
}
Interval add(Interval a, Interval b) { return {a.lo+b.lo,a.hi+b.hi}; }
Interval neg(Interval a) { return {-a.hi,-a.lo}; }
Interval times(Interval a, Interval b) {
    auto [l,h]=std::minmax({a.lo*b.lo,a.lo*b.hi,a.hi*b.lo,a.hi*b.hi});
    return {down(l,S),up(h,S)};
}
Int minabs(Interval a) { return std::max<Int>(0,std::max(a.lo,-a.hi)); }
Int maxabs(Interval a) { return std::max(std::abs(a.lo),std::abs(a.hi)); }
Int lower_ratio(Int a, Interval b) { return down(Wide(a)*S,a<0?b.lo:b.hi); }
Int upper_ratio(Int a, Interval b) { return up(Wide(a)*S,a<0?b.hi:b.lo); }
Interval ratio(Interval a, Interval b) {
    return {lower_ratio(a.lo,b),upper_ratio(a.hi,b)};
}
Int clipped(Interval band, Interval height, Int hole) {
    Int start=std::max({Int(0),band.lo,height.lo});
    Int end=std::min({S,band.hi,height.hi});
    return std::max<Int>(0,std::min(end,S/2-hole)-start)
         + std::max<Int>(0,end-std::max(start,S/2+hole));
}

int main(int argc, char** argv) {
    Int n=argc>1?std::stoll(argv[1]):1000;
    Int angles=argc>2?std::stoll(argv[2]):32;
    if(argc>3 || n<=0 || n>4000 || S%n || angles<=0 || angles>256)
        throw std::invalid_argument("expected transverse denominator and sine bins");
    // Scaled versions of the geometric bounds in CORNER_COUPLING.md.
    const Interval D{5740000,5744570}, H{3996700,4000000}, Z{973400,1000000};
    const Int depth=4*S-H.lo, trans_lo=-7603, trans_hi=S+3, step=S/n, sine_max=58000;
    const Interval pitch=ratio(Z,D), z_gain=ratio({2*H.lo,2*H.hi},D);
    const Int hole_axis=17*S/40-up(S*S,D.lo), hole_trans=3*D.lo/8-S;
    const Int hole_sq=hole_trans*hole_trans;
    Int best=0;
    for(Int k=0;k<angles;++k) {
        const Interval sn{down(2*sine_max*k,angles)-sine_max,
                          up(2*sine_max*(k+1),angles)-sine_max};
        const Interval cs{root(S*S-maxabs(sn)*maxabs(sn)),root(S*S-minabs(sn)*minabs(sn))+1};
        Int total=0;
        for(Int i=down(trans_lo,step);i<up(trans_hi,step);++i) {
            const Interval u{i*step,(i+1)*step};
            // Include every square meeting the enlarged diamond
            // trans_lo <= u+v,u-v <= trans_hi.
            const Int trans=std::min({u.hi-trans_lo,trans_hi-u.lo,up(trans_hi-trans_lo,2)});
            for(Int j=down(-trans,step);j<up(trans,step);++j) {
                const Interval v{j*step,(j+1)*step};
                const Interval U=add(times(cs,u),neg(times(sn,v)));
                const Interval V=add(times(sn,u),times(cs,v));
                const Interval correction=times(pitch,V);
                const Interval outgoing=add(neg(U),correction), incoming=add(U,correction);
                const Interval left{lower_ratio(incoming.lo-depth,H),upper_ratio(S+incoming.hi,H)};
                const Interval right{lower_ratio(H.lo-S+outgoing.lo,H),upper_ratio(4*S+outgoing.hi,H)};
                const Interval leakage=times(z_gain,V);
                const Interval height{lower_ratio(-(S-Z.lo)-leakage.hi,Z),
                                      upper_ratio(S-leakage.lo,Z)};
                // The rotation leaves distance from the chord unchanged.
                // Round the radius in the longitudinal coordinate down.
                const Int radial=2*(maxabs(u)*maxabs(u)+maxabs(v)*maxabs(v));
                const Int root_bound=root(down(Wide(std::max<Int>(0,hole_sq-radial))*S*S,hole_sq));
                const Int hole=down(hole_axis*root_bound,S);
                total+=clipped(left,height,hole)+clipped(right,height,hole);
            }
        }
        best=std::max(best,total);
    }
    const Int cap=up(Wide(2)*D.hi*best,S*n*n);
    std::cout<<cap<<'/'<<S<<'\n';
    return cap<15*S/8?0:2;
}
