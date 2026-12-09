// Exact interval attempt to cover the central square by four empty chord-ball
// sections at one of four contact-dependent heights for each parameter box.
// A successful run is a certificate only for this parameterized contact model.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <optional>
#include <vector>

#include "../upper/poses/polar_interval.hpp"

using namespace polar_interval;

constexpr Bounds zero{0,0};
constexpr Bounds one{scale,scale};
constexpr Bounds two{2*scale,2*scale};
constexpr Bounds three{3*scale,3*scale};
constexpr Bounds four{4*scale,4*scale};

namespace high_interval {
using WideInt = __int128_t;
constexpr WideInt scale = 1000000000000LL;

struct Bounds { WideInt lo,hi; };

WideInt down(WideInt n, WideInt d) {
    return n/d-(n%d<0);
}

WideInt up(WideInt n, WideInt d) {
    return n/d+(n%d>0);
}

Bounds operator+(Bounds a, Bounds b) { return {a.lo+b.lo,a.hi+b.hi}; }
Bounds operator-(Bounds a) { return {-a.hi,-a.lo}; }
Bounds operator-(Bounds a, Bounds b) { return a+(-b); }

Bounds operator*(Bounds a, Bounds b) {
    const std::array<WideInt,4> products{
        a.lo*b.lo,a.lo*b.hi,a.hi*b.lo,a.hi*b.hi};
    const auto [lo,hi]=std::minmax_element(products.begin(),products.end());
    return {down(*lo,scale),up(*hi,scale)};
}

Bounds operator/(Bounds a, Bounds b) {
    if (b.lo<=0) throw std::logic_error("high interval division needs positive divisor");
    return a*Bounds{down(scale*scale,b.hi),up(scale*scale,b.lo)};
}

WideInt abs(WideInt x) { return x<0 ? -x : x; }

WideInt isqrt(WideInt value) {
    WideInt root=0;
    for (WideInt bit=WideInt(1)<<60;bit;bit>>=1) {
        const WideInt candidate=root+bit;
        if (candidate*candidate<=value) root=candidate;
    }
    return root;
}

Bounds square(Bounds x) {
    const WideInt minabs=(x.lo<=0 && x.hi>=0) ? 0 : std::min(abs(x.lo),abs(x.hi));
    const WideInt maxabs=std::max(abs(x.lo),abs(x.hi));
    return {down(minabs*minabs,scale),up(maxabs*maxabs,scale)};
}

Bounds sqrt(Bounds x) {
    if (x.lo<0) throw std::logic_error("high interval sqrt needs nonnegative input");
    return {isqrt(x.lo*scale),isqrt(x.hi*scale)+1};
}

Bounds fromCoarse(Integer x) {
    return {WideInt(x)*1000000,WideInt(x)*1000000};
}

Bounds fromCoarse(::polar_interval::Bounds x) {
    return {WideInt(x.lo)*1000000,WideInt(x.hi)*1000000};
}

Bounds rational(WideInt numerator, WideInt denominator) {
    return {down(numerator*scale,denominator),up(numerator*scale,denominator)};
}
} // namespace high_interval

struct ParamBox {
    Bounds c, d, alpha, beta, k;
    int depth = 0;
};

struct DiskSection {
    Bounds dx, dz, y_gap, height_offset;
    Integer corner_x, corner_z;
};

using Balls = std::array<DiskSection,4>;
using HBounds = high_interval::Bounds;
using HInt = high_interval::WideInt;

struct ParamBoxHi {
    HBounds c,d,alpha,beta,k;
    int depth=0;
};

struct DiskSectionHi {
    HBounds dx,dz,y_gap,height_offset;
    HInt corner_x,corner_z;
};

using BallsHi=std::array<DiskSectionHi,4>;

struct Dual {
    Bounds value;
    std::array<Bounds,5> derivative;
};

Dual dual_variable(Bounds value, std::size_t index) {
    Dual result{value,{}};
    result.derivative[index]={scale,scale};
    for (std::size_t i=0;i<result.derivative.size();++i)
        if (i!=index) result.derivative[i]={0,0};
    return result;
}

Dual dual_constant(Bounds value) { return {value,{}}; }

Dual dual_add(Dual a, Dual b) {
    Dual result{a.value+b.value,{}};
    for (std::size_t i=0;i<result.derivative.size();++i)
        result.derivative[i]=a.derivative[i]+b.derivative[i];
    return result;
}

Dual dual_neg(Dual a) {
    Dual result{-a.value,{}};
    for (std::size_t i=0;i<result.derivative.size();++i)
        result.derivative[i]=-a.derivative[i];
    return result;
}

Dual dual_sub(Dual a, Dual b) { return dual_add(a,dual_neg(b)); }

Dual dual_mul(Dual a, Dual b) {
    Dual result{a.value*b.value,{}};
    for (std::size_t i=0;i<result.derivative.size();++i)
        result.derivative[i]=a.derivative[i]*b.value+a.value*b.derivative[i];
    return result;
}

Dual dual_scale(Integer factor, Dual a) {
    const Bounds coefficient{factor*scale,factor*scale};
    Dual result{coefficient*a.value,{}};
    for (std::size_t i=0;i<result.derivative.size();++i)
        result.derivative[i]=coefficient*a.derivative[i];
    return result;
}

Dual dual_square(Dual a) {
    Dual result{square(a.value),{}};
    const Bounds two{2*scale,2*scale};
    for (std::size_t i=0;i<result.derivative.size();++i)
        result.derivative[i]=two*a.value*a.derivative[i];
    return result;
}

Dual dual_inverse(Dual a) {
    Dual result{one/a.value,{}};
    const Bounds denominator=square(a.value);
    for (std::size_t i=0;i<result.derivative.size();++i)
        result.derivative[i]=-(a.derivative[i]/denominator);
    return result;
}

Dual dual_div(Dual a, Dual b) { return dual_mul(a,dual_inverse(b)); }

Dual contact_polynomial_dual(Dual c, Dual d, Dual alpha, Dual beta, Dual k) {
    const Dual lam=dual_div(c,alpha), mu=dual_div(d,beta);
    const Dual c2=dual_square(c), d2=dual_square(d), k2=dual_square(k);
    const Dual sum=dual_add(c2,d2), product=dual_mul(c2,d2);
    const Dual k3=dual_mul(k2,k);
    const Dual coefficient=dual_sub(dual_add(dual_mul(lam,d2),dual_mul(mu,c2)),
                                    dual_scale(4,sum));
    return dual_add(
        dual_sub(dual_sub(dual_add(lam,mu),dual_scale(2,dual_mul(k,sum))),
                 dual_scale(2,dual_mul(k3,product))),
        dual_mul(k2,coefficient));
}

Dual contact_polynomial(const ParamBox& p) {
    return contact_polynomial_dual(dual_variable(p.c,0),dual_variable(p.d,1),
        dual_variable(p.alpha,2),dual_variable(p.beta,3),dual_variable(p.k,4));
}

Dual boundary_contact_polynomial(const ParamBox& p) {
    const Dual c=dual_variable(p.c,0), alpha=dual_variable(p.alpha,1);
    const Dual beta=dual_variable(p.beta,2), k=dual_variable(p.k,3);
    const Dual d=dual_inverse(dual_sub(dual_constant(one),dual_mul(alpha,k)));
    return contact_polynomial_dual(c,d,alpha,beta,k);
}

high_interval::Bounds high_contact_polynomial(high_interval::Bounds c,
    high_interval::Bounds d, high_interval::Bounds alpha,
    high_interval::Bounds beta, high_interval::Bounds k) {
    using high_interval::Bounds;
    const Bounds oneHi{high_interval::scale,high_interval::scale};
    const Bounds twoHi{2*high_interval::scale,2*high_interval::scale};
    const Bounds fourHi{4*high_interval::scale,4*high_interval::scale};
    const Bounds lam=c/alpha, mu=d/beta;
    const Bounds c2=high_interval::square(c), d2=high_interval::square(d);
    const Bounds k2=high_interval::square(k), k3=k2*k;
    const Bounds sum=c2+d2, product=c2*d2;
    const Bounds coefficient=lam*d2+mu*c2-fourHi*sum;
    return lam+mu-twoHi*k*sum-twoHi*k3*product+k2*coefficient;
}

high_interval::Bounds exact_contact_polynomial_at_corner(const ParamBox& p) {
    using high_interval::Bounds;
    const Bounds c=high_interval::fromCoarse(p.c.lo), d=high_interval::fromCoarse(p.d.lo);
    const Bounds alpha=high_interval::fromCoarse(p.alpha.lo);
    const Bounds beta=high_interval::fromCoarse(p.beta.lo);
    const Bounds k=high_interval::fromCoarse(p.k.lo);
    return high_contact_polynomial(c,d,alpha,beta,k);
}

high_interval::Bounds exact_boundary_contact_polynomial(
    Integer c, Integer alpha, Integer beta, Integer k) {
    using high_interval::Bounds;
    const Bounds oneHi{high_interval::scale,high_interval::scale};
    const Bounds ch=high_interval::fromCoarse(c), ah=high_interval::fromCoarse(alpha);
    const Bounds bh=high_interval::fromCoarse(beta), kh=high_interval::fromCoarse(k);
    const Bounds d=oneHi/(oneHi-ah*kh);
    return high_contact_polynomial(ch,d,ah,bh,kh);
}

// If every partial derivative has a fixed sign on the box, P is coordinatewise
// monotone there. Evaluate its maximizing corner with outward interval
// arithmetic so dependency in the full-box polynomial cannot keep an
// infeasible box alive.
std::optional<bool> contact_monotone_corner_negative(const ParamBox& p) {
    const Dual range=contact_polynomial(p);
    std::array<Bounds,5> intervals{p.c,p.d,p.alpha,p.beta,p.k};
    std::array<Integer,5> corner{};
    for (std::size_t i=0;i<intervals.size();++i) {
        if (range.derivative[i].lo>=0) corner[i]=intervals[i].hi;
        else if (range.derivative[i].hi<=0) corner[i]=intervals[i].lo;
        else return std::nullopt;
    }
    ParamBox corner_box=p;
    corner_box.c={corner[0],corner[0]};
    corner_box.d={corner[1],corner[1]};
    corner_box.alpha={corner[2],corner[2]};
    corner_box.beta={corner[3],corner[3]};
    corner_box.k={corner[4],corner[4]};
    return exact_contact_polynomial_at_corner(corner_box).hi<0;
}

bool rz_boundary_prunes(const ParamBox& p) {
    if (p.k.hi>=0) return false;
    const Dual range=contact_polynomial(p);
    if (range.derivative[1].lo<=0) return false;
    const auto high_box=[](Bounds x) {
        return high_interval::Bounds{high_interval::WideInt(x.lo)*1000000,
                                     high_interval::WideInt(x.hi)*1000000};
    };
    const high_interval::Bounds oneHi{high_interval::scale,high_interval::scale};
    const auto alpha=high_box(p.alpha), k=high_box(p.k);
    const auto denominator=oneHi-alpha*k;
    if (denominator.lo<=0) return false;
    const auto d_limit=oneHi/denominator;
    const high_interval::WideInt d_lo=high_interval::WideInt(p.d.lo)*1000000;
    const high_interval::WideInt d_hi=high_interval::WideInt(p.d.hi)*1000000;
    if (d_limit.hi<d_lo) return true;
    if (d_limit.hi>=d_hi) return false;
    const Dual boundary=boundary_contact_polynomial(p);
    const std::array<Bounds,4> boundary_ranges{p.c,p.alpha,p.beta,p.k};
    std::array<Integer,4> maximizing{};
    bool monotone=true;
    for (std::size_t i=0;i<boundary_ranges.size();++i) {
        const Bounds derivative=boundary.derivative[i];
        if (derivative.lo>=0) maximizing[i]=boundary_ranges[i].hi;
        else if (derivative.hi<=0) maximizing[i]=boundary_ranges[i].lo;
        else { monotone=false; break; }
    }
    if (monotone && exact_boundary_contact_polynomial(
            maximizing[0],maximizing[1],maximizing[2],maximizing[3]).hi<0)
        return true;
    const auto p_upper=high_contact_polynomial(high_box(p.c),
        {d_limit.hi,d_limit.hi},alpha,high_box(p.beta),k);
    return p_upper.hi<0;
}

bool possible_contact(const ParamBox& p, Bounds& sx, Bounds& rz) {
    const Bounds lam = p.c/p.alpha, mu = p.d/p.beta;
    if ((lam+mu).lo>4*scale) return false;
    if ((p.alpha+p.beta).hi<300000) return false;
    const Bounds c2 = square(p.c), d2 = square(p.d);
    const Bounds k2 = square(p.k);
    const Bounds k3 = k2*p.k;
    const Bounds ab=p.alpha*p.beta, S=c2+d2, T=c2*d2;
    // Multiplying by alpha*beta>0 removes the division dependency.
    const Bounds second_order_num=p.c*p.beta+p.d*p.alpha
        -two*p.k*S*ab-two*k3*T*ab
        +k2*(p.c*p.beta*d2+p.d*p.alpha*c2-four*S*ab);
    const Bounds second_order=lam+mu-two*p.k*S-two*k3*T
        +k2*(lam*d2+mu*c2-four*S);
    if (std::min(second_order_num.hi,second_order.hi)<0) return false;
    if (const auto corner_negative=contact_monotone_corner_negative(p);
        corner_negative && *corner_negative) return false;
    if (rz_boundary_prunes(p)) return false;
    sx = p.c*(one-p.beta*p.k);
    rz = one-p.d+p.alpha*p.k*p.d;
    const auto hi=[&](Integer x) { return high_interval::fromCoarse(x); };
    const high_interval::Bounds hiOne{high_interval::scale,high_interval::scale};
    if (p.k.hi<=0) {
        const auto sxMin=hi(p.c.lo)*(hiOne-hi(p.beta.lo)*hi(p.k.hi));
        const auto sxMax=hi(p.c.hi)*(hiOne-hi(p.beta.hi)*hi(p.k.lo));
        const auto rzMin=hiOne-hi(p.d.hi)*(hiOne-hi(p.alpha.hi)*hi(p.k.lo));
        const auto rzMax=hiOne-hi(p.d.lo)*(hiOne-hi(p.alpha.lo)*hi(p.k.hi));
        const Bounds sxMono{down(sxMin.lo,1000000),up(sxMax.hi,1000000)};
        const Bounds rzMono{down(rzMin.lo,1000000),up(rzMax.hi,1000000)};
        sx={std::max(sx.lo,sxMono.lo),std::min(sx.hi,sxMono.hi)};
        rz={std::max(rz.lo,rzMono.lo),std::min(rz.hi,rzMono.hi)};
    } else if (p.k.lo>=0 && (one-p.beta*p.k).lo>=0 && (one-p.alpha*p.k).lo>=0) {
        const auto sxMin=hi(p.c.lo)*(hiOne-hi(p.beta.hi)*hi(p.k.hi));
        const auto sxMax=hi(p.c.hi)*(hiOne-hi(p.beta.lo)*hi(p.k.lo));
        const auto rzMin=hiOne-hi(p.d.hi)*(hiOne-hi(p.alpha.lo)*hi(p.k.lo));
        const auto rzMax=hiOne-hi(p.d.lo)*(hiOne-hi(p.alpha.hi)*hi(p.k.hi));
        const Bounds sxMono{down(sxMin.lo,1000000),up(sxMax.hi,1000000)};
        const Bounds rzMono{down(rzMin.lo,1000000),up(rzMax.hi,1000000)};
        sx={std::max(sx.lo,sxMono.lo),std::min(sx.hi,sxMono.hi)};
        rz={std::max(rz.lo,rzMono.lo),std::min(rz.hi,rzMono.hi)};
    }
    if (sx.hi<0 || sx.lo>scale || rz.hi<0 || rz.lo>scale) return false;
    if (sx.lo>sx.hi || rz.lo>rz.hi) return false;
    sx.lo = std::max<Integer>(0,sx.lo);
    sx.hi = std::min<Integer>(scale,sx.hi);
    rz.lo = std::max<Integer>(0,rz.lo);
    rz.hi = std::min<Integer>(scale,rz.hi);
    return true;
}

std::array<Bounds,4> contact_height_offsets(const Bounds& alpha,
                                             const Bounds& beta,
                                             int plane) {
    const Bounds half=rational(1,2);
    switch (plane) {
    case 0: return {zero,beta*half,alpha*half,(beta-alpha)*half};
    case 1: return {beta*half,zero,(alpha+beta)*half,alpha*half};
    case 2: return {alpha*half,(alpha+beta)*half,zero,-beta*half};
    default:return {(beta-alpha)*half,-alpha*half,beta*half,zero};
    }
}

std::array<HBounds,4> contact_height_offsets_hi(const HBounds& alpha,
                                                 const HBounds& beta,
                                                 int plane) {
    const HBounds zeroH{0,0};
    const HBounds half=high_interval::rational(1,2);
    switch (plane) {
    case 0: return {zeroH,beta*half,alpha*half,(beta-alpha)*half};
    case 1: return {beta*half,zeroH,(alpha+beta)*half,alpha*half};
    case 2: return {alpha*half,(alpha+beta)*half,zeroH,-beta*half};
    default:return {(beta-alpha)*half,-alpha*half,beta*half,zeroH};
    }
}

Balls contact_balls(const ParamBox& p, Bounds sx, Bounds rz, int plane) {
    const Bounds one_minus_d = one-p.d;
    const Bounds one_minus_c = one-p.c;
    const Bounds one_minus_sx = one-sx;
    const Bounds u = p.alpha+p.beta;
    const Bounds y_ps = four+p.beta;
    const Bounds y_rq = four+p.alpha;
    const Bounds y_rs = four+u;
    const auto height=contact_height_offsets(p.alpha,p.beta,plane);
    return {{
        {p.c,-p.d,four,height[0],0,scale},
        {sx,one_minus_d,y_ps,height[1],0,0},
        {-one_minus_c,-(one-rz),y_rq,height[2],scale,scale},
        {-one_minus_sx,rz,y_rs,height[3],scale,0}
    }};
}

bool possible_contact_hi(const ParamBoxHi& p,HBounds& sx,HBounds& rz) {
    using high_interval::rational;
    const HBounds oneH{high_interval::scale,high_interval::scale};
    const HBounds fourH{4*high_interval::scale,4*high_interval::scale};
    const HBounds twoH{2*high_interval::scale,2*high_interval::scale};
    const HBounds lam=p.c/p.alpha,mu=p.d/p.beta;
    if ((lam+mu).lo>fourH.lo) return false;
    if ((p.alpha+p.beta).hi<rational(3,10).lo) return false;
    const HBounds c2=high_interval::square(p.c),d2=high_interval::square(p.d);
    const HBounds k2=high_interval::square(p.k),k3=k2*p.k;
    const HBounds ab=p.alpha*p.beta,S=c2+d2,T=c2*d2;
    const HBounds q=p.c*p.beta+p.d*p.alpha-twoH*p.k*S*ab-twoH*k3*T*ab
        +k2*(p.c*p.beta*d2+p.d*p.alpha*c2-fourH*S*ab);
    if (q.hi<0) return false;
    sx=p.c*(oneH-p.beta*p.k);
    rz=oneH-p.d+p.alpha*p.k*p.d;
    if (sx.hi<0 || sx.lo>oneH.hi || rz.hi<0 || rz.lo>oneH.hi) return false;
    sx={std::max<HInt>(0,sx.lo),std::min<HInt>(oneH.hi,sx.hi)};
    rz={std::max<HInt>(0,rz.lo),std::min<HInt>(oneH.hi,rz.hi)};
    return sx.lo<=sx.hi && rz.lo<=rz.hi;
}

BallsHi contact_balls_hi(const ParamBoxHi& p,HBounds sx,HBounds rz,int plane) {
    const HBounds oneH{high_interval::scale,high_interval::scale};
    const HBounds fourH{4*high_interval::scale,4*high_interval::scale};
    const HBounds one_minus_d=oneH-p.d,one_minus_c=oneH-p.c;
    const HBounds one_minus_sx=oneH-sx,u=p.alpha+p.beta;
    const auto height=contact_height_offsets_hi(p.alpha,p.beta,plane);
    return {{
        {p.c,-p.d,fourH,height[0],0,high_interval::scale},
        {sx,one_minus_d,fourH+p.beta,height[1],0,0},
        {-one_minus_c,-(oneH-rz),fourH+p.alpha,height[2],
            high_interval::scale,high_interval::scale},
        {-one_minus_sx,rz,fourH+u,height[3],high_interval::scale,0}
    }};
}

bool disk_covers_hi(const DiskSectionHi& disk,HBounds x,HBounds z) {
    using high_interval::rational;
    const HBounds wx=x-HBounds{disk.corner_x,disk.corner_x};
    const HBounds wz=z-HBounds{disk.corner_z,disk.corner_z};
    const HBounds transverse_sq=high_interval::square(disk.dx)+high_interval::square(disk.dz);
    const HBounds diameter=high_interval::sqrt(
        high_interval::square(disk.y_gap)+transverse_sq);
    const HBounds margin=HBounds{high_interval::scale,high_interval::scale}
        +rational(9,64)*high_interval::square(disk.y_gap)
        -high_interval::square(disk.height_offset)-high_interval::square(wx)
        -high_interval::square(wz)+wx*disk.dx+wz*disk.dz
        -rational(7,64)*transverse_sq-rational(3,4)*diameter;
    return margin.lo>0;
}

bool cover_cell_hi(const BallsHi& balls,HBounds x,HBounds z,int depth,
                   std::uint64_t& cells) {
    ++cells;
    for (const auto& ball:balls) if (disk_covers_hi(ball,x,z)) return true;
    if (depth>=48) return false;
    if (x.hi-x.lo>=z.hi-z.lo) {
        const HInt mid=(x.lo+x.hi)/2;
        if (mid==x.lo || mid==x.hi) return false;
        return cover_cell_hi(balls,{x.lo,mid},z,depth+1,cells)
            && cover_cell_hi(balls,{mid,x.hi},z,depth+1,cells);
    }
    const HInt mid=(z.lo+z.hi)/2;
    if (mid==z.lo || mid==z.hi) return false;
    return cover_cell_hi(balls,x,{z.lo,mid},depth+1,cells)
        && cover_cell_hi(balls,x,{mid,z.hi},depth+1,cells);
}

bool cover_high_box(const ParamBox& coarse,std::uint64_t& nodes,std::uint64_t& cells) {
    auto lift=[](Bounds x) { return high_interval::fromCoarse(x); };
    ParamBoxHi root{lift(coarse.c),lift(coarse.d),lift(coarse.alpha),lift(coarse.beta),lift(coarse.k),0};
    const std::array<HBounds,5> initial{root.c,root.d,root.alpha,root.beta,root.k};
    std::array<HInt,5> initial_width{};
    for (std::size_t i=0;i<initial.size();++i)
        initial_width[i]=initial[i].hi-initial[i].lo;
    std::vector<ParamBoxHi> pending{root};
    std::uint64_t accepted=0,discarded=0;
    constexpr std::uint64_t max_nodes=20000000;
    while (!pending.empty()) {
        ParamBoxHi p=pending.back(); pending.pop_back(); ++nodes;
        if (nodes>max_nodes) {
            std::cerr<<"High-precision contact cover reached its node limit: "
                     <<accepted<<" covered, "<<discarded<<" infeasible, "
                     <<cells<<" section cells, "<<pending.size()<<" pending.\n";
            return false;
        }
        HBounds sx,rz;
        if (!possible_contact_hi(p,sx,rz)) { ++discarded; continue; }
        bool covered=false;
        for (int plane=0;plane<4 && !covered;++plane) {
            const BallsHi balls=contact_balls_hi(p,sx,rz,plane);
            covered=cover_cell_hi(balls,{0,high_interval::scale},
                                  {0,high_interval::scale},0,cells);
        }
        if (covered) {
            ++accepted;
            continue;
        }
        if (nodes%100000==0)
            std::clog<<"high cover "<<nodes<<" boxes, "<<accepted<<" covered, "
                     <<discarded<<" infeasible, "<<cells<<" cells\n";
        if (p.depth>=120) return false;
        const std::array<HBounds,5> ranges{p.c,p.d,p.alpha,p.beta,p.k};
        std::size_t axis=ranges.size(); long double widest=-1;
        for (std::size_t i=0;i<ranges.size();++i) {
            if (ranges[i].hi-ranges[i].lo<=1) continue;
            const long double ratio=static_cast<long double>(ranges[i].hi-ranges[i].lo)
                /static_cast<long double>(initial_width[i]);
            if (ratio>widest) { widest=ratio; axis=i; }
        }
        if (axis==ranges.size()) return false;
        const HBounds range=ranges[axis];
        const HInt mid=(range.lo+range.hi)/2;
        ParamBoxHi left=p,right=p; ++left.depth; ++right.depth;
        auto assign=[&](ParamBoxHi& q,HInt lo,HInt hi) {
            switch(axis) {
            case 0:q.c={lo,hi};break; case 1:q.d={lo,hi};break;
            case 2:q.alpha={lo,hi};break; case 3:q.beta={lo,hi};break;
            default:q.k={lo,hi};break;
            }
        };
        assign(left,range.lo,mid); assign(right,mid,range.hi);
        pending.push_back(left); pending.push_back(right);
    }
    return true;
}

high_interval::Bounds disk_margin(const DiskSection& disk,
                                  high_interval::Bounds x,
                                  high_interval::Bounds z) {
    using high_interval::Bounds;
    const Bounds xh=x, zh=z;
    const Bounds dx=high_interval::fromCoarse(disk.dx), dz=high_interval::fromCoarse(disk.dz);
    const Bounds y=high_interval::fromCoarse(disk.y_gap);
    const Bounds h=high_interval::fromCoarse(disk.height_offset);
    const Bounds wx=xh-Bounds{high_interval::WideInt(disk.corner_x)*1000000,
                              high_interval::WideInt(disk.corner_x)*1000000};
    const Bounds wz=zh-Bounds{high_interval::WideInt(disk.corner_z)*1000000,
                              high_interval::WideInt(disk.corner_z)*1000000};
    const Bounds transverse_sq=high_interval::square(dx)+high_interval::square(dz);
    const Bounds diameter=high_interval::sqrt(high_interval::square(y)+transverse_sq);
    // Expand (3D/8-1)^2-height_offset^2-|w-(dx,dz)/2|^2.
    // This keeps the repeated transverse square in a single interval term.
    const Bounds margin=Bounds{high_interval::scale,high_interval::scale}
        +high_interval::rational(9,64)*high_interval::square(y)
        -high_interval::square(h)-high_interval::square(wx)-high_interval::square(wz)
        +wx*dx+wz*dz-high_interval::rational(7,64)*transverse_sq
        -high_interval::rational(3,4)*diameter;
    return margin;
}

bool disk_covers(const DiskSection& disk, high_interval::Bounds x,
                 high_interval::Bounds z) {
    // For fixed contact parameters the margin is concave quadratic in the
    // target coordinates, so its minimum on this rectangle is at a corner.
    for (const high_interval::WideInt px : {x.lo,x.hi})
        for (const high_interval::WideInt pz : {z.lo,z.hi})
            if (disk_margin(disk,{px,px},{pz,pz}).lo<=0) return false;
    return true;
}

// A convex squared distance attains its maximum on a rectangle at a corner;
// the interval calculation encloses all parameter choices in this box.
bool cover_section_cell(const Balls& balls, high_interval::Bounds x,
                       high_interval::Bounds z, int depth,
                       int max_depth, std::uint64_t& cells,
                       high_interval::Bounds& failed_x,
                       high_interval::Bounds& failed_z) {
    ++cells;
    for (const auto& ball : balls)
        if (disk_covers(ball,x,z)) return true;
    if (depth==max_depth) {
        failed_x=x; failed_z=z;
        return false;
    }
    if (x.hi-x.lo>=z.hi-z.lo) {
        const high_interval::WideInt mid=(x.lo+x.hi)/2;
        if (mid==x.lo || mid==x.hi) { failed_x=x; failed_z=z; return false; }
        return cover_section_cell(balls,{x.lo,mid},z,depth+1,max_depth,cells,failed_x,failed_z)
            && cover_section_cell(balls,{mid,x.hi},z,depth+1,max_depth,cells,failed_x,failed_z);
    }
    const high_interval::WideInt mid=(z.lo+z.hi)/2;
    if (mid==z.lo || mid==z.hi) { failed_x=x; failed_z=z; return false; }
    return cover_section_cell(balls,x,{z.lo,mid},depth+1,max_depth,cells,failed_x,failed_z)
        && cover_section_cell(balls,x,{mid,z.hi},depth+1,max_depth,cells,failed_x,failed_z);
}

bool cover_square(const ParamBox& p, int plane, std::uint64_t& cells,
                  high_interval::Bounds& failed_x, high_interval::Bounds& failed_z) {
    Bounds sx,rz;
    if (!possible_contact(p,sx,rz)) return true;
    const Balls balls=contact_balls(p,sx,rz,plane);
    return cover_section_cell(balls,{0,high_interval::scale},{0,high_interval::scale},
                              0,60,cells,failed_x,failed_z);
}

int main() {
    const Bounds alpha_min=rational(3,37);
    std::vector<ParamBox> pending{{{300000,700000},{300000,700000},
        {alpha_min.lo,scale},{alpha_min.lo,scale},
        {rational(-140,9).lo,rational(11,4).hi},0}};
    const std::array<Integer,5> initial_width{
        400000,400000,scale-alpha_min.lo,scale-alpha_min.lo,
        rational(11,4).hi-rational(-140,9).lo};
    std::uint64_t visited=0, discarded=0, accepted=0, cells=0;
    constexpr std::uint64_t max_nodes=5000000;
    while (!pending.empty()) {
        ParamBox p=pending.back();
        pending.pop_back();
        ++visited;
        if (visited>max_nodes) {
            std::cerr<<"Node limit reached with "<<pending.size()<<" boxes pending.\n";
            return 2;
        }
        Bounds sx,rz;
        if (!possible_contact(p,sx,rz)) {
            ++discarded;
            continue;
        }
        high_interval::Bounds failed_x{0,high_interval::scale},
                               failed_z{0,high_interval::scale};
        int covered_plane=-1;
        for (int plane=0;plane<4 && covered_plane<0;++plane) {
            if (cover_square(p,plane,cells,failed_x,failed_z))
                covered_plane=plane;
        }
        if (covered_plane>=0) {
            ++accepted;
            continue;
        }
        if (p.depth>=100) {
            std::uint64_t high_nodes=0,high_cells=0;
            if (cover_high_box(p,high_nodes,high_cells)) {
                ++accepted;
                cells+=high_cells;
                continue;
            }
            std::cerr<<"Unresolved box at depth "<<p.depth<<".\n";
            for (const Bounds x : {p.c,p.d,p.alpha,p.beta,p.k})
                std::cerr<<'['<<x.lo<<','<<x.hi<<"] ";
            std::cerr<<" section ["<<static_cast<long long>(failed_x.lo)<<','
                     <<static_cast<long long>(failed_x.hi)<<"] x ["
                     <<static_cast<long long>(failed_z.lo)<<','
                     <<static_cast<long long>(failed_z.hi)<<"] (1e-12 units)\n";
            const Dual deriv=contact_polynomial(p);
            const auto high_box=[](Bounds x) {
                return high_interval::Bounds{high_interval::WideInt(x.lo)*1000000,
                                             high_interval::WideInt(x.hi)*1000000};
            };
            const high_interval::Bounds hiOne{high_interval::scale,high_interval::scale};
            const auto denominator=hiOne-high_box(p.alpha)*high_box(p.k);
            const auto dlim=hiOne/denominator;
            const auto pb=high_contact_polynomial(high_box(p.c),{dlim.hi,dlim.hi},
                                                   high_box(p.alpha),high_box(p.beta),high_box(p.k));
            std::cerr<<"d-upper allowed ["<<static_cast<long long>(dlim.lo)<<','
                     <<static_cast<long long>(dlim.hi)<<"], box d-hi "
                     <<static_cast<long long>(high_interval::WideInt(p.d.hi)*1000000)<<", P_d ["
                     <<deriv.derivative[1].lo<<','<<deriv.derivative[1].hi
                     <<"], boundary P-hi "<<static_cast<long long>(pb.hi)
                     <<"; high fallback "<<high_nodes<<" boxes, "<<high_cells<<" cells.\n";
            return 2;
        }
        const std::array<Bounds,5> ranges{p.c,p.d,p.alpha,p.beta,p.k};
        std::size_t axis=ranges.size();
        long double widest=-1;
        for (std::size_t i=0;i<ranges.size();++i) {
            if (ranges[i].hi-ranges[i].lo<=1) continue;
            const long double scaled=static_cast<long double>(ranges[i].hi-ranges[i].lo)
                                     /initial_width[i];
            if (scaled>widest) { widest=scaled; axis=i; }
        }
        if (axis==ranges.size()) {
            std::uint64_t high_nodes=0,high_cells=0;
            if (cover_high_box(p,high_nodes,high_cells)) {
                ++accepted;
                cells+=high_cells;
                continue;
            }
            std::cerr<<"Parameter precision exhausted in unresolved box.\n";
            for (const Bounds x : ranges)
                std::cerr<<'['<<x.lo<<','<<x.hi<<"] ";
            std::cerr<<'\n';
            return 2;
        }
        const Bounds range=ranges[axis];
        const Integer mid=(range.lo+range.hi)/2;
        ParamBox left=p,right=p;
        ++left.depth; ++right.depth;
        auto set_axis=[&](ParamBox& q, Integer lo, Integer hi) {
            switch (axis) {
            case 0: q.c={lo,hi}; break;
            case 1: q.d={lo,hi}; break;
            case 2: q.alpha={lo,hi}; break;
            case 3: q.beta={lo,hi}; break;
            default: q.k={lo,hi}; break;
            }
        };
        set_axis(left,range.lo,mid);
        set_axis(right,mid,range.hi);
        pending.push_back(left);
        pending.push_back(right);
        if (visited%100000==0)
            std::clog<<visited<<" parameter boxes, "<<accepted<<" covered, "
                     <<discarded<<" infeasible, "<<cells<<" spatial cells\n";
    }
    std::cout<<"Certified all central contact parameter boxes: "<<visited
             <<" boxes, "<<accepted<<" covered, "<<discarded
             <<" infeasible; "<<cells<<" spatial cells.\n";
}
