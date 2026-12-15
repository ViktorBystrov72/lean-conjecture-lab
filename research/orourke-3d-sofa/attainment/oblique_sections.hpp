// Axial section bounds at the compulsory pose in OBLIQUE_GATE.md.
#pragma once
#include "gate_bounds.hpp"

namespace {
struct Sections {
    // The final pair bounds the oblique pose's full slab.
    std::array<Plane, 5> bottom, top;
    int nb = 0, nt = 0;
    Plane n, q, f, g;

    template<bool compress = false>
    bool small(Int count) const {
        Int sum = 0;
        Int reduced = (2645*D/10000+1)*8*count*count*count;
        const Int limit = volume * 8 * count * count * count;
        for (Int i = 0; i < count; ++i) {
            for (Int j = 0; j < count; ++j) {
                auto at = [=](Plane a) {
                    return Local{2*count*a.c + (2*i+1)*a.x + (2*j+1)*a.u, a.x, a.u};
                };
                Local low = at(bottom[0]), high = at(top[0]);
                for (int k = 1; k < nb-1; ++k) low = larger(low, at(bottom[k]));
                for (int k = 1; k < nt-1; ++k) high = smaller(high, at(top[k]));
                const Local l = larger(low, at(bottom[nb-1]));
                const Local h = smaller(high, at(top[nt-1]));
                Int bound = part(h,l);
                if (!bound) continue;
                const Local N = at(n), Q = at(q), F = at(f), G = at(g);
                const Local qEnd = smaller(N,Q), gEnd = smaller(F,G);
                auto both = [&](Local a, Local b) {
                    const Local an = larger(a,N), bq = smaller(b,qEnd);
                    const Local af = larger(a,F), bg = smaller(b,gEnd);
                    return part(b,larger(an,F)) + part(bg,an)
                        + part(bq,af) + part(smaller(bq,bg),a);
                };
                // Each call gives a bound on the integral on the whole cell.
                // Selecting an affine function at the center only chooses
                // which supporting inequality to integrate.
                bound = min(bound, part(h,larger(l,N)) + part(smaller(h,qEnd),l));
                if (!bound) continue;
                bound = min(bound, part(h,larger(l,F)) + part(smaller(h,gEnd),l));
                bound = min(bound, both(l,h));
                if (bound && (h.y != high.y || l.y != low.y))
                    bound = min(bound, both(low,high));
                sum += bound;
                if constexpr (compress) {
                    if (reduced <= limit) {
                        Local roof = h;
                        roof.y -= 2*count*(2050*D/1000);
                        reduced += min(bound,8*count*(1700*D/1000+1)+part(roof,l));
                    }
                    if (sum > limit && reduced > limit) return false;
                } else if (sum > limit) return false;
            }
        }
        return true;
    }
};

// The last five coordinates are pitch, circle parameter, A, B and Z0.
// If separate is true each witness must satisfy the disjunction individually.
template<bool separate, class Geometry, class Box>
bool oblique(const Geometry &data, Sections &e, Box &box) {
    auto &b = box.b;
    const auto offset = b.size()-5;
    const Range p = b[offset+0], lambda = (one-p.square()).sqrt_range();
    const auto left = circle(b[offset+1].lo), right = circle(b[offset+1].hi);
    Range C{right[0],left[0]+1}, S{left[1],right[1]+1};
    if (box.negative_cos) C = -C;
    if (box.negative_sin) S = -S;
    const Range fx = (-(p*S)-C.scale(3,4)).over(lambda);
    const Range fu = (p*C-S.scale(3,4)).over(lambda);
    const Range gx = (p*S-C.scale(4,3)).over(lambda);
    const Range gu = (-(p*C)-S.scale(4,3)).over(lambda);
    const Range zx = lambda*S, zu = -(lambda*C);
    Range &A = b[offset+2], &B = b[offset+3], &Z = b[offset+4];
    A.lo = max(A.lo,data.support(fx,fu,one));
    B.lo = max(B.lo,data.support(gx,gu,-one));
    const Int cf = div_hi(5*D/4,lambda.lo), cg = div_hi(up(5*D,3),lambda.lo);
    const Int total = cf+cg+div_hi(up((C.magnitude()+S.magnitude())*25,24),lambda.lo);
    if (A.lo+B.lo>total) return false;
    Z.lo = max(Z.lo,data.support(zx,zu,p)-D);
    Z.hi = min(Z.hi,-data.support(-zx,-zu,-p));
    if (Z.empty()) return false;
    if constexpr (separate) {
        const auto negF = data.scores(-fx,-fu,-one);
        const auto negG = data.scores(-gx,-gu,one);
        for (std::size_t i = 0; i<negF.size(); ++i) {
            if (A.lo>cf-negF[i]) B.hi = min(B.hi,cg-negG[i]);
            if (B.lo>cg-negG[i]) A.hi = min(A.hi,cf-negF[i]);
        }
    }
    A.hi = min(A.hi,total-B.lo);
    B.hi = min(B.hi,total-A.lo);
    if (A.empty() || B.empty()) return false;

    auto band = [&](Range x, Range v, Range wall, Int width, bool first) {
        const Int X = x.mid(), U = v.mid(), error = up(x.radius()+v.radius(),2);
        const Plane hi{wall.hi+up(X+U,2)+error,-X,-U};
        const Plane lo{wall.lo-width+down(X+U,2)-error,-X,-U};
        if (first) {
            e.top[e.nt++] = hi;
            e.f = lo;
        } else {
            e.bottom[e.nb++] = -hi;
            e.g = -lo;
        }
    };
    band(fx,fu,A,cf,true);
    band(gx,gu,B,cg,false);
    auto slab = [&](Range x, Range v, Range h, Range wall) {
        const Int X = x.mid(), U = v.mid(), error = up(x.radius()+v.radius(),2);
        // Never divide by a pitch below 1/256. Charge the change in
        // pitch at the worst possible height of the respective sign.
        const Int a = max(D/256,h.lo), b = max(D/256,h.hi);
        const Int d0 = a-h.lo, d1 = b-h.hi;
        const Plane hi{wall.hi+D+up(X+U,2)+error+h.width()+5*d0,-X,-U};
        const Plane lo{wall.lo+down(X+U,2)-error-h.width()-d1,-X,-U};
        e.top[e.nt++] = hi.upper(a);
        e.bottom[e.nb++] = lo.lower(b);
    };
    if (p.lo >= 0) slab(zx,zu,p,Z);
    else slab(-zx,-zu,-p,-Z-one);
    return true;
}

}  // namespace
