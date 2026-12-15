// Integer certificate for PAIRED_GATE.md. Build as C++20.
#include "oblique_sections.hpp"

// Define WIDE_LOW for the version using arbitrary low outer witnesses.
// WIDE_PLANAR covers the extra planar parameter interval.
namespace {
#if defined(WIDE_PLANAR) && !defined(WIDE_LOW)
#error WIDE_PLANAR requires WIDE_LOW
#endif
constexpr int slices = 16;
constexpr int jobs = 8*slices;

struct Box {
    // R, d, e, z, p, circle parameter, A, B, Z0.
    std::array<Range,9> b;
    bool negative_cos, negative_sin;
};

struct Geometry {
    Range R, d, e, w, S, T;
    Int delta, xN, uN, depth, lowU, high, zLower, u0Lower, u1Upper;

    // A lower bound for the form at each of the eight witnesses.
    // Each index denotes the same material point for every call.
    std::array<Int,8> scores(Range x, Range v, Range h) const {
        const Int X = x.mid(), U = v.mid();
        const Int pay = up(X+U,2)+up(x.radius()+v.radius(),2);
        const Range h0{h.lo,h.lo};
        const Int n = mul_lo(h.lo>=0 ? T.lo : T.hi,h.lo)
            + mul_lo(min<Int>(0,X+(h0*R).lo),xN)
            + mul_lo(min<Int>(0,U+(h0*d).lo),uN);
        const Int q = -h.hi+U-mul_hi(delta,max({Int(0),-h.hi,
            div_hi(-X,S.lo),div_hi(U,e.lo)}));
        const Int low = X+mul_lo(U,U<0 ? lowU : zLower)
            + mul_lo(h.hi,h.hi>0 ? -D : -depth);
        const Int top = X+min<Int>(U,0)+mul_lo(h.lo,h.lo>0 ? high : height);
        const Int contact = mul_lo(U,U>=0 ? w.lo : w.hi);
        const Int end = -h.hi+min<Int>(0,X)+min<Int>(0,U);
        const Int u0 = min<Int>(0,X)+(h*Range{u0Lower,height}).lo;
        const Int u1 = min<Int>(0,X)+U+(h*Range{-D,u1Upper}).lo;
        return {n-pay,q-pay,low-pay,top-pay,contact-pay,end-pay,u0-pay,u1-pay};
    }
    Int support(Range x, Range v, Range h) const {
        const auto values = scores(x,v,h);
        return *std::max_element(values.begin(),values.end());
    }

    bool backward(Sections &a, Box &box) {
        auto &b = box.b;
        R = b[0];
        d = b[1];
        e = b[2];
        Range &z = b[3];  // the positive part of the actual lower wall
        S = (one+d*e).over(R);
        S.hi = min(S.hi,root(2*e.hi)+1);
        if (S.empty()) return false;
        const Range Q = (one+S.square()+e.square()).sqrt_range();
        const Range N = (one+R.square()+d.square()).sqrt_range();
        Int W = min(D,D-div_lo(Q.lo-D,e.hi));
        if (d.lo>0) W = min(W,div_hi(R.hi-13*D/10,d.lo));
        z.hi = min(z.hi,W);
        if (z.empty() || N.lo>height+mul_hi(d.hi,W)) return false;

        // Equivalent expressions for the same coefficients tighten intervals.
        const Range denom = R+S, c = (e-d).over(denom);
        const Range k0 = (d*S+R*e).over(denom), k1 = e-S*c, k2 = d+R*c;
        const Range K{max({k0.lo,k1.lo,k2.lo,min(d.lo,e.lo)}),
                      min({k0.hi,k1.hi,k2.hi,max(d.hi,e.hi)})};
        if (K.empty()) return false;
        const Int H = min((N*Q).over(denom).hi,(one+K.square()+c.square()).sqrt_range().hi);
        if (mul_lo(K.lo,volume)>H) return false;
        if (K.lo<=0 || S.lo<=0) std::abort();
        const Int cost = mul_lo(K.lo,N.lo)-H;
        if (cost>0) z.lo = max(z.lo,cost-mul_hi(mul_hi(K.hi,d.hi),W));
        if (z.empty()) return false;
        zLower = z.lo;
        w = {z.lo,W};
        if (N.lo>height) w.lo = max(w.lo,div_lo(N.lo-height,d.hi));
        if (w.empty()) return false;
        T = N-d*w;
        T.lo = max(T.lo,13*D/10);
        T.hi = min(T.hi,height);
        if (T.empty()) return false;
        delta = D+mul_hi(e.hi,D-w.lo)-Q.lo;
        if (delta<0) return false;

        // Support of the first branch and witnesses on the outer side.
        const Int space = z.hi+H-mul_lo(K.lo,T.lo);
        if (space<0) return false;
        const Int side = max(mul_lo(K.lo,R.lo)+c.lo,(e*N.square()).over(denom).lo);
        if (side<=0) std::abort();
        xN = min({D,div_hi(height-T.lo,R.lo),div_hi(space,side)});
        uN = min(D,div_hi(space,D+mul_lo(K.lo,d.lo)));
        if (d.lo>0) uN = min(uN,div_hi(height-T.lo,d.lo));
        const Int threshold = max(13*D/10,R.lo-mul_hi(d.hi,w.hi));
#ifdef WIDE_LOW
        lowU = D;
        depth = max<Int>(0,S.lo-mul_hi(e.hi,D-w.lo));
#else
        const Int maxSlope = div_hi(w.hi,threshold);
        lowU = min(D,w.hi+maxSlope);
        depth = div_lo(S.lo,D+mul_hi(e.hi,maxSlope));
#endif
        if (depth>D) return false;
        high = mul_hi(e.hi,D-w.lo)<S.lo ? threshold : 0;

        // Witnesses on the other pair of transverse faces.
        u0Lower = -D;
        if (z.lo>0) {
            const Int val = z.lo-max<Int>(0,c.hi);
            u0Lower = max(u0Lower,div_lo(val,val>=0 ? K.hi : K.lo));
            u0Lower = max(u0Lower,-mul_hi(d.hi,w.hi));
            if (c.lo>=0) {
                const Int t0 = mul_lo(R.lo,z.lo)-mul_hi(c.hi,mul_hi(d.hi,w.hi));
                u0Lower = max(u0Lower,div_lo(t0,t0>=0 ? mul_hi(K.hi,R.hi)+c.hi : side));
            }
        }
        u1Upper = min(height,div_hi(z.hi+H-D-min<Int>(0,c.lo),K.lo));
        if (u0Lower>height || u1Upper<-D) return false;

        a.n = {-mul_hi(d.hi,w.hi),R.lo,d.lo};
        a.q = {-mul_lo(e.lo,w.lo),-S.lo,e.hi};
        a.top[a.nt++] = {height,0,0};
        a.top[a.nt++] = {T.hi,R.hi,d.hi};
        a.bottom[a.nb++] = {-D,0,0};
        if (z.lo>0) a.bottom[a.nb++] = (Plane{z.lo-K.width(),-c.hi,-D}).lower(K.hi);
        const Int slope = max(D/256,K.lo);
        const Int extra = max<Int>(0,min(D,div_hi(D+max<Int>(0,c.lo)-z.hi-H,K.hi)));
        const Int price = mul_hi(extra,max<Int>(0,K.hi-slope))+5*(slope-K.lo);
        a.top[a.nt++] = (Plane{z.hi+H+price,-c.lo,-D}).upper(slope);
        return true;
    }
};

struct Cover {
    std::uint64_t boxes = 0;
    int depth = 0;

    void visit(Box box, int level = 0) {
        ++boxes;
        depth = max(depth,level);
        Geometry data;
        Sections e;
        if (!data.backward(e,box) || !oblique<true>(data,e,box)) return;
        constexpr int weights[9] = {2,1,7,4,8,9,2,2,3};
        int axis = 0;
        Int longest = 0;
        for (int i = 0; i<9; ++i) {
            const Int length = box.b[i].width()*weights[i];
            if (length>longest) {
                longest = length;
                axis = i;
            }
        }
        const int n = longest>D ? 3 : longest>D/4 ? 4
                    : longest>D/8 ? 6 : longest>D/16 ? 9 : 14;
        if (e.small<true>(n) || (longest<D/64 && e.small<true>(2*n))) return;
        if (longest<D/1024 || level>128) {
            std::fprintf(stderr,"Unresolved parameter box at depth %d\n",level);
            for (auto t : box.b)
                std::fprintf(stderr," [%lld, %lld] / 2^20\n",(long long)t.lo,(long long)t.hi);
            std::abort();
        }
        const Range original = box.b[axis];
        box.b[axis].hi = original.mid();
        visit(box,level+1);
        box.b[axis] = {original.mid(),original.hi};
        visit(box,level+1);
    }
};

Box initial(int task) {
    const int i = task % slices;
    const Range pitch{0,52*D/100+1};
    Box box{};
    box.negative_cos = (task & (4*slices)) != 0;
    box.negative_sin = (task & (2*slices)) != 0;
    box.b[0] = {13*D/10+down(57*D*i,10*slices),
                13*D/10+up(57*D*(i+1),10*slices)+1};
#ifdef WIDE_PLANAR
    box.b[1] = {0,0};
    box.b[2] = {D,9*D/8};
#else
    box.b[1] = {0,7*D};
    box.b[2] = {D/64,D};
#endif
    box.b[3] = {0,D};
    box.b[4] = (task & slices) ? pitch : -pitch;
    box.b[5] = {0,D};
    box.b[6] = box.b[7] = box.b[8] = {-10*D,10*D};
    return box;
}
}  // namespace
int main(int argc, char **argv) {
    const int workers = argc == 1 ? 1 : std::atoi(argv[1]);
    if (argc > 2 || workers < 1 || workers > jobs) return 2;
    std::atomic<int> next{0};
    std::array<Cover,jobs> result{};
    auto work = [&] {
        for (int task = next++; task < jobs; task = next++) {
            result[task].visit(initial(task));
            std::fprintf(stderr,"Completed part %d of %d. Boxes %llu, depth %d.\n",
                         task+1,jobs,(unsigned long long)result[task].boxes,result[task].depth);
        }
    };
    std::vector<std::thread> pool;
    for (int i = 1; i < workers; ++i) pool.emplace_back(work);
    work();
    for (auto &thread : pool) thread.join();
    std::uint64_t total = 0;
    int depth = 0;
    for (const auto &part : result) {
        if (!part.boxes) return 1;
        total += part.boxes;
        depth = max(depth,part.depth);
    }
    std::printf("Covered all %d parts. Boxes %llu, depth %d.\n",
                jobs,(unsigned long long)total,depth);
}
