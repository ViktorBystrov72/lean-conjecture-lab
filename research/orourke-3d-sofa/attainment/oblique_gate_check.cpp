// Integer certificate for OBLIQUE_GATE.md. Build as C++20.
#include "oblique_sections.hpp"

namespace {
constexpr int slices = 16;
constexpr int jobs = 8 * slices;

struct Box {
    // r, m, w, p, t, A, B, Z0 in the note.
    std::array<Range,8> b;
    bool negative_cos, negative_sin;
};

struct Geometry {
    Range r, u, L, m, w;
    Int delta, xN, uN, maxU;

    // Lower bound for the maximum of a centered linear form on the body.
    // Its coefficients are x on X-1/2, v on U-1/2 and h on y.
    Int support(Range x, Range v, Range h) const {
        const Int X = x.mid(), U = v.mid();
        const Int error = up(x.radius()+v.radius(),2);
        const Int n = mul_lo(L.lo,h.lo)
            + mul_lo(min<Int>(0, X + (Range{h.lo,h.lo}*r).lo),xN)
            + mul_lo(min<Int>(0,U),uN);
        const Int q = -h.hi + U - mul_hi(delta, max({Int(0), -h.hi,
            div_hi(-X,u.lo), div_hi(U,m.lo)}));
        const Int lowU = min(D, mul_hi(D+u.hi,maxU));
        const Int depth = div_lo(u.lo, D+mul_hi(mul_hi(m.hi,u.hi),maxU));
        const Int low = X + mul_lo(U,U<0 ? lowU : w.lo)
            + mul_lo(h.hi,h.hi>0 ? -D : -depth);
        const Int middle = X + min<Int>(0,U);
        const Int contact = mul_lo(U,U>=0 ? w.lo : maxU);
        const Int end = -h.hi + min<Int>(0,X) + min<Int>(0,U);
        Int high = middle;
        if (mul_hi(m.hi,D-w.lo) < u.lo)
            high += mul_lo(h.lo,h.lo>0 ? r.lo : height);
        return max({n,q,low,middle,contact,end,high}) - up(X+U,2) - error;
    }

    bool backward(Sections &e, Box &box) {
        auto &b = box.b;
        r = b[0];
        u = one.over(r);
        L = (one+r.square()).sqrt_range();
        const Range s = one+u.square();
        b[1].lo = max(b[1].lo, (s.lo-D)/2);
        if (b[1].empty()) return false;
        m = b[1];
        const Range k = m.over(s);
        const Int H = (one+m*k).sqrt_range().hi;
        if (mul_lo(k.lo,volume) > H) return false;
        const Int g = (s+m.square()).sqrt_range().lo;
        maxU = D-div_lo(g-D,m.hi);
        b[2].hi = min(b[2].hi, maxU);
        b[2].lo = max(b[2].lo, mul_lo(k.lo,L.lo)-H);
        if (b[2].empty()) return false;
        w = b[2];
        delta = D+mul_hi(m.hi,D-w.lo)-g;
        if (delta < 0) return false;
        const Int room = w.hi+H-mul_lo(k.lo,L.lo);
        if (room < 0) return false;
        uN = min(D,room);
        xN = min({D, div_hi(height-L.lo,r.lo), div_hi(room,mul_lo(k.lo,r.lo+u.lo))});
        if (xN < 0) return false;

        e.n = {0,r.lo,0};
        e.q = {-mul_lo(m.lo,w.lo),-u.lo,m.hi};
        e.top[e.nt++] = {height,0,0};
        e.top[e.nt++] = {L.hi,r.hi,0};
        e.bottom[e.nb++] = {-D,0,0};
        if (w.lo > 0)
            e.bottom[e.nb++] = {div_lo(w.lo-k.width(),k.hi),-u.hi,-div_hi(D,k.hi)};
        e.top[e.nt++] = {div_hi(w.hi+H,k.lo),-u.lo,-div_lo(D,k.lo)};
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
        if (!data.backward(e,box) || !oblique<false>(data,e,box)) return;
        constexpr int weights[8] = {1,4,2,4,4,1,1,2};
        int axis = 0;
        Int longest = 0;
        for (int i = 0; i < 8; ++i) {
            const Int length = box.b[i].width()*weights[i];
            if (length > longest) {
                longest = length;
                axis = i;
            }
        }
        const int n = longest>D/2 ? 3 : longest>D/8 ? 4
                    : longest>D/16 ? 6 : longest>D/32 ? 9 : 14;
        if (e.small(n) || (longest<D/64 && e.small(2*n))) return;
        if (longest < D/1024 || level > 128) {
            std::fprintf(stderr,"Unresolved parameter box at depth %d\n",level);
            for (auto t : box.b)
                std::fprintf(stderr," [%lld, %lld] / 2^20\n",
                             (long long)t.lo, (long long)t.hi);
            std::abort();
        }
        const Range original = box.b[axis];
        box.b[axis].hi = original.mid();
        visit(box,level+1);
        box.b[axis].lo = original.mid();
        box.b[axis].hi = original.hi;
        visit(box,level+1);
    }
};

Box initial(int task) {
    const int i = task % slices;
    const Range pitch{0,52*D/100+1};
    const Range wide{-10*D,10*D};
    Box box{};
    box.negative_cos = (task & (4*slices)) != 0;
    box.negative_sin = (task & (2*slices)) != 0;
    box.b[0] = {4*D/3 + down(10*D*i,3*slices), 4*D/3 + up(10*D*(i+1),3*slices)+1};
    box.b[1] = {D/50,108*D/100+1};
    box.b[2] = {0,D};
    box.b[3] = (task & slices) ? pitch : -pitch;
    box.b[4] = {0,D};
    box.b[5] = box.b[6] = box.b[7] = wide;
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
