// Integer certificate for THRESHOLD_GATE.md. Build as C++20.
#include "gate_bounds.hpp"

namespace {
constexpr Range zero{0,0}, half{D/2,D/2}, unit{0,D};

struct Vec {
    Range x, y, u;
    Range eval(Range X, Range Y, Range U) const { return x*X + y*Y + u*U; }
    Vec operator-() const { return {-x,-y,-u}; }
};

std::array<Range,2> sin_cos(Range t) {
    const auto lo = circle(t.lo), hi = circle(t.hi);
    return {Range{lo[1],min(D,hi[1]+1)}, Range{hi[0],min(D,lo[0]+1)}};
}

struct Sections {
    std::array<Plane,4> bottom, top;
    Plane n, q;
    int nb = 0, nt = 0;
    bool upward, pitch = false;

    // Replace the y coefficient by a positive one and bound the
    // resulting error separately for y >= 0 and y <= 0.
    static Plane roof(Vec m, Int k) {
        const Int a = max(D/128,m.y.lo);
        const Int cost = max<Int>(0,m.y.hi-a) + mul_hi(height,a-m.y.lo);
        return (Plane{k+cost,-m.x.lo,-m.u.lo}).upper(a);
    }
    static Plane floor(Vec m, Int k) {
        const Int a = max(D/128,m.y.hi);
        return (Plane{k-(a-m.y.lo),-m.x.hi,-m.u.hi}).lower(a);
    }
    void setup(Vec f, Vec g, Vec h, Range sw, Range ell, Range beta, bool rising) {
        upward = rising;
        bottom[nb++] = {-D,0,0};
        top[nt++] = {height,0,0};
        top[nt++] = roof(f,D+sw.hi);
        n = floor(f,sw.lo);
        if (upward) {
            top[nt++] = roof(g,D-ell.lo);
            q = floor(g,-ell.hi);
        } else {
            bottom[nb++] = floor(-g,ell.lo-D);
            q = roof(-g,ell.hi);
        }
        if (h.y.mid()<0) {
            h = -h;
            beta = one-beta;
        }
        top[nt++] = roof(h,D-beta.lo);
        bottom[nb++] = floor(h,-beta.hi);
    }

    bool small(Int count) const {
        const Int scale = 8*count*count*count;
        const Int limit = volume*scale;
        Int sum = 0;
        Int compressed = scale*((pitch ? 2386 : 2645)*D/10000+1);
        if (count<5) compressed = limit+1;  // skip the second test
        for (Int i = 0; i<count; ++i) {
            for (Int j = 0; j<count; ++j) {
                auto at = [=](Plane a) {
                    return Local{2*count*a.c+(2*i+1)*a.x+(2*j+1)*a.u,a.x,a.u};
                };
                Local l = at(bottom[0]), h = at(top[0]);
                for (int k = 1; k<nb; ++k) l = larger(l,at(bottom[k]));
                for (int k = 1; k<nt; ++k) h = smaller(h,at(top[k]));
                Int bound = part(h,l);
                if (!bound) continue;
                const Local N = at(n), Q = at(q);
                const Int first = part(h,larger(l,N));
                const Int second = upward ? part(smaller(h,N),larger(l,Q))
                                          : part(smaller(h,smaller(N,Q)),l);
                bound = min(bound,first+second);
                if (upward)
                    bound = min(bound,part(h,larger(l,Q))+part(smaller(h,Q),larger(l,N)));
                sum += bound;
                if (compressed<=limit) {
                    Local reduced = h;
                    reduced.y -= 2*count*(2050*D/1000);
                    compressed += min(bound,8*count*(1700*D/1000+1)+part(reduced,l));
                }
                if (sum>limit && compressed>limit) return false;
            }
        }
        return true;
    }
};

struct Box {
    // Three circle parameters, w, beta, ell.
    std::array<Range,6> b;
    bool negative_a, negative_p, rising;
};

// Test each row of ROOF.md using an upper bound on mean and slope.
bool short_roof(Vec m, Int cap, Sections &sections) {
    if (m.y.lo<=0) return false;
    const Int y = m.y.lo, base = 2*cap-m.x.lo-m.u.lo;
    const Int rad = m.x.square().hi+m.u.square().hi;
    auto flat = [&](Int t) {
        const Int a = y*t/1000;
        return rad*D<=a*a;
    };
    if (base*500<=y*1130 && flat(275)) sections.pitch = true;
    constexpr int rows[][2] = {
        {2092,165},{2091,175},{2090,180},{2087,200},{2084,220},
        {2080,250},{2078,270},{2072,300},{2068,320},{2064,350},
        {2050,425},{2025,540},{2003,650}
    };
    for (const auto &row : rows) {
        if (base*500>y*(row[0]-1000)) return false;
        if (flat(row[1])) return true;
    }
    return false;
}

struct Geometry {
    Vec f,g,h;

    bool possible(Box &box, Sections &sections) {
        auto &r = box.b;
        auto [a,b] = sin_cos(r[0]);
        const auto [s,c] = sin_cos(r[1]);
        auto [t,p] = sin_cos(r[2]);
        if (box.negative_a) a = -a;
        if (box.negative_p) p = -p;
        f = {a*c,b*c,s};
        g = {b*p+a*s*t,b*s*t-a*p,-(c*t)};
        h = {a*s*p-b*t,b*s*p+a*t,-(c*p)};
        if (max(h.y.lo,-h.y.hi)>519*D/1000+1) return false;
        if (box.rising) {
            g.y.lo = max<Int>(0,g.y.lo);
            if (min(f.y.lo,g.y.lo)>519*D/1000) return false;
        } else {
            g.y.hi = min<Int>(0,g.y.hi);
            if (box.negative_a) g.x.hi = min<Int>(0,g.x.hi);
            else g.x.lo = max<Int>(0,g.x.lo);
        }
        if (g.y.empty() || g.x.empty()) return false;

        Range &w = r[3], &beta = r[4], &ell = r[5];
        // Only f with negative pairing can obstruct the displacement.
        const Range gap = f.x-f.y;
        if ((gap+s*(half-w)).lo>0) return false;
        if (s.hi>0 && (gap.lo>=0 || s.lo>0))
            w.lo = max(w.lo,D/2+div_lo(gap.lo,gap.lo>=0 ? s.hi : s.lo));
        const Int cost = max<Int>(0,f.x.hi)+mul_hi(height,f.y.hi);
        if (cost<D) {
            if (!s.hi) return false;
            w.hi = min(w.hi,D-div_lo(D-cost,s.hi));
        }
        ell.lo = max(ell.lo,D-max<Int>(0,g.x.hi)-max(mul_hi(height,g.y.hi),-g.y.lo));
        if (g.u.lo<0) w.lo = max(w.lo,div_lo(ell.lo,-g.u.lo));
        if (w.empty()) return false;
        ell.hi = min(ell.hi,mul_hi(-g.u.lo,w.hi));
        if (ell.empty()) return false;
        const Range sw = s*w;
        if (mul_lo(f.y.lo,11*D/10)+min<Int>(0,f.x.lo)>D+sw.hi) return false;
        if (g.y.lo>=0 && mul_lo(g.y.lo,11*D/10)+min<Int>(0,g.x.lo)+g.u.lo>D-ell.lo)
            return false;
        if (box.negative_a && !box.rising) {
            // There must be outer witnesses at both signs of y.
            if (f.x.hi+mul_hi(f.y.hi,height)+s.hi<sw.lo && g.x.hi<-ell.hi)
                return false;
            if (f.x.hi+s.hi<sw.lo && g.x.hi-g.y.lo<-ell.hi) return false;
        }
        if (short_roof(f,D+sw.hi,sections) || short_roof(g,D-ell.lo,sections))
            return false;

        auto witness = [&](Range X, Range Y, Range U) {
            const Range v = h.eval(X,Y,U);
            beta.lo = max(beta.lo,-v.hi);
            beta.hi = min(beta.hi,D-v.lo);
        };
        witness(zero,zero,w);
        witness(one,{0,height},unit);
        witness(one,{-D,0},unit);
        witness(unit,-one,unit);
        witness(unit,{11*D/10,height},unit);
        witness(unit,{-D,height},one);
        witness(unit,{-D,height},zero);
        if (beta.empty()) return false;

        // At a support point coefficient * h belongs to value.
        auto strip = [&](Range coefficient, Range value) {
            if (coefficient.hi<0) {
                coefficient = -coefficient;
                value = -value;
            }
            if (coefficient.lo>0) {
                const Int lo = div_lo(value.lo,value.lo>0 ? coefficient.hi : coefficient.lo);
                const Int hi = div_hi(value.hi,value.hi>0 ? coefficient.lo : coefficient.hi);
                beta.lo = max(beta.lo,-hi);
                beta.hi = min(beta.hi,D-lo);
            }
            if (beta.empty()) return false;
            const Range error = coefficient*Range{-beta.hi,D-beta.lo}-value;
            return error.lo<=0 && error.hi>=0;
        };
        if (!strip(f.y,h.y*(one+sw)+g.u*unit-g.x*unit)) return false;
        if (!strip(g.y,h.y*(one-ell)-f.u*unit+f.x*unit)) return false;

        // f_y g - g_y f = -h_u X + h_x U.
        const Range cross = f.y*(one-ell)-g.y*(one+sw)+h.u*unit-h.x*unit;
        if (cross.hi<0 || (g.y.lo>=0 && cross.lo>0)) return false;

        sections.setup(f,g,h,sw,ell,beta,box.rising);
        return true;
    }

    // A box reaching the second calculation is covered there, including
    // all endpoints. Its w coordinate there is 1-w.
    bool transfer(const Box &box) const {
        return box.negative_a && !box.rising && f.y.lo>0 && g.y.hi<0
            && -f.x.lo<=7*f.y.lo && f.u.hi<=7*f.y.lo
            && -g.u.lo<=-g.y.hi && -g.u.hi*64>=-g.y.lo
            && -10*f.x.hi>=13*f.y.hi+10*mul_hi(f.u.hi,D-box.b[3].lo);
    }
};

struct Cover {
    std::uint64_t boxes = 0, transfers = 0;
    int depth = 0;
    void visit(Box box, int level = 0) {
        ++boxes;
        depth = max(depth,level);
        Geometry data;
        Sections sections;
        if (!data.possible(box,sections)) return;
        if (data.transfer(box)) {
            ++transfers;
            return;
        }
        int axis = 0;
        Int longest = 0;
        constexpr int weight[6] = {3,3,3,1,1,1};
        for (int i = 0; i<6; ++i) {
            Int length = box.b[i].width()*weight[i];
            if (i==3) length = mul_hi(length,max(data.f.u.hi,-data.g.u.lo));
            if (length>longest) {
                longest = length;
                axis = i;
            }
        }
        const int n = longest>D/3 ? 3 : longest>D/7 ? 5 : longest>D/16 ? 6
                    : longest>D/32 ? 8 : longest>D/64 ? 10 : longest>D/128 ? 12 : 16;
        if (sections.small(n)) return;
        if (longest<=D/512 || level>100) {
            if (sections.small(3*n)) return;
            std::fprintf(stderr,"Unresolved box at depth %d\n",level);
            for (auto x : box.b)
                std::fprintf(stderr,"[%lld,%lld] / 2^20\n",(long long)x.lo,(long long)x.hi);
            std::abort();
        }
        const Range old = box.b[axis];
        box.b[axis].hi = old.mid();
        visit(box,level+1);
        box.b[axis] = {old.mid(),old.hi};
        visit(box,level+1);
    }
};

constexpr int slices = 16, jobs = 8*slices;
Box initial(int task) {
    const int i = task % slices;
    Box box{};
    box.negative_a = (task & slices) != 0;
    box.negative_p = (task & (2*slices)) != 0;
    box.rising = (task & (4*slices)) != 0;
    box.b.fill(unit);
    box.b[2] = {i*D/slices,(i+1)*D/slices};
    box.b[4] = {-D,2*D};
    return box;
}
}  // namespace

int main(int argc, char **argv) {
    const int workers = argc==1 ? 1 : std::atoi(argv[1]);
    if (argc>2 || workers<1 || workers>jobs) return 2;
    std::atomic<int> next{0};
    std::array<Cover,jobs> result{};
    auto work = [&] {
        for (int task = next++; task<jobs; task = next++) {
            result[task].visit(initial(task));
            std::fprintf(stderr,"Part %d of %d. Boxes %llu, transfers %llu, depth %d.\n",
                         task+1,jobs,(unsigned long long)result[task].boxes,
                         (unsigned long long)result[task].transfers,result[task].depth);
        }
    };
    std::vector<std::thread> pool;
    for (int i = 1; i<workers; ++i) pool.emplace_back(work);
    work();
    for (auto &thread : pool) thread.join();
    std::uint64_t total = 0, transfers = 0;
    int depth = 0;
    for (const auto &part : result) {
        if (!part.boxes) return 1;
        total += part.boxes;
        transfers += part.transfers;
        depth = max(depth,part.depth);
    }
    std::printf("Checked all %d parts. Boxes %llu, transfers %llu, depth %d.\n",
                jobs,(unsigned long long)total,(unsigned long long)transfers,depth);
}
