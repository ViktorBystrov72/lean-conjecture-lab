#include "gate_bounds.hpp"

// Two finite covers for a pair of inner walls through one point.
// See PINCHED_GATE.md for the parameter ranges and integration proof.
namespace {
using namespace std;

Int section(Local a, Local b) {
    Int r = abs(a.x - b.x) + abs(a.u - b.u);
    if (r > 2'000'000'000)
        return 4 * max(a.y - b.y, Int(0)) + r;
    return part(a, b);
}

constexpr Range zero{0, 0}, unit{0, D}, full{-D, D}, base{-D, height};
constexpr Int maxpitch = 519 * D / 1000 + 1;
Range point(Int a) { return {a, a}; }
struct Vec {
    Range x, y, u;
    Vec operator-() const { return {-x, -y, -u}; }
    Vec operator+(Vec v) const { return {x + v.x, y + v.y, u + v.u}; }
    Vec operator*(Range c) const { return {x * c, y * c, u * c}; }
    Range dot(Vec v) const { return x * v.x + y * v.y + u * v.u; }
};
bool meet(Range &a, Range b) {
    a.lo = max(a.lo, b.lo);
    a.hi = min(a.hi, b.hi);
    return !a.empty();
}
bool restrict_var(Range &x, Range m, Range y) {
    if (m.hi < 0)
        return restrict_var(x, -m, -y);
    if (m.lo > 0)
        return meet(
            x, {div_lo(y.lo, y.lo > 0 ? m.hi : m.lo), div_hi(y.hi, y.hi > 0 ? m.lo : m.hi)});
    return true;
}
array<Range, 2> trig(Range t) {
    const auto l = circle(t.lo), r = circle(t.hi);
    return {Range{l[1], min(r[1] + 1, D)}, Range{r[0], min(l[0] + 1, D)}};
}
struct Piece {
    Plane lo[16]{}, hi[16]{};
    int l = 0, r = 0;
    void add(Vec v, Int k) {
        constexpr Int tiny = D / 256;
        if (v.y.mid() >= 0) {
            Int a = max(v.y.lo, tiny),
                cost = max<Int>(0, v.y.hi - a) + mul_hi(height, a - v.y.lo);
            hi[r++] = (Plane{k + cost, -v.x.lo, -v.u.lo}).upper(a);
        } else {
            Int a = max(-v.y.lo, tiny);
            lo[l++] = (Plane{-k - a - v.y.hi, v.x.lo, v.u.lo}).lower(a);
        }
    }
    void init() {
        lo[l++] = {-D, 0, 0};
        hi[r++] = {height, 0, 0};
    }
    Int sum(int n, Int stop) const {
        Int s = 0;
        for (int i = 0; i < n; i++) {
            for (int j = 0; j < n; j++) {
                auto at = [=](Plane a) {
                    return Local{2 * n * a.c + (2 * i + 1) * a.x + (2 * j + 1) * a.u, a.x,
                                 a.u};
                };
                Local low = at(lo[0]), up = at(hi[0]);
                for (int k = 1; k < l; k++)
                    low = larger(low, at(lo[k]));
                for (int k = 1; k < r; k++)
                    up = smaller(up, at(hi[k]));
                s += section(up, low);
            }
            if (s > stop)
                return s;
        }
        return s;
    }
};
struct Box {
    array<Range, 11> r;
    int bits;
};

[[noreturn]] void unresolved(const Box &b) {
    fprintf(stderr, "Unresolved box %d\n", b.bits);
    for (auto r : b.r)
        fprintf(stderr, "%lld..%lld ", (long long)r.lo, (long long)r.hi);
    abort();
}
namespace angles {
// The first cover only tests one pinched rotation.
// The second cover uses the narrower ranges obtained here.
enum class Case { SameAxialSign, OtherTransverseSigns, Remaining };
struct Gate {
    Vec f, g, h;
    Range a, b, c, d, K, H, w, beta, xA, xB, hA, hB, R;
    Vec witness[7];
    Piece P, Q;
    bool build(Box &box, bool overlap) {
        auto &r = box.r;
        auto sc = trig(r[0]);
        a = sc[0];
        b = sc[1];
        if (box.bits & 1)
            a = -a;
        if (box.bits & 2)
            b = -b;
        c = r[1];
        d = (one - c.square()).sqrt_range();
        sc = trig(r[2]);
        K = sc[0];
        H = sc[1];
        if (box.bits & 4)
            K = -K;
        Range ca = c * a, cb = c * b;
        f = {b * K - ca * H, a * d, b * H + ca * K};
        g = {a * K + cb * H, -(b * d), a * H - cb * K};
        h = {d * H, c, -(d * K)};
        meet(f.x, full);
        meet(f.u, full);
        meet(g.x, full);
        meet(g.u, full);
        if (g.y.lo > maxpitch)
            return false;
        w = r[3];
        beta = r[4];
        R = r[5]; // R=lambda/(1+lambda)
        if (g.y.lo >= 0 && mul_hi(max(f.y.hi, g.y.hi), D) +
                                   max(mul_hi(c.hi, D - beta.lo), mul_hi(-c.lo, beta.hi)) <
                               12 * D / 10)
            return false;
        Range hs = {-beta.hi, D - beta.lo};
        auto face = [&](Vec k, Vec t, Range &s, Range &z, Vec &ww) {
            auto coord = [&](Range u, Range v, Range m, Range &r) {
                if (!meet(r, u - v * s + m * z))
                    return false;
                if (!restrict_var(s, v, u + m * z - r))
                    return false;
                if (!restrict_var(z, m, r - u + v * s))
                    return false;
                return true;
            };
            Vec v{unit, base, unit - w};
            if (!coord(k.y, t.y, h.y, v.y) || !coord(k.x, t.x, h.x, v.x) ||
                !coord(k.u, t.u, h.u, v.u))
                return false;
            if (!meet(w, unit - v.u) || !meet(beta, unit - z))
                return false;
            if (!meet(s, -t.dot(v)) || !meet(z, h.dot(v)))
                return false;
            if (!meet(v.x, unit) || !meet(v.y, base) || !meet(v.u, unit - w))
                return false;
            ww = v;
            return true;
        };
        xA = {div_lo(R.lo, D - R.lo), height};
        xB = {div_lo(D - R.hi, R.hi), height};
        hA = hB = hs;
        auto corner = [&]() {
            Range t = unit - w;
            auto keep = [&](Range k, Range v, Range y) {
                return meet(y, k + v * t) && restrict_var(t, v, y - k);
            };
            if (!keep(h.x, h.u, {-beta.hi, D - beta.lo}) || !meet(beta, unit - h.x - h.u * t))
                return false;
            Range F = f.x + f.u * t, G = g.x + g.u * t;
            if (F.lo > D || G.lo > D || (F.hi < 0 && G.hi < 0) || (F.lo > 0 && G.lo > 0))
                return false;
            if (!keep(f.x, f.u, {F.lo, G.lo > 0 ? Int(0) : D}) ||
                !keep(g.x, g.u, {G.lo, F.lo > 0 ? Int(0) : D}))
                return false;
            Vec cap = f * R + g * (one - R);
            if (overlap && (cap.x.lo > 0 || max(f.x.hi, g.x.hi) < 0 || h.x.lo > D - beta.lo))
                return false;
            if (!keep(cap.x, cap.u, {-3 * D, 0}) || !meet(w, unit - t))
                return false;
            witness[2] = {one, zero, t};
            return true;
        };
        for (int i = 0; i < 2; i++) {
            if (!corner() || !face(g, f, xB, hB, witness[1]) ||
                !face(f, g, xA, hA, witness[0]))
                return false;
            if (!meet(R, {div_lo(D, D + xB.hi), div_hi(xA.hi, D + xA.hi)}))
                return false;
            if (!meet(xA, {div_lo(R.lo, D - R.lo), height}) ||
                !meet(xB, {div_lo(D - R.hi, R.hi), height}))
                return false;
            auto gap = (one + xA).square() + (one + xB).square() + (hA - hB).square();
            if (gap.lo > 33 * D)
                return false;
            for (auto s : {&hA, &hB})
                if (!meet(*s, {-beta.hi, D - beta.lo}))
                    return false;
        }
        r[3] = w;
        r[4] = beta;
        r[5] = R;
        Vec cap = f * R + g * (one - R);
        auto filter = [&](Vec &v) {
            Range F = f.dot(v), G = g.dot(v);
            if (F.lo > D || G.lo > D || (F.hi < 0 && G.hi < 0) || (F.lo > 0 && G.lo > 0) ||
                cap.dot(v).lo > 0)
                return false;
            return meet(beta, unit - h.dot(v));
        };
        witness[3] = {unit, -one, unit - w};
        witness[4] = {unit, {12 * D / 10, height}, unit - w};
        witness[5] = {unit, base, -w};
        witness[6] = {unit, base, one - w};
        for (int i = 3; i < 7; i++)
            if (!filter(witness[i]))
                return false;
        r[4] = beta;
        auto poly = [&](Piece &m, Vec j, Vec n, Int lo) {
            m.init();
            auto wall = [&](Vec v, Int k) { m.add(v, k + (v.u * w).hi); };
            wall(j, D);
            wall(-j, 0);
            wall(n, 0);
            wall(j * point(lo) + n * point(D - lo), 0);
            wall(h, D - beta.lo);
            wall(-h, beta.hi);
        };
        poly(P, f, g, R.lo);
        poly(Q, g, f, D - R.hi);
        return true;
    }
    bool small(int n) const {
        Int limit = 8 * n * n * n * volume;
        Int s = Q.sum(n, limit);
        return s <= limit && P.sum(n, limit - s) <= limit - s;
    }
};
constexpr Int ts = 415 * D / 1000 + 1;
Box start(int id) {
    Box b{};
    b.bits = id & 7;
    b.r[0] = {0, D};
    b.r[1] = {-maxpitch, maxpitch};
    b.r[2] = b.r[3] = b.r[4] = unit;
    b.r[5] = {17 * D / 100, 83 * D / 100 + 1};
    if (id & 1)
        b.r[0].hi = ts;
    if (id & 2)
        b.r[0].lo = 414 * D / 1000;
    return b;
}
struct Result {
    long long nodes = 0;
    int depth = 0;
    void check(Box b, Case kind, int dep = 0) {
        ++nodes;
        depth = max(depth, dep);
        Gate g;
        if (!g.build(b, kind == Case::Remaining))
            return;
        if (kind == Case::OtherTransverseSigns) {
            if (g.f.u.lo > 0 && g.g.u.lo > 0)
                return;
        }
        if (kind == Case::Remaining) {
            if (g.f.u.hi <= 0 || g.g.u.hi <= 0)
                return;
            if (g.f.x.hi < 0 && g.R.lo >= D / 2 && g.f.y.hi <= g.f.u.lo &&
                -4 * g.f.x.lo <= 5 * g.f.u.lo && 2 * g.g.x.hi <= -g.g.y.hi &&
                g.g.u.hi <= -g.g.y.hi && 20 * g.h.y.hi <= 13 * g.h.x.lo &&
                4 * g.h.u.lo >= -g.h.x.lo && 10 * g.h.u.hi <= 13 * g.h.x.lo)
                return;
        }
        if (g.small(dep < 16 ? 3 : 5))
            return;
        int weight[6] = {18, 10, 18, 8, 5, 3};
        Int best = 0;
        int j = -1;
        for (int i = 0; i < 6; i++)
            if (weight[i] * b.r[i].width() > best) {
                best = weight[i] * b.r[i].width();
                j = i;
            }
        if (j < 0 || b.r[j].width() <= 1 || dep >= 84)
            unresolved(b);
        Box a = b;
        a.r[j].hi = b.r[j].lo = b.r[j].mid();
        check(a, kind, dep + 1);
        check(b, kind, dep + 1);
    }
};
void check() {
    Result s, t, u;
    for (int id : {1, 2, 5, 6})
        s.check(start(id), Case::SameAxialSign);
    for (int id : {0, 4}) {
        t.check(start(id), Case::OtherTransverseSigns);
        u.check(start(id), Case::Remaining);
    }
    printf("axial %lld %d\ntransverse %lld %d\nranges %lld %d\n", s.nodes, s.depth, t.nodes,
           t.depth, u.nodes, u.depth);
    fflush(stdout);
}
} // namespace angles
#ifndef PINCH_ANGLES_ONLY
constexpr Int inf = 32 * D;
bool narrow(Range &x, Range m, Range y) {
    if (m.hi < 0)
        return narrow(x, -m, -y);
    if (m.lo > 0)
        return restrict_var(x, m, y);
    if (y.lo > 0) {
        if (m.hi == 0 && m.lo == 0)
            return false;
        if (x.lo >= 0 || m.lo == 0)
            return m.hi > 0 && meet(x, {div_lo(y.lo, m.hi), inf});
        if (x.hi <= 0 || m.hi == 0)
            return m.lo < 0 && meet(x, {-inf, div_hi(-y.lo, -m.lo)});
    }
    if (y.hi < 0)
        return narrow(x, -m, -y);
    return true;
}
bool aff(Range &y, Range A, Range &x, Range B, Range &z, Range W = zero) {
    return meet(y, A * x + B * z + W) && narrow(x, A, y - W - B * z) &&
           narrow(z, B, y - W - A * x);
}
struct Gate {
    Vec f, g, h;
    Vec witness[7];
    Range q, R, S, p, N, M, C, E, H, w, beta, k, Px, Pt, Qx, Qv;
    Piece P, Q;
    bool build(Box &box) {
        auto &r = box.r;
        q = r[0];
        R = r[1];
        S = r[2];
        w = r[3];
        beta = r[4];
        k = r[5];
        p = q + R * S;
        if (!meet(p, unit))
            return false;
        auto hyp = [](Range v, Range d) {
            return (one + v.square() + d.square()).sqrt_range();
        };
        N = hyp(q, R);
        M = hyp(p, S);
        Range L = one + q * p;
        C = (S + R * p).over(L);
        E = (R - q * S).over(L);
        if (!meet(C, {0, 65 * D / 100 + 1}) || !meet(E, {-D / 4, 13 * D / 10 + 1}))
            return false;
        if (!meet(C, S + E * p) || !meet(E, R - C * q))
            return false;
        H = hyp(C, E);
        if (!meet(beta, {0, H.hi - D}))
            return false;
        Range hk = unit * H - beta, Lb = one + C;
        if (!meet(k, {-q.hi, 2 * D}))
            return false;
        if (!narrow(k, C, {-inf, E.hi}))
            return false; // r>=0
        if (!narrow(k, p * Lb, {-inf, (Lb - M).hi}))
            return false;
        if (!narrow(k, M + p * N, {-inf, (N - q * M).hi}))
            return false; // lambda >=1
        if (!narrow(k, M * point(height) + p * N, {(N - q * M * point(height)).lo, inf}))
            return false;
        Range a = q + k, d = one - p * k;
        if (a.hi <= 0 || d.hi <= 0)
            return false;
        Pt = {max(div_lo(N.lo, a.hi), div_lo(M.lo + mul_lo(p.lo, N.lo), L.hi)),
              height}; // T>=N/(q+k), A>=1
        Qv = {-3 * D, div_hi((-k * M).hi, (-k * M).hi < 0 ? d.hi : max(Int(1), d.lo))};
        if (!meet(Qv, {(q * M - point(height) * N).over(L).lo,
                       (q * M - N * point(21 * D / 100)).over(L).hi}))
            return false;
        Px = Qx = unit;
        Range hp = hk, hq = hk;

        Vec A{Px, base, unit - w}, B{Qx, base, unit - w};
        Range H2 = H.square();
        for (int rep = 0; rep < 3; rep++) {
            if (Pt.empty() || Qv.empty())
                return false;
            if (!aff(hp, H2, Px, S + R * S * E, Pt, E * N) ||
                !aff(hq, H2, Qx, R + R * S * C, Qv, -C * M))
                return false;
            if (!aff(A.y, C, Px, one, Pt) || !aff(A.u, E, Px, -q, Pt, N))
                return false;
            if (!aff(B.y, C, Qx, p, Qv, -M) || !aff(B.u, E, Qx, one, Qv))
                return false;
            if (!meet(w, unit - A.u) || !meet(w, unit - B.u))
                return false;
            if (!meet(A.u, unit - w) || !meet(B.u, unit - w))
                return false;
            if (!meet(beta, unit * H - hp) || !meet(beta, unit * H - hq))
                return false;
            if (!meet(hp, unit * H - beta) || !meet(hq, unit * H - beta))
                return false;
            if (!meet(A.u, N + R * Px - q * A.y) || !meet(B.y, S * Qx + p * B.u - M))
                return false;
            if (!narrow(Px, R, A.u - N + q * A.y) || !narrow(Qx, S, B.y - p * B.u + M))
                return false;
            Range aux = (L * Pt - p * N).over(M), aux2 = (q * M - L * Qv).over(N);
            if ((one + aux).square().lo + (one + aux2).square().lo > 33 * D)
                return false;
            if (!narrow(k, Pt, {(N - q * Pt).lo, inf}) ||
                !narrow(k, M - p * Qv, {-inf, -Qv.lo}))
                return false;
        }
        A.x = Px;
        B.x = Qx;
        witness[0] = A;
        witness[1] = B;
        witness[2] = {one, zero, unit - w};
        witness[3] = {unit, -one, unit - w};
        witness[4] = {unit, {12 * D / 10, height}, unit - w};
        witness[5] = {unit, base, -w};
        witness[6] = {unit, base, one - w};
        r[3] = w;
        r[4] = beta;
        r[5] = k;
        f = {-R, q, one};
        g = {S, -one, p};
        h = {one, C, E};
        const auto bounds = [&](Piece &part, bool onP) {
            part.init();
            auto wall = [&](Vec v, Int maxval) {
                Int z = v.u.mid(), shift = (point(z) * w).hi + v.u.radius();
                part.add({point(v.x.lo), v.y, point(z)}, maxval + shift);
            };
            auto phi = [&](Vec v, Int maxval, Int l, Int u) {
                Int z = v.u.mid(), shift = (point(z) * w).hi + v.u.radius();
                Int y = max(Int(D / 256), l < 0 ? v.y.mid() : v.y.lo);
                Int cost = max(mul_hi(y - v.y.hi, l), mul_hi(y - v.y.lo, u));
                part.hi[part.r++] = (Plane{maxval + shift + cost, -v.x.lo, -z}).upper(y);
            };
            if (onP) {
                part.lo[part.l++] = {0, C.lo, 0};
                phi(f, N.hi, 0, height);
                part.lo[part.l++] =
                    (Plane{w.lo, R.lo, -D}).lower(max(Int(D / 256), q.hi)); // y>=0
                phi(h, H.hi - beta.lo, 0, height);
                wall(-h, beta.hi);
            } else {
                part.hi[part.r++] = {0, C.hi, 0};
                wall(g, M.hi);
                wall(-g, 0);
                Int z = E.mid();
                Int sm = (point(-z) * w).hi + E.radius();
                phi(h, H.hi - beta.lo, -D, C.hi);
                Int mid = max(Int(D / 256), C.mid());
                part.lo[part.l++] =
                    (Plane{-beta.hi - sm - max(mid - C.lo, mul_hi(C.hi - mid, C.hi)), -D, -z})
                        .lower(mid);
            }
            Int K = onP ? k.hi : k.lo;
            wall({C * point(K) - E, point(-K), one}, 0);
        };
        bounds(P, true);
        bounds(Q, false);
        return true;
    }
    bool small(int n) const {
        Int limit = 8 * n * n * n * volume;
        Int s = Q.sum(n, limit);
        return s <= limit && P.sum(n, limit - s) <= limit - s;
    }
};
Box start() {
    Box b{};
    b.r[0] = unit;
    b.r[1] = {0, 5 * D / 4};
    b.r[2] = {0, D / 2};
    b.r[3] = unit;
    b.r[4] = unit;
    b.r[5] = {-D, 2 * D};
    b.r[6] = {-maxpitch, maxpitch};
    b.r[7] = unit;
    b.r[8] = {0, 6 * D};
    b.r[9] = {-2 * D, 3 * D};
    b.r[10] = {-2 * D, D};
    return b;
}
// y+fx x+fu u, -y+gx x+gu u, zx x+zu u+p y.
constexpr Int cf0 = 1328769 * D / 1000000 + 1,
              cg0 = 1518593 * D / 1000000 + 1; // sqrt(113)/8, /7
constexpr Int invrad = 113 * D / 112 + 1;
struct Pose {
    Vec f, g, h;
    Plane lf, hf, lg, hg, bz, tz;
    Int cf, cg;
    bool setup(Box &box, const Gate &a, int quadrant) {
        auto &r = box.r;
        const Range p = r[6], L = (one - p.square()).sqrt_range();
        auto cs = trig(r[7]);
        Range C = cs[1], S = cs[0];
        if (quadrant & 1)
            C = -C;
        if (quadrant & 2)
            S = -S;
        f = {(-p * S + C.scale(7, 8)).over(L), one, (p * C + S.scale(7, 8)).over(L)};
        g = {(p * S + C.scale(8, 7)).over(L), -one, (-p * C + S.scale(8, 7)).over(L)};
        h = {L * S, p, -L * C};
        cf = div_hi(cf0, L.lo);
        cg = div_hi(cg0, L.lo);
        Int total = cf + cg + div_hi(mul_hi(invrad, C.magnitude() + S.magnitude()), L.lo);
        Range &A = r[8], &B = r[9], &Z = r[10];
        auto take = [&](Vec v) {
            v.u = v.u + a.w - point(D / 2);
            v.x = v.x - point(D / 2);
            auto F = f.dot(v), G = g.dot(v), H = h.dot(v);
            A.lo = max(A.lo, F.lo);
            B.lo = max(B.lo, G.lo);
            if (!meet(Z, {H.lo - D, H.hi}))
                return false;
            if (A.lo > F.hi + cf)
                B.hi = min(B.hi, G.hi + cg);
            if (B.lo > G.hi + cg)
                A.hi = min(A.hi, F.hi + cf);
            if (A.lo + B.lo > total || A.empty() || B.empty())
                return false;
            return true;
        };
        if (!take({zero, zero, zero}))
            return false;
        for (int i : {0, 1, 2, 3, 4, 5, 6})
            if (!take(a.witness[i]))
                return false;
        A.hi = min(A.hi, total - B.lo);
        B.hi = min(B.hi, total - A.lo);
        if (A.empty() || B.empty())
            return false;
        auto band = [&](Vec m, Range r, Int width, bool F) {
            Int X = m.x.mid(), U = m.u.mid(), pay = up(m.x.radius() + m.u.radius(), 2);
            Plane hi{r.hi + up(X + U, 2) + pay, -X, -U};
            Plane lo{r.lo - width + down(X + U, 2) - pay, -X, -U};
            if (F) {
                lf = lo;
                hf = hi;
            } else {
                lg = -hi;
                hg = -lo;
            }
        };
        band(f, A, cf, true);
        band(g, B, cg, false);
        auto slab = [&](Vec m, Range r) {
            Int X = m.x.mid(), U = m.u.mid(), pay = up(m.x.radius() + m.u.radius(), 2);
            Int l = max(D / 256, m.y.lo), k = max(D / 256, m.y.hi);
            tz = (Plane{r.hi + D + up(X + U, 2) + pay + m.y.width() + 5 * (l - m.y.lo), -X,
                        -U})
                     .upper(l);
            bz = (Plane{r.lo + down(X + U, 2) - pay - m.y.width() - k + m.y.hi, -X, -U})
                     .lower(k);
        };
        if (p.mid() >= 0)
            slab(h, Z);
        else
            slab(-h, -one - Z);
        return true;
    }
    bool passes(const Gate &g0) const {
        auto fit = [&](Piece s, Vec v, int mode) {
            // 0 common, 1 F arm, 2 G arm, -1 both alternatives tested separately
            s.lo[s.l++] = lg;
            s.lo[s.l++] = bz;
            s.hi[s.r++] = hf;
            s.hi[s.r++] = tz;
            if (mode != 2)
                s.lo[s.l++] = lf;
            if (mode != 1)
                s.hi[s.r++] = hg;
            s.lo[s.l++] = {v.y.lo, 0, 0};
            s.hi[s.r++] = {v.y.hi, 0, 0};
            Range X = v.x, U = unit;
            if (!meet(U, v.u + g0.w))
                return false;
            for (int rep = 0; rep < 2; rep++) {
                for (int t = 0; t < s.l; t++)
                    for (int r = 0; r < s.r; r++) {
                        auto a = s.lo[t], b = s.hi[r];
                        Int m = a.x - b.x, n = a.u - b.u, k = b.c - a.c;
                        Int mx = mul_lo(m, m < 0 ? X.hi : X.lo),
                            nu = mul_lo(n, n < 0 ? U.hi : U.lo);
                        if (mx + nu > k)
                            return false;
                        if (m > 0 && mul_lo(m, X.hi) + nu > k)
                            X.hi = min(X.hi, div_hi(k - nu, m));
                        if (m < 0 && mul_lo(m, X.lo) + nu > k)
                            X.lo = max(X.lo, div_lo(nu - k, -m));
                        if (n > 0 && mul_lo(n, U.hi) + mx > k)
                            U.hi = min(U.hi, div_hi(k - mx, n));
                        if (n < 0 && mul_lo(n, U.lo) + mx > k)
                            U.lo = max(U.lo, div_lo(mx - k, -n));
                        if (X.empty() || U.empty())
                            return false;
                    }
            }
            return true;
        };
        auto any = [&](Piece s, Vec v) { return fit(s, v, 1) || fit(s, v, 2); };
        Vec all{unit, base, unit - g0.w};
        if (!fit(g0.P, all, 0) && !fit(g0.Q, all, 0))
            return false;
        Piece pa = g0.P, qa = g0.Q;
        pa.add(-g0.f, -g0.N.lo - (g0.f.u * g0.w).lo);
        qa.add(-g0.g, -g0.M.lo - (g0.g.u * g0.w).lo);
        if (!any(pa, g0.witness[0]) || !any(qa, g0.witness[1]))
            return false;
        for (int i : {2, 3, 5, 6, 4})
            if (!any(g0.P, g0.witness[i]) && !any(g0.Q, g0.witness[i]))
                return false;
        return true;
    }

    Int test(const Gate &gate, int n) const {
        Int s = 0, limit = 8 * n * n * n * volume;
        for (int i = 0; i < n; i++) {
            for (int j = 0; j < n; j++) {
                auto at = [=](Plane a) {
                    return Local{2 * n * a.c + (2 * i + 1) * a.x + (2 * j + 1) * a.u, a.x,
                                 a.u};
                };
                Local lo = larger(at(lg), at(bz)), hi = smaller(at(hf), at(tz));
                if (!section(hi, lo))
                    continue;
                Local N = at(lf), Q = smaller(at(hg), N);
                auto count = [&](Local l, Local u) {
                    Int v = section(u, l);
                    return v ? min(v, section(u, larger(l, N)) + section(smaller(Q, u), l))
                             : v;
                };
                auto piece = [&](const Piece &m) {
                    Local low = lo, up = hi;
                    for (int k = 0; k < m.l; k++)
                        low = larger(low, at(m.lo[k]));
                    for (int k = 0; k < m.r; k++)
                        up = smaller(up, at(m.hi[k]));
                    return count(low, up);
                };
                Int v = piece(gate.P) + piece(gate.Q);
                if (v)
                    s += min(v, count(larger(lo, at(gate.P.lo[0])),
                                      smaller(hi, at(gate.P.hi[0]))));
            }
            if (s > limit)
                return s;
        }
        return s;
    }
};
struct LinearTest {
    enum Id { BASE, DIAG, PF, PG, PH, LF, LG, ZSLAB, MAX };
    // Each plane is the bound y=(a+b(X-x0)+c(U-u0))/d
    // with a common uncertainty in each coefficient per band.
    static constexpr Int angle = 2048;
    struct Band {
        Int a, b, c, d, x0, u0;
    };
    struct Tilt {
        Plane plane;
        Id id;
        Int r;
    };
    struct Entry {
        Int y, rr;
        const Tilt *t;
        bool operator<(const Entry &a) const { return y < a.y; }
    };
    Tilt base, height0, diag, botF, topF, botG, topG, botH, topH, capP, capQ, loF, hiF, loG,
        hiG, zmin, zmax;
    Band bands[MAX]{};
    Int cf, cg, aux;
    bool uncap = false, caplow = false;
    Tilt fixed(Plane p) const { return {p, BASE, std::abs(p.x) + std::abs(p.u)}; }
    void init(Id id, Range a, Range b, Range c, Range d, Int a0, Int a1, Int x0, Int u0,
              Tilt &lo, Tilt &hi) {
        // For d strictly positive. a shared additive offset, a0..a1 constant.
        auto radius = [&](Range x) { return div_hi(x.radius(), d.lo); };
        Band &m = bands[id];
        m = {radius(a), radius(b), radius(c), radius(d), x0, u0};
        auto set = [&](Tilt &t, Int v, int sign) {
            Plane p{a.mid() + v - mul_lo(b.mid(), x0) - mul_lo(c.mid(), u0) -
                        (sign < 0 ? 2 : 0),
                    b.mid(), c.mid()};
            p = sign < 0 ? p.lower(d.mid()) : p.upper(d.mid());
            const Int r = abs(p.x) + abs(p.u);
            t = {p, id, r + mul_hi(m.d, r) + m.b + m.c};
        };
        set(lo, a0, -1);
        set(hi, a1, 1);
    }
    void build(const Gate &g, const Pose &p, const Box &box) {
        cf = p.cf;
        cg = p.cg;
        aux = D + g.C.hi;
        base = fixed({-D, 0, 0});
        height0 = fixed({height, 0, 0});
        diag = {Plane{0, g.C.mid(), 0}, DIAG, g.C.hi};
        bands[DIAG].b = g.C.radius();
        constexpr Int tiny = D / 30;
        auto cent = [&](Range v) { return -v * (g.w - point(g.w.mid())); };
        if (g.q.lo >= tiny)
            init(PF, g.w, g.R, -one, g.q, 0, g.N.hi, 0, 0, botF, topF);
        else {
            botF = fixed(g.P.lo[2]);
            topF = fixed(g.P.hi[1]);
        }
        init(PG, cent(g.p), g.S, g.p, one, -g.M.hi, 0, 0, g.w.mid(), botG, topG);
        if (g.C.lo >= tiny)
            init(PH, cent(-g.E) - g.beta, -one, -g.E, g.C, 0, g.H.hi, 0, g.w.mid(), botH,
                 topH);
        else {
            Piece r;
            r.add(g.h, g.H.hi - g.beta.lo + (g.E * g.w).hi);
            r.add(-g.h, g.beta.hi - (g.E * g.w).lo);
            // At C = [0,0] both inequalities are put on the upper side.
            // Use the tube floor in that degenerate input.
            botH = r.l ? fixed(r.lo[0]) : base;
            topH = fixed(r.hi[0]);
        }
        auto fixedCap = [&](Int v) {
            Piece r;
            r.add({g.C * point(v) - g.E, point(-v), one}, g.w.hi);
            return fixed(v > 0 ? r.lo[0] : r.hi[0]);
        };
        capP = fixedCap(g.k.hi);
        capQ = fixedCap(g.k.lo);
        init(LF, box.r[8], -p.f.x, -p.f.u, one, -p.cf, 0, D / 2, D / 2, loF, hiF);
        init(LG, -box.r[9], p.g.x, p.g.u, one, 0, p.cg, D / 2, D / 2, loG, hiG);
        if (p.h.y.lo >= tiny)
            init(ZSLAB, box.r[10], -p.h.x, -p.h.u, p.h.y, 0, D, D / 2, D / 2, zmin, zmax);
        else if (p.h.y.hi <= -tiny)
            init(ZSLAB, -box.r[10], p.h.x, p.h.u, -p.h.y, -D, 0, D / 2, D / 2, zmin, zmax);
        else {
            zmin = fixed(p.bz);
            zmax = fixed(p.tz);
        }
        uncap = g.k.hi > 0;
        caplow = g.k.lo > 0;
    }
    struct Add {
        Int a, b, c, d;
        void push(Int w, Int x, Int u, Int y) {
            a += w;
            b += w * x;
            c += w * u;
            d -= w * y;
        }
    };
    static Int pos(Int c, Int r) {
        if (c >= r)
            return 4 * c;
        if (c <= -r)
            return 0;
        auto v = r - abs(c);
        if (v > (Int(2) << 30))
            return 4 * max(Int(0), c) + r;
        return 4 * max(Int(0), c) + (v * v + r - 1) / r;
    }
    Int total(int n) const {
        Int sum = 0;
        Add ac[MAX]{};
        for (int i = 0; i < n; i++) {
            for (int j = 0; j < n; j++) {
                const int x = 2 * i + 1, u = 2 * j + 1;
                auto at = [&](const Tilt &t) {
                    Int y = 2 * n * t.plane.c + x * t.plane.x + u * t.plane.u;
                    const Band &a = bands[t.id];
                    Int rr = 2 * n * a.a + mul_hi(a.b, abs(x * D - 2 * n * a.x0)) +
                             mul_hi(a.c, abs(u * D - 2 * n * a.u0)) + mul_hi(a.d, abs(y));
                    return Entry{y, rr, &t};
                };
                auto plus = [](Entry e) { return e.y + e.rr; };
                auto minus = [](Entry e) { return e.y - e.rr; };
                auto top = [&](Entry e, Entry f) { return plus(e) < plus(f) ? e : f; };
                auto bot = [&](Entry e, Entry f) { return minus(e) > minus(f) ? e : f; };
                auto take = [&](Entry lo, Entry hi, Int L) {
                    const Tilt &a = *lo.t, &b = *hi.t;
                    const Int m = hi.y - lo.y;
                    Int var = hi.rr + lo.rr;
                    Int r = abs(a.plane.x - b.plane.x) + abs(a.plane.u - b.plane.u) + a.r -
                            abs(a.plane.x) - abs(a.plane.u) + b.r - abs(b.plane.x) -
                            abs(b.plane.u);
                    if (a.id == b.id && a.id != BASE) {
                        var = mul_hi(bands[a.id].d, abs(m));
                    }
                    if (m + var <= -r)
                        return;
                    if (r > n * L) {
                        const Int mx =
                            max(abs(a.plane.x - b.plane.x), abs(a.plane.u - b.plane.u)) -
                            (r - abs(a.plane.x - b.plane.x) - abs(a.plane.u - b.plane.u));
                        const Int wc = m + var;
                        Int bound = 8 * n * L;
                        if (wc <= 0)
                            bound = up(bound * (r + wc), 2 * r);
                        else if (wc < mx)
                            bound = up(bound * (mx + wc), 2 * mx);
                        if (bound <= pos(wc, r)) {
                            sum += bound;
                            return;
                        }
                    }
                    Int k = angle;
                    if (m - var >= r)
                        sum += 4 * m;
                    else if (!var) {
                        sum += pos(m, r);
                        return;
                    } else {
                        Int l = pos(m - var, r), h = pos(m + var, r);
                        k = down((h - l) * angle, 8 * var); // scaled by 1/4
                        sum += h - down(4 * k * var, angle);
                    }
                    if (a.id != BASE)
                        ac[a.id].push(-k, x, u, lo.y);
                    if (b.id != BASE)
                        ac[b.id].push(k, x, u, hi.y);
                };
                auto f0 = at(loF), f1 = at(hiF), g0 = at(loG), g1 = at(hiG);
                auto low = bot(bot(at(base), at(zmin)), bot(g0, at(botH)));
                auto high = top(top(at(height0), at(zmax)), top(f1, at(topH)));
                auto d = at(diag);
                auto calc = [&](Entry a, Entry b, Entry cap, bool up, Int L) {
                    a = bot(a, low);
                    b = top(b, high);
                    if (up)
                        a = bot(a, cap);
                    else
                        b = top(b, cap);
                    Entry l = bot(f0, a), h = top(g1, b);
                    if (plus(b) - minus(a) <= plus(b) - minus(l) + plus(h) - minus(a))
                        take(a, b, L);
                    else {
                        take(l, b, min(cf, L));
                        take(a, h, min(cg, L));
                    }
                };
                calc(bot(d, at(botF)), at(topF), at(capP), uncap, cf + cg);
                calc(at(botG), top(d, at(topG)), at(capQ), caplow, aux);
            }
        }
        for (int k = 1; k < MAX; k++) {
            Band v = bands[k];
            Add a = ac[k];
            // add 4/angle * radius of total
            Int x = a.b * D - 2 * n * a.a * v.x0, u = a.c * D - 2 * n * a.a * v.u0;
            Int den = angle / 4;
            sum += up(2 * n * abs(a.a) * v.a, den) + mul_hi(up(abs(x), den), v.b) +
                   mul_hi(up(abs(u), den), v.c) + mul_hi(up(abs(a.d), den), v.d);
        }
        return sum;
    }
};
struct Report {
    long long nodes = 0;
    int depth = 0;
    void cover(Box b, int quadrant = -1, int dep = 0) {
        ++nodes;
        depth = max(depth, dep);
        Gate g;
        if (!g.build(b) || g.small(dep < 19 ? 3 : 5))
            return;
        constexpr int weights[11] = {17, 10, 25, 13, 3, 5, 16, 12, 4, 6, 7};
        int j = -1;
        Int best = 0;
        auto choose = [&](int a, int c) {
            for (int i = a; i < c; i++)
                if (b.r[i].width() * weights[i] > best) {
                    best = b.r[i].width() * weights[i];
                    j = i;
                }
        };
        choose(0, 6);
        if (quadrant < 0 && best <= 5 * D / 2) {
            for (int t = 0; t < 4; t++)
                cover(b, t, dep + 1);
            return;
        }
        if (quadrant >= 0) {
            Pose p;
            if (!p.setup(b, g, quadrant))
                return;
            choose(6, 11);
            int n = best > 3 * D   ? 4
                    : best > D     ? 5
                    : best > D / 2 ? 7
                    : best > D / 4 ? 9
                                   : 11;
            Int limit = 8 * n * n * n * volume;
            if (p.test(g, n) <= limit)
                return;
            if (!p.passes(g))
                return;
            LinearTest lt;
            lt.build(g, p, b);
            if (lt.total(n) <= limit)
                return;
        }
        if (j < 0 || b.r[j].width() < 2 || dep >= 110)
            unresolved(b);
        Box a = b;
        a.r[j].hi = b.r[j].lo = b.r[j].mid();
        cover(a, quadrant, dep + 1);
        cover(b, quadrant, dep + 1);
    }
};
constexpr int parts = 512;
// Independent closed subintervals of the full q,R,S,w box.
void verify(int threads) {
    std::atomic<int> next{0};
    array<Report, parts> results{};
    auto run = [&] {
        while (true) {
            int i = next.fetch_add(1);
            if (i >= parts)
                return;
            Box b = start();
            auto part = [&](int row, int n, int k) {
                Int span = b.r[row].width();
                if (b.r[row].lo != 0 || span % n)
                    abort();
                b.r[row] = {span / n * k, span / n * (k + 1)};
            };
            part(0, 8, i % 8);
            part(1, 4, i / 8 % 4);
            part(2, 4, i / 32 % 4);
            part(3, 4, i / 128);
            auto &r = results[i];
            r.cover(b);
            printf("part %03d %lld %d\n", i, r.nodes, r.depth);
            fflush(stdout);
        }
    };
    vector<thread> workers;
    for (int i = 0; i < threads; i++)
        workers.emplace_back(run);
    for (auto &t : workers)
        t.join();
    long long total = 0;
    int depth = 0;
    for (auto v : results) {
        if (!v.nodes)
            abort();
        total += v.nodes;
        depth = max(depth, v.depth);
    }
    printf("closed %d parts, %lld boxes, depth %d\n", parts, total, depth);
}
#endif
} // namespace
#ifndef PINCH_LIBRARY
int main(int argc, char **argv) {
    if (argc > 2)
        return 1;
    int workers = argc == 1 ? 1 : std::atoi(argv[1]);
    if (workers < 0 || workers > 32)
        return 1;
    angles::check();
#ifndef PINCH_ANGLES_ONLY
    if (workers > 0)
        verify(workers);
#endif
}
#endif
