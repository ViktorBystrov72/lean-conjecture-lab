// Upper certificates for REMOTE_THIRD.md. The fourth grid also uses
// two short walks in each of the initial and final labels.
// At each compulsory cut, form a family covering every large enough set
// of sites. Intersect the families and discard contained masks.
#include <algorithm>
#include <array>
#include <atomic>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <future>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

namespace cuts {

using Quaternion = std::array<int, 4>;

struct Cut {
    int x, y;
};

template<int n>
struct Grid {
    static_assert(n == 3 || n == 4);
    static constexpr int m = 80*n;
    static constexpr int cells = 4*m*m*m;
    static constexpr int count = 6*n*n*n;
    static constexpr int tolerance = n == 3 ? 145 : 109;
    using Mask = std::bitset<count>;
    using Family = std::vector<Mask>;
    using Row = std::array<int, count>;

    // Translate the selected sites so the first occupied station is zero.
    static bool anchored(const Mask& p) {
        return (p & Mask((1ULL << (n*n)) - 1)).any();
    }

    static Quaternion center(int index) {
        const int face = index / (m*m*m);
        Quaternion q{};
        for (int i = 3; i >= 0; --i) {
            if (i == face) {
                q[i] = m;
            } else {
                q[i] = 2*(index % m) - (m-1);
                index /= m;
            }
        }
        return q;
    }

    struct Frame {
        int den, X, Y, Z;
        Row x, y, z;

        explicit Frame(Quaternion q) {
            const auto [a,b,c,d] = q;
            den = a*a + b*b + c*c + d*d;
            X = a*a + b*b - c*c - d*d;
            Y = 2*(b*c + a*d);
            Z = 2*(b*d - a*c);
        }

        bool meets(Cut cut, int target) const {
            const int span = (target-1)/(n*n);
            return X > 0 && Y > 0 && span*std::abs(Z) <= (n+2)*den &&
                std::abs(1LL*cut.y*X - 1LL*cut.x*Y) <= 1LL*tolerance*den;
        }

        bool accepts(const Mask& p) const {
            const int width = (n+2)*den;
            int top = -100000000, bottom = -top;
            int left = bottom, right = top;
            for (int i = 0; i < count; ++i) {
                if (!p[i]) continue;
                top = std::max(top, x[i]);
                bottom = std::min(bottom, y[i]);
                left = std::min(left, z[i]);
                right = std::max(right, z[i]);
                if (right - left > width) return false;
            }
            for (int i = 0; i < count; ++i) {
                if (p[i] && top-x[i] > width && y[i]-bottom > width) return false;
            }
            return true;
        }

        // Defer the transverse columns until the frame meets the cut.
        void fill(Quaternion q) {
            const auto [a,b,c,d] = q;
            for (int i = 0; i < count; ++i) {
                const int s = i/(n*n), u = i/n % n, v = i % n;
                x[i] = X*s + 2*(b*c-a*d)*u + 2*(b*d+a*c)*v;
                y[i] = Y*s + (a*a-b*b+c*c-d*d)*u + 2*(c*d-a*b)*v;
                z[i] = Z*s + 2*(c*d+a*b)*u + (a*a-b*b-c*c+d*d)*v;
            }
        }

        static Row order(const Row& values, int sign) {
            Row indices;
            std::iota(indices.begin(), indices.end(), 0);
            std::sort(indices.begin(), indices.end(), [&](int i, int j) {
                return sign*values[i] < sign*values[j];
            });
            return indices;
        }

        // For a candidate minimum b of the signed coordinate r, use
        // allowed = [r >= b] and far = [r > b + width]. Each successive
        // minimum can gain sites only where the preceding far mask lost bits.
        struct Wall {
            Mask allowed, far, gain;
        };

        std::vector<Wall> walls(const Row& values, int sign, int target) const {
            const Row p = order(values, sign);
            std::array<Mask, count+1> tail;
            for (int i = count-1; i >= 0; --i) {
                tail[i] = tail[i+1];
                tail[i].set(p[i]);
            }
            std::vector<Wall> result;
            result.reserve(count-target+1);
            for (int i = 0, j = 0; i <= count-target; ++i) {
                if (i && values[p[i]] == values[p[i-1]]) continue;
                while (j < count && sign*(values[p[j]]-values[p[i]]) <= (n+2)*den) ++j;
                Mask gain;
                if (i) gain = result.back().far ^ tail[j];
                result.push_back({tail[i], tail[j], gain});
            }
            return result;
        }

        Family windows(int target) const {
            const Row p = order(z, 1);
            Family result;
            Mask window;
            for (int i = 0, j = 0; i <= count-target; ++i) {
                if (i) window.reset(p[i-1]);
                if (i && z[p[i]] == z[p[i-1]]) continue;
                const int previous = j;
                while (j < count && z[p[j]]-z[p[i]] <= (n+2)*den) {
                    window.set(p[j]);
                    ++j;
                }
                // The same right end and a later left end give a subset.
                if (j != previous && j-i >= target && anchored(window)) {
                    result.push_back(window);
                }
            }
            return result;
        }

        template<class Emit>
        void enumerate(int target, Emit emit) const {
            const auto w = windows(target);
            if (w.empty()) return;
            const auto a = walls(x, -1, target);
            const auto b = walls(y, 1, target);
            const auto need = static_cast<std::size_t>(target);
            for (std::size_t j = 0; j < b.size() && anchored(b[j].allowed); ++j) {
                for (std::size_t i = 0; i < a.size(); ++i) {
                    const Mask dx = a[i].gain & b[j].far;
                    const Mask dy = b[j].gain & a[i].far;
                    if ((i && dx.none()) || (j && dy.none())) continue;
                    const Mask xy = a[i].allowed & b[j].allowed & ~(a[i].far & b[j].far);
                    if (xy.count() < need || !anchored(xy)) continue;
                    for (std::size_t k = 0; k < w.size(); ++k) {
                        const Mask p = xy & w[k];
                        if (p.count() < need || !anchored(p)) continue;
                        // If lowering any index preserves the sites, that
                        // earlier triple suffices, even if itself dominated.
                        if ((i && (p & dx).none()) || (j && (p & dy).none())) continue;
                        if (k && (p & w[k-1]) == p) continue;
                        emit(p);
                    }
                }
            }
        }
    };

    // A binary index for two operations. All sites in a mask must lie
    // in the node union. The node intersection is compulsory in every mask.
    class Tree {
        struct Node {
            Mask any, every;
            std::size_t high, first, last;
            std::size_t left = 0, right = 0;
        };
        Family masks;
        std::vector<Node> nodes;

        std::size_t build(std::size_t first, std::size_t last) {
            const auto index = nodes.size();
            Node node{Mask{}, masks[first], 0, first, last};
            for (auto i = first; i < last; ++i) {
                node.any |= masks[i];
                node.every &= masks[i];
                node.high = std::max(node.high, masks[i].count());
            }
            nodes.push_back(node);
            if (last-first <= 24) return index;

            // Sampling affects the speed of the split only. Both children
            // are retained and the split bit varies on the full range.
            const auto sample = std::min<std::size_t>(64, last-first);
            const Mask varies = node.any ^ node.every;
            int bit = -1, best = -1;
            for (int i = 0; i < count; ++i) {
                if (!varies[i]) continue;
                int hits = 0;
                for (std::size_t j = 0; j < sample; ++j) {
                    hits += masks[first + ((last-first)/sample)*j][i];
                }
                const int score = std::min(hits, static_cast<int>(sample)-hits);
                if (score > best) {
                    best = score;
                    bit = i;
                }
                if (2*best >= static_cast<int>(sample)) break;
            }
            if (bit < 0) return index;
            const auto middle = static_cast<std::size_t>(std::partition(
                masks.begin()+first, masks.begin()+last,
                [bit](const Mask& p) { return p[bit]; }) - masks.begin());
            const auto l = build(first, middle);
            const auto r = build(middle, last);
            nodes[index].left = l;
            nodes[index].right = r;
            return index;
        }

        bool covered(const Mask& p, std::size_t size, std::size_t index) const {
            const Node& t = nodes[index];
            if (t.high <= size || (p & t.any) != p) return false;
            if (t.left) {
                return covered(p, size, t.left) || covered(p, size, t.right);
            }
            for (auto j = t.first; j < t.last; ++j) {
                if (p != masks[j] && (p & masks[j]) == p) return true;
            }
            return false;
        }

    public:
        explicit Tree(Family input) : masks(std::move(input)) {
            if (!masks.empty()) build(0, masks.size());
        }

        Family maximal() const {
            Family result;
            for (const auto& p : masks) {
                if (!covered(p, p.count(), 0)) result.push_back(p);
            }
            return result;
        }

        // A visitor can stop at the first hit, or request every intersection.
        template<class Visitor>
        bool visit(const Mask& p, std::size_t target, Visitor& visitor,
                   std::size_t index = 0) const {
            if (nodes.empty()) return false;
            const Node& t = nodes[index];
            if ((p & t.any).count() < target ||
                t.high - (t.every & ~p).count() < target) return false;
            if (t.left) {
                return visit(p, target, visitor, t.left) || visit(p, target, visitor, t.right);
            }
            for (auto j = t.first; j < t.last; ++j) {
                const Mask r = p & masks[j];
                if (r.count() >= target && anchored(r) && visitor(r)) return true;
            }
            return false;
        }

        template<class Emit>
        void query(const Mask& p, std::size_t target, Emit emit) const {
            auto all = [&](const Mask& r) { emit(r); return false; };
            visit(p, target, all);
        }

        bool supports(const Mask& p, std::size_t target) const {
            auto first = [](const Mask&) { return true; };
            for (int r = 0; r < 4; ++r) {
                if (visit(reflect(p, r), target, first)) return true;
            }
            return false;
        }

        Family take() && { return std::move(masks); }
    };

    // Bound peak memory by processing chunks. Combining two chunks can
    // only discard a mask when another mask still covers it.
    class Collector {
        std::unordered_set<Mask> pending;
        std::vector<Family> bins;

        Family reduce() {
            Family input(pending.begin(), pending.end());
            pending.clear();
            return Tree(std::move(input)).maximal();
        }

        void include(Family& bin) {
            pending.insert(bin.begin(), bin.end());
            Family().swap(bin);
        }

    public:
        std::uint64_t emitted = 0;

        void add(const Mask& p) {
            ++emitted;
            pending.insert(p);
            if (pending.size() < 800000) return;
            std::size_t i = 0;
            while (i < bins.size() && !bins[i].empty()) include(bins[i++]);
            if (i == bins.size()) bins.emplace_back();
            bins[i] = reduce();
        }

        Family finish() {
            for (auto& bin : bins) include(bin);
            return reduce();
        }
    };

    static Mask reflect(const Mask& p, int r) {
        if (r == 0) return p;
        if constexpr (n == 4) {
            // Within a station the two bits of each reflected coordinate
            // are complemented. Exchange their zero and one positions.
            static const auto low = [] {
                std::array<Mask, 4> bits;
                for (int i = 0; i < count; ++i) {
                    for (int j = 0; j < 4; ++j) {
                        if (!(i & (1 << j))) bits[j].set(i);
                    }
                }
                return bits;
            }();
            Mask q = p;
            for (int j = 0; j < 4; ++j) {
                if (r & (j < 2 ? 2 : 1)) {
                    const int h = 1 << j;
                    q = ((q & low[j]) << h) | ((q >> h) & low[j]);
                }
            }
            return q;
        }
        Mask q;
        for (int i = 0; i < count; ++i) {
            if (!p[i]) continue;
            const int s = i/(n*n), y = i/n % n, z = i % n;
            q.set(s*n*n + n*((r & 1) ? n-1-y : y) + ((r & 2) ? n-1-z : z));
        }
        return q;
    }

    struct Section {
        int kept = 0;
        std::uint64_t emitted = 0;
        Family masks;

        void print(Cut cut) const {
            std::cout << cut.x << ' ' << cut.y << ' ' << kept << ' '
                      << emitted << ' ' << masks.size();
        }
    };

    static void check_cut(Cut cut) {
        if (cut.x < 4300 || cut.y < 4300 || cut.x > 9000 || cut.y > 9000 ||
            (n == 3 ? 430 : 423)*cut.y >= 800*cut.x ||
            12LL*(cut.x*cut.x+cut.y*cut.y) > 1LL*m*m*tolerance*tolerance) {
            throw std::logic_error("uncertified cut");
        }
    }

    static Section section(Cut cut, int target, bool symmetry) {
        check_cut(cut);
        Collector out;
        int kept = 0;
        for (int i = 0; i < cells; ++i) {
            const auto q = center(i);
            Frame f(q);
            if (!f.meets(cut, target)) continue;
            f.fill(q);
            if (symmetry && (f.z[n] < 0 || f.z[1] < 0)) continue;
            ++kept;
            f.enumerate(target, [&](const Mask& p) { out.add(p); });
        }
        return {kept, out.emitted, out.finish()};
    }

    static Family combine(Family prior, Family next, int target, bool symmetry) {
        // The common material frame is fixed by the first cut. At each
        // later cut all four reflections of the new family are available.
        const bool reversed = prior.size() > next.size();
        if (reversed) prior.swap(next);
        Tree large(std::move(next));
        Collector out;
        for (int r = 0; r < (symmetry ? 4 : 1); ++r) {
            for (const auto& p : prior) {
                large.query(reflect(p, r), target, [&](const Mask& hit) {
                    out.add(reversed ? hit : reflect(hit, r));
                });
            }
        }
        return out.finish();
    }

    static bool exclude(int target, const std::vector<Cut>& list, bool symmetry) {
        if (target <= (n == 3 ? 120 : 240) || target > count || list.empty()) {
            throw std::logic_error("invalid target or empty list");
        }
        std::cout << "level " << n << " target " << target << " cells " << cells << '\n'
                  << "x y kept generated maximal remaining largest" << std::endl;
        Family prior;
        for (const auto& cut : list) {
            auto data = section(cut, target, symmetry);
            data.print(cut);
            std::cout << ' ';
            auto next = std::move(data.masks);
            if (prior.empty()) {
                prior = std::move(next);
            } else {
                prior = combine(std::move(prior), std::move(next), target, symmetry);
            }
            std::size_t largest = 0;
            for (const auto& p : prior) largest = std::max(largest, p.count());
            std::cout << prior.size() << ' ' << largest << std::endl;
            if (prior.empty()) {
                std::cout << "A(" << n << ") <= " << target-1 << '\n';
                return true;
            }
        }
        std::cerr << "Inconclusive cut list\n";
        return false;
    }
};

// A necessary walk on either side of a diagonal. On the last upper
// chain, order the world coordinates as (y,z,x) to reuse the lower
// inequalities. This reorders tests, never the quaternion lattice.
struct Crossing : Grid<4> {
    static constexpr int slope = 7071;
    using Triple = std::array<int, 3>;
    static constexpr int rays = 16;

    struct Lines {
        std::array<int, rays> bits{}, lo{}, hi{};
        explicit Lines(const Mask& p) {
            for (int i = 0; i < count; ++i) {
                if (p[i]) bits[i%rays] |= 1 << (i/rays);
            }
            hi.fill(23);
            for (int k = 0; k < rays; ++k) trim(k);
        }

        void trim(int k) {
            while (bits[k] && !(bits[k] & (1 << lo[k]))) ++lo[k];
            while (bits[k] && !(bits[k] & (1 << hi[k]))) --hi[k];
        }

        void drop(int i) {
            bits[i%rays] &= ~(1 << (i/rays));
            trim(i%rays);
        }
    };

    struct Pose {
        Triple x, y, z;
        int width;
        Pose(Quaternion q, bool upper) {
            const auto [a,b,c,d] = q;
            width = 6*(a*a + b*b + c*c + d*d);
            x = {a*a+b*b-c*c-d*d, 2*(b*c-a*d), 2*(b*d+a*c)};
            y = {2*(b*c+a*d), a*a-b*b+c*c-d*d, 2*(c*d-a*b)};
            z = {2*(b*d-a*c), 2*(c*d+a*b), a*a-b*b-c*c+d*d};
            if (upper) {
                std::swap(x, y);
                std::swap(y, z);
            }
        }

        long long offset() const {
            return 6LL*slope*(y[0]-x[0]);
        }

        bool diagonal() const {
            return x[0] > 0 && y[0] > 0 && 15*std::abs(z[0]) <= width &&
                   std::abs(offset()) <= 1LL*tolerance*width;
        }

        // Return a conflicting pair or triple of sites, or all -1 for
        // acceptance. In the tested sector x,y increase along each line.
        Triple conflict(const Lines& p) const {
            int top = -100000000, bottom = -top, low = bottom, high = top;
            int a = -1, b = -1, c = -1, d = -1;
            for (int k = 0; k < rays; ++k) {
                if (!p.bits[k]) continue;
                const int u = k/4, v = k%4;
                const int i = z[0] > 0 ? p.lo[k] : p.hi[k];
                const int j = z[0] > 0 ? p.hi[k] : p.lo[k];
                const int t = z[1]*u + z[2]*v;
                if (z[0]*i+t < low) {
                    low = z[0]*i+t;
                    c = rays*i+k;
                }
                if (z[0]*j+t > high) {
                    high = z[0]*j+t;
                    d = rays*j+k;
                }
                if (high-low > width) return {c,d,-1};
                const int s = x[0]*p.hi[k] + x[1]*u + x[2]*v;
                const int r = y[0]*p.lo[k] + y[1]*u + y[2]*v;
                if (s > top) {
                    top = s;
                    a = rays*p.hi[k]+k;
                }
                if (r < bottom) {
                    bottom = r;
                    b = rays*p.lo[k]+k;
                }
            }
            for (int k = 0; k < rays; ++k) {
                if (!p.bits[k]) continue;
                const int u = k/4, v = k%4;
                const int r = top-width-x[1]*u-x[2]*v;
                const int s = bottom+width-y[1]*u-y[2]*v;
                if (x[0]*p.lo[k] >= r || y[0]*p.hi[k] <= s) continue;
                const int left = s < 0 ? 0 : s/y[0]+1;
                const int right = std::min(p.hi[k], (r-1)/x[0]);
                for (int i = left; i <= right; ++i) {
                    if (p.bits[k] & (1 << i)) return {a,b,rays*i+k};
                }
            }
            return {-1,-1,-1};
        }
    };

    static int index(Quaternion q) {
        int f = 0;
        while (std::abs(q[f]) != m) ++f;
        int i = f;
        for (int j = 0; j < 4; ++j) {
            if (j == f) continue;
            const int t = q[f] < 0 ? -q[j] : q[j];
            i = i*m + (t+m-1)/2;
        }
        return i;
    }

    template<class Emit>
    static void neighbors(Quaternion q, Emit emit) {
        int f = 0;
        while (std::abs(q[f]) != m) ++f;
        const int i = (f+1)%4, j = (f+2)%4, k = (f+3)%4;
        for (int a : {-2,0,2}) for (int b : {-2,0,2}) for (int c : {-2,0,2}) {
            if (!a && !b && !c) continue;
            Quaternion p = q;
            p[i] += a;
            p[j] += b;
            p[k] += c;
            const bool u = std::abs(p[i]) > m, v = std::abs(p[j]) > m;
            const int exits = u + v + (std::abs(p[k]) > m);
            if (exits > 1) continue;
            if (exits == 1) {
                // The facet changes. Its new fixed coordinate was one
                // unit from the edge, and the old fixed one becomes free.
                const int g = u ? i : v ? j : k;
                p[g] = q[g] < 0 ? -m : m;
                p[f] = q[f] < 0 ? 1-m : m-1;
            }
            emit(p);
        }
    }

    using Seeds = std::vector<std::pair<int, Pose>>;

    static Seeds seeds(bool upper) {
        Seeds result;
        for (int i = 0; i < cells; ++i) {
            const Pose w(center(i), upper);
            if (w.diagonal()) result.emplace_back(i, w);
        }
        return result;
    }

    struct Packet {
        int cell;
        Mask sites;
    };
    struct Arrival {
        int previous;
        Mask sites;
    };

    std::size_t target;
    bool upper, increasing;
    std::vector<int> head, touched;
    std::vector<Arrival> history;
    std::vector<Packet> queue;
    Family hits;

    Crossing(std::size_t size, bool second, bool forward) :
        target(size), upper(second), increasing(forward), head(cells, -1) {}

    // Discard a packet covered by a successful one at the end of this
    // half-walk. Local conflicts are split at the same cell, before the
    // resulting legal packets can move to a neighbor.
    bool finished(const Mask& p) const {
        for (const auto& t : hits) if ((p & t) == p) return true;
        return false;
    }

    void resolve(int cell, const Pose& w, const Mask& p, const Lines& lines,
                 std::size_t spare) {
        const auto failed = w.conflict(lines);
        if (failed[0] >= 0) {
            if (spare) {
                for (int i : failed) {
                    if (i < 0) continue;
                    Mask child = p;
                    child.reset(i);
                    if (!anchored(child)) continue;
                    Lines next = lines;
                    next.drop(i);
                    resolve(cell, w, child, next, spare-1);
                }
            }
            return;
        }
        if (finished(p)) return;
        if (increasing ? 100*w.y[0] >= 182*w.x[0] : 100*w.y[0] <= 55*w.x[0]) {
            hits.push_back(p);
        } else {
            queue.push_back({cell,p});
        }
    }

    // Record inputs, including failed ones. A previous superset at this
    // cell already explored every way to survive its local conflicts.
    void enter(int cell, const Pose& w, const Mask& p, const Lines& lines,
               std::size_t spare) {
        for (int i = head[cell]; i >= 0; i = history[i].previous) {
            if ((p & history[i].sites) == p) return;
        }
        if (head[cell] < 0) touched.push_back(cell);
        history.push_back({head[cell],p});
        head[cell] = static_cast<int>(history.size())-1;
        resolve(cell, w, p, lines, spare);
    }

    Family follow(const Mask& p, const Seeds& start) {
        for (int i : touched) head[i] = -1;
        touched.clear();
        history.clear();
        queue.clear();
        hits.clear();
        const Lines lines(p);
        const auto spare = p.count()-target;
        for (const auto& entry : start) {
            // The search only moves outside the seed strip. No seed
            // can be revisited, so it needs no arrival record.
            resolve(entry.first, entry.second, p, lines, spare);
        }
        for (std::size_t i = 0; i < queue.size(); ++i) {
            const Packet here = queue[i];
            if (finished(here.sites)) continue;
            const Lines current(here.sites);
            const auto extra = here.sites.count()-target;
            neighbors(center(here.cell), [&](const Quaternion& q) {
                const Pose w(q, upper);
                const auto side = increasing ? w.offset() : -w.offset();
                if (side <= 1LL*tolerance*w.width) return;
                if (w.x[0] <= 0 || w.y[0] <= 0) throw std::logic_error("left quadrant");
                enter(index(q), w, here.sites, current, extra);
            });
        }
        return hits;
    }
};

// The fourth level needs a larger intersection. Retain a mask only if
// it has a compatible partner at each of some later cuts. These tests
// can rule out masks but cannot certify a successful selection.
struct Fourth : Grid<4> {
    std::size_t target;
    std::size_t workers;

    explicit Fourth(int size, int jobs) : target(size), workers(jobs) {
        if (size <= 240 || size > count || jobs < 1 || jobs > 8) {
            throw std::logic_error("invalid fourth-level parameters");
        }
    }

    template<class Job>
    void parallel(std::size_t total, Job job) const {
        std::atomic<std::size_t> next{0};
        std::vector<std::future<void>> tasks;
        for (std::size_t i = 0; i < std::min(workers, total); ++i) {
            tasks.emplace_back(std::async(std::launch::async, [&] {
                for (;;) {
                    const auto j = next.fetch_add(1);
                    if (j >= total) break;
                    job(j);
                }
            }));
        }
        for (auto& task : tasks) task.get();
    }

    void filter(Family& a, Family& b) const {
        Tree t(std::move(b));
        std::vector<unsigned char> keep(a.size());
        constexpr std::size_t block = 256;
        parallel((a.size()+block-1)/block, [&](std::size_t j) {
            const auto last = std::min(a.size(), (j+1)*block);
            for (auto i = j*block; i < last; ++i) keep[i] = t.supports(a[i], target);
        });
        std::size_t used = 0;
        for (std::size_t i = 0; i < a.size(); ++i) {
            if (keep[i]) a[used++] = a[i];
        }
        a.resize(used);
        b = std::move(t).take();
    }

    // Output in the frame of the second family. Each extra tree
    // is tested in all four relative frames, independently.
    Family join(Family a, Family b, const std::vector<const Tree*>& extra,
                std::size_t block) const {
        if (a.empty() || b.empty()) return {};
        if (a.size() > b.size()) a.swap(b);
        // Group similar queries so the local dominance check is effective.
        a = Tree(std::move(a)).take();
        Tree t(std::move(b));
        std::vector<Family> chunks((a.size()+block-1)/block);
        parallel(chunks.size(), [&](std::size_t j) {
            std::unordered_set<Mask> batch;
            auto flush = [&] {
                if (batch.empty()) return;
                Family distinct(batch.begin(), batch.end());
                batch.clear();
                for (const auto& p : Tree(std::move(distinct)).maximal()) {
                    if (std::all_of(extra.begin(), extra.end(), [&](const Tree* f) {
                        return f->supports(p, target);
                    })) chunks[j].push_back(p);
                }
            };
            const auto last = std::min(a.size(), (j+1)*block);
            for (auto i = j*block; i < last; ++i) {
                for (int r = 0; r < 4; ++r) {
                    t.query(reflect(a[i], r), target, [&](const Mask& p) {
                        batch.insert(p);
                        if (batch.size() >= 450000) flush();
                    });
                }
            }
            flush();
        });
        Collector out;
        for (auto& chunk : chunks) {
            for (const auto& p : chunk) out.add(p);
            Family().swap(chunk);
        }
        return out.finish();
    }

    static void show(const Family& v, const char* label) {
        std::size_t largest = 0;
        for (const auto& p : v) largest = std::max(largest, p.count());
        std::cout << label << ' ' << v.size() << ' ' << largest << std::endl;
    }

    Family intersect(std::array<Family, 7> data) const {
        auto& [a,b,c,d,e,f,g] = data;
        filter(a,b);
        filter(b,a);
        filter(a,c);
        filter(a,e);
        filter(b,d);
        filter(b,e);
        filter(a,b);
        filter(b,a);
        filter(c,a);
        filter(d,b);
        filter(c,b);
        filter(d,a);
        filter(c,d);
        filter(d,c);
        std::cout << "supported " << a.size() << ' ' << b.size() << ' '
                  << c.size() << ' ' << d.size() << std::endl;

        if (target == 249) {
            Tree third(std::move(c)), fourth(std::move(d));
            auto v = join(std::move(a), std::move(b), {&third, &fourth}, 1600);
            show(v, "pair");
            v = join(std::move(v), std::move(third).take(), {&fourth}, 400);
            show(v, "three");
            v = join(std::move(v), std::move(fourth).take(), {}, 500);
            show(v, "four");
            v = join(std::move(v), std::move(e), {}, 1000);
            show(v, "five");
            v = join(std::move(v), std::move(f), {}, 1000);
            show(v, "six");
            v = join(std::move(v), std::move(g), {}, 1000);
            show(v, "seven");
            return v;
        }

        Tree third(std::move(c)), fourth(std::move(d)), fifth(std::move(e));
        auto v = join(std::move(a), std::move(b), {&third, &fourth}, 800);
        show(v, "pair");
        v = join(std::move(v), std::move(third).take(), {&fourth, &fifth}, 400);
        show(v, "three");
        Tree sixth(std::move(f));
        v = join(std::move(v), std::move(g), {&fourth, &fifth, &sixth}, 500);
        show(v, "four");
        v = join(std::move(v), std::move(sixth).take(), {&fourth, &fifth}, 500);
        show(v, "five");
        v = join(std::move(v), std::move(fourth).take(), {&fifth}, 500);
        show(v, "six");
        v = join(std::move(v), std::move(fifth).take(), {}, 500);
        show(v, "seven");
        return v;
    }

    // No subsets need be searched when each remaining mask has target size.
    // All signs are used here, so a representative of each orbit suffices.
    bool final_cut(const Family& candidates, Cut cut) const {
        check_cut(cut);
        for (const auto& p : candidates) {
            if (p.count() != target) throw std::logic_error("unexpected candidate size");
        }
        int kept = 0;
        for (int i = 0; i < cells; ++i) {
            const auto q = center(i);
            Frame f(q);
            if (!f.meets(cut, static_cast<int>(target))) continue;
            ++kept;
            f.fill(q);
            for (const auto& p : candidates) {
                if (f.accepts(p)) return false;
            }
        }
        std::cout << "last " << cut.x << ' ' << cut.y << ' ' << kept << " 0" << std::endl;
        return true;
    }

    // Keep one representative of each orbit. Each half-walk starts
    // again with all signs on the full diagonal strip.
    static Family representatives(const Family& masks) {
        std::unordered_set<Mask> result;
        for (const auto& p : masks) {
            Mask best = p;
            for (int s = 1; s < 4; ++s) {
                const Mask v = reflect(p, s);
                for (int i = 0; i < count; ++i) {
                    if (v[i] == best[i]) continue;
                    if (v[i]) best = v;
                    break;
                }
            }
            result.insert(best);
        }
        return Family(result.begin(), result.end());
    }

    Family walks(Family v, bool upper) const {
        const auto start = Crossing::seeds(upper);
        std::cout << (upper ? "upper" : "lower") << " seeds " << start.size() << std::endl;
        for (bool forward : {false, true}) {
            std::vector<Family> out(v.size());
            std::atomic<std::size_t> next{0};
            parallel(std::min(workers, v.size()), [&](std::size_t) {
                Crossing c(target, upper, forward);
                for (;;) {
                    const auto i = next.fetch_add(1);
                    if (i >= v.size()) break;
                    out[i] = c.follow(v[i], start);
                }
            });
            Collector combined;
            for (const auto& hits : out) for (const auto& p : hits) combined.add(p);
            v = representatives(combined.finish());
            show(v, forward ? "increasing" : "decreasing");
        }
        return v;
    }

    bool exclude() const {
        constexpr std::array<Cut, 7> list{{
            {7771,6293}, {6293,7771}, {5446,8387}, {8387,5446},
            {7071,7071}, {8988,4384}, {4695,8829}
        }};
        std::cout << "level 4 target " << target << " cells " << cells << '\n'
                  << "x y kept generated maximal" << std::endl;
        std::array<Section, 7> cuts;
        parallel(cuts.size(), [&](std::size_t i) {
            cuts[i] = section(list[i], static_cast<int>(target), true);
        });
        std::array<Family, 7> data;
        for (std::size_t i = 0; i < cuts.size(); ++i) {
            cuts[i].print(list[i]);
            std::cout << std::endl;
            data[i] = std::move(cuts[i].masks);
        }
        auto masks = intersect(std::move(data));
        if (target == 249) {
            if (!masks.empty() && !final_cut(masks, {8829,4695})) return false;
            std::cout << "A(4) <= 248" << std::endl;
            return true;
        }
        auto v = representatives(masks);
        show(v, "orbits");
        for (bool upper : {false,true}) v = walks(std::move(v), upper);
        if (v.empty()) {
            std::cout << "A(4) <= " << target-1 << std::endl;
            return true;
        }
        std::cerr << "Inconclusive cut list\n";
        return false;
    }
};

}  // namespace cuts

#ifndef GRID_CUTS_LIBRARY
int main(int argc, char** argv) {
    using cuts::Grid;
    const std::string option = argc == 2 ? argv[1] : "";
    if (option == "--third") {
        return !Grid<3>::exclude(121, {{6428,7660}, {8660,5000}, {5000,8660},
            {7071,7071}, {7431,6691}, {6691,7431}, {8090,5878}}, true);
    }
    if (option == "--third-direct") {
        return !Grid<3>::exclude(121, {{7071,7071}, {8090,5878}, {6691,7431},
            {7431,6691}, {6428,7660}, {8660,5000}, {5000,8660}}, false);
    }
    const bool bound = argc >= 2 && std::string(argv[1]) == "--fourth-bound";
    if ((argc == 2 || argc == 3) && (bound || std::string(argv[1]) == "--fourth")) {
        const std::string jobs = argc == 3 ? argv[2] : "1";
        if (jobs.size() == 1 && '1' <= jobs[0] && jobs[0] <= '8') {
            return !cuts::Fourth(bound ? 249 : 246, jobs[0]-'0').exclude();
        }
    }
    std::cerr << "Expected --third, --third-direct, --fourth-bound [1-8] or --fourth [1-8]\n";
    return 2;
}
#endif
