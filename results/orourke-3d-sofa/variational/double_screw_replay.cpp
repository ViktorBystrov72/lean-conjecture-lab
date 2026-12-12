// Verify a supplied list of dyadic cells without reconstructing the carve.
// Time intervals bound the signed affine wall coefficients independently.
// The displacement column in the control stream is deliberately unused.
#include <algorithm>
#include <array>
#include <cstdint>
#include <exception>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>

namespace {

using I = std::int64_t;
using Key = std::uint64_t;
using Wide = __int128_t;
constexpr I unit = I(1) << 36;
constexpr int grid = 2048;
constexpr int steps = 7304;
constexpr int seam = 3600;

struct Cube {
    // In units of 1/2048, with nonnegative coordinates (-x,y,z).
    int u, v, w, h;
};

struct Plane {
    I a, b, c, d;

    I at(int u, int v, int w) const {
        return a*u + b*v + c*w + d*grid;
    }

    I minimum(Cube s) const {
        return at(s.u + (a < 0 ? s.h : 0), s.v + (b < 0 ? s.h : 0),
                  s.w + (c < 0 ? s.h : 0));
    }
};

// Indices 0..4 are required individually. At least one of 5 and 6
// must be nonnegative at every material point and time.
using Walls = std::array<Plane, 7>;
using Controls = std::array<Walls, 4>;

Walls read_walls(bool lower) {
    std::array<Plane, 3> row{};
    for (auto& p : row) {
        if (!(std::cin >> p.a >> p.b >> p.c >> p.d))
            throw std::runtime_error("incomplete affine map");
        for (I v : {p.a, p.b, p.c, p.d})
            if (v < -12*unit || v > 12*unit)
                throw std::runtime_error("coefficient out of range");
    }
    // Lower the signed distance by 4/2^36 for simultaneous rounding.
    auto wall = [&](int i, int sign, int offset) {
        const auto& p = row[i];
        return Plane{-sign*p.a, sign*p.b, sign*p.c, offset*unit + sign*p.d - 4};
    };
    const Plane xpos = wall(0, 1, 0), zcap = wall(2, -1, 1);
    return {wall(0, -1, 1), wall(1, 1, 0), wall(1, -1, 6), wall(2, 1, 0),
            lower ? zcap : xpos, lower ? xpos : zcap,
            lower ? wall(1, -1, 1) : wall(1, 1, -5)};
}

// On the nonnegative material box, coefficientwise minima give lower
// bounds valid throughout the union of both time ranges.
Walls combine(Walls p, const Walls& q) {
    for (int k = 0; k < 7; ++k) {
        p[k].a = std::min(p[k].a, q[k].a);
        p[k].b = std::min(p[k].b, q[k].b);
        p[k].c = std::min(p[k].c, q[k].c);
        p[k].d = std::min(p[k].d, q[k].d);
    }
    return p;
}

struct Range {
    Walls bound;
    int first, count, left, right;
};

struct Trace {
    std::vector<Controls> controls;
    std::vector<Range> tree;
    int lower, upper;

    int add(int begin, int end) {
        const int id = static_cast<int>(tree.size());
        if (end == begin + 1) {
            const auto& t = controls[begin];
            tree.push_back({combine(combine(t[0], t[1]), combine(t[2], t[3])),
                            begin, 1, -1, -1});
        } else {
            tree.emplace_back();
            const int mid = (begin + end)/2;
            const int l = add(begin, mid), r = add(mid, end);
            tree[id] = {combine(tree[l].bound, tree[r].bound), begin, end-begin, l, r};
        }
        return id;
    }

    Trace() : controls(steps) {
        int n;
        if (!(std::cin >> n) || n != steps) throw std::runtime_error("wrong segment count");
        for (int i = 0; i < n; ++i) {
            I ignored;
            if (!(std::cin >> ignored)) throw std::runtime_error("missing segment");
            for (auto& q : controls[i]) q = read_walls(i < seam);
        }
        std::cin >> std::ws;
        if (!std::cin.eof()) throw std::runtime_error("unexpected control data");
        lower = add(0, seam);
        upper = add(seam, steps);
    }
};

// Every pair of opposite deficiencies must have a nonnegative
// determinant in this order. This tests the whole convex hull.
bool gate(const Controls& t, Cube s) {
    struct Pair { I f, g; };
    Pair negative_f[32], negative_g[32];
    int m = 0, n = 0;
    for (const auto& q : t)
        for (int u : {s.u, s.u+s.h})
            for (int v : {s.v, s.v+s.h})
                for (int w : {s.w, s.w+s.h}) {
                    const I f = q[5].at(u,v,w), g = q[6].at(u,v,w);
                    if (f < 0 && g < 0) return false;
                    if (f < 0) negative_f[m++] = {f,g};
                    if (g < 0) negative_g[n++] = {f,g};
                }
    for (int i = 0; i < m; ++i)
        for (int j = 0; j < n; ++j)
            if (Wide(negative_f[i].g)*negative_g[j].f <
                Wide(negative_f[i].f)*negative_g[j].g) return false;
    return true;
}

struct Work { int range; unsigned mask; };
using List = std::vector<Work>;
constexpr unsigned all = 63;

struct Audit {
    const Trace& trace;
    std::array<List,8> pending;
    std::array<Key,8> previous;
    Key ranges = 0, hulls = 0, leaves = 0, volume = 0;

    explicit Audit(const Trace& t) : trace(t) { previous.fill(~Key(0)); }

    void cover(Cube s, Work job, List* later) {
        ++ranges;
        const auto& node = trace.tree[job.range];
        unsigned mask = job.mask;
        for (int k = 0; k < 5; ++k)
            if ((mask & (1u<<k)) && node.bound[k].minimum(s) >= 0) mask &= ~(1u<<k);
        if ((mask & 32) && (node.bound[5].minimum(s) >= 0 ||
                            node.bound[6].minimum(s) >= 0)) mask &= ~32u;
        if (!mask) return;
        if (later && node.count <= s.h) {
            later->push_back({job.range, mask});
            return;
        }
        if (node.count > 1) {
            cover(s, {node.left, mask}, later);
            cover(s, {node.right, mask}, later);
            return;
        }
        const auto& t = trace.controls[node.first];
        for (int k = 0; k < 5; ++k)
            if (mask & (1u<<k))
                for (const auto& q : t)
                    if (q[k].minimum(s) < 0)
                        throw std::runtime_error("wall " + std::to_string(k) +
                                                 " at segment " + std::to_string(node.first));
        if (mask & 32) {
            ++hulls;
            if (!gate(t, s))
                throw std::runtime_error("gate at segment " + std::to_string(node.first));
        }
    }

    void verify(Key key) {
        if ((key >> 40) > 7) throw std::runtime_error("bad depth");
        const int depth = int(key >> 40);
        const int x = (key >> 26) & 16383, y = (key >> 13) & 8191, z = key & 8191;
        if (x >= (64<<depth) || y >= (16<<depth) || z >= (16<<depth))
            throw std::runtime_error("cell outside material domain");
        // A parent cache can be used only for its literal descendants.
        // No ordering assumption on the keys is needed.
        for (int level = 0; level <= depth; ++level) {
            const int shift = depth-level, h = 128>>level;
            const int i = x>>shift, j = y>>shift, k = z>>shift;
            const Key id = (Key(i)<<26) | (Key(j)<<13) | Key(k);
            const bool leaf = level == depth;
            if (!leaf && previous[level] == id) continue;
            const Cube s{4*grid-(i+1)*h, j*h, k*h, h};
            List* out = nullptr;
            if (!leaf) {
                previous[level] = id;
                out = &pending[level];
                out->clear();
            }
            if (!level) {
                cover(s, {trace.lower, all}, out);
                cover(s, {trace.upper, all}, out);
            } else {
                for (Work job : pending[level-1]) cover(s, job, out);
            }
        }
        ++leaves;
        volume += Key(1) << (3*(7-depth));
    }
};

} // namespace

int main(int argc, char** argv) {
    try {
        if (argc != 3) throw std::runtime_error("usage: replay KEYS THREADS < CONTROLS");
        const int n = std::stoi(argv[2]);
        if (n < 1 || n > 32) throw std::runtime_error("thread count out of range");
        std::ifstream data(argv[1], std::ios::binary | std::ios::ate);
        const auto bytes = data.tellg();
        if (bytes <= 0 || bytes%8 || bytes > 400000000)
            throw std::runtime_error("invalid or unsupported key count");
        std::vector<Key> keys(bytes/8);
        data.seekg(0);
        if (!data.read(reinterpret_cast<char*>(keys.data()), bytes))
            throw std::runtime_error("truncated key file");
        const Trace trace;
        std::vector<Audit> jobs;
        std::vector<std::string> errors(n);
        std::vector<std::thread> workers;
        for (int j = 0; j < n; ++j) jobs.emplace_back(trace);
        for (int j = 0; j < n; ++j)
            workers.emplace_back([&,j] {
                for (std::size_t i = keys.size()*j/n; i < keys.size()*(j+1)/n; ++i) {
                    try {
                        jobs[j].verify(keys[i]);
                    } catch (const std::exception& e) {
                        errors[j] = "key " + std::to_string(keys[i]) + " at index " +
                                    std::to_string(i) + ": " + e.what();
                        break;
                    }
                }
            });
        for (auto& worker : workers) worker.join();
        for (const auto& e : errors)
            if (!e.empty()) throw std::runtime_error(e);
        Key leaves = 0, volume = 0, ranges = 0, hulls = 0;
        for (auto& a : jobs) {
            leaves += a.leaves;
            volume += a.volume;
            ranges += a.ranges;
            hulls += a.hulls;
        }
        if (leaves != keys.size()) throw std::runtime_error("incomplete coverage");
        std::cout << "verified " << leaves << " entries over " << steps << " segments\n"
                  << "time ranges " << ranges << ", direct gate hulls " << hulls << '\n'
                  << "sum of cell volumes " << volume << "/8589934592\n";
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
