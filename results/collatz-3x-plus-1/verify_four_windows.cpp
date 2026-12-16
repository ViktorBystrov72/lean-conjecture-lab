// Cover both sides of a minimum in a band [m,4m], 2^71 <= m < 2^75.
// The search includes a small overestimate of the admissible anchors.
// Use a C++17 compiler with unsigned 128-bit integers.
#include "collatz_tail.hpp"
#include <algorithm>
#include <limits>

using namespace collatz_tail;

namespace {
constexpr unsigned depth = 47;
constexpr unsigned split = 14;
constexpr unsigned units = 1u << 20;
constexpr unsigned shift = 77 - 20;

struct Shard {
    unsigned index = 0, total = 1;
};

unsigned parse(const std::string& s) {
    std::size_t end = 0;
    auto n = std::stoul(s, &end);
    require(end == s.size() && n <= std::numeric_limits<unsigned>::max(), "invalid shard");
    return unsigned(n);
}

template<bool backward> struct Search {
    std::array<Nat, depth+1> three{};
    unsigned ceilings[depth+1][2*depth+1]{};
    Shard shard;
    unsigned prefixes = 0;
    std::uint64_t paths = 0, tested = 0, reached = 0;
    Record latest;

    // At distance d the ratio to the minimum is within a factor
    // 1+1e-12 of a/b. An upper bound of zero rejects this word.
    // Otherwise bound the anchor in units of 2^57, rounding up.
    void prepare() {
        three[0] = 1;
        for (unsigned d = 1; d <= depth; ++d) {
            three[d] = 3 * three[d-1];
            for (unsigned t = d; t <= 2*d; ++t) {
                const Nat two = Nat(1) << t;
                // Avoid large products before applying the ratio test.
                const Nat a = backward ? two : three[d], b = backward ? three[d] : two;
                if (a > 5*b || b > 2*a) continue;
                if (scale*b > (scale+1)*a || scale*a > 4*(scale+1)*b) continue;
                // 2^20*b/a <= 2^21. Adding one unit covers the error.
                ceilings[d][t] = std::min(units, unsigned((units*b+a-1)/a)+1);
            }
        }
    }

    // Replay one representative per shard literally, including all 47
    // specified edges. The fast verification below visits every anchor.
    static void check_sample(Nat x, Nat y, unsigned t, unsigned time) {
        Nat z = backward ? y : x;
        unsigned divisions = 0;
        for (unsigned i = 0; i < depth; ++i) {
            require(z % 2 == 1, "expected odd input");
            z = 3*z + 1;
            unsigned g = 0;
            while (!(z & 1)) { z >>= 1; ++g; }
            require(g == 1 || g == 2, "unexpected gap");
            divisions += g;
        }
        require(z == (backward ? x : y) && divisions == t, "edge replay failed");
        require(literal(x) == time, "arrival replay failed");
    }

    void verify(Nat x, Nat y, unsigned t, unsigned bound) {
        ++paths;
        const Nat dx = backward ? 2*three[depth] : Nat(2) << t;
        const Nat dy = backward ? Nat(2) << t : 2*three[depth];
        for (; x < (Nat(bound) << shift); x += dx, y += dy) {
            if (x < floor71) continue;
            ++tested;
            try {
                // All forward edges are short. The minimum cannot
                // reach 1 inside the path since 4^47/3^47 < 2^71.
                const unsigned time = backward ? tail(x) : depth + t + tail(y);
                if (tested == 1) check_sample(x, y, t, time);
                latest.add(time, x);
                ++reached;
            } catch (const std::exception&) {
                std::cerr << "unresolved anchor " << decimal(x) << '\n';
                throw;
            }
        }
    }

    // x is the least positive odd residue of the anchor. y is the
    // corresponding value d edges away. Strides (dx,dy) are respectively
    // (2*2^t,2*3^d) forwards and (2*3^d,2*2^t) backwards.
    void visit(unsigned d, unsigned t, Nat x, Nat y, unsigned bound) {
        if (d == split && prefixes++ % shard.total != shard.index) return;
        if (d == depth) {
            verify(x, y, t, bound);
            return;
        }
        for (unsigned g = 1; g <= 2; ++g) {
            const unsigned u = std::min(bound, ceilings[d+1][t+g]);
            if (!u) continue;
            if constexpr (backward) {
                // (2^g*(y+dy*j)-1)/3 must be integral. Both 2^g
                // and dy are their own inverses modulo three.
                const unsigned target = g == 1 ? 2 : 1;
                const unsigned inverse = (t & 1) ? 1 : 2;
                const unsigned j = ((target+3-unsigned(y%3))*inverse) % 3;
                const Nat z = y + (Nat(j) << (t+1));
                visit(d+1, t+g, x + 2*three[d]*j, ((z << g)-1)/3, u);
            } else {
                // (3*y+1)/2 + 3^(d+1)*j must be 2^(g-1) mod 2^g.
                // Every odd number is its own inverse modulo four.
                const Nat v = (3*y+1)/2;
                const unsigned j = (((1u << (g-1))-unsigned(v))*unsigned(three[d+1]))
                                 & ((1u << g)-1);
                visit(d+1, t+g, x + (Nat(j) << (t+1)), (v + three[d+1]*j) >> (g-1), u);
            }
        }
    }

    void run(Shard part) {
        shard = part;
        prepare();
        visit(0, 0, 1, 1, units);
        require(paths && reached == tested && tested, "empty or incomplete search");
        std::cout << (backward ? "backward" : "forward") << ' ' << shard.index << ' '
                  << shard.total << " prefixes " << prefixes << " paths " << paths
                  << " tested " << tested << " reached_one " << reached
                  << " latest_arrival " << latest.time << ' ' << decimal(latest.start)
                  << std::endl;
    }
};
} // namespace

int main(int argc, char** argv) {
    try {
        require(argc == 1 || argc == 3, "usage: verify_four_windows [index total]");
        Shard part;
        if (argc == 3) part = {parse(argv[1]), parse(argv[2])};
        require(part.index < part.total, "invalid shard");
        prepare_jumps();
        Search<false>{}.run(part);
        Search<true>{}.run(part);
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
