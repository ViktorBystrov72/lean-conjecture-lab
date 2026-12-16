// Exact search in a restricted family of starts in [2^71, 2^75).
// Build with a C++17 compiler supporting unsigned 128-bit integers.
#include "collatz_tail.hpp"

using namespace collatz_tail;

namespace {

struct Search {
    std::array<Nat, 50> powers{};
    unsigned mask[75][49]{};
    std::uint64_t count = 0, above72 = 0, upward = 0, completed = 0;
    Record exit, descent, arrival;

    // For the prefix below, 3^d*x / 2^k <= y <= (1+1e-12)*3^d*x / 2^k.
    // Verify that the two integer cutoffs never straddle this uncertainty.
    void prepare_masks() {
        powers[0] = 1;
        for (unsigned d = 1; d < powers.size(); ++d) powers[d] = 3 * powers[d-1];
        for (unsigned k = 1; k < 75; ++k) {
            const Nat b = Nat(1) << k;
            for (unsigned d = 1; d <= 48; ++d) {
                const Nat a = powers[d];
                const bool odd = 10 * a < 31 * b;
                require(!odd || (scale + 1) * 10 * a <= scale * 31 * b,
                        "ambiguous upper bound");
                require(!odd || d < 48, "too many odd steps before bit 75");
                for (unsigned bit = 0; bit < 2; ++bit) {
                    Nat next = powers[d + bit];
                    require(next >= 2 * b || (scale + 1) * next < scale * 2 * b,
                            "ambiguous lower bound");
                    if ((!bit || odd) && next >= 2 * b) mask[k][d] |= 1u << bit;
                }
            }
        }
    }

    // x is the full start, y its value after 75 shortcuts.
    void check(Nat x, Nat y, unsigned d) {
        if (x < floor71) return;
        if (x >= limit || !(x & 1)) throw std::runtime_error("invalid start residue");
        unsigned ticks = 75 + d;
        for (;;) {
            if (y < x) return;
            if (y & 1) {
                if (10 * y > 31 * x) return;
                if (d == 49) break;
                ++d;
            }
            ticks += step(y);
        }
        ++count;
        above72 += x >= (Nat(1) << 72);
        bool outside = false, dropped = false;
        while (!outside || !dropped) {
            if (ticks > time_limit || (y >> 124)) {
                throw std::runtime_error("unresolved start " + decimal(x));
            }
            if (y < x && !dropped) {
                descent.add(ticks, x);
                dropped = true;
            }
            if (y & 1) {
                if (!outside && (y < x || 10 * y > 31 * x)) {
                    exit.add(d, x);
                    upward += y > x;
                    outside = true;
                }
                ++d;
            }
            if (outside && dropped) break;
            ticks += step(y);
        }
        arrival.add(ticks + tail(y), x);
        ++completed;
    }

    // For every j >= 0 the start is x+2^k*j and the state is y+3^d*j.
    // The two parities of j split this progression into disjoint children.
    void visit(unsigned k, unsigned d, Nat x, Nat y) {
        if (k == 75) {
            check(x, y, d);
            return;
        }
        const unsigned branches = mask[k][d];
        const Nat b = Nat(1) << k, a = powers[d];
        const bool odd = y & 1;
        if (branches & 1) {
            visit(k + 1, d, odd ? x + b : x, (odd ? y + a : y) >> 1);
        }
        if (branches & 2) {
            Nat z = odd ? y : y + a;
            visit(k + 1, d + 1, odd ? x : x + b, (3 * z + 1) >> 1);
        }
    }
};
} // namespace

int main() {
    try {
        prepare_jumps();
        Search s;
        s.prepare_masks();
        s.visit(1, 1, 1, 2);
        std::cout << "starts " << s.count << "\nat_least_2^72 " << s.above72
                  << "\nupward_exits " << s.upward << "\nreached_one " << s.completed
                  << "\nlast_exit_odd_index " << s.exit.time << ' ' << decimal(s.exit.start)
                  << "\nlast_descent " << s.descent.time << ' ' << decimal(s.descent.start)
                  << "\nlast_arrival " << s.arrival.time << ' ' << decimal(s.arrival.start) << '\n';
        require(s.count == s.completed && s.count > 0, "incomplete enumeration");
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
