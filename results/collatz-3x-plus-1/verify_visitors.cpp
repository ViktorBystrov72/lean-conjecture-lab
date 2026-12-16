// First visits for every partner budget from zero through 152.
// The two cutoffs are the start itself and the verified floor 2^71.
#include "collatz_tail.hpp"
#include <algorithm>

using namespace collatz_tail;

namespace {
constexpr unsigned maximum = 152;

struct Search {
    const Nat floor;
    Nat top[maximum+1], witness = 0;
    // Only budgets strictly below this value could improve an earlier row.
    unsigned best = maximum+1;

    explicit Search(Nat f) : floor(f) {
        require(f > 1 && f < limit, "invalid floor");
        top[0] = f-1;
        top[1] = 3*f-2;
        for (unsigned k = 2; k <= maximum; ++k) {
            require(top[k-2] < (Nat(1)<<125), "height guard");
            top[k] = std::max(top[k-1], (3*top[k-2]+2)/2);
        }
    }

    void visit(Nat y, unsigned j) {
        if (j >= best) return;
        if (y < floor) {
            best = j;
            witness = y;
            return;
        }
        const unsigned k = best-1-j;
        if (k == 0 || y > top[k] || y%3 == 0) return;
        if (y%6 == 4) visit((y-1)/3, j+1);
        require(y < (Nat(1)<<127), "predecessor guard");
        visit(2*y, j+1);
    }

    void run(Nat x) {
        Nat previous = 0, y = x;
        for (unsigned t = 0; t <= time_limit; ++t) {
            require(y < (Nat(1)<<124), "orbit guard");
            const unsigned old = best;
            if (t == 0 || y < floor) {
                visit(y, 0);
            } else if (y%6 == 4) {
                // A path via previous would already have met at time t-1.
                visit(previous%2 ? 2*y : (y-1)/3, 1);
            }
            if (best < old) {
                std::cout << decimal(x) << ' ' << decimal(floor) << ' '
                          << t << ' ' << best << ' ' << decimal(witness)
                          << ' ' << decimal(y) << '\n';
                if (best == 0) return;
            }
            previous = y;
            y = y%2 ? 3*y+1 : y/2;
        }
        throw std::runtime_error("no crossing of the floor");
    }
};
} // namespace

int main() {
    try {
        for (unsigned q : {42506684, 121181728, 94665305, 132945511}) {
            const Nat x = (Nat(q)<<48)-1;
            Search(x).run(x);
            Search(floor71).run(x);
        }
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
