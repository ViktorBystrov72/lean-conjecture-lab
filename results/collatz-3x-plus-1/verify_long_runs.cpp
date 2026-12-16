// All x = q*2^48-1 in [2^71, 2^75). The first 48 shortcuts are odd.
// A second test looks for early collisions with smaller starts.
// The Python driver replays every overflow with arbitrary precision.
#include "collatz_tail.hpp"
#include <algorithm>

using namespace collatz_tail;

namespace {
constexpr unsigned width = 48;
constexpr unsigned budget = 32;

struct Inverse {
    Nat x;
    Nat top[budget+1];

    explicit Inverse(Nat start) : x(start) {
        top[0] = x-1;
        top[1] = 3*top[0]+1;
        for (unsigned k = 2; k <= budget; ++k) {
            // For every positive n, C^2(n) <= (3n+2)/2.
            top[k] = std::max(top[k-1], (3*top[k-2]+2)/2);
        }
    }

    bool reached(Nat y, unsigned k) const {
        if (y < x) return true;
        if (k == 0 || y > top[k] || y%3 == 0) return false;
        if (y%6 == 4 && reached((y-1)/3, k-1)) return true;
        return reached(2*y, k-1);
    }

    unsigned first(unsigned descent) const {
        Nat y = x;
        for (unsigned t = 0; t < descent; ++t) {
            if (reached(y, budget)) return t;
            // The full prefix to descent was already checked for overflow.
            y = y&1 ? 3*y+1 : y/2;
        }
        return descent;
    }
};
} // namespace

int main() {
    try {
        prepare_jumps();
        Record descent, arrival, meeting, periodic;
        Nat a = 1;
        for (unsigned i = 0; i < width; ++i) a *= 3;
        unsigned done = 0, deferred = 0;
        const unsigned low = unsigned(floor71 >> width), high = unsigned(limit >> width);
        for (unsigned q = low+1; q <= high; ++q) {
            const Nat x = (Nat(q) << width)-1;
            Nat y = a*q-1;
            unsigned t = 2*width;
            try {
                while (y >= x) {
                    t += step(y);
                    if (t > time_limit) throw std::runtime_error("no descent for " + decimal(x));
                }
                const unsigned time = t + tail(y);
                descent.add(t, x);
                arrival.add(time, x);
                const bool allowed = x%9 == 1 || x%9 == 7;
                // A descent is itself a meeting with a zero-step partner.
                // q runs in increasing order, so a tie cannot improve a record.
                if (t > meeting.time || (allowed && t > periodic.time)) {
                    const unsigned early = Inverse(x).first(t);
                    meeting.add(early, x);
                    if (allowed) periodic.add(early, x);
                }
                ++done;
            } catch (const std::overflow_error&) {
                std::cout << "deferred " << decimal(x) << '\n';
                ++deferred;
            }
        }
        require(done+deferred == high-low, "incomplete range");
        std::cout << "done " << done << "\nretry " << deferred
                  << "\ndescent " << descent.time << ' ' << decimal(descent.start)
                  << "\narrival " << arrival.time << ' ' << decimal(arrival.start)
                  << "\nmeeting " << meeting.time << ' ' << decimal(meeting.start)
                  << "\nperiodic_filter " << periodic.time << ' ' << decimal(periodic.start)
                  << '\n';
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
