// Integer-only accelerated tails shared by the finite searches.
#pragma once

#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>

namespace collatz_tail {
using Nat = __uint128_t;
constexpr Nat floor71 = Nat(1) << 71;
constexpr Nat limit = Nat(1) << 75;
constexpr unsigned chunk = 14;
constexpr unsigned size = 1u << chunk;
constexpr unsigned time_limit = 10000;
constexpr Nat scale = 1000000000000ULL;

inline std::string decimal(Nat n) {
    return n < 10 ? std::to_string(unsigned(n)) : decimal(n / 10) + char('0' + n % 10);
}

inline void require(bool test, const std::string& message) {
    if (!test) throw std::runtime_error(message);
}

struct Record {
    unsigned time = 0;
    Nat start = 0;

    void add(unsigned t, Nat x) {
        if (t > time || (t == time && x < start)) {
            time = t;
            start = x;
        }
    }
};

// A shortcut is a halving, preceded by an odd operation when needed.
inline unsigned step(Nat& y) {
    if (y & 1) {
        if (y >> 124) throw std::overflow_error("odd step needs a larger integer");
        y = (3 * y + 1) >> 1;
        return 2;
    }
    y >>= 1;
    return 1;
}

struct Jump {
    unsigned multiplier;
    unsigned offset;
    unsigned duration;
};

inline std::array<Jump, size> jumps;
inline std::array<unsigned, size> small;

inline unsigned literal(Nat y) {
    unsigned ticks = 0;
    while (y != 1) {
        ticks += step(y);
        if (ticks > time_limit) throw std::runtime_error("literal tail did not finish");
    }
    return ticks;
}

inline unsigned tail(Nat y) {
    unsigned ticks = 0;
    while (y >= size) {
        if (y >> 115) {
            ticks += step(y);
        } else {
            // No visit to one before the end of this chunk is possible.
            // 3^14 < 2^23 and the shifted input is below 2^101.
            const Jump& j = jumps[unsigned(y) & (size - 1)];
            y = (y >> chunk) * j.multiplier + j.offset;
            ticks += j.duration;
        }
        if (ticks > time_limit) throw std::runtime_error("accelerated tail did not finish");
    }
    if (!y) throw std::runtime_error("zero is not a positive input");
    return ticks + small[unsigned(y)];
}

inline void prepare_jumps() {
    for (unsigned r = 0; r < size; ++r) {
        Nat y = r;
        unsigned a = 1, t = 0;
        for (unsigned i = 0; i < chunk; ++i) {
            if (y & 1) a *= 3;
            t += step(y);
        }
        jumps[r] = {a, unsigned(y), t};
        if (r) small[r] = literal(r);
    }
    for (unsigned r = 0; r < size; ++r) {
        Nat x = (Nat(1) << 72) + r;
        require(tail(x) == literal(x), "chunk self-test failed");
    }
}
} // namespace collatz_tail
