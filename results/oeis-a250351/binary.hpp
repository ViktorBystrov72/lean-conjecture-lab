// Scalar reference for the four binary channels and the window test.
// Both order verifiers use the same mask convention and reflection.
#pragma once

#include <algorithm>
#include <bitset>
#include <cstdint>
#include <stdexcept>
#include <vector>

namespace a250351 {
using Word = std::uint64_t;
using Coeff = std::uint32_t;
using Vector = std::vector<Coeff>;

inline void require(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

// Reflection gives T(2r-k) = <u,u>, T(2r+1-k) = <u,M u> for u=M^r e.
// Both forms are symmetric. Only the diagonals contribute modulo two.
// Record the masks A with A = J A or with a legal transition A -> J A.
struct Middle {
    std::vector<int> fixed, edge;
    explicit Middle(int k) {
        for (int a = 0; a < (1 << k); ++a) {
            int b = 0;
            for (int i = 0; i < k; ++i) b = (b << 1) | (1-((a >> i) & 1));
            if (a == b) fixed.push_back(a);
            if ((a >> 1) & ~b) continue;
            int added = (a & 1) ? 0 : 1;
            for (int j = b ^ (a >> 1); j && added <= 2; j &= j-1) ++added;
            if (added <= 2) edge.push_back(a);
        }
    }
};

// Channel j stores the coefficient of e_j p at each mask. In the
// binary field only j = 0,1,2,3 are needed. Each word works on 64 masks
// at once. See the local rule in Section 9 and ShiftedArraysChannels.lean.
struct Channel {
    Word p, s, t, u;
};

inline void local(Channel& low, Channel& high) {
    const Word a = low.p, b = high.p, c = low.s, d = high.s;
    const Word f = low.t, g = high.t, r = low.u, v = high.u;
    const Word m = b ^ d, n = c ^ g, l = f ^ v;
    low = {m ^ g, a ^ c ^ d ^ l, n ^ r ^ v, l ^ r};
    high = {m, a ^ b ^ n, a ^ d ^ f ^ g, f ^ n};
}

// For the first six bit positions each pair is inside one word.
template<int index>
void within_word(std::vector<Channel>& state) {
    constexpr int bit = 1 << index;
    constexpr Word mask = ~Word(0) / ((Word(1) << bit) + 1);
    for (auto& x : state) {
        Channel low{x.p & mask, x.s & mask, x.t & mask, x.u & mask};
        Channel high{(x.p >> bit) & mask, (x.s >> bit) & mask,
                     (x.t >> bit) & mask, (x.u >> bit) & mask};
        local(low, high);
        x = {low.p | (high.p << bit), low.s | (high.s << bit),
             low.t | (high.t << bit), low.u | (high.u << bit)};
    }
}

inline void binary_step(std::vector<Channel>& state, int i) {
    switch (i) {
    case 0: return within_word<0>(state);
    case 1: return within_word<1>(state);
    case 2: return within_word<2>(state);
    case 3: return within_word<3>(state);
    case 4: return within_word<4>(state);
    case 5: return within_word<5>(state);
    }
    const int bit = 1 << (i-6);
    for (int j = 0; j < int(state.size()); j += 2*bit)
        for (int t = j; t < j+bit; ++t) local(state[t], state[t+bit]);
}

// The new slot replaces the outgoing one in place. After i steps the
// logical low bit is at physical position i modulo k.
struct Readout {
    std::vector<int> fixed, edge;

    Readout(const Middle& middle, int k, int i) {
        auto rotate = [k, i](unsigned a) {
            return int(((a << i) | (a >> (k-i))) & ((1u << k)-1));
        };
        for (int a : middle.fixed) fixed.push_back(rotate(a));
        for (int a : middle.edge) edge.push_back(rotate(a));
    }

    static Coeff parity(const std::vector<Channel>& state, const std::vector<int>& masks) {
        Word x = 0;
        for (int a : masks) x ^= state[a/64].p >> (a%64);
        return x & 1;
    }
};

inline Vector binary_terms(int k, int length) {
    require(k >= 6, "binary transfer requires at least 64 masks");
    const Middle middle(k);
    std::vector<Readout> readout;
    for (int i = 0; i < k; ++i) readout.emplace_back(middle, k, i);

    Vector a(length);
    std::vector<Channel> state(1 << (k-6));
    state.back().p = Word(1) << 63;
    for (int j = -k, i = 0; j < length; j += 2, i = (i+1)%k) {
        if (j >= 0) a[j] = Readout::parity(state, readout[i].fixed);
        if (j+1 >= 0 && j+1 < length) a[j+1] = Readout::parity(state, readout[i].edge);
        binary_step(state, i);
    }
    return a;
}

// Pack the history in reverse order. For discrepancy i the block of
// bits starting at n-1-i holds a[i], a[i-1], ... . The final zero
// word lets us read a block across the last word boundary.
using Bits = std::vector<Word>;

inline Bits pack(const Vector& a, bool reverse) {
    Bits result((a.size()+63)/64 + 1);
    for (int i = 0, n = int(a.size()); i < n; ++i) {
        const int j = reverse ? n-1-i : i;
        result[j/64] |= Word(a[i]) << (j%64);
    }
    return result;
}

inline Vector binary_witness(const Vector& a, int d) {
    const int n = int(a.size());
    const Bits history = pack(a, true);
    Bits q((d+63)/64 + 1), old(q.size()), temp(q.size());
    q[0] = old[0] = 1;
    int length = 0, previous = 0, last = -1;
    for (int i = 0; i < n; ++i) {
        const int offset = n-1-i, right = offset%64, top = length/64;
        const Word* row = history.data() + offset/64;
        Word dot = 0;
        if (right == 0) {
            for (int j = 0; j <= top; ++j) dot ^= q[j] & row[j];
        } else {
            for (int j = 0; j <= top; ++j)
                dot ^= q[j] & ((row[j] >> right) | (row[j+1] << (64-right)));
        }
        if (!(std::bitset<64>(dot).count() & 1)) continue;
        require(i + 1 - length <= d, "binary candidate too long");
        if (i + 1 - length == d) {
            Vector result(length + 1);
            for (int j = 0; j <= length; ++j) result[j] = (q[j/64] >> (j%64)) & 1;
            return result;
        }

        // q ^= old << (i-last). Neither a shift by 64 nor an unaligned
        // load is needed. The reserved word receives any final carry.
        const int shift = i-last, left = shift%64;
        require(previous + shift < d, "binary update too long");
        if (2*length <= i) std::copy_n(q.begin(), top + 1, temp.begin());
        Word* at = q.data() + shift/64;
        if (left == 0) {
            for (int j = 0; j <= previous/64; ++j) at[j] ^= old[j];
        } else {
            Word carry = 0;
            for (int j = 0; j <= previous/64; ++j) {
                at[j] ^= (old[j] << left) | carry;
                carry = old[j] >> (64-left);
            }
            at[previous/64+1] ^= carry;
        }
        if (2*length <= i) {
            previous = length;
            old.swap(temp);
            length = i + 1 - length;
            last = i;
        }
    }
    throw std::runtime_error("no binary witness");
}

inline Coeff binary_verify(const Vector& a, const Vector& q, int d) {
    const int L = int(q.size()) - 1;
    require(0 <= L && L < d && int(a.size()) >= L + d, "bad binary witness length");
    const Bits series = pack(a, false);
    Bits product((d+63)/64);
    // A set bit of q at j contributes the d bits starting at a[L-j].
    for (int j = 0; j <= L; ++j) if (q[j]) {
        const int start = L-j, r = start%64;
        const Word* input = series.data() + start/64;
        if (r == 0) {
            for (std::size_t t = 0; t < product.size(); ++t) product[t] ^= input[t];
        } else {
            for (std::size_t t = 0; t < product.size(); ++t)
                product[t] ^= (input[t] >> r) | (input[t+1] << (64-r));
        }
    }
    for (int i = 0; i < d-1; ++i)
        require(((product[i/64] >> (i%64)) & 1) == 0, "nonzero early binary entry");
    return (product.back() >> ((d-1)%64)) & 1;
}

// When k is odd, no mask is its own reflected complement. The odd
// terms vanish modulo two. A witness v for a[2], a[4], ... lifts to
// q[2*j] = v[j], q[2*j+1] = 0, including a trailing zero. Its window
// alternates zeros and the verified short window (order_of_half_witness).
inline Vector positive_even(const Vector& a) {
    require(a.size() % 2 == 1, "incomplete binary window");
    Vector half(a.size()/2);
    for (std::size_t i = 0; i < half.size(); ++i) {
        require(a[2*i+1] == 0, "nonzero odd term");
        half[i] = a[2*i+2];
    }
    return half;
}
}  // namespace a250351
