// Lower bounds for the recurrence orders of OEIS A250351, widths 2 through 24.
// Build with c++ -std=c++17 -O3 orders.cpp -o orders. No external libraries.
#include <algorithm>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <type_traits>
#include <vector>

namespace {
using Word = std::uint64_t;
using Coeff = std::uint32_t;
using Vector = std::vector<Coeff>;
constexpr Coeff prime = 65521;
constexpr int max_width = 24;

void require(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

// Write the input as a + x_1 b. The two outputs (new slot absent/present)
// start at a+b. For each unchanged variable x, update
//   low += x * high, high += x * b.
// This gives low = (1+s)(a+b) + e_2 b and high = a+b+s b.
// The smallest five strides have fixed bounds to help vectorization.
template<int bit, class T>
void add_bits(T* low, T* high, const T* b, int size) {
    if constexpr (bit > 1) add_bits<bit/2>(low, high, b, size);
    for (int j = bit; j < size; j += 2*bit)
        for (int i = j; i < j+bit; ++i) {
            low[i] += high[i-bit];
            high[i] += b[i-bit];
        }
}

template<class T>
void apply_bits(T* low, T* high, const T* b, int size, int bit) {
    for (; bit < size; bit *= 2)
        for (int j = bit; j < size; j += 2*bit)
            for (int i = j; i < j+bit; ++i) {
                low[i] += high[i-bit];
                high[i] += b[i-bit];
            }
}

template<Coeff modulus, class T>
void step(const T* input, T* low, T* b, int size) {
    T* high = low + size;
    // Steps involving only the low bits can be done in cache-sized blocks.
    const int block = std::min(4096, size);
    for (int j = 0; j < size; j += block) {
        for (int i = j; i < j+block; ++i) {
            b[i] = input[2*i+1];
            low[i] = high[i] = input[2*i] + b[i];
        }
        if (block >= 32) {
            add_bits<16>(low+j, high+j, b+j, block);
            apply_bits(low+j, high+j, b+j, block, 32);
        } else apply_bits(low+j, high+j, b+j, block, 1);
    }
    apply_bits(low, high, b, size, block);
    for (int i = 0; i < 2*size; ++i) low[i] %= modulus;
}

// Before reduction each entry sums at most 2 + 2(k-1) + binom(k-1,2)
// residues. At k=21, p=251 the maximum is 58000, which fits in 16 bits.
template<Coeff modulus, class T = Coeff>
Vector terms(int k, int length) {
    const int size = 1 << (k-1);
    std::vector<T> state(2*size), next(2*size), b(size);
    Vector a(length);
    state.back() = 1;
    for (int n = -k; n < length; ++n) {
        if (n >= 0) a[n] = state[0];
        step<modulus>(state.data(), next.data(), b.data(), size);
        state.swap(next);
    }
    return a;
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

void binary_step(std::vector<Channel>& state, int i) {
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

Vector binary_terms(int k, int length) {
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

template<Coeff modulus>
Coeff inverse(Coeff x) {
    Word y = 1;
    for (unsigned e = modulus - 2; e; e >>= 1) {
        if (e & 1) y = y * x % modulus;
        x = Word(x) * x % modulus;
    }
    return static_cast<Coeff>(y);
}

// Stop Berlekamp--Massey just before the first increase to d.
// Only the separate convolution check below is needed for the proof.
template<Coeff modulus>
Vector witness(const Vector& input, int d) {
    using Item = std::conditional_t<(modulus <= 251), std::uint8_t, Coeff>;
    const std::vector<Item> a(input.begin(), input.end());
    std::vector<Item> q(d), old(d), temp(d);
    q[0] = old[0] = 1;
    int length = 0, previous = 0, last = -1;
    Coeff scale = 1;
    for (int i = 0; i < int(a.size()); ++i) {
        // 65536 * 250^2 fits in 32 bits. With p=65521 use 64 bits.
        Word dot = 0;
        if constexpr (modulus <= 251) {
            for (int t = 0; t <= length; t += 65536) {
                Coeff sum = 0;
                const int end = std::min(t + 65536, length + 1);
                for (int j = t; j < end; ++j) sum += Coeff(q[j]) * a[i-j];
                dot += sum;
            }
        } else {
            for (int j = 0; j <= length; ++j) dot += Word(q[j]) * a[i-j];
        }
        Coeff error = dot % modulus;
        if (!error) continue;
        if (i + 1 - length == d) {
            q.resize(length + 1);
            return Vector(q.begin(), q.end());
        }
        require(previous + i - last < d, "candidate too long");
        if (2*length <= i) std::copy_n(q.begin(), length + 1, temp.begin());
        Coeff factor = Word(modulus - error) * scale % modulus;
        for (int j = 0; j <= previous; ++j) {
            auto& x = q[i-last+j];
            if constexpr (modulus <= 251) {
                const std::uint16_t y = x + factor * old[j];
                x = y % modulus;
            } else {
                x = (x + Word(factor) * old[j]) % modulus;
            }
        }
        if (2*length <= i) {
            previous = length;
            old.swap(temp);
            length = i + 1 - length;
            last = i;
            scale = inverse<modulus>(error);
        }
    }
    throw std::runtime_error("no witness at this prime");
}

// Pack the history in reverse order. For discrepancy i the block of
// bits starting at n-1-i holds a[i], a[i-1], ... . The final zero
// word lets us read a block across the last word boundary.
using Bits = std::vector<Word>;

Bits pack(const Vector& a, bool reverse) {
    Bits result((a.size()+63)/64 + 1);
    for (int i = 0, n = int(a.size()); i < n; ++i) {
        const int j = reverse ? n-1-i : i;
        result[j/64] |= Word(a[i]) << (j%64);
    }
    return result;
}

Vector binary_witness(const Vector& a, int d) {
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

// Compute the coefficient window [L,L+d) of q(z) sum a_n z^n.
// Its only nonzero entry must be the last. Any recurrence of order
// less than d would force that entry to be zero as well.
Coeff verify(const Vector& a, const Vector& q, int d, Coeff modulus) {
    const int L = int(q.size()) - 1;
    require(0 <= L && L < d && int(a.size()) >= L + d, "bad witness length");
    // For k <= 18, d * 65520^2 < 2^50. At k=21, d * 250^2 < 2^37.
    // Computing a block of coefficients at a time keeps the sums in cache.
    constexpr int block = 4096;
    std::vector<Word> out(block);
    Coeff tail = 0;
    for (int t = 0; t < d; t += block) {
        const int count = std::min(block, d - t);
        std::fill(out.begin(), out.end(), 0);
        for (int j = 0; j <= L; ++j)
            for (int i = 0; i < count; ++i) out[i] += Word(q[j]) * a[t+i+L-j];
        for (int i = 0; i < count; ++i) {
            const Coeff value = out[i] % modulus;
            if (t+i == d-1) tail = value;
            else require(value == 0, "nonzero early entry");
        }
    }
    return tail;
}

Coeff binary_verify(const Vector& a, const Vector& q, int d) {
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

// Compare the local and ordinary transfers on smaller windows.
// Width 10 has full order at both small primes.
void check_small_primes() {
    constexpr int D = 3 << 8;
    for (int k = 6; k <= 10; ++k) {
        auto a = binary_terms(k, 2*D - 1);
        require(a == terms<2>(k, 2*D - 1), "binary transfer mismatch");
        if (k == 10) {
            auto q = binary_witness(a, D);
            require(q == witness<2>(a, D), "binary search mismatch");
            require(binary_verify(a, q, D) == 1 && verify(a, q, D, 2) == 1,
                    "binary verification failed");
            auto b = terms<251, std::uint16_t>(k, 2*D - 1);
            require(b == terms<251>(k, 2*D - 1), "small-prime transfer mismatch");
            require(verify(b, witness<251>(b, D), D, 251) != 0,
                    "small-prime verification failed");
        }
    }
}

int width(const std::string& text) {
    require(!text.empty() && text.find_first_not_of("0123456789") == std::string::npos,
            "width must be an integer");
    return std::stoi(text);
}

void certify(int k) {
    const int d = 3 << (k - 2);
    const Coeff p = k == 21 ? 251 : (k > 18 ? 2 : prime);
    Vector a;
    if (p == 2) a = binary_terms(k, 2*d-1);
    else if (p == 251) a = terms<251, std::uint16_t>(k, 2*d-1);
    else a = terms<prime>(k, 2*d-1);
    const Coeff w = k + 1;
    require(a[0] == 1 && a[1] == w % p && a[2] == w*w % p &&
            a[3] == (w*w*w - (k-1)) % p, "wrong initial terms");
    Vector q;
    Coeff tail;
    if (p == 2) {
        q = binary_witness(a, d);
        tail = binary_verify(a, q, d);
    } else {
        q = p == 251 ? witness<251>(a, d) : witness<prime>(a, d);
        tail = verify(a, q, d, p);
    }
    require(tail != 0, "zero last entry");
    std::cout << "k=" << k << " p=" << p << " order=" << d
              << " ell=" << q.size()-1 << " last=" << tail << std::endl;
}
}  // namespace

int main(int argc, char** argv) {
    try {
        const int first = argc == 1 ? 2 : width(argv[1]);
        const int last = argc == 1 ? 12 : (argc == 2 ? first : width(argv[2]));
        require(argc <= 3 && 2 <= first && first <= last && last <= max_width,
                "usage: orders [first [last]] with 2 <= first <= last <= 24");
        check_small_primes();
        for (int k = first; k <= last; ++k) certify(k);
        return 0;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
