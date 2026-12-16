// Faster binary witness search and an independent convolution.
// C++20. Polynomial coefficients are packed low bit first.
#pragma once

#include "binary.hpp"
#include <bit>
#include <utility>

#if defined(__aarch64__) && defined(__ARM_FEATURE_CRYPTO)
#include <arm_neon.h>
#elif defined(__PCLMUL__)
#include <wmmintrin.h>
#endif

namespace a250351::gf2 {

inline void trim(Bits& a) {
    while (!a.empty() && !a.back()) a.pop_back();
}

inline int degree(const Bits& a) {
    return a.empty() ? -1 : 64*int(a.size()) - 1 - std::countl_zero(a.back());
}

// Add x^shift b, without aliasing a and b.
inline void add(Bits& a, const Bits& b, int shift = 0) {
    if (b.empty()) return;
    const int h = shift/64, r = shift%64;
    a.resize(std::max(a.size(), h+b.size()+(r != 0)));
    if (r == 0) {
        for (std::size_t i = 0; i < b.size(); ++i) a[h+i] ^= b[i];
    } else {
        Word carry = 0;
        for (std::size_t i = 0; i < b.size(); ++i) {
            a[h+i] ^= carry ^ (b[i] << r);
            carry = b[i] >> (64-r);
        }
        a[h+b.size()] ^= carry;
    }
    trim(a);
}

inline Bits high(const Bits& a, int shift) {
    const int h = shift/64, r = shift%64;
    if (h >= int(a.size())) return {};
    Bits b(a.begin()+h, a.end());
    if (r != 0) {
        for (std::size_t i = 0; i+1 < b.size(); ++i)
            b[i] = (b[i] >> r) | (b[i+1] << (64-r));
        b.back() >>= r;
        trim(b);
    }
    return b;
}

struct DoubleWord { Word lo, hi; };

inline DoubleWord product(Word a, Word b) {
#if defined(__aarch64__) && defined(__ARM_FEATURE_CRYPTO)
    auto c = vmull_p64(a, b);
    return {Word(c), Word(c >> 64)};
#elif defined(__PCLMUL__)
    auto x = std::bit_cast<__m128i>(DoubleWord{a, 0});
    auto y = std::bit_cast<__m128i>(DoubleWord{b, 0});
    return std::bit_cast<DoubleWord>(_mm_clmulepi64_si128(x, y, 0));
#else
    DoubleWord c{0, 0};
    for (; b; b &= b-1) {
        int r = std::countr_zero(b);
        c.lo ^= a << r;
        if (r) c.hi ^= a >> (64-r);
    }
    return c;
#endif
}

// Multiply n words by n words into 2n words. Above eight words n is
// even at each split. The scratch space has 4n words, of which the
// third recursive product uses 2n for its own scratch space.
inline void karatsuba(Word* out, const Word* a, const Word* b, int n, Word* tmp) {
    if (n <= 8) {
        std::fill_n(out, 2*n, Word(0));
        for (int i = 0; i < n; ++i) {
            Word carry = 0;
            for (int j = 0; j < n; ++j) {
                auto c = product(a[i], b[j]);
                out[i+j] ^= carry ^ c.lo;
                carry = c.hi;
            }
            out[i+n] = carry;
        }
        return;
    }
    const int h = n/2;
    karatsuba(out, a, b, h, tmp);
    karatsuba(out+n, a+h, b+h, h, tmp);
    for (int i = 0; i < h; ++i) {
        tmp[i] = a[i] ^ a[i+h];
        tmp[h+i] = b[i] ^ b[i+h];
    }
    Word* mid = tmp+n;
    karatsuba(mid, tmp, tmp+h, h, mid+n);
    for (int i = 0; i < n; ++i) mid[i] ^= out[i] ^ out[i+n];
    for (int i = 0; i < n; ++i) out[i+h] ^= mid[i];
}

inline Bits multiply(const Bits& a, const Bits& b) {
    if (a.size() < b.size()) return multiply(b, a);
    if (b.empty()) return {};
    if (b.size() == 1 && b[0] == 1) return a;
    int n = int(b.size()), depth = 0;
    while (n > 8) {
        n = (n+1)/2;
        ++depth;
    }
    n <<= depth;
    Bits out(a.size()+2*n), tmp(8*n);
    Word *x = tmp.data(), *y = x+n, *z = y+n;
    std::copy(b.begin(), b.end(), y);
    for (int i = 0; i < int(a.size()); i += n) {
        const int used = std::min(n, int(a.size())-i);
        std::copy_n(a.data()+i, used, x);
        std::fill(x+used, x+n, Word(0));
        karatsuba(z, x, y, n, z+2*n);
        for (int j = 0; j < 2*n; ++j) out[i+j] ^= z[j];
    }
    trim(out);
    return out;
}

inline Bits dot(const Bits& a, const Bits& b, const Bits& u, const Bits& v) {
    Bits r = multiply(a, u);
    add(r, multiply(b, v));
    return r;
}

// Rows express the two current remainders in terms of the input pair.
struct Matrix {
    Bits p{1}, q, r, s{1};

    void divide(Bits& a, const Bits& b) {
        while (degree(a) >= degree(b)) {
            int j = degree(a)-degree(b);
            add(a, b, j);
            add(p, r, j);
            add(q, s, j);
        }
        p.swap(r);
        q.swap(s);
    }

    Matrix operator*(const Matrix& b) const {
        return {dot(p, q, b.p, b.r), dot(p, q, b.q, b.s),
                dot(r, s, b.p, b.r), dot(r, s, b.q, b.s)};
    }
};

// Half-GCD search. Stop once the second remainder has degree below
// cut. The high parts suffice to propose the early Euclidean steps.
// Correctness of a certificate never relies on the search.
inline Matrix reduce(const Bits& a, const Bits& b, int length) {
    const int n = degree(a), cut = n-length;
    if (degree(b) < cut) return {};
    if (n > 2*length+4) {
        const int h = n-2*length;
        return reduce(high(a, h), high(b, h), length);
    }
    if (length <= 384) {
        Matrix u;
        Bits x = a, y = b;
        while (degree(y) >= cut) {
            u.divide(x, y);
            x.swap(y);
        }
        return u;
    }
    Matrix u = reduce(a, b, length/2);
    Bits y = dot(u.r, u.s, a, b);
    if (degree(y) < cut) return u;
    Bits x = dot(u.p, u.q, a, b);
    u.divide(x, y);
    if (degree(x) < cut) return u;
    return reduce(y, x, degree(y)-cut) * u;
}

inline Vector search(const Vector& a, int d) {
    int n = 2*d-1;
    require(d > 0 && int(a.size()) == n, "wrong binary series length");
    Bits power(n/64+1), history = pack(a, true);
    power.back() = Word(1) << (n%64);
    trim(history);
    // Reduce (x^n, reversed series). Reverse the multiplier of the
    // second input to get a candidate for the original series.
    Bits p = reduce(power, history, d-1).s;
    int ell = degree(p);
    require(0 <= ell && ell < d, "bad Euclidean multiplier");
    Vector q(ell+1);
    for (int i = 0; i <= ell; ++i) q[ell-i] = (p[i/64] >> (i%64)) & 1;
    return q;
}

inline bool verify(const Vector& a, const Vector& q, int d) {
    const int ell = int(q.size())-1;
    require(0 <= ell && ell < d && int(a.size()) >= ell+d, "bad convolution window");
    Bits u = pack(a, false), v = pack(q, false);
    trim(u);
    trim(v);
    Bits c = multiply(u, v);
    if (degree(c) < ell+d-1) return false;
    for (int i = 0; i < d; ++i) {
        int j = ell+i;
        if (((c[j/64] >> (j%64)) & 1) != Word(i == d-1)) return false;
    }
    return true;
}
}  // namespace a250351::gf2
